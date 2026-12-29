"""Verify and report archived first submissions across benchmark rounds."""

import json
import subprocess
import sys
from datetime import datetime
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GROUPS = ("Trials", "MachineTests", "Bench", "Workshop", "Applications")
LOG_FILES = ("first.lean.txt", "status", "submitted", "finished", "output")
# Preserve the existing entries so removing a log and its manifest row cannot hide a result.
BASELINE_COUNT = 83
BASELINE_HASH = "8b32b537ba26612e955a1a2fd70a98f5b6919db435710a68200d9c995de0264d"
MACHINE_STARTS = {"sol": "Quota", "terra": "Score", "paths": "Routes", "map": "Map"}


def check_hash(path, expected):
    if not path.is_file():
        raise ValueError(f"Missing archived file {path}")
    if sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f"Hash mismatch for {path}")


def clock(text):
    return datetime.fromisoformat(text.strip().replace("Z", "+00:00"))


def read_attempt(root, entry):
    folder = root / entry["group"] / "logs" / entry["task"]
    submitted = clock((folder / "submitted").read_text())
    finished = clock((folder / "finished").read_text())
    start = (root / entry["start"]).read_text()
    model = entry["model"]
    if entry["group"] == "Trials":
        _, model, begin = next(
            line.split("\t") for line in start.splitlines()
            if line.split("\t", 1)[0] == entry["task"]
        )
        start = f"{submitted.date()}T{begin}+00:00"
    dispatch = (submitted - clock(start)).total_seconds()
    lean = (finished - submitted).total_seconds()
    # Bench's original reporter treats nonpositive dispatch intervals as missing.
    if entry["group"] == "Bench" and dispatch <= 0:
        dispatch = None
    return {
        "model": model, "dispatch_seconds": dispatch, "lean_seconds": lean,
        "exit": int((folder / "status").read_text()),
    }


def discovered(root):
    clients = set()
    for group in GROUPS:
        logs = root / group / "logs"
        for path in logs.iterdir():
            if path.is_dir() and (
                any((path / name).exists() for name in LOG_FILES)
                or (root / group / f"{path.name}.lean").is_file()
            ):
                clients.add((group, path.name))
            if path.is_file() and path.name.endswith("-start"):
                name = path.name.removesuffix("-start")
                if group == "MachineTests":
                    name = MACHINE_STARTS.get(name, name)
                clients.add((group, name))
    for name in ("starts.tsv", "followup.tsv"):
        for row in (root / "Trials" / name).read_text().splitlines():
            clients.add(("Trials", row.split("\t", 1)[0]))
    return clients


def verify(root=ROOT, manifest=None):
    """Return verified attempts. Raise ValueError if archive checks fail."""
    if manifest is None:
        manifest = root / "Bench" / "history.json"
    archive = json.loads(manifest.read_text())
    for name, digest in archive["files"].items():
        check_hash(root / name, digest)

    attempts = archive["attempts"]
    baseline = json.dumps(attempts[:BASELINE_COUNT], sort_keys=True).encode()
    if sha256(baseline).hexdigest() != BASELINE_HASH:
        raise ValueError("Historical first-submission entries changed; append new registrations")
    registered = set()
    for entry in attempts:
        group, task = entry["group"], entry["task"]
        key = (group, task)
        if key in registered:
            raise ValueError(f"Duplicate archive entry {group}/{task}")
        registered.add(key)
        folder = root / group / "logs" / task
        if not set(LOG_FILES).issubset(entry["files"]):
            raise ValueError(f"Missing required log entries for {group}/{task}")
        for name, digest in entry["files"].items():
            check_hash(folder / name, digest)
        if entry["start"] not in archive["files"]:
            raise ValueError(f"Unpinned start file for {group}/{task}")
        for field, value in read_attempt(root, entry).items():
            if entry[field] != value:
                raise ValueError(f"Incorrect {field} for {group}/{task}")

    found = discovered(root)
    if registered != found:
        discrepancies = [
            *(f"Unregistered client {group}/{task}" for group, task in sorted(found - registered)),
            *(f"Missing client {group}/{task}" for group, task in sorted(registered - found)),
        ]
        raise ValueError("\n".join(discrepancies))

    for name in ("library.sha256", "staging.sha256"):
        for row in (root / "Trials" / name).read_text().splitlines():
            digest, filename = row.split()
            check_hash(root / filename, digest)
    versions = ("compiler", "map", "literals", "traversal", "occupancy", "invariants", "substitution")
    for version in versions:
        for line in (root / f"Applications/{version}.sha256").read_text().splitlines():
            digest, name = line.split()
            snapshot = root / "Applications/snapshot"
            candidates = [root / name, snapshot / (name + ".txt"), (snapshot / name).with_suffix(".map.txt")]
            candidates.extend(snapshot / (name + "." + label + ".txt")
                              for label in versions)
            if not any(p.is_file() and sha256(p.read_bytes()).hexdigest() == digest for p in candidates):
                raise ValueError(f"Missing {version} version of {name}")
    for group in ("MachineTests", "Workshop"):
        result = subprocess.run(
            [sys.executable, str(root / group / "report.py")],
            cwd=root, capture_output=True, text=True, check=False,
        )
        if result.returncode:
            raise ValueError(f"{group} report verification failed: {result.stderr.strip()}")
    return attempts


def seconds(value):
    return "" if value is None else f"{value:g}"


def report(attempts):
    print("| Group | Round | Task | Model | Dispatch to submission (s) | Lean (s) | First check |")
    print("| --- | --- | --- | --- | ---: | ---: | --- |")
    for entry in attempts:
        outcome = "Pass" if entry["exit"] == 0 else f"Fail (exit {entry['exit']})"
        print(f"| {entry['group']} | {entry['round']} | {entry['task']} | {entry['model']} | "
              f"{seconds(entry['dispatch_seconds'])} | {seconds(entry['lean_seconds'])} | {outcome} |")


if __name__ == "__main__":
    try:
        report(verify())
    except (OSError, ValueError) as error:
        raise SystemExit(str(error)) from error
