"""Verify frozen trial sources and summarize recorded times in whole seconds."""
from datetime import datetime
from hashlib import sha256
from pathlib import Path

tests = Path(__file__).resolve().parent
logs = tests / "logs"


def verify(manifest, cohort):
    for row in (tests / manifest).read_text().splitlines():
        digest, filename = row.split()
        archive = logs / cohort / (filename + ".txt")
        src = archive if archive.exists() else tests.parent / filename
        if sha256(src.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Hash mismatch for {src}")


def timestamp(path):
    return datetime.fromisoformat(path.read_text().strip().replace("Z", "+00:00"))


verify("cohort.sha256", "cohort")
verify("current.sha256", "second")
for name, model, stamp in [
    ("Quota", "Sol", "sol"), ("Score", "Terra", "terra"),
    ("Routes", "Sol", "paths"), ("Map", "Sol", "map"),
]:
    folder = logs / name
    if (folder / "first.lean.txt").read_bytes() != (tests / (name + ".lean")).read_bytes():
        raise SystemExit(f"{name} was edited after the measured submission")
    start = timestamp(logs / (stamp + "-start"))
    submitted = timestamp(folder / "submitted")
    finished = timestamp(folder / "finished")
    code = int((folder / "status").read_text())
    print(f"{name:7} {model:5} dispatched to submission {(submitted - start).total_seconds():2.0f}s"
          f"   Lean {(finished - submitted).total_seconds():.0f}s   exit {code}")
