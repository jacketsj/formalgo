"""Run a disposable, one-submission translation trial.

From the Lean project root run
    lake env python3 -B -m AlgoFramework.Bench.workspace Periodic
Give a fresh author only the printed directory and its referenced paper.
The author's single command is python3 -B submit.py with the draft on stdin.
The reviewer receives the unedited text and diagnostics on stdout. The files
expire when the check ends. No attempt is saved in the checkout.
"""
import argparse
from contextlib import redirect_stdout
from dataclasses import dataclass
from io import StringIO
import json
import os
from pathlib import Path
import re
import shutil
import sys
from tempfile import TemporaryDirectory
import time

from .one import EXTENSIONS, check

ROOT = Path(__file__).resolve().parents[1]
PAPERS = ROOT / "Applications/paper/translations"
LOCAL = ROOT.parent / ".lake/build/lib/lean"


@dataclass(frozen=True)
class Task:
    root: str
    guides: tuple
    supplements: tuple = ()


CASES = {
    "Young": Task("Engine.WithEstimates", ("ANALYSIS", "ESTIMATES", "COMPOSE", "POTENTIALS", "STREAMS")),
    "Ellipsoid": Task("Engine.BasicGeometry", ("ANALYSIS", "GEOMETRY", "ESTIMATES")),
    "WeightedMatching": Task("Engine.BasicAnalysis", ("WRITING", "ANALYSIS")),
    "Breadth": Task("Engine.Basic", ("LOCAL",)),
    "Depth": Task("Engine.Basic", ("LOCAL", "LINKS")),
    "Shortest": Task("Engine.Basic", ("LOCAL", "CHOICE")),
    "Labels": Task("Engine.Basic", ("TABLES",)),
    "SparseCover": Task("Engine.WithAveraging", ("AFFINE", "TABLES", "TAILS")),
    "Padding": Task("Engine.WithAveraging", ("AFFINE", "BOUNDED", "TABLES", "TAILS")),
    "SparseCoverRounding": Task("Engine.BasicChance", ("TABLES", "TAILS")),
    "PaddingRounding": Task("Engine.BasicChance", ("BOUNDED", "TABLES", "TAILS")),
    "Packing": Task("Engine.WithStochasticEstimates",
                    ("ANALYSIS", "ESTIMATES", "POTENTIALS", "TAILS", "COMPOSE", "STREAMS")),
    "Periodic": Task("Engine.Basic", ("STREAMS",)),
    "OrderedUpdates": Task("Engine.Basic", ("DEVICE", "TREES")),
    "MetricCenters": Task("Engine.BasicAnalysis", ("ANALYSIS",)),
    "FractionalCover": Task("Engine.BasicAnalysis", ("ANALYSIS", "DECAY")),
    **{case: Task("Engine.WithIncidence", ("ANALYSIS", "COMPOSE", "INCIDENCE"), ("Network",))
       for case in ("Scaling", "Blocking", "Preflow")},
}


def compiler_path(stage):
    """Keep one coherent set of project interfaces while an author works.

    Lake may replace object files during another build. The small interface
    trees for this project are copied once before dispatch. The immutable
    external dependencies and Formalgo remain on their original paths.
    """
    for module in ("Engine", "MachineKit"):
        directory = LOCAL / module
        for original in directory.rglob("*.olean"):
            target = stage / original.relative_to(LOCAL)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(original, target)
    return str(stage) + os.pathsep + os.environ["LEAN_PATH"]


def author_path(stage, local=LOCAL, root=None):
    """Replace the project module tree with the reviewed pure surface.

    The compiler receives the ordinary Lake environment only after the
    mathematical file has been checked in this smaller environment. This
    enforces an import boundary. Author access to other files is governed
    separately by the task instructions.
    """
    paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    if LOCAL not in paths:
        raise ValueError("Run with lake env from the Lean project root")
    allowed = (ROOT / "Bench/AuthorBoundary.lean").read_text()
    names = set(re.findall(r"`(Engine\.[\w.]+)", allowed))
    names.update(EXTENSIONS.get(root, ()))
    for name in names:
        relative = Path(*name.split(".")).with_suffix(".olean")
        original = local / relative
        if not original.is_file():
            raise FileNotFoundError(f"Build +Bench.AuthorBoundary first. Missing {name}")
        target = stage / relative
        target.parent.mkdir(exist_ok=True, parents=True)
        target.symlink_to(original)
    external = [p for p in paths if p != LOCAL and not (p / "Engine").exists()]
    return os.pathsep.join(str(p) for p in [stage, *external])


def prepare(directory, name):
    task = CASES[name]
    directory.mkdir()
    brief = (PAPERS / f"{name}.md").read_text()
    header = (f"Use exactly one import, `import {task.root}`. "
              "The runner encloses the source in namespace `Submission`. "
              "Put each `build_all` request on its own line at the end. "
              "For example, `build_all verified within time for result from ok` "
              "uses the source theorem `ok` and the work estimate `time`. "
              "The runner checks all three models.\n\n")
    (directory / "TASK.md").write_text(header + brief)
    for guide in task.guides:
        shutil.copy(ROOT / "Engine" / f"{guide}.md", directory)
    for brief in task.supplements:
        shutil.copy(PAPERS / f"{brief}.md", directory)
    shutil.copyfile(ROOT / "Bench/handin.py", directory / "submit.py")


def trial(name, folder, timeout):
    task = CASES[name]
    compiler = folder / "compiler"
    target = compiler_path(compiler)
    search = author_path(folder / "reviewed", compiler, task.root)
    directory = folder / "author"
    prepare(directory, name)
    submission = directory / "Submission.lean"
    start = time.monotonic()
    print(json.dumps({"workspace": str(directory), "import": task.root,
                      "read": sorted(p.name for p in directory.glob("*.md"))}), flush=True)
    while not submission.is_file():
        if time.monotonic() - start >= timeout:
            return {"status": 124, "error": "No submission before timeout"}
        time.sleep(0.1)
    received = time.monotonic()
    source = submission.read_text()
    output = StringIO()
    timings = {}
    with redirect_stdout(output):
        rc = check(source, folder, source_path=search, target_path=target,
                   required_root=task.root, scoped=True, timings=timings)
    status = folder / "source-status"
    return {"task": name, "author_s": round(received - start, 1),
            "check_s": round(time.monotonic() - received, 1),
            "source_status": int(status.read_text()) if status.is_file() else None,
            "status": rc, "source": source, "output": output.getvalue(), **timings}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=CASES)
    parser.add_argument("--timeout", type=int, default=600, help="seconds for the author")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="formalgo-author-") as temp:
        result = trial(args.case, Path(temp), args.timeout)
    print(json.dumps(result, ensure_ascii=False))
    return result["status"]


if __name__ == "__main__":
    sys.exit(main())
