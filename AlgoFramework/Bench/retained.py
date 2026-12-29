"""Recheck archived author sources unchanged against the current Lean library.

Run python3 -B -m Bench.retained from AlgoFramework. This is a compatibility
check. Only an independent first submission is evidence about ease of use.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory

from Bench.history import ROOT, verify
from Bench.workspace import compiler_path


def selected(attempts, all_sources):
    """Retain passes and later fixes without revising any original score."""
    locked = set((ROOT / "Bench/retained.txt").read_text().splitlines())
    seen = set()
    for entry in attempts:
        if "source-status" not in entry["files"]:
            continue
        task = entry["task"]
        client = ROOT / entry["group"] / "logs" / task
        passed = entry["exit"] == 0
        if not passed and task not in locked and not all_sources:
            continue
        if int((client / "source-status").read_text()) != 0:
            if passed:
                raise ValueError(f"Invalid source status for {task}")
            # A later interface correction can also repair a mathematical
            # elaboration failure. Replay the exact original if locked.
            if task not in locked:
                continue
        seen.add(task)
        yield client
    if locked - seen:
        raise ValueError(f"Missing archived clients {sorted(locked - seen)}")


def replay(folder):
    source = (folder / "first.lean.txt").read_text()
    # Separate processes isolate stdout, imported names and compiler environments.
    with TemporaryDirectory() as where:
        result = subprocess.run(
            [sys.executable, "-B", "-c",
             "from Bench.one import check; import sys, pathlib; "
             "sys.exit(check(sys.stdin.read(), pathlib.Path(sys.argv[1])))", where],
            input=source, text=True, cwd=ROOT, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, check=False)
    return folder.name, result.returncode, result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-sources", action="store_true",
                        help="also diagnose every source whose mathematical proof passed")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("names", nargs="*", help="restrict this run to named cases")
    args = parser.parse_args()
    wanted = set(args.names)
    folders = [p for p in selected(verify(), args.all_sources)
               if not wanted or p.name in wanted]
    missing = wanted - {p.name for p in folders}
    if missing or not folders:
        parser.error(f"No retained source for {sorted(missing)}")
    repo = ROOT.parent
    subprocess.run(["lake", "build", "+Bench.AuthorBoundary", "+MachineKit.FunctionPlans",
                    "+MachineKit.Resource", "+MachineKit.ProcessPlans"],
                   cwd=repo, check=True)
    os.environ["LEAN_PATH"] = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=repo, text=True).strip()
    failed = []
    with TemporaryDirectory() as temp, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        os.environ["LEAN_PATH"] = compiler_path(Path(temp))
        for name, code, log in pool.map(replay, folders):
            if code:
                print(log, flush=True)
                failed.append(name)
            print(f"{name} compatibility {'failed' if code else 'passed'}", flush=True)
    if failed:
        sys.exit(f"Could not recheck {', '.join(failed)}")


if __name__ == "__main__":
    main()
