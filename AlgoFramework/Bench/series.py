"""One frozen compiler, independent workspaces, bounded Lean feedback.

Run with lake env python3 -B -m AlgoFramework.Bench.series [CASE ...].
The default runs all complete translation tasks. No draft survives the run.
"""
from concurrent.futures import ProcessPoolExecutor
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import re
import shutil
import subprocess
import time

from .one import check
from .workspace import CASES, ROOT, compiler_path, author_path, prepare


TASKS = ("Breadth", "Depth", "Shortest", "OrderedUpdates", "MetricCenters", "Packing",
         "WeightedMatching", "Scaling", "Blocking", "Preflow", "SparseCover",
         "Padding", "Ellipsoid", "Young")


def digest(root, pattern):
    result = sha256()
    for p in sorted(root.rglob(pattern)):
        result.update(p.relative_to(root).as_posix().encode() + b"\0")
        result.update(sha256(p.read_bytes()).digest())
    return result.hexdigest()


def diagnostics(raw):
    """Keep reported line numbers aligned to the submitted source."""
    messages = re.split(r"(?m)(?=^(?:Source|Deploy)\.lean:\d+:\d+: )", raw)
    # Lean also prints named errors, e.g. error(lean.synthInstanceFailed).
    # A secondary plain error must not hide those earlier diagnostics.
    errors = [m for m in messages if re.search(r": error(?:\([^)]+\))?:", m) or "PANIC at " in m]
    report = "".join(errors) or raw
    return re.sub(r"(?m)^Source\.lean:(\d+):",
                  lambda m: "Draft:" + str(max(1, int(m[1]) - 2)) + ":", report)


def run_check(source, folder, search, target, root):
    folder.mkdir()
    output = StringIO()
    timings = {}
    with redirect_stdout(output):
        rc = check(source, folder, source_path=search, target_path=target,
                   required_root=root, scoped=True, timings=timings)
    state = folder / "source-status"
    return rc, int(state.read_text()) if state.exists() else None, output.getvalue(), timings


def emit(**event):
    print(json.dumps(event, ensure_ascii=False), flush=True)


def series(path, names, limit, timeout, jobs, idle):
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    compiler = path / "compiler"
    target = compiler_path(compiler)
    fingerprint = digest(compiler, "*.olean")
    searches, rooms, work = {}, {}, {}
    for name in names:
        root = CASES[name].root
        if root not in searches:
            searches[root] = author_path(path / root, compiler, root)
        room = path / name
        prepare(room, name)
        shutil.copyfile(ROOT / "Bench/revision.py", room / "submit.py")
        (room / "limit").write_text(str(limit))
        rooms[name] = {"workspace": str(room), "import": root, "brief": digest(room, "*.md")}
        work[name] = {"room": room, "draft": 1}
    emit(event="ready", revision=revision, interfaces=fingerprint, rooms=rooms, limit=limit)
    last_activity = time.monotonic()
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        while work:
            now = time.monotonic()
            for name, state in list(work.items()):
                room, i = state["room"], state["draft"]
                if "finished" in state:
                    if (room / f"seen{i}").exists() or now - state["finished"] > 60:
                        del work[name]
                    continue
                if (room / "stop").exists():
                    elapsed = round(now - state["start"], 1) if "start" in state else None
                    emit(event="stop", task=name, submitted=i-1, author_s=elapsed)
                    del work[name]
                    continue
                if "start" not in state:
                    if (room / "start").is_file():
                        state["start"] = float((room / "start").read_text())
                        emit(event="started", task=name)
                    elif now - last_activity > idle:
                        emit(event="idle", task=name)
                        del work[name]
                    continue
                last_activity = now
                if "future" not in state:
                    draft = room / f"draft{i}.lean"
                    if not draft.is_file():
                        if now - state["start"] > timeout:
                            emit(event="timeout", task=name, submitted=i-1,
                                 author_s=round(now - state["start"], 1))
                            del work[name]
                        continue
                    state["author"] = now - state["start"]
                    state["received"] = now
                    state["source"] = draft.read_text()
                    root = CASES[name].root
                    state["future"] = pool.submit(run_check, state["source"], path / f"{name}-{i}",
                                                  searches[root], target, root)
                    emit(event="submitted", task=name, draft=i, author_s=round(state["author"], 1))
                if not state["future"].done():
                    continue
                rc, source_rc, raw, timings = state.pop("future").result()
                finished = rc == 0 or i == limit
                msg = "Lean accepted the proof and all three targets." if rc == 0 else diagnostics(raw)
                result = room / f"result{i}.json"
                tmp = result.with_suffix(".tmp")
                tmp.write_text(json.dumps({"feedback": msg, "finished": finished}, ensure_ascii=False))
                tmp.rename(result)
                sent = time.monotonic()
                emit(event="checked", task=name, draft=i, author_s=round(state["author"], 1),
                     check_s=round(sent - state["received"], 1), source_status=source_rc,
                     status=rc, source=state.pop("source"), output=raw, **timings)
                if finished:
                    state["finished"] = sent
                else:
                    state.update(start=sent, draft=i+1)
            if work:
                time.sleep(0.1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="*")
    parser.add_argument("--drafts", type=int, default=3, choices=[1, 2, 3])
    parser.add_argument("--timeout", type=int, default=600)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--idle", type=int, default=3600)
    args = parser.parse_args()
    names = args.cases or TASKS
    if set(names) - set(TASKS) or len(set(names)) != len(names):
        parser.error(f"Choose distinct tasks from {TASKS}")
    with TemporaryDirectory(prefix="formalgo-series-") as tmp:
        series(Path(tmp), names, args.drafts, args.timeout, args.jobs, args.idle)


if __name__ == "__main__":
    main()
