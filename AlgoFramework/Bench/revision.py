"""Read a single brief, then submit up to the allowed number of drafts."""
from pathlib import Path
import argparse
import json
import sys
import time


def atomic(path, data):
    temp = path.with_suffix(".pending")
    with temp.open("x") as stream:
        stream.write(data)
    temp.rename(path)


def main():
    folder = Path(__file__).resolve().parent
    limit = int((folder / "limit").read_text())
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--read", action="store_true", help="start the timer and read the handout")
    mode.add_argument("--edit", action="store_true", help="replace unique strings in the last draft")
    mode.add_argument("--stop", action="store_true", help="end this attempt without another draft")
    args = parser.parse_args()
    start = folder / "start"
    if args.read:
        if not start.exists():
            atomic(start, str(time.monotonic()))
        for guide in sorted(folder.glob("*.md"), key=lambda p: (p.name != "TASK.md", p.name)):
            print(guide.name, guide.read_text(), sep="\n")
        return
    if not start.is_file():
        parser.error("First read the brief with --read")
    if args.stop:
        atomic(folder / "stop", "stop")
        return
    i = next((n for n in range(1, limit + 1) if not (folder / f"draft{n}.lean").exists()), None)
    if i is None:
        parser.error("No drafts left")
    if i > 1:
        previous = folder / f"result{i-1}.json"
        if not previous.is_file() or json.loads(previous.read_text())["finished"]:
            parser.error("No revision requested")
    source = sys.stdin.read()
    if args.edit:
        if i == 1:
            parser.error("Submit a full first draft")
        changes = json.loads(source)
        source = (folder / f"draft{i-1}.lean").read_text()
        for old, new in changes:
            if not old or source.count(old) != 1:
                parser.error(f"Expected one occurrence of {old!r}, found {source.count(old)}")
            source = source.replace(old, new, 1)
    atomic(folder / f"draft{i}.lean", source)
    print(f"Received draft {i} of {limit}", flush=True)
    reply = folder / f"result{i}.json"
    while not reply.is_file():
        time.sleep(0.1)
    report = json.loads(reply.read_text())
    print(report["feedback"])
    print("Finished" if report["finished"] else "Submit a revision")
    atomic(folder / f"seen{i}", str(time.monotonic()))


if __name__ == "__main__":
    main()
