"""Tabulate the archived first drafts and the final source lengths."""
from datetime import datetime
from pathlib import Path

root = Path(__file__).resolve().parent
logs = root / "logs"


def time(path):
    return datetime.fromisoformat(path.read_text().strip().replace("Z", "+00:00"))


if __name__ == "__main__":
    ok = 0
    trials = sorted(logs.glob("*-start"), key=time)
    for start in trials:
        name = start.name.removesuffix("-start")
        folder = logs / name
        draft = time(folder / "submitted") - time(start)
        lean = time(folder / "finished") - time(folder / "submitted")
        result = int((folder / "status").read_text()) == 0
        counts = [len(p.read_text().splitlines()) for p in
                  (folder / "first.lean.txt", root / f"{name}.lean")]
        elapsed = f"{draft.total_seconds():3.0f}s" if draft.total_seconds() > 0 else " n/a"
        model = "Terra" if name == "Compare" else "Sol"
        print(f"{name:12} {model:5} {elapsed} + {lean.total_seconds():2.0f}s   "
              f"{'PASS' if result else 'FAIL'}   lines {counts[0]} -> {counts[1]}")
        ok += result
    print(f"{ok}/{len(trials)} timed first drafts passed")
