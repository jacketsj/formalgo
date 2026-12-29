"""Display fresh author attempts by target. Never substitute a repaired file."""
from pathlib import Path
import re

from Bench.history import ROOT, clock, seconds


def targets():
    brief = ROOT / "Applications/paper/FreshSuite.md"
    for line in brief.read_text().splitlines():
        if line.startswith("| Fresh"):
            _, name, target, _ = (part.strip() for part in line.split("|"))
            yield name, target


def result(name):
    logs = ROOT / "Applications/logs"
    path = logs / name
    start = logs / f"{name}-start"
    if (logs / "interrupted" / start.name).exists() and not start.exists():
        return "Interrupted before submission", "", "", ""
    if not start.exists():
        return "Not run", "", "", ""
    if not (path / "status").exists():
        return "Started", "", "", ""
    elapsed = lambda a, b: seconds((clock(a.read_text()) - clock(b.read_text())).total_seconds())
    draft = elapsed(path / "submitted", start)
    check = elapsed(path / "finished", path / "submitted")
    output = (path / "output").read_text()
    if int((path / "status").read_text()):
        outcome = "Failed"
    elif re.search(r"\b(sorry|admit|axiom|native_decide)\b", (path / "first.lean.txt").read_text()):
        outcome = "Review"
    else:
        outcome = "Pass" if "warning:" not in output else "Pass with warnings"
    return outcome, draft, check, str(len((path / "first.lean.txt").read_text().splitlines()))


def report():
    print("# Fresh Sol submissions by problem")
    print()
    print("The [trial brief](Applications/paper/FreshSuite.md) defines the scope. "
          "Each row shows the first Lean exit status. A passing check still needs "
          "review against the mathematical target. Times are in seconds. "
          "Lines include definitions and comments. Generate with `python3 -m Bench.fresh`.")
    print()
    print("| Trial | Target | First check | Draft | Lean | Lines |")
    print("|---|---|---|---:|---:|---:|")
    for name, target in targets():
        status, draft, lean, lines = result(name)
        label = name.removeprefix("Fresh")
        if draft:
            link = f"Applications/logs/{name}"
            label = f"[{label}]({link}/first.lean.txt)"
            status = f"[{status}]({link}/output)"
        print(f"| {label} | {target} | {status} | {draft} | {lean} | {lines} |")


if __name__ == "__main__":
    report()
