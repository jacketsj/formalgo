"""Compare proof bodies against a shared, verbatim Lean exercise."""
import argparse
from pathlib import Path

from Bench.history import ROOT, verify


def proof_lines(source, exercise):
    """Count nonblank lines after the supplied ':= by' and before 'end'."""
    before, found, after = source.partition(exercise)
    if not found or exercise in after:
        raise ValueError("Expected one exact copy of the supplied declarations")
    if "sorry" in after or "axiom " in before:
        raise ValueError("Invalid comparison proof")
    body = after.split("\nend ", 1)[0]
    return sum(bool(line.strip()) for line in body.splitlines())


def report(entries, exercise):
    for entry in entries:
        name = entry["task"]
        directory = ROOT / entry["group"]
        archive = directory / "logs" / name
        initial = proof_lines((archive / "first.lean.txt").read_text(), exercise)
        current = proof_lines((directory / f"{name}.lean").read_text(), exercise)
        warnings = (archive / "output").read_text().count("warning:")
        print(f"{name:14} {entry['model']:6} {entry['dispatch_seconds']:5g} {entry['lean_seconds']:5g}"
              f" {initial:5} {current:5} {warnings:5} {entry['exit']:5}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--round", default="Matched")
    parser.add_argument("--task", type=Path, default=ROOT / "Applications/paired/task.txt",
                        help="Prompt with the exercise from def through := by")
    args = parser.parse_args()
    prompt = args.task.read_text()
    start = prompt.index("def ")
    exercise = prompt[start:prompt.index(":= by", start) + len(":= by")]
    entries = [e for e in verify() if e["round"] == args.round]
    if not entries:
        parser.error("No matching archived clients")
    print("Client         Model  Draft  Lean First Final  Warn  Exit")
    report(entries, exercise)


if __name__ == "__main__":
    main()
