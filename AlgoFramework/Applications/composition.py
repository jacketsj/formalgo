"""Replay the four composition drafts, checking the published resource theorems."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from Bench.history import ROOT, verify


def main():
    names = {entry["task"] for entry in verify() if entry["group"] == "Applications" and entry["round"] == "Composition"}
    if names != {"Portfolio", "Records", "Signals", "Regional"}:
        raise RuntimeError(f"Expected the four composition trials, found {names}")
    with TemporaryDirectory() as directory:
        paths = []
        for name in sorted(names):
            text = (ROOT / "Applications/logs" / name / "first.lean.txt").read_text()
            if name == "Regional":
                # Lean searches the receiver's namespace for definitions used via dot notation.
                begin = "variable (p : Problem n m)"
                if text.count(begin) != 1 or text.count("end Regional") != 1:
                    raise RuntimeError("Unexpected Regional source")
                text = text.replace(begin, "namespace Problem\n" + begin)
                text = text.replace("end Regional", "end Problem\nend Regional")
                text += """
open Lean in
run_cmd do
  for name in [`Regional.Problem.greedy_work, `Regional.Problem.sample_work] do
    let info ← getConstInfo name
    let deps := info.type.getUsedConstants
    unless deps.contains `Engine.Plan.spent && deps.contains `Engine.Routing.Prices.budget do
      throwError "missing measured work or producer bound in {name}"
    if deps.contains `Engine.Plan.budget || deps.contains `Engine.Plan.value then
      throwError "unexpanded plan in {name}"
"""
            path = Path(directory) / f"{name}.lean"
            path.write_text(text)
            paths.append(path)
        subprocess.run([str(ROOT / "machine"), *paths], check=True, cwd=ROOT)
    print("Passed three unchanged drafts and one namespace-only repair.")
    print("Both regional work bounds expand through the optimizer to the input data.")


if __name__ == "__main__":
    main()
