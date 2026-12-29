"""Retest the authoring rounds independently of the historical first checks."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

from Bench.history import ROOT, verify

ROUNDS = {"Authoring", "Equations", "ProofSearch", "Layout"}


def client(entry):
    name = entry["task"]
    text = (ROOT / "Applications" / "logs" / name / "first.lean.txt").read_text()
    if name == "RecordsPair":
        # New model_by closes every goal. Lean now warns about the dead fallback.
        extra = "  all_goals\n    split_ifs <;> simp_all [Cells.get_set] <;> omega\n"
        if text.count(extra) != 1:
            raise RuntimeError("Unexpected RecordsPair fallback")
        text = text.replace(extra, "")
    if name == "Replace":
        text = text.replace("import Engine.Steps", "import Engine.Author")
    return text


def main():
    entries = [e for e in verify() if e["group"] == "Applications" and e["round"] in ROUNDS]
    if len(entries) != 12:
        raise RuntimeError("Expected the twelve authoring clients")
    with TemporaryDirectory() as directory:
        paths = []
        for entry in entries:
            name = entry["task"]
            path = Path(directory) / f"{name}.lean"
            path.write_text(client(entry))
            paths.append(path)
        command = [str(ROOT / "machine")]
        subprocess.run(command + paths, check=True, cwd=ROOT)
        print("Rechecked ten unchanged drafts, one import fix, and one redundant fallback removal.")
        for name, body, diagnostic in [
            ("Invalid", "example (xs : List ℕ) : xs.length = 0 := by prove_steps []",
             "prove_steps could not finish"),
            ("Unsupported", "def f : Rule := fun i x s => (i * x, s)\nderive_machine fast for f.spec",
             "cannot compile"),
        ]:
            path = Path(directory) / f"{name}.lean"
            path.write_text("import Engine.Author\nopen Engine\n" + body + "\n")
            result = subprocess.run(command + [path], cwd=ROOT, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if not result.returncode or diagnostic not in result.stdout or "PANIC" in result.stdout:
                raise RuntimeError(f"Unexpected diagnostic for {name}\n{result.stdout}")
            print(f"Rejected {name} as expected.")


if __name__ == "__main__":
    main()
