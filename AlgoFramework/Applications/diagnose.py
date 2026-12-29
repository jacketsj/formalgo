"""Retest archived compiler inputs separately from the authors' invariant proofs."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from Bench.history import ROOT, verify


def source(name):
    return (ROOT / "Applications" / "logs" / name / "first.lean.txt").read_text()


def main():
    verify()
    with TemporaryDirectory() as workspace:
        folder = Path(workspace)
        checks = []
        # These prefixes contain the original implementations up to the first
        # client-specific proof definition. They make no assumption of correctness.
        for name, marker in [("Ripple", "def digit"), ("Drain", "private def weight"),
                             ("Release", "theorem release_preserves")]:
            program, found, _ = source(name).partition(marker)
            if not found:
                raise RuntimeError(f"Cannot locate the implementation of {name}")
            path = folder / f"{name}Implementation.lean"
            path.write_text(program + "derive_machine timed for p.linearSpec\n")
            checks.append(path)
        for name in ("Ancestors", "Reverse", "Sorted"):
            path = folder / f"{name}Original.lean"
            path.write_text(source(name))
            checks.append(path)
        guide = (ROOT / "Applications" / "TRAVERSALS.md").read_text()
        example = folder / "Guide.lean"
        example.write_text(guide.split("```lean\n", 1)[1].split("```", 1)[0])
        checks.append(example)
        command = [str(ROOT / "machine")]
        subprocess.run(command + checks, check=True, cwd=ROOT)

        negative = folder / "RequireLinear.lean"
        negative.write_text("import Applications.Successor\n"
                            "derive_machine cyclic for Successor.p.linearSpec\n")
        result = subprocess.run(command + [negative], cwd=ROOT, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if not result.returncode or "could not infer linear time" not in result.stdout:
            raise RuntimeError(f"Unexpected result on read-only cycles\n{result.stdout}")
        print("Rejected a required linear bound for the read-only successor walk.")


if __name__ == "__main__":
    main()
