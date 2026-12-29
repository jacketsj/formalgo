"""Run the full Lean suite, audit theorem coverage and axioms, and test the LP clients."""

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from Bench import clustering, ellipsoid
from Bench.coverage import (ROOT, DECLARATION_PREFIX, REPLAY_COUNTS, audit_source, check_modules,
                            check_theorems, local_modules, pin_additions, theorem_inventory)
from Bench.generate import render
from Bench.history import verify as verify_history


def run_lean_suite(modules):
    with TemporaryDirectory() as temp:
        audit_file = Path(temp) / "Audit.lean"
        audit_file.write_text(audit_source(modules))
        generated = Path(temp) / "generated"
        generated.mkdir()
        suite_file = generated / "Emitted.lean"
        suite_file.write_text(render())
        command = [str(ROOT / "machine"), "--fresh", "--extra-modules", str(generated),
                   str(audit_file)]
        with subprocess.Popen(command, cwd=ROOT, text=True, stdout=subprocess.PIPE) as process:
            inventory = []
            for line in process.stdout:
                if line.startswith(DECLARATION_PREFIX):
                    inventory.append(line)
                else:
                    print(line, end="", flush=True)
            if process.wait():
                raise subprocess.CalledProcessError(process.returncode, command)
        return theorem_inventory("".join(inventory))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pin-additions", action="store_true", help="retain new modules and theorems after all tests pass")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled for numerical tests")
    attempts = verify_history()
    print(f"Verified the archives of {len(attempts)} first submissions")
    modules = local_modules(ROOT)
    check_modules(modules)
    print(f"Checking {len(modules)} local Lean modules and the generated replay suite")
    # The inventory must refer to the sources we checked. A long build
    # can overlap edits made after Lean has read a particular module.
    snapshot = {m: sha256(p.read_bytes()).digest() for m, p in modules.items()}
    declarations = run_lean_suite(modules)
    changed = sorted(m for m, p in modules.items()
                     if not p.is_file() or sha256(p.read_bytes()).digest() != snapshot[m])
    if changed:
        raise RuntimeError("Sources changed during verification. Recheck " + ", ".join(changed))
    check_theorems(declarations)
    counts = ", ".join(f"{name} {count}" for name, count in REPLAY_COUNTS.items())
    print(f"Passed {sum(REPLAY_COUNTS.values())} generated Lean replay cases ({counts})")
    print("Passed the same 29 BFS and 29 DFS cases through the sparse image encoder and linked scans")
    clustering.selftest()
    ellipsoid.selftest()
    if args.pin_additions:
        pin_additions(modules, declarations)


if __name__ == "__main__":
    main()
