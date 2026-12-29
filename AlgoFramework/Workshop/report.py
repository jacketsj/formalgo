"""Verify the archived tools and summarize first drafts, including linter warnings."""
from datetime import datetime
from hashlib import sha256
from pathlib import Path

here = Path(__file__).resolve().parent
logs = here / "logs"

def stamp(p):
    return datetime.fromisoformat(p.read_text().strip().replace("Z", "+00:00"))

def verify():
    for batch in ("first", "second", "third", "final"):
        for row in (here / f"{batch}.sha256").read_text().splitlines():
            digest, name = row.split()
            copies = [here.parent / name, here / "snapshot" / (name + ".txt")]
            # A module may have several archived versions. The manifest's
            # exact digest still identifies the unique acceptable contents.
            local = here / "snapshot" / name
            copies.extend(local.parent.glob(f"{local.stem}.v[0-9]*.txt"))
            if not any(p.is_file() and sha256(p.read_bytes()).hexdigest() == digest for p in copies):
                raise ValueError(f"missing {batch} version of {name}")

def report():
    attempts = sorted(logs.glob("*-start"), key=stamp)
    passed = clean = 0
    for start in attempts:
        name = start.name.removesuffix("-start")
        folder = logs / name
        sent = stamp(folder / "submitted")
        finished = stamp(folder / "finished")
        ok = int((folder / "status").read_text()) == 0
        warnings = (folder / "output").read_text().count("warning:")
        passed += ok
        clean += ok and not warnings
        model = "Sol" if name in {"Moment", "Directed", "Geometric", "Frontier", "Simultaneous"} else "Terra"
        n = len((folder / "first.lean.txt").read_text().splitlines())
        print(f"{name:13} {model:5} {(sent - stamp(start)).total_seconds():3.0f}s + "
              f"{(finished - sent).total_seconds():2.0f}s  {'pass' if ok else 'FAIL'}  "
              f"{n:3} lines  warnings {warnings}")
    print(f"{passed}/{len(attempts)} passed, {clean}/{len(attempts)} warning-free passes")

if __name__ == "__main__":
    verify()
    report()
