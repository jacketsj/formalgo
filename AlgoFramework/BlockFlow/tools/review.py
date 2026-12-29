"""Build the block-flow branch and check its public declarations in batches.

Run on a trusted checkout. Like Lean elaboration, loading extensions for
axiom collection can run module initializers. Individual tasks still use
bf.py check for file ownership, forbidden text and worktree checks.
"""
from collections import Counter
from pathlib import Path
import subprocess

import bf
import release_plan


BASE = "fe22bdd1"


def targets():
    paths = subprocess.check_output(
        ["git", "diff", "--name-only", "--diff-filter=ACMR", BASE, "--", "*.lean"],
        cwd=bf.ROOT, text=True).splitlines()
    modules = {"Formalgo.Algorithms.MaxFlow.Statement", "MachineTests.PublicMaxFlow"}
    for path in paths:
        if path.startswith("AlgoFramework/BlockFlow/tools/"):
            continue
        name = Path(path.removeprefix("AlgoFramework/")).with_suffix("")
        modules.add(".".join(name.parts))
    return modules


def extract(modules, flag):
    rc, out = bf.sh(["lake", "env", "lean", "--run", str(bf.TOOLS / "Sig.lean"),
                     flag, *modules], bf.ROOT, timeout=900)
    if rc:
        raise SystemExit(out[-3000:])
    result = {}
    current = None
    for line in out.splitlines():
        fields = line.split("\t")
        if len(fields) == 2 and fields[0] == "module" and fields[1] not in result:
            current = result[fields[1]] = {}
        elif len(fields) == 5 and current is not None and fields[0] not in current:
            current[fields[0]] = fields
        else:
            raise SystemExit(f"Unexpected signature output {line[:200]}")
    if set(result) != set(modules):
        raise SystemExit("Incomplete module scan")
    return result


def main():
    tasks = bf.tasks()
    designs = release_plan.check(tasks)
    links = release_plan.check_guides()
    proofs = {k: t for k, t in tasks.items()
              if k.startswith("BCF") and bf.task_state(t) == "done" and t["stage"] == "proof"}
    modules = sorted(targets() | {m for t in proofs.values() for m in t["modules"]})
    print(f"{len(designs)} designs remaining, {links} local links. Building {len(modules)} modules.",
          flush=True)
    rc, out = bf.build(modules, bf.ROOT)
    if rc:
        raise SystemExit(out[-6000:])
    hashes = extract(modules, "--hashes")
    axioms = extract(modules, "--axioms")
    errors = []
    kinds = Counter()
    for m, group in hashes.items():
        if group.keys() != axioms[m].keys():
            raise SystemExit(f"Different declarations between scans of {m}")
        for name, fields in group.items():
            other = axioms[m][name]
            if fields[:3] != other[:3]:
                raise SystemExit(f"Type changed between scans of {name}")
            fields[4] = other[4]
            kinds[fields[1]] += 1
        errors.extend(f"{m} {e}" for e in bf.axiom_errors(group))
    frozen = 0
    for key, task in proofs.items():
        path = bf.BF / "frozen" / f"{key}.tsv"
        frozen += sum(bool(line.strip()) for line in path.read_text().splitlines())
        group = {n: row for m in task["modules"] for n, row in hashes[m].items()}
        errors.extend(f"{key} {e}" for e in bf.frozen_errors(task, path, group))
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Passed {kinds.total()} public declarations including {kinds['theorem']} theorems, "
          f"{frozen} frozen entries across {len(proofs)} completed proof tasks.")


if __name__ == "__main__":
    main()
