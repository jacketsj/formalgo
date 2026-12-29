"""Check the retained Lean suite against its module and theorem baselines."""

from pathlib import Path
from hashlib import sha256
from collections import Counter
import json

ROOT = Path(__file__).resolve().parents[1]
GROUPS = ("Bench", "Workshop", "Engine", "MachineKit", "MachineTests",
          "CompilerLab", "Staging", "Trials", "Applications")
REPLAY_COUNTS = {"breadth": 29, "depth": 29, "shortest": 29, "treap": 18}
DECLARATION_PREFIX = "Suite theorem\t"


def local_modules(root):
    sources = list(root.glob("*.lean"))
    for group in GROUPS:
        sources.extend((root / group).rglob("*.lean"))
    return {".".join(source.relative_to(root).with_suffix("").parts): source
            for source in sources}


def required_modules():
    baseline = set((ROOT / "Bench/suite-modules.txt").read_text().splitlines())
    if not baseline:
        raise RuntimeError("The Lean module baseline is empty")
    return baseline


def check_modules(modules):
    missing = required_modules() - modules.keys()
    if missing:
        raise RuntimeError("Missing Lean modules: " + ", ".join(sorted(missing)))


def audit_source(modules):
    imports = sorted(set(modules) | {"MachineKit.Discover", "Emitted"})
    permitted = ", ".join(f"`{module}" for module in imports)
    guards = "".join(f"#guard Emitted.{name}.tests.length == {count}\n"
                     for name, count in REPLAY_COUNTS.items())
    guards += ("#guard Emitted.breadth.tests.all (Bench.GraphReplay.check false)\n"
               "#guard Emitted.depth.tests.all (Bench.GraphReplay.check true)\n")
    return "\n".join(f"import {name}" for name in imports) + "\n" + guards + f"""
open Lean
set_option maxHeartbeats 30000000 in
run_cmd Elab.Command.liftCoreM do
  let audited := ([{permitted}] : List Name).toArray
  let env ← getEnv
  for mod in audited do
    unless env.header.moduleNames.contains mod do
      throwError "Missing module {{mod}} in the Lean environment"
  let mut publicCount := 0
  let mut privateCount := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless audited.contains mod do continue
    for info in data.constants do
      if info matches .axiomInfo _ then
        throwError "Unexpected axiom {{info.name}} in {{mod}}"
      unless (info matches .thmInfo _) || wasOriginallyTheorem env info.name do continue
      MachineKit.checkDependencies info.name
      if isPrivateName info.name then
        privateCount := privateCount + 1
      else
        publicCount := publicCount + 1
        IO.println s!"{DECLARATION_PREFIX}{{mod}}\t{{info.name}}\t{{info.type.hash}}"
  if publicCount == 0 then throwError "No theorems audited"
  IO.println s!"Audited {{publicCount}} public and {{privateCount}} private theorems with standard axioms only"
"""


def theorem_inventory(output):
    declarations = {}
    for line in output.splitlines():
        if line.startswith(DECLARATION_PREFIX):
            module, name, fingerprint = line.removeprefix(DECLARATION_PREFIX).split("\t")
            declarations[module, name] = fingerprint
    return declarations


def check_theorems(actual):
    baseline = theorem_inventory((ROOT / "Bench/suite-theorems.txt").read_text())
    if not baseline:
        raise RuntimeError("The Lean theorem baseline is empty")
    errors = []
    for key, fingerprint in sorted(baseline.items()):
        module, name = key
        if key not in actual:
            errors.append(f"Missing theorem {name} in {module}")
        elif actual[key] != fingerprint:
            errors.append(f"Changed theorem statement for {name} in {module}")
    if errors:
        raise RuntimeError("\n".join(errors))
    module_count = len({module for module, _ in baseline})
    print(f"Matched {len(baseline)} pinned theorem statements across {module_count} modules")

def replay_fingerprint(case):
    return sha256(json.dumps(case, separators=(",", ":")).encode()).hexdigest()


def check_replays(clients):
    recorded = json.loads((ROOT / "Bench/replay-cases.json").read_text())
    for name, count in REPLAY_COUNTS.items():
        if len(recorded.get(name, [])) != count:
            raise RuntimeError(f"Invalid replay inventory for {name}")
    current = {fn.__name__: Counter(map(replay_fingerprint, cases)) for fn, cases in clients}
    for name, expected in recorded.items():
        lost = Counter(expected) - current.get(name, Counter())
        if lost:
            raise RuntimeError(f"Missing or changed {name} input/output cases: {sum(lost.values())}")


def pin_additions(modules, actual):
    """Append only after existing coverage has passed. Never change an old fingerprint."""
    check_modules(modules)
    check_theorems(actual)
    proof_file = ROOT / "Bench/suite-theorems.txt"
    prior = theorem_inventory(proof_file.read_text())
    with proof_file.open("a") as out:
        for module, name in sorted(actual.keys() - prior.keys()):
            print(f"{DECLARATION_PREFIX}{module}\t{name}\t{actual[module, name]}", file=out)
    missing = modules.keys() - required_modules()
    with (ROOT / "Bench/suite-modules.txt").open("a") as out:
        for module in sorted(missing):
            print(module, file=out)
    print(f"Pinned {len(missing)} new modules and {len(actual) - len(prior)} new public theorem statements")
