"""Replay archived first attempts and isolate selected edits without changing the archives."""
from concurrent.futures import ThreadPoolExecutor
import json
from runpy import run_path
from tempfile import TemporaryDirectory
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
fixes = {
    "Breadth": [("simpa using hc", "simp only [Fintype.card_fin] at hc\n  omega")],
    "Compare": [("by omega", "by simp")],
    "Paths": [
        ("Valid g source · ∧ rank · ≤ fuel", "fun t => Valid g source t ∧ rank t ≤ fuel"),
        ("have hp := Finset.card_pos", "change Cross g s d v at cross\n    have hp := Finset.card_pos"),
        ("hv cross least, by omega", "hv cross least, by change rank (settle s v d) ≤ fuel; omega")],
    "Depth": [
        ("import Trials.DFS", "import Trials.DFS\nimport Mathlib.Data.Fintype.Card"),
        ("hinv Finset.erase_subset", "hinv (Finset.erase_subset _ _)"),
        ("· rw [ht]\n\ndef run", "· rw [ht]; exact Or.inl rfl\n\ndef run")],
    "Trees": [
        ("hp.trans (root_priority", "Nat.le_trans hp (root_priority"),
        ("(Nat.le_of_lt (Nat.lt_of_not_ge hp)).trans", "Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge hp))"),
        ("(bl x hx).1.trans", "Nat.lt_trans (bl x hx).1"),
        ("cases a with", "cases ha : a with"),
        ("cases b with", "rw [ha] at va sep\n    cases hb : b with"),
        ("by_cases hp : p ≤ q", "rw [hb] at vb sep\n      by_cases hp : p ≤ q"),
        ("· exact Nat.add_lt_add_", "· rw [ha, hb]\n    exact Nat.add_lt_add_")],
    "Cuts": [("open scoped RealInnerProductSpace", "open scoped InnerProductSpace")],
}

def check(src, cwd, env):
    p = subprocess.run(["lean", "--stdin", "--json"], input=src, cwd=cwd,
                       env=env, capture_output=True, text=True)
    messages = [json.loads(line) for line in p.stdout.splitlines() if line.startswith("{")]
    errors = [f"{m['pos']['line']} {m['data'].splitlines()[0][:100]}" for m in messages
              if m["severity"] == "error"]
    if bool(errors) != bool(p.returncode):
        raise RuntimeError(p.stderr + p.stdout[:400])
    return errors

def replay(cache):
    sys.path.insert(0, str(root))
    loader = run_path(str(root / "machine"))
    cwd = loader["repo"]
    files = sorted((root / "Bench/logs").glob("*/first.lean.txt"))
    imports = set().union(*(loader["imports"](file) for file in files))
    prelude = cache / "Prelude.lean"
    prelude.write_text("".join(f"import {module}\n" for module in sorted(imports)))
    loader["build"](cache, [prelude], False, loader["modules"])
    env = os.environ.copy()
    le = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=cwd, text=True)
    env["LEAN_PATH"] = str(cache) + os.pathsep + le.strip()
    def diagnose(file):
        name = file.parent.name
        src = file.read_text()
        errors = check(src, cwd, env)
        assert bool(errors) == bool(int((file.parent / "status").read_text())), name
        runs = {"original": errors}
        for i, (a, b) in enumerate(fixes.get(name, [])):
            assert a in src, (name, a)
            src = b.join(src.rsplit(a, 2)) if a == "· exact Nat.add_lt_add_" else src.replace(a, b)
            if i == 0 or i + 1 == len(fixes[name]):
                runs[f"after {i+1} edits"] = check(src, cwd, env)
        print(name, {k:len(v) for k,v in runs.items()}, flush=True)
        return name, runs
    with ThreadPoolExecutor(max_workers=3) as pool:
        result = dict(pool.map(diagnose, files))
    (root / "Workshop/diagnostics.json").write_text(json.dumps(result, indent=2) + "\n")

if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        replay(Path(folder))
