"""Clean, dependency-ordered Lean check of design prototypes and final trial clients.

Run from AlgoFramework with python3 verify_lab.py. FORMALGO can select another built checkout.
No source files or cached oleans get overwritten.
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
CHECKOUT = Path(os.environ.get("FORMALGO", ROOT.parent)).resolve()
MODULES = {f"{group}.{p.stem}": p for group in ("CompilerLab", "Staging", "Trials")
           for p in sorted((ROOT / group).glob("*.lean"))}


def deps(source):
    return set(re.findall(r"^import ((?:CompilerLab|Staging|Trials)\.\w+)", source, re.M))


def check(cache, env, name):
    source = MODULES[name]
    out = cache / (name.replace(".", "/") + ".olean")
    out.parent.mkdir(exist_ok=True)
    cmd = ["lean", f"--root={ROOT}", "-o", str(out), str(source)]
    p = subprocess.run(cmd, cwd=CHECKOUT, env=env, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode or "warning:" in p.stdout or "error:" in p.stdout:
        raise RuntimeError(p.stdout)
    return name


def main():
    subprocess.run(["sha256sum", "--quiet", "-c", "Trials/library.sha256", "Trials/staging.sha256"],
                   cwd=ROOT, check=True)
    with TemporaryDirectory() as tmp:
        cache = Path(tmp)
        lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                            text=True, cwd=CHECKOUT).strip()
        env = dict(os.environ, LEAN_PATH=f"{cache}:{lean_path}")
        remaining = {k: deps(p.read_text()) for k, p in MODULES.items()}
        done = set()
        with ThreadPoolExecutor(max_workers=4) as pool:
            while remaining:
                ready = [k for k, dependencies in remaining.items() if dependencies <= done]
                if not ready:
                    raise RuntimeError(f"Missing or cyclic module dependencies {remaining}")
                for k in pool.map(lambda x: check(cache, env, x), ready):
                    print(f"OK {k}", flush=True)
                    done.add(k)
                    del remaining[k]
        # Every trial has independent imports. Audit statements by their qualified names.
        names = []
        for mod, path in MODULES.items():
            ns = []
            for line in path.read_text().splitlines():
                if m := re.match(r"namespace ([\w.]+)$", line):
                    ns.append(m[1])
                elif ns and line == "end " + ns[-1]:
                    ns.pop()
                elif m := re.match(r"theorem ([\w.]+)", line):
                    names.append(".".join(ns + [m[1]]))
        script = "\n".join([f"import {k}" for k in MODULES] +
                           [f"#print axioms {name}" for name in names])
        p = subprocess.run(["lean", "--stdin"], cwd=CHECKOUT, env=env, input=script,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if p.returncode:
            raise RuntimeError("\n".join(line for line in p.stdout.splitlines()
                                         if "depends on axioms:" not in line))
        for line in p.stdout.splitlines():
            if "depends on axioms:" in line:
                axioms = line.split("depends on axioms: ")[1].strip("[]").split(", ")
                if set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
                    raise RuntimeError(line)
        print(f"{len(MODULES)} modules, {len(names)} public theorem checks, standard axioms only")


if __name__ == "__main__":
    main()
