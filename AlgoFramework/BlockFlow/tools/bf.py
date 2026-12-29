#!/usr/bin/env python3
"""BlockFlow task harness (PLAN.md §5–§6).

Subcommands (run from anywhere):
  bf.py freeze <Id>            record frozen signatures of the task's modules
  bf.py check  <Id> [--wt DIR] acceptance check (in the main checkout or a worktree)
  bf.py run    <Id> [--model M] [--attempts N] [--minutes T]
                               worktree + brief + OpenCode + check, with retries
  bf.py merge  <Id>            copy the task's allowed files from its worktree back
  bf.py status                 one line per task

Tasks are listed in tools/tasks.json. The DeepSeek key is read from the
environment variable DEEPSEEK_API_KEY and never written to disk.
"""
import argparse, fcntl, fnmatch, json, os, shutil, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]          # repository root
BF = ROOT / "AlgoFramework" / "BlockFlow"
TOOLS = BF / "tools"
WT_BASE = ROOT.parent / "formalgo-wt"
OK_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = ["implemented_by", "@[extern", "unsafe ", "debug.skipKernelTC", "csimp",
             "native_decide", "admit", "axiom "]


def tasks():
    return json.loads((TOOLS / "tasks.json").read_text())


def task(tid):
    t = tasks().get(tid)
    if t is None:
        sys.exit(f"unknown task {tid}")
    return t


def sh(cmd, cwd, timeout=None, env=None):
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout, env=env)
    return p.returncode, p.stdout + p.stderr


def mod_path(mod):
    return "AlgoFramework/" + mod.replace(".", "/") + ".lean"


def signatures(mod, cwd):
    rc, out = sh(["lake", "env", "lean", "--run", str(TOOLS / "Sig.lean"), mod], cwd, timeout=900)
    if rc != 0:
        raise RuntimeError(f"signature extraction failed for {mod}:\n{out[-3000:]}")
    sigs = {}
    for line in out.splitlines():
        parts = line.split("\t")
        if len(parts) == 5:
            sigs[parts[0]] = parts
    return sigs


def build(mods, cwd):
    return sh(["lake", "build", *mods], cwd, timeout=3600)


def cmd_freeze(tid):
    t = task(tid)
    rc, out = build(t["modules"], ROOT)
    if rc != 0:
        sys.exit(f"build failed:\n{out[-4000:]}")
    lines = []
    for mod in t["modules"]:
        for name, parts in sorted(signatures(mod, ROOT).items()):
            lines.append("\t".join(parts[:4]))
    (BF / "frozen" / f"{tid}.tsv").write_text("\n".join(lines) + "\n")
    print(f"froze {len(lines)} declarations for {tid}")
    # NOTE: freeze never touches worktrees (an earlier version did, and overwrote agent work).
    # Use `push` (or `accept`, which merges first) to send manager files to a worktree.


def cmd_push(tid):
    """Copy the manager's version of the task's own files into its worktree (destructive
    for the worktree copy: only use after merging or when the agent's work is not needed)."""
    t = task(tid)
    wt = WT_BASE / tid
    if not wt.exists():
        return
    for f in own_files(t, ROOT):
        dst = wt / f
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / f, dst)
    issue = wt / f"AlgoFramework/BlockFlow/issues/{tid}.md"
    if issue.exists():
        (BF / "issues").mkdir(exist_ok=True)
        shutil.copy2(issue, BF / "issues" / f"{tid}.resolved-{int(time.time())}.md")
        issue.unlink()
    print(f"pushed manager files into {wt}")


def changed_files(cwd):
    """Files under AlgoFramework/ or lakefile.toml that differ from the synced snapshot,
    plus git-tracked modifications."""
    snap = {}
    marker = cwd / ".bf-synced"
    if marker.exists():
        for line in marker.read_text().splitlines():
            path, digest = line.split("\t")
            snap[path] = digest
    out = set()
    files = [p for p in (cwd / "AlgoFramework").rglob("*") if p.is_file()]
    for p in files + [cwd / "lakefile.toml"]:
        rel = str(p.relative_to(cwd))
        if "/runs/" in rel or "/.lake/" in rel:
            continue
        if rel in snap and digest_of(p) != snap[rel]:
            out.add(rel)
    rc, git = sh(["git", "status", "--porcelain", "--untracked-files=all"], cwd)
    for l in git.splitlines():
        rel = l[3:].strip()
        if rel and rel not in snap and not rel.startswith((".lake", "opencode.json", "BRIEF.md", ".bf-synced", ".opencode")):
            out.add(rel)
    return sorted(out)


def digest_of(p):
    import hashlib
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check(tid, cwd):
    """Return (ok, report)."""
    t = task(tid)
    rep = []
    statement_stage = t["stage"] == "statement"
    frozen_file = BF / "frozen" / f"{tid}.tsv"
    if not statement_stage and not frozen_file.exists():
        return False, "no frozen signature file; run freeze first"
    issue = f"AlgoFramework/BlockFlow/issues/{tid}.md"
    if cwd != ROOT:
        bad = [c for c in changed_files(cwd)
               if c not in (issue, issue.replace(".md", "-framework.md")) and not any(fnmatch.fnmatch(c, a) for a in t["allowed"])]
        if bad:
            rep.append("FAIL edits outside allowed paths: " + ", ".join(bad))
    for f in own_files(t, cwd):
        src = (cwd / f).read_text()
        for pat in FORBIDDEN:
            if pat in src:
                rep.append(f"FAIL forbidden text {pat!r} in {f}")
    rc, out = build(t["modules"], cwd)
    if rc != 0:
        rep.append("FAIL build:\n" + out[-6000:])
        rep.append("REJECTED")
        return False, "\n".join(rep)
    sigs = {}
    for m in t["modules"]:
        sigs.update(signatures_cached(m, cwd))
    if not statement_stage:
        rep.extend(frozen_errors(t, frozen_file, sigs))
    rep.extend(axiom_errors(sigs, statement_stage))
    ok = not any(r.startswith("FAIL") for r in rep)
    rep.append("PASS" if ok else "REJECTED")
    return ok, "\n".join(rep)


def frozen_errors(t, frozen_file, sigs):
    """Shared comparison for individual checks and the release audit."""
    rep = []
    for line in frozen_file.read_text().splitlines():
        if not line.strip():
            continue
        name, kind, th, vh = line.split("\t")[:4]
        found = sigs.get(name)
        if found is None:
            rep.append(f"FAIL frozen declaration missing: {name}")
            continue
        agent_def = name in t.get("agent_defs", [])
        if found[1] != kind or found[2] != th or (kind != "theorem" and not agent_def and found[3] != vh):
            rep.append(f"FAIL frozen declaration changed: {name}")
    return rep


def axiom_errors(sigs, statement_stage=False):
    rep = []
    allowed_axioms = OK_AXIOMS | ({"sorryAx"} if statement_stage else set())
    for name, parts in sigs.items():
        if parts[1] == "axiom":
            rep.append(f"FAIL new axiom {name}")
        axs = set(a for a in parts[4].split(",") if a and a != "-")
        extra = axs - allowed_axioms
        if extra:
            rep.append(f"FAIL {name} uses {sorted(extra)}")
    return rep


_sig_cache = {}


def signatures_cached(mod, cwd):
    key = (mod, str(cwd))
    if key not in _sig_cache:
        _sig_cache[key] = signatures(mod, cwd)
    return _sig_cache[key]


def own_files(t, cwd):
    out = []
    for a in t["allowed"]:
        for p in cwd.glob(a):
            if p.is_file() and p.suffix == ".lean":
                out.append(p.relative_to(cwd))
    return out


def make_worktree(tid):
    wt = WT_BASE / tid
    if wt.exists():
        return wt
    WT_BASE.mkdir(parents=True, exist_ok=True)
    rc, out = sh(["git", "worktree", "add", "--detach", str(wt), "HEAD"], ROOT)
    if rc != 0:
        sys.exit(out)
    # share the build cache copy-on-write
    subprocess.run(["cp", "-a", "--reflink=auto", str(ROOT / ".lake"), str(wt / ".lake")], check=True)
    sync_into(wt)
    return wt


def sync_into(wt, keep=()):
    """Copy the manager's current (possibly uncommitted) BlockFlow tree into a worktree.
    Paths matching a glob in `keep` (the task's own files) are left untouched."""
    synced = []
    for p in BF.rglob("*"):
        rel = p.relative_to(ROOT)
        if "runs" in rel.parts or p.is_dir():
            continue
        if any(fnmatch.fnmatch(str(rel), k) for k in keep):
            continue
        dst = wt / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(p, dst)
    shutil.copy2(ROOT / "lakefile.toml", wt / "lakefile.toml")
    files = [p for p in (wt / "AlgoFramework").rglob("*") if p.is_file()]
    for p in files + [wt / "lakefile.toml"]:
        rel = str(p.relative_to(wt))
        if "/.lake/" not in rel:
            synced.append(f"{rel}\t{digest_of(p)}")
    (wt / ".bf-synced").write_text("\n".join(synced))


def write_opencode_config(wt, t):
    edit_rules = {"*": "deny"}
    for a in t["allowed"]:
        edit_rules[a] = "allow"
        edit_rules[str(wt / a)] = "allow"
    issue = f"AlgoFramework/BlockFlow/issues/{t['id']}.md"
    edit_rules[issue] = "allow"
    edit_rules[issue.replace(".md", "-framework.md")] = "allow"
    edit_rules[str(wt / issue)] = "allow"
    cfg = {
        "$schema": "https://opencode.ai/config.json",
        "permission": {
            "edit": edit_rules,
            "bash": {"*": "allow", "git push*": "deny", "git commit*": "deny",
                     "git checkout*": "deny", "git reset*": "deny", "rm -rf*": "deny",
                     "curl*": "deny", "wget*": "deny"},
            "webfetch": "deny",
            "external_directory": "deny",
        },
        "mcp": {
            "lean-lsp": {"type": "local", "command": [str(Path.home() / ".local/bin/lean-lsp-mcp")],
                          "environment": {"LEAN_PROJECT_PATH": str(wt)}, "enabled": True,
                          "timeout": 120000}
        },
        "instructions": ["BRIEF.md"],
    }
    (wt / "opencode.json").write_text(json.dumps(cfg, indent=2))


def write_brief(wt, t, feedback):
    paper = (TOOLS.parent / "briefs" / "paper.txt")
    tmpl = (TOOLS / "brief_template.md").read_text()
    sections = t.get("paper", "")
    extra = (TOOLS.parent / "briefs" / f"{t['id']}.md")
    body = tmpl.format(
        id=t["id"], title=t["title"], stage=t["stage"], modules=", ".join(t["modules"]),
        files="\n".join(f"- `{mod_path(m)}`" for m in t["modules"]),
        allowed="\n".join(f"- `{a}`" for a in t["allowed"]),
        paper=sections, guides="\n".join(f"- `{g}`" for g in t.get("guides", [])),
        extra=extra.read_text() if extra.exists() else "",
        feedback=("## Feedback from the previous attempt\n\n```\n" + feedback[-8000:] + "\n```\n") if feedback else "",
    )
    # Cost discipline (PLAN D10): only the shared tips and explicitly listed files.
    bundle = ["AlgoFramework/BlockFlow/briefs/common.md"] + list(t.get("context_files", []))
    parts = [body, "\n\n# Reference material (full text)\n"]
    for g in bundle:
        fp = ROOT / g
        if fp.exists():
            parts.append(f"\n\n---\n## FILE: {g}\n\n" + fp.read_text())
    (wt / "BRIEF.md").write_text("".join(parts))


def session_cost(wt, since_ms):
    import sqlite3
    db = Path.home() / ".local/share/opencode/opencode.db"
    try:
        c = sqlite3.connect(f"file:{db}?mode=ro", uri=True)
        r = c.execute("select coalesce(sum(cost),0) from session_v2 where directory=? and time_created>=?",
                      (str(wt), since_ms - 5000)).fetchone()
        return float(r[0] or 0)
    except Exception:
        return 0.0


def cmd_run(tid, model, attempts, minutes, cap):
    who = os.environ.get("BF_AGENT", f"manager-dispatch:{model}")
    cmd_claim(tid, who)
    try:
        return _cmd_run(tid, model, attempts, minutes, cap)
    finally:
        def f(allt):
            if (allt[tid].get("claim") or {}).get("by") == who:
                allt[tid]["claim"] = None
        update_tasks(f)


def _cmd_run(tid, model, attempts, minutes, cap):
    keyfile = Path.home() / ".config" / "blockflow" / "deepseek.key"
    if not os.environ.get("DEEPSEEK_API_KEY") and keyfile.exists():
        os.environ["DEEPSEEK_API_KEY"] = keyfile.read_text().strip()
    if not os.environ.get("DEEPSEEK_API_KEY"):
        sys.exit("DEEPSEEK_API_KEY is not set and ~/.config/blockflow/deepseek.key is missing")
    t = task(tid)
    t["id"] = tid
    wt = make_worktree(tid)
    sync_into(wt, keep=t["allowed"])
    stale = wt / f"AlgoFramework/BlockFlow/issues/{tid}.md"
    if stale.exists():
        stale.unlink()
    write_opencode_config(wt, t)
    feedback = ""
    for k in range(1, attempts + 1):
        logdir = BF / "runs" / tid / f"{int(time.time())}-{k}"
        logdir.mkdir(parents=True, exist_ok=True)
        write_brief(wt, t, feedback)
        shutil.copy2(wt / "BRIEF.md", logdir / "BRIEF.md")
        prompt = ("Read BRIEF.md in the project root and carry out the task it describes, "
                  "using the lean4 skill. Do not stop until the acceptance check in BRIEF.md "
                  "passes or you have written an issue file as BRIEF.md describes.")
        env = dict(os.environ)
        cmd = ["opencode", "run", "--standalone", "--auto", "--format", "json", "--title", f"bf-{tid}-{k}",
               "--model", model, prompt]
        started = time.time() * 1000
        proc = subprocess.Popen(cmd, cwd=wt, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                text=True, env=env, start_new_session=True)
        reason = "finished"
        last_spent, last_change = -1.0, time.time()
        while proc.poll() is None:
            time.sleep(15)
            spent = session_cost(wt, started)
            if spent != last_spent:
                last_spent, last_change = spent, time.time()
            if spent > 0 and time.time() - last_change > 240:
                reason = "IDLE (no spend change for 4 min)"
                os.killpg(proc.pid, 9)
            elif spent > cap:
                reason = f"COST CAP ${cap} exceeded (${spent:.3f})"
                os.killpg(proc.pid, 9)
            elif time.time() * 1000 - started > minutes * 60000:
                reason = "TIMEOUT"
                os.killpg(proc.pid, 9)
        out, err = proc.communicate()
        (logdir / "transcript.jsonl").write_text(out or "")
        (logdir / "stderr.txt").write_text((err or "") + "\n" + reason)
        print(f"[{tid}] attempt {k}: {reason}, spent ${session_cost(wt, started):.3f}")
        issue = wt / f"AlgoFramework/BlockFlow/issues/{tid}.md"
        if issue.exists():
            print(f"[{tid}] agent filed a statement issue: {issue}")
            return 3
        _sig_cache.clear()
        ok, report = check(tid, wt)
        (logdir / "check.txt").write_text(report)
        print(f"[{tid}] attempt {k}: {'PASS' if ok else 'REJECTED'}")
        if ok:
            return 0
        feedback = report
    return 1


def cmd_merge(tid):
    t = task(tid)
    wt = WT_BASE / tid
    for f in own_files(t, wt):
        dst = ROOT / f
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(wt / f, dst)
        print("merged", f)


def cmd_accept(tid):
    """Accept a reviewed statement draft: merge it, switch to the proof stage, freeze."""
    cmd_merge(tid)
    allt = tasks()
    allt[tid]["stage"] = "proof"
    (TOOLS / "tasks.json").write_text(json.dumps(allt, indent=1))
    cmd_freeze(tid)
    cmd_push(tid)


def save_tasks(allt):
    (TOOLS / "tasks.json").write_text(json.dumps(allt, indent=1))


def update_tasks(fn):
    """Locked read-modify-write of tasks.json (several dispatches run concurrently)."""
    with open(TOOLS / ".tasks.lock", "w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        allt = json.loads((TOOLS / "tasks.json").read_text())
        res = fn(allt)
        save_tasks(allt)
        return res


def task_state(t):
    if t.get("stage") == "retired":
        return "retired"
    if t.get("done"):
        return "done"
    if t.get("claim"):
        return "claimed"
    return "open"


def module_imports(mod):
    f = ROOT / "AlgoFramework" / (mod.replace(".", "/") + ".lean")
    if not f.exists():
        return []
    return [l.split()[1] for l in f.read_text().splitlines() if l.startswith("import BlockFlow.")]


def task_deps(tid, allt):
    if allt[tid].get("kind") == "design":
        return list(allt[tid].get("after", []))
    owner = {}
    for k, t in allt.items():
        if t.get("stage") == "retired":
            continue
        for m in t.get("modules", []):
            owner[m] = k
    deps = set()
    for m in allt[tid].get("modules", []):
        for imp in module_imports(m):
            o = owner.get(imp)
            if o and o != tid:
                deps.add(o)
    return sorted(deps)


def cmd_claim(tid, by):
    def f(allt):
        t = allt[tid]
        if t.get("claim") and t["claim"]["by"] != by:
            return t["claim"]
        t["claim"] = {"by": by, "since": time.strftime("%Y-%m-%d %H:%M %Z")}
        return None
    other = update_tasks(f)
    if other:
        sys.exit(f"{tid} is already claimed by {other['by']} since {other['since']}")
    print(f"claimed {tid} for {by}")


def cmd_release(tid):
    update_tasks(lambda allt: allt[tid].__setitem__("claim", None))
    print(f"released {tid}")


def cmd_done(tid):
    if task(tid).get("kind") == "design":
        def g(allt):
            allt[tid]["done"] = True
            allt[tid]["claim"] = None
        update_tasks(g)
        print(f"{tid} (design) done")
        return
    ok, rep = check(tid, ROOT)
    if not ok:
        print(rep)
        sys.exit(f"{tid}: check on the main tree failed; not marking done")
    def f(allt):
        allt[tid]["done"] = True
        allt[tid]["claim"] = None
    update_tasks(f)
    print(f"{tid} done")


def cmd_status(write=False):
    allt = tasks()
    rows = []
    for tid, t in allt.items():
        st = task_state(t)
        deps = task_deps(tid, allt) if st not in ("done", "retired") else []
        blocking = [d for d in deps if task_state(allt[d]) not in ("done",)]
        if st == "open" and blocking:
            st = "blocked"
        claim = f"{t['claim']['by']} ({t['claim']['since']})" if t.get("claim") else ""
        rows.append((tid, st, ", ".join(t.get("modules", [])), claim, ", ".join(blocking), t["title"], t.get("tier", "any")))
    if not write:
        for r in rows:
            print(f"{r[0]:10} {r[1]:8} {r[3][:30]:30} {r[5][:70]}")
        return
    order = {"claimed": 0, "open": 1, "blocked": 2, "done": 3, "retired": 4}
    counts = {}
    for r in rows:
        counts[r[1]] = counts.get(r[1], 0) + 1
    design = [r for r in rows if allt[r[0]].get("kind") == "design"]
    rows = [r for r in rows if allt[r[0]].get("kind") != "design"]
    out = ["# BlockFlow task board (generated by `tools/bf.py status --write`; do not edit by hand)", "",
           "[Manager guide](COORDINATION.md) · [Proof guide](CONTRIBUTING.md) · "
           "[Checked results and assignments](briefs/Resume.md) · [Proof tasks](#proof-tasks)", "",
           "**Open** means available, **claimed** has an owner, **blocked** lists prerequisites, "
           "and **retired** means superseded. **Done** on a design records decomposition. "
           "On a proof it records a successful main-tree check. See the checkpoint for actual integration.", "",
           "All tasks including historical max flow · " + ", ".join(f"{k} {v}" for k, v in sorted(counts.items(), key=lambda kv: order.get(kv[0], 9))), "",
           "Tier: **smart** = needs a strong model (statement writing, decomposition, hard proofs); "
           "**any** = cheaper models are fine.", "",
           "| Task | State | Tier | Claimed by | Waits on | Module(s) | Title |", "|---|---|---|---|---|---|---|"]
    dout = ["## Coordination / design tasks", "",
            "Run `python3 -B AlgoFramework/BlockFlow/tools/release_plan.py` for available designs, "
            "owners, direct callers and unfinished block-flow proofs.", "",
            "| Task | State | Tier | Claimed by | Waits on | Scope |", "|---|---|---|---|---|---|"]
    for r in sorted(design, key=lambda r: (order.get(r[1], 9), r[0])):
        dout.append(f"| {r[0]} | {r[1]} | {r[6]} | {r[3]} | {r[4]} | **{r[5]}** — {allt[r[0]].get('scope', '')} |")
    out = out[:-2] + dout + ["", "## Proof tasks", ""] + out[-2:]
    for r in sorted(rows, key=lambda r: (order.get(r[1], 9), r[0])):
        out.append(f"| {r[0]} | {r[1]} | {r[6]} | {r[3]} | {r[4]} | `{r[2]}` | {r[5]} |")
    (BF / "TASKS.md").write_text("\n".join(out) + "\n")
    print("wrote TASKS.md")


def cmd_sync(msg):
    cmd_status(write=True)
    subprocess.run(["git", "add", "lakefile.toml", "AlgoFramework/BlockFlow", "ref"], cwd=ROOT, check=True)
    r = subprocess.run(["git", "commit", "-m", msg], cwd=ROOT)
    print("committed" if r.returncode == 0 else "nothing to commit")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    for c in ["freeze", "check", "merge", "accept", "push"]:
        s = sub.add_parser(c); s.add_argument("id")
        if c == "check":
            s.add_argument("--wt")
    r = sub.add_parser("run"); r.add_argument("id")
    r.add_argument("--model", default="deepseek/deepseek-flash#low")
    r.add_argument("--attempts", type=int, default=1)
    r.add_argument("--cap", type=float, default=0.05)
    r.add_argument("--minutes", type=int, default=30)
    st = sub.add_parser("status"); st.add_argument("--write", action="store_true")
    c = sub.add_parser("claim"); c.add_argument("id"); c.add_argument("--by", required=True)
    rl = sub.add_parser("release"); rl.add_argument("id")
    dn = sub.add_parser("done"); dn.add_argument("id")
    sy = sub.add_parser("sync"); sy.add_argument("-m", "--message", default="BlockFlow: update task board")
    a = ap.parse_args()
    if a.cmd == "freeze":
        cmd_freeze(a.id)
    elif a.cmd == "check":
        cwd = Path(a.wt).resolve() if a.wt else ROOT
        ok, rep = check(a.id, cwd)
        print(rep)
        sys.exit(0 if ok else 1)
    elif a.cmd == "run":
        sys.exit(cmd_run(a.id, a.model, a.attempts, a.minutes, a.cap))
    elif a.cmd == "merge":
        cmd_merge(a.id)
    elif a.cmd == "accept":
        cmd_accept(a.id)
    elif a.cmd == "push":
        cmd_push(a.id)
    elif a.cmd == "claim":
        cmd_claim(a.id, a.by)
    elif a.cmd == "release":
        cmd_release(a.id)
    elif a.cmd == "done":
        cmd_done(a.id)
    elif a.cmd == "sync":
        cmd_sync(a.message)
    else:
        cmd_status(a.write)


if __name__ == "__main__":
    main()
