"""Audit the block-flow design dependencies recorded by bf.py. No Lean claims."""
from graphlib import CycleError, TopologicalSorter
import re

import bf


ROOT = "C-BCPublish"
CLIENTS = ("Word", "Power", "Edge", "High")
# Required ancestors (WORD_RAM_PLAN.md, D73), not a second scheduling graph.
USES = {
    "Trial": ("Sampler", "Seed", "Cut", "Check", "RetryAdapter"),
    "Refine": ("Trim", "Graph", "Trial"),
    "StageRun": ("Startup", "Refine", "ExitRun", "Interfaces"),
    "Finite": ("StageRun", "Grad", "IO", "WidthPlan"),
    "Word": ("Finite",),
    "Power": ("Word", "Transport"),
    "Edge": ("Word", "Transport"),
    "High": ("Word", "Transport"),
    "Precision": ("Round", "Outward"),
    "Trim": ("Generalize",),
}
GUIDES = ("Delivery", "Assembly", "MaxFlowPort", "NumericalPlan", "ResidentPlan",
          "CircuitWidth", "PublicResults", "Resume", "BlockStatus", "Completion")
ENTRY_PAGES = ("../../README.md", "../../CONTRIBUTING.md", "CONTRIBUTING.md",
               "COORDINATION.md", "TASKS.md", "WORD_RAM_PLAN.md")


def closure(graph, root):
    seen = set()
    stack = [root]
    while stack:
        node = stack.pop()
        if node not in seen:
            seen.add(node)
            stack.extend(graph.get(node, ()))
    return seen


def check(tasks):
    graph = {k: t.get("after", []) for k, t in tasks.items()
             if k.startswith("C-BC") and bf.task_state(t) != "retired"}
    required = {ROOT} | {"C-BC" + name for name in CLIENTS}
    missing = (required - graph.keys()) | {
        d for ds in graph.values() for d in ds
        if d not in tasks or bf.task_state(tasks[d]) == "retired"
    }
    if missing:
        raise ValueError(f"Missing or retired designs or dependencies {sorted(missing)}")
    # Design links and proof imports have distinct sources. bf.py checks Lean imports.
    list(TopologicalSorter(graph).static_order())
    active = {k for k in graph if bf.task_state(tasks[k]) != "done"}
    orphaned = (required | active) - closure(graph, ROOT)
    if orphaned:
        raise ValueError(f"Outside the release dependency graph {sorted(orphaned)}")
    for caller, providers in USES.items():
        deps = closure(graph, "C-BC" + caller)
        absent = ["C-BC" + name for name in providers if "C-BC" + name not in deps]
        if absent:
            raise ValueError(f"{caller} lost required providers {absent}")
    waiting = {k: [d for d in deps if bf.task_state(tasks[d]) != "done"]
               for k, deps in graph.items()}
    premature = {k: ds for k, ds in waiting.items() if k not in active and ds}
    if premature:
        raise ValueError(f"Closed designs with outstanding dependencies {premature}")
    return {k: waiting[k] for k in sorted(active)}


def check_guides(pages=None):
    count = 0
    if pages is None:
        pages = [bf.BF / "briefs" / f"{name}.md" for name in GUIDES]
        pages.extend(bf.BF / name for name in ENTRY_PAGES)
    for page in pages:
        for link in re.findall(r"\]\(([^)]+)\)", page.read_text()):
            path, _, section = link.partition("#")
            if "://" in path:
                continue
            target = page.parent / path if path else page
            if not target.exists():
                raise ValueError(f"{page.name} refers to missing {path}")
            if section and target.suffix == ".md":
                headings = re.findall(r"^#{1,6} +(.+)$", target.read_text(), re.MULTILINE)
                anchors = {re.sub(r"[^\w -]", "", h.strip().lower()).replace(" ", "-")
                           for h in headings}
                if section not in anchors:
                    raise ValueError(f"{page.name} refers to missing section {link}")
            count += 1
    return count


def show_work(tasks, waiting):
    ready = [k for k, deps in waiting.items() if not deps]
    claimed = [k for k in ready if tasks[k].get("claim")]
    print(f"Designs remaining {len(waiting)} · ready to claim {len(ready)-len(claimed)} "
          f"· in progress {len(claimed)} · waiting on dependencies {len(waiting)-len(ready)}")
    proofs = [k for k, task in tasks.items() if k.startswith("BCF")
              and bf.task_state(task) in ("open", "claimed")]
    print(f"Unfinished BCF proof tasks {len(proofs)}")
    for k in proofs:
        deps = [d for d in bf.task_deps(k, tasks) if bf.task_state(tasks[d]) != "done"]
        owner = (tasks[k].get("claim") or {}).get("by", "unclaimed")
        print(f"  {k}  {owner}  {tasks[k]['title']}  waits on {', '.join(deps) or 'none'}")
    for k, deps in waiting.items():
        task = tasks[k]
        if deps and not task.get("claim"):
            continue
        owner = (task.get("claim") or {}).get("by", "unclaimed")
        consumers = [c for c, blockers in waiting.items() if k in blockers]
        print(f"\n{k}  {owner}  {task['title']}")
        if deps:
            print(f"  Still waiting on {', '.join(deps)}")
        print(f"  {task['scope']}")
        print(f"  Direct callers  {', '.join(consumers) or 'final release'}")


def main():
    tasks = bf.tasks()
    try:
        waiting = check(tasks)
        links = check_guides()
    except (CycleError, ValueError, OSError) as err:
        raise SystemExit(str(err)) from err
    print(f"Checked the release graph and {links} local links. Use review.py for Lean evidence.")
    show_work(tasks, waiting)


if __name__ == "__main__":
    main()
