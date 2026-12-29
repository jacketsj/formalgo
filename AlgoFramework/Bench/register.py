"""Append archived first drafts to the verification inventory without modifying earlier rows."""
import argparse
import json
from hashlib import sha256
from Bench.history import ROOT, LOG_FILES, read_attempt, verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("round")
    parser.add_argument("trials", nargs="+", help="task=model pairs from Applications/logs")
    args = parser.parse_args()
    path = ROOT / "Bench/history.json"
    data = json.loads(path.read_text())
    for trial in args.trials:
        task, model = trial.split("=")
        if model not in {"Sol", "Terra"} or not task.isidentifier():
            raise ValueError(trial)
        start = f"Applications/logs/{task}-start"
        folder = ROOT / "Applications/logs" / task
        item = dict(group="Applications", round=args.round, task=task, model=model, start=start)
        if start in data["files"]:
            raise ValueError(f"Already registered {task}")
        data["files"][start] = sha256((ROOT / start).read_bytes()).hexdigest()
        item.update(read_attempt(ROOT, item))
        item["files"] = {name: sha256((folder / name).read_bytes()).hexdigest() for name in LOG_FILES}
        for name in ("source-status", "received"):
            if (folder / name).exists():
                item["files"][name] = sha256((folder / name).read_bytes()).hexdigest()
        data["attempts"].append(item)
    proposed = path.with_suffix(".proposed")
    proposed.write_text(json.dumps(data, indent=2) + "\n")
    verify(manifest=proposed)
    proposed.replace(path)


if __name__ == "__main__":
    main()
