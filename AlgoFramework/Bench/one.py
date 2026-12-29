"""Check one mathematical submission, then derive its requested deployments.

Use Bench.workspace for fresh trials. Historical compatibility checks call
check on unmodified submissions without dispatching an author.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import time


# Extra imports are attached to explicitly selected advanced trials.
# Basic authors and historical replay never receive library modules.
EXTENSIONS = {
    "Engine.WithIncidence": (
        "Engine.WithIncidence", "Engine.Library.Transport", "Engine.Library.Frontier",
        "Engine.Library.Extremum", "Engine.Library.ArgBest", "Engine.Sweep",
        "Engine.Library.BoundedTransfer", "Engine.Library.UnitBounds",
        "Engine.Library.ActivePriority", "Engine.Library.CoordinateLimit", "Engine.Library.Regions",
        "Engine.Library.FrontierCost", "Engine.Library.FrontierPending",
        "Engine.Library.ParentChain", "Engine.Library.FrontierCorrect",
        "Engine.Library.ChainWalk", "Engine.Library.Adjacency", "Engine.Library.Navigation",
        "Engine.Library.Levels", "Engine.Library.LevelWalk", "Engine.Library.WalkBound",
        "Engine.Library.WalkViews",
        "Engine.Pullback",
        "Engine.Library.LocalTransfer", "Engine.Library.ReducedCosts", "Engine.Library.ClosedSets", "Engine.ScanCursor",
        "Engine.ActiveSet", "Engine.ActiveCharges", "Engine.DifferenceConstraints",
        "Engine.CapturedLoop", "Engine.CapturePlan", "Engine.CompletionStep",
    ),
    "Engine.WithEstimates": (
        "Engine.WithEstimates", "Engine.Library.Weights", "Engine.Library.LogSum",
        "Engine.Library.Extremum", "Engine.Library.ArgBest", "Engine.Sweep",
        "Engine.Library.SoftExtrema", "Engine.Library.FactorBounds",
        "Engine.Library.Sparse", "Engine.Library.SignedUpdates", "Engine.ScanCursor",
        "Engine.ActiveSet", "Engine.ActiveCharges", "Engine.DifferenceConstraints",
        "Engine.CapturedLoop", "Engine.CapturePlan", "Engine.CompletionStep",
    ),
    "Engine.BasicGeometry": ("Engine.BasicGeometry", "Engine.Library.RankOne"),
    "Engine.WithAveraging": (
        "Engine.WithAveraging", "Engine.Library.Averaging", "Engine.Library.Form",
        "Engine.Library.Dense", "Engine.Library.Screen", "Engine.ScoreSelection",
        "Engine.Library.Reindex", "Engine.Library.Sensitivity", "Engine.Library.Provider",
        "Engine.Library.Tabulated", "Engine.Numbering", "Engine.NumberedTable",
    ),
}

EXTENSIONS["Engine.WithStochasticEstimates"] = (
    "Engine.WithStochasticEstimates", *EXTENSIONS["Engine.WithEstimates"],
    "Engine.AdaptiveDrift", "Engine.AdaptiveEvents",
    "Engine.WeightedLaw", "Engine.AdaptiveLaw", "Engine.Factor", "Engine.FactorBudget",
    "Engine.Library.MassTree", "Engine.Library.Tickets",
    "Engine.LawComposition", "Engine.ThresholdAgreement",
    "Engine.AdaptiveBounds", "Engine.StoppedDrift", "Engine.ExpIncrement", "Engine.DrawSimulation",
)


def split_submission(source):
    """Send trailing build commands unchanged to the compiler environment.

    The basic environment stays isolated. Only a contiguous suffix of
    single-line requests is moved. A misplaced command still fails in
    Source.lean. Commented requests remain valid for standalone authors.
    """
    parts = source.splitlines(keepends=True)
    end = len(parts)
    while end and not parts[end - 1].strip():
        end -= 1
    start = end
    while start and parts[start - 1].strip().startswith("build_all "):
        start -= 1
    prefix = "".join(parts[:start]) if start < end else source
    builds = [s.strip()[3:] for s in parts[:start] if s.strip().startswith("-- build_all ")]
    return prefix, builds + [s.strip() for s in parts[start:end]]


def check(source, folder, *, source_path=None, target_path=None, required_root=None, scoped=False,
          timings=None):
    lines = [s.strip() for s in source.splitlines()]
    math, builds = split_submission(source)
    counts = [s[3:] for s in lines if s.startswith("-- build_count ")]
    rules = [s[3:] for s in lines if s.startswith("-- attribute [local function_plan] ")]
    imports = [s for s in lines if re.match(r"(?:public )?import\b", s)]
    roots = {"Engine.Basic", "Engine.BasicChance", "Engine.BasicAnalysis"}
    if required_root in EXTENSIONS:
        roots.add(required_root)
    if len(imports) != 1 or imports[0] not in {f"import {root}" for root in roots}:
        print("Choose a single approved mathematical import for this exercise")
        return 2
    if required_root and imports != [f"import {required_root}"]:
        print(f"Expected only import {required_root}")
        return 2
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|run_cmd|run_meta)\b", source):
        print("Review the mathematical source for disallowed declarations")
        return 2
    with TemporaryDirectory() as temp:
        root = Path(temp)
        path = root / "Source.lean"
        if scoped:
            # Give independently written definitions a fresh namespace. In
            # particular a common mathematical noun may already name a class.
            header, found, body = math.partition(imports[0])
            math = f"{header}{found}\nnamespace Submission\n{body}\nend Submission\n"
        path.write_text(math)

        def lean(file, *args, search=None):
            search = search or os.environ["LEAN_PATH"]
            env = dict(os.environ, LEAN_PATH=temp + os.pathsep + search)
            started = time.monotonic()
            result = subprocess.run(["lean", "--root", temp, *args, str(file)], env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if timings is not None:
                timings[file.stem.lower() + "_lean_s"] = round(time.monotonic() - started, 3)
            print(result.stdout.replace(temp + "/", ""), end="", flush=True)
            # A recovered internal error is still a failed attempt.
            if "PANIC at " in result.stdout:
                return result.returncode or 1
            return result.returncode

        status = lean(path, "-o", str(path.with_suffix(".olean")), search=source_path)
        (folder / "source-status").write_text(str(status) + "\n")
        if status:
            return status
        if not builds:
            print("Missing deployment request")
            return 2
        chance = imports[0] in {
            "import Engine.BasicChance", "import Engine.WithAveraging",
            "import Engine.WithStochasticEstimates",
        }
        linker = "MachineKit.ProcessPlans" if chance else "MachineKit.FunctionPlans"
        harness = ["import Source", f"import {linker}", "open Engine",
                   "set_option maxHeartbeats 8000000", "set_option maxRecDepth 8192", *rules]
        if scoped:
            harness.insert(2, "namespace Submission")
        if counts:
            harness.insert(2, "import MachineKit.Resource")
            harness.extend(counts)
        for command in builds:
            name = command.split()[1]
            harness.append(command)
            harness += [f"#machine_check {name}.{model}" for model in ("word", "integer", "real")]
        if scoped:
            harness.append("end Submission")
        deployment = root / "Deploy.lean"
        deployment.write_text("\n".join(harness) + "\n")
        return lean(deployment, search=target_path)
