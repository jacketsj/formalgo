# First-pass trials

The experiment uses the frozen modules hashed in library.sha256. Every client
is a separate file under Trials. No problem-specific library changes are permitted.

Use `import CompilerLab.Work` for Job.iterate_spec, Job.loop_spec and
Job.Refines.batch_spec. `CompilerLab.Coin`, `Replay`, `Sample` and `Retry`
give fair choice trees, replay and exact expectations. `Source`, `Accuracy`,
`Word`, `Sparse` and `ScalarRAM` cover binary expressions, real error bounds
and compiled scalar or packed reductions. Inspect modules as needed.

Read the task and APIs, write one solution, then run `Trials/submit NAME` once.
No candidate preflight or debugging before submission. The runner preserves
the original, clock times, Lean output and exit code. Report honestly if partial.
Units of resource bounds must be explicit. A Lean program with abstract charges
does not establish a RAM time bound. No new axioms, proof holes or native_decide.

## After the first round

Run `python3 verify_lab.py` from `AlgoFramework/` for a clean, self-contained verification
using the locally built Formalgo checkout. This does not modify cached modules.
To make persistent local oleans for editing, run these commands from `AlgoFramework/`.

```bash
CompilerLab/check Source Work Coin Accuracy Lower NatStream Word Sparse ScalarRAM Replay Retry Sample
Staging/check Rules Source Composition Bridge Jobs Compile Backend Kit
Trials/check Smoke Integration
```

Read the first group in `starts.tsv` and the later, separate group in
`followup.tsv`. The study kept the first submission as plain text in
`logs/NAME/first.lean.txt` so build tools only see the checked final files.
Timing records use UTC at one-second resolution. The first group used the
`CompilerLab` hash manifest. Integration used the later composition modules.
The final two clients had the additional fixed-price rules in `Staging.Kit`.
