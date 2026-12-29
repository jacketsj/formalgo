# Proving a BlockFlow task

Start on `block-convex-flow` from the repository root. The goal is a word-RAM machine theorem for block-convex flow and each application, following the [main plan](WORD_RAM_PLAN.md) (D73). Check your task's package and §6b of the plan before proving. Use the [board](TASKS.md#proof-tasks) to find a proof, or run

```sh
git status -sb
python3 -B AlgoFramework/BlockFlow/tools/release_plan.py
```

**If the unfinished BCF count is zero**, the manager needs to register proofs before they can be assigned. Check [ready designs](briefs/Resume.md#allocation-of-work) with the manager. A `C-BC…` row is a [coordination task](COORDINATION.md#register-and-dispatch). Only proof rows have frozen Lean targets. Choose an open row matching your tier and confirm its owner and scope.

## Claim and record work

Set `id` and `owner` to the actual task and contributor. The manager can do this for a team sharing one checkout.

```sh
python3 -B AlgoFramework/BlockFlow/tools/bf.py claim "$id" --by "$owner"
python3 -B AlgoFramework/BlockFlow/tools/bf.py status --write
git diff -- AlgoFramework/BlockFlow/tools/tasks.json AlgoFramework/BlockFlow/TASKS.md
```

Share the claim with the team. Commit only reviewed paths, including the two board files when publishing registry changes. Check `git diff --cached --check` and `git diff --cached --stat`. Coordinate pushes with the manager. Use `bf.py release "$id"` to return your unfinished task, then regenerate the board. Never release another contributor's claim without checking with the manager.

## Verify a proof

1. Read your entry in [tasks.json](tools/tasks.json), the frozen statement, proof sketch and the named caller. Edit only the allowed files. Keep helper declarations private or task-prefixed. Leave frozen definitions unchanged except for bodies in `agent_defs`. Their types remain fixed.
2. Use `lake env lean path/to/File.lean` for fast feedback with built imports. Run `lake build Module.Name Caller.Name` for the actual modules. Include a nontrivial test exercising the premise your caller uses.
3. For source algorithms charge scalar operations via the existing service interface and account for every scan. For machine work use the [compiler map](briefs/MaxFlowPort.md) and [tooling guide](../MACHINE_TOOLING.md). Check memory preservation, every exit, spent work and tape movement where relevant.
4. Run the proof check below. A passing proof builds with the frozen signatures and allowed axioms. In the main checkout inspect the file list yourself. Only the separate worktree check compares edits with allowed paths.

```sh
python3 -B AlgoFramework/BlockFlow/tools/bf.py check "$id"
git diff --check
git status --short
```

Send the manager the proof ID, changed paths, theorem and caller, tests run and remaining premises. Once reviewed on the main tree, run `bf.py done "$id"` through the same Python command and regenerate the board. If the statement is false or missing a premise, record a minimal example and proposed correction in `AlgoFramework/BlockFlow/issues/ID.md`. Leave changes to the frozen interface to its owner.

## Optional worktree harness

The [harness reference](PLAN.md#6-harness) covers OpenCode. `bf.py run` currently checks for a DeepSeek key even with a different model. It claims and releases the task around the run. Use `check "$id" --wt PATH` and review the diff before `merge "$id"` copies files back. `bf.py push` overwrites task files in the worktree. Keep credentials and run logs out of commits.

For work across Formalgo, Engine, MachineKit and MachineTests, check actual imports and build from a checkout containing all changes. The harness refreshes BlockFlow and the Lake file. Automatic proof dependencies only detect direct `import BlockFlow.…` lines under AlgoFramework. `bf.py sync` stages the whole BlockFlow tree, `lakefile.toml` and `ref`, then commits the index. It can include unrelated edits and miss other source directories. Use scoped Git commands for shared work.
