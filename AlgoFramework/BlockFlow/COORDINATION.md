# Taking over block-convex flow

**The main plan is [WORD_RAM_PLAN.md](WORD_RAM_PLAN.md) (D73). Read it first; it overrides the briefs linked below where they conflict.** Your job is to deliver the word-RAM public results listed in its §1. Preserve the [two exact max-flow theorems](../../Formalgo/Algorithms/MaxFlow/Statement.lean). Use the [authoring standard](../AUTHORING_STANDARD.md) and [inherited architecture](ARCHITECTURE.md) when reviewing the code. The [proof route](briefs/Delivery.md#strategy-and-dependency-order) shows where the existing solver and compiler fit. The [current checkpoint](briefs/Resume.md) gives the strongest checked callers, missing inputs and first assignments.

## First session

Run from the repository root. These commands leave claims and the checkout unchanged.

```sh
git status -sb
git log -5 --oneline
git rev-list --left-right --count HEAD...origin-slop/block-convex-flow
python3 -B AlgoFramework/BlockFlow/tools/release_plan.py
```

1. Confirm branch `block-convex-flow`. The counts compare local commits with the last fetched tracking ref. Inspect pending edits and claims before assigning files. Keep unrelated work out of the change.
2. Read the first unchecked caller in [Resume](briefs/Resume.md#current-integration-point). Run [the branch review](briefs/Resume.md#review-and-restart) on a trusted checkout. Inspect any failure against the last passing commit before dispatching dependent work.
3. Match the ready designs printed above to [the allocation table](briefs/Resume.md#allocation-of-work). If there are no open BCF proofs, the next job is to specify the missing interfaces and register their proofs. A design can be ready while its implementation still depends on other providers.
4. Own the public consumer, shared types, board and final import files. Give each worker a separate module and a caller to satisfy. Use [the compiler map](briefs/MaxFlowPort.md) to find the closest existing client first.

## Decide what to assign

| Decision | Evidence to inspect | Action |
| --- | --- | --- |
| Which work moves the theorem forward? | [Release conditions](briefs/Delivery.md#the-release-test), [composition lemmas](briefs/Assembly.md#1-first-prove-a-consumer-for-each-interface) | Start from the missing conclusion. Write the smallest provider premise needed by its caller. |
| Can the existing code supply it? | Read the actual Lean type, including its data representation, risk, cost and width hypotheses. | Reuse it directly or generalize the failing hypothesis once. Keep the original max-flow client building. |
| Can two people work independently? | Fix shared inputs, output relation, preserved memory, cursor and charges. | Let a consumer quantify over the provider. Give separate owners the implementation and proof where each can be tested independently. |
| Is the task blocked? | Get the failing caller, missing hypothesis and a minimal example. | Repair the shared interface with its owner. Rebuild importers. Leave unrelated work running. Record changes of direction in [the decision log](PLAN.md#8-decision-log). |

**Example assignment** · `C-BCRetryAdapter` supplies `C-BCTrial`. Take [the owned retry plan](../Engine/FlagRetryOwned.lean) and [slice loader](Ipm/Nonlinear/Tape/MachineSlice.lean). Compile retries over a supplied attempt. Prove the result, work, memory preservation and reserved tape advance. Test a failed attempt followed by success and no execution of later attempts. Leave the numerical solver and circuit evaluator to their owners.

## Register and dispatch

1. Check the [board](TASKS.md) and claim the ready design using the [claim procedure](CONTRIBUTING.md#claim-and-record-work). A claim only records ownership. The CLI does not reject blocked rows.
2. For each proof write the Lean interface, proof sketch, target caller and test. Select a fresh BCF ID. Register the module, allowed paths, tier and context in [tasks.json](tools/tasks.json) using `bf.update_tasks` under its lock. Use an existing proof row such as `BCF346` as a schema. Record parent design, proof IDs and caller in [Resume](briefs/Resume.md). Keep generic machinery in Engine or MachineKit, solver reasoning in BlockFlow and public statements in Formalgo.
3. Run `python3 -B AlgoFramework/BlockFlow/tools/bf.py freeze ID` for each new proof. Check that the signature file contains the intended declarations. Keep unfinished proofs out of the checked public imports. Never re-freeze an unexpected change to make a check pass.
4. Close the design with `bf.py done DESIGN_ID` only after registration and review. Regenerate the board and run `release_plan.py`. Assign each [proof contributor](CONTRIBUTING.md) the ID, allowed files, existing inputs, exact consumer, acceptance test and build target. Agree who edits shared imports. Review the dependency list manually for cross-tree work.

## Accept and report

| Evidence level | What the manager may report |
| --- | --- |
| Design registered | Statements and ownership defined. `done` on a design only changes the registry. |
| Proof checked | The implementation passed [proof checks](CONTRIBUTING.md#verify-a-proof). Name the theorem and remaining assumptions. |
| Integrated | A named caller imports the provider, discharges the intended premise and passes the concrete test. Check the same execution supplies the answer, time and tape law. |
| Public result | An independent MachineTests client unpacks the machine witness, guarantee, probability, time and applicable width from ordinary input. Only the advertised input and evaluator hypotheses remain. Build both max-flow clients as well. |

For each milestone, update [Resume](briefs/Resume.md) with the design and proof IDs, importing theorem, checked commit and next missing premise. Update [BlockStatus](briefs/BlockStatus.md) when a public result changes. Record ownership only in the registry. Report **result, checked evidence, missing premise, next owner**. Board totals include historical max-flow work and cannot measure completion.

Review the diff and [commit only the intended paths](CONTRIBUTING.md#claim-and-record-work). Publish checked milestones to the authorized branch with `git push origin-slop block-convex-flow`. Confirm the tracking counts again. Leave unfinished work identified by owner and path so the next manager can resume without chat history.
