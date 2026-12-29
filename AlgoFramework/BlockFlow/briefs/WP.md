# Package briefs for package owners (WORD_RAM_PLAN.md, D74)

Each package owner, for example a Sonnet subagent, works from this file and
[WORD_RAM_PLAN.md](../WORD_RAM_PLAN.md) alone. Read the plan's §0–§3, your package's section
in §3, and §6b for any lemma you prove. Follow
[AUTHORING_STANDARD.md](../../AUTHORING_STANDARD.md).

## Protocol

1. **Worktree.** Never edit the main checkout. From `/home/jacketsj/proj/formalgo`:
   ```sh
   W=/home/jacketsj/proj/formalgo-wt/<PKG>
   git worktree add -b wp/<PKG> $W HEAD
   cp -a --reflink=auto .lake $W/.lake
   cd $W
   ```
   Build only your modules there: `lake build BlockFlow.Word.<Module>`. Builds may be slow.
   Run long builds in the background and poll.
2. **Phase A (interface).** Write the package's interface file. It holds the definitions
   and theorem statements that later packages consume, with `sorry` proofs. It must build.
   Commit it on `wp/<PKG>`, then stop and report the file path and the full statements.
   The manager reviews and freezes them. **Do not change a frozen interface statement.**
   If one is wrong or unprovable, stop and report a minimal counterexample or the failing
   hypothesis.
3. **Phase B (proofs).** Prove everything, splitting into helper modules under your
   allowed paths as needed. You may stub internal lemmas with `sorry` while working.
   The final state has **no `sorry`, no `axiom`, no `native_decide`, no
   `set_option ... maxHeartbeats 0`**. Check with:
   ```sh
   grep -rn "sorry\|^axiom\|native_decide" <your files>
   ```
   Commit on `wp/<PKG>` and report.
4. **Scope.**
   - Edit only your allowed paths. Never weaken an existing theorem.
   - If you must change a shared file outside them, report it instead.
   - Both max-flow theorems must keep building. If you touched any file they import, run
     `lake build Formalgo.Algorithms.MaxFlow.Statement MachineTests.PublicMaxFlow`.
5. **Reuse first.** Search before writing: `grep -rn "theorem <name>"`. The plan names the
   lemmas to reuse. Do not re-prove existing facts, add a second sampler, stage proof,
   retry law or hierarchy, or encode costs by fiat. Every cost bound must come from a
   counted program or a measured region.
6. **Regions cannot create large scales.** A `VerifiedRegion` keeps every output value
   polynomial in its input values (`Envelope.small` plus a polynomial `plan.cost`). So a
   region can never compute 2^b, a grid denominator or a precision scale from a small
   parameter b. Pass every such scale as an input word, computed once at startup from the
   public scale R. This was found in WP-E, where the evaluator's request now carries S = 2^b.
7. **Show that contracts are satisfiable (Phase A).** For every contract structure in an
   interface (e.g. `Implements`), the Phase A report must name at least one instance that
   meets it, or explain why one exists. A contract nobody can meet makes every consumer
   vacuously true.
8. **Report format** (final message): branch, commit, files, interface statements, build
   result (the last lines), grep result, and any open issue with its exact failing goal.

## WP1 · Rounding mathematics (`C-BCRound`, `C-BCOutward`, WP1b and WP1c statements)

- **Interface file:** `AlgoFramework/BlockFlow/Word/Rounding.lean`. Allowed paths:
  `AlgoFramework/BlockFlow/Word/Rounding*.lean` and `AlgoFramework/BlockFlow/Word/Rounding/`.
- **Pure mathematics at ℝ**, no machine code. State and prove, following §6b exactly:
  1. **`rounded_refine_inv`** (WP1a). It is the nonlinear sibling of
     `Impl/Finite/OuterUpdate.rounded_active`, with the same shape but `d : Problem I` and
     `costGrad I.totalCost`.
     - The hypothesis is `RefineMargin` plus the stronger cost bound G ≤ 34m/ε, which is
       proved inside `Ipm/RefineStep.lean` (see line ~619).
     - Add a lemma `refine_accepted_margin34` exposing it, in your own file, re-deriving it
       from `refine_step_inv`'s proof or its pieces. Do not edit `RefineStep.lean`.
     - Use the §6b chain of lemmas. Choose S ≥ B²⁶⁰ via a hypothesis like
       `(hS : dyadicScale R ^ 260 ≤ S)`.
  2. **`lower_trimmed_inv_equal_loads`** (trim). It is the sibling of
     `GridTrim/LowerTrimInv.active_lower_trimmed_inv` without `hlin`, and requires exact
     loads (`loadOf Z = loadOf Y`). Prove equal-load versions of `transfer_J`,
     `weightedResidual_down` and `G_down_linear` first.
  3. **`start_inv_certified`** (WP1b). Define `startStageWith f0 L C0` with
     τ = 1/(10L(1+C0)) (and a power-of-two variant). Under C(z0) ≤ C0 ≤ R, re-prove the
     facts used from `startStage`: `start_residual`, `center_G_le_start`, `start_J`, the
     τ bounds in `DataBounds` and `StageCost`, and `StageStart.start_inv`. Then show the
     chosen schedule built on it satisfies the same downstream lemmas. List any lemma that
     cannot be re-proved.
  4. **`accurate_of_approx`** (WP1c). Given approximations within e/2, the clipped lowered
     values form `SamplingMagnitudes` with `Accurate e` (`Rbcd/Scalar/GridSampler/Data.lean`).
  5. **`Problem.outward_testOK`** (WP1d), mirroring `LinearProblem.outward_testOK` in
     `Ipm/Driver/OutwardCertificate.lean`. The premises are an `OutwardCertificateInput`
     built from evaluator intervals and the grid gap bound. Prove the gap after flow and
     price rounding as in §6b WP1d.
- **Test:** each statement specialized to a `LinearProblem` instance must recover the
  existing linear lemma's conclusion.

## WP0 · Public word-RAM statements (`C-BCSpec`, `C-BCInterfaces`)

- **Interface files:** `Formalgo/Algorithms/BlockConvexFlow/WordSpec.lean` and
  `WordConsumer.lean`. Allowed paths: those two files and
  `AlgoFramework/MachineTests/BlockWordSpec.lean`.
- **Model on** `Formalgo/Algorithms/MaxFlow/{Spec,Statement}.lean`: the `NearLinear` budgets,
  the `bad` set, `failureProbability`, `tdWordRAM ... SolvableWithin`, and the
  `...WithLogarithmicWords` companion with an explicit `TDAlgorithm` witness.
- **Contents:**
  - the trial (encoded network with j/U data, groups, blocks, start, ε, cost data and tape);
  - the output (rejection flag, or flows and prices in original order);
  - the statements T-circ, T-lin, T-quad, T-pow and T-high from plan §1. There is no
    evaluator contract and no T-core in the public files (D75); T-core is internal;
  - the consumer theorem: given one witness with encoded run, time, rejection coverage and
    width, conclude the corresponding public statement.
- **Test** in `MachineTests/BlockWordSpec.lean`: unpack every conclusion. Show that a witness
  that always rejects does **not** satisfy the consumer's premises.
- Phase A is the whole package. Report the statements for review.

## WP-E · Evaluator contract (`C-BCEval`, `C-BCGrad`)

- **Interface file:** `AlgoFramework/BlockFlow/Word/Eval.lean`. Allowed paths:
  `AlgoFramework/BlockFlow/Word/Eval*.lean` and `Word/Eval/`.
- **Contract:** a callable `VerifiedRegion`. Input: block id, local point as signed ratios
  of width W, precision b. Output: value and gradient with |g̃_j−g_j|·z_j ≤ η·C(z) and
  |C̃−C| ≤ η·C(z), where η = 2^-b·poly. Include time T(W,b), a bounded output width, and
  preservation of caller memory.
- **E-circ provider:** from `Formalgo/Algorithms/BlockConvexFlow/RationalCircuit.lean`
  (`answerRegion`) and `Applications/Circuit/Local/GuardedAt.circuit_errorAt`. The weighted
  error form must match `Cache/Live/Response.grouped_liveAt`'s `herr`.

## WP4a · Retry adapter (`C-BCRetryAdapter`)

- Allowed paths: `AlgoFramework/Engine/FlagRetryAdapter*.lean` and
  `AlgoFramework/MachineTests/FlagRetryAdapter.lean`.
- See the task scope in `tools/tasks.json` and `briefs/ResidentPlan.md` §"Reuse the retry
  controller and fixed slices". Build a generic compiled retry over a *supplied* attempt
  region `P × List Nat → A × Nat` via `FlagRetry.ownedPlan`, with its cost
  (`owned_cost_le`).
- **Test:** fail then succeed, no execution of later attempts, and the cursor advancing by the
  full reservation.

## WP1e · Probe accuracy size lemma (part of `C-BCPrecision`)

- **Interface file:** `AlgoFramework/BlockFlow/Word/ProbeSize.lean`. Allowed paths:
  `Word/ProbeSize*.lean` and `Word/ProbeSize/`.
- **State and prove `probeAccuracyAt_lower`:** for a `Call c` at an active state with data
  bounds at scale B = `dyadicScale R`, and every live (r, v), meaning `Dom r` and
  Σ|r|+Σ|v| < `cutoff (initialBound c)`:
  `1 / B ^ E ≤ probeAccuracyAt c k i index ω r v`, for an explicit natural E. Then
  ω = `storedTolerance c k` gives `liveBitsAt` ≤ C·(log B + 1).
- **Definitions** are in `Ipm/Nonlinear/Cache/Live/{Accuracy,Bounds,Source,Stored}.lean`,
  `Ipm/Nonlinear/Oracle/ScaledProbe/Contract.lean` (absFee, relFee), `Rbcd/BlockSolver/Certificate.lean`
  (retained), `Rbcd/Ellipsoid/Solver/Monotone.lean`, `Rbcd/Scalar/Caps.lean` (responseBound, upCap),
  `Ipm/Nonlinear/Local/{Point,Growth}.lean` and `Ipm/Nonlinear/Refine/{LocalRegular,CallPlan,LocalProgress}.lean`.
- **Reuse:** `Ipm/Driver/{StepSize,ToleranceSize,NoiseSize,InitialBudget}.lean` (h, α, μ, the
  tolerances, refinementU) and `Ipm/Driver/PointSize.lean`. Plan §6b WP3 lists why each
  factor is polynomial.
- If some factor is **not** polynomially bounded, stop and report it with its definition.
  Do not weaken the statement.

## WP3 · Block step on words (`C-BCCut`, `C-BCResponse`)

- **Interface file:** `AlgoFramework/BlockFlow/Word/BlockStep.lean`. Allowed paths:
  `Word/BlockStep*.lean`, `Word/BlockStep/`, and the additive file
  `Rbcd/Ellipsoid/Solver/Regrid/FrameBound.lean` (the frame-value invariant).
- **Phase A:** state
  1. a word region computing the selected block's local answer, given the gathered local
     data, an evaluator `E : Evaluator S` with `Implements` (frozen `Word/Eval.lean`) and a
     precision b;
  2. its correctness: on live states with `hbits`, the decoded answer satisfies
     `IsApproxBlockResponse` at the stored tolerance, via `herr_of_implements`,
     `Cache/Live/Response.grouped_liveAt` and `Cache/Live/Stored.stored_callApprox`;
  3. its cost: O(k²·log R) cuts at O((k² + T)·polylog) each, and its word width.
- **Source to replay:** `Rbcd/Ellipsoid/Solver/Regrid/TightSolve.lean` (`tightSolveM`) at ℚ.
  Normalize float gradients by a common binary exponent before the cut (plan §3 WP3).
  Answer the oracle with E at representable points and exactly elsewhere.
- **Template for the compiled region:** `Impl/Fair/PairWords/` (a dynamic-precision rational
  routine on words), `Engine/RationalServiceWord.lean` and `MachineKit/KernelRegion.lean`.
- **Consumer to fit:** the local-answer callback of `Ipm/Nonlinear/Words/Runtime/`
  (`LocalBlock.Accurate`, `ResidentBoundedAnswer`, `TickAnswerWords`). Read them first and
  match their types exactly.

## WP2 · Block finite controller (`C-BCStageRun`, `C-BCGeneralize`, `C-BCTrim`)

- **Interface file:** `AlgoFramework/BlockFlow/Word/Controller.lean`. Allowed paths:
  `Word/Controller*.lean` and `Word/Controller/`. You may make *additive*
  generalizations of `Impl/Finite/*` lemmas from `LinearProblem` to `Problem`, keeping
  every existing signature and both max-flow theorems building.
- **State:**
  1. the block cursor (phase, refinements left, represented point on grid S, stage);
  2. the open refinement callback type `BlockRefine` (cursor and trimmed point in, an
     optional next point out, metered), with `Correct` (an Almost-law to the next live
     cursor) and `Bounded` (all-reply work), mirroring `Impl/Finite/OuterRefineService`;
  3. an open exit callback (WP5 provides it), mirroring how the max-flow controller calls
     its exit;
  4. `blockStep` on the `Impl/Finite/OuterController.lean` template: penalty
     halve/drop, the grouped trim (`FixedGridTrim`, proved by the frozen
     `lower_trimmed_inv_equal_loads` and `active_exactPoint_bounds`), refine via the
     callback, and objective exit/double;
  5. the theorem instantiating `Formalgo/Algorithms/BlockConvexFlow/StageLoop.Contract`
     from the callback contracts.
- **Use** the frozen `Word/Rounding.lean` (`StartTau`, `scheduleAt`, `rounded_refine_inv`,
  the trim lemmas, `outward_testOK`) and `Impl/Finite/{OuterCursor,OuterMeterLoop,OuterStage,OuterPoint}`.

## WP4 · Compiled trial for a represented block system (`C-BCTrial` core, `C-BCSeed`, `C-BCCheck`, `C-BCContext`, `C-BCSampler`, `C-BCLayout`)

- **Interface file:** `AlgoFramework/BlockFlow/Word/Trial.lean`. Allowed paths:
  `Word/Trial*.lean`, `Word/Trial/`, plus *additive* edits in
  `Ipm/Nonlinear/Words/Runtime/*` and `Ipm/Nonlinear/Cap/Stored/Retry.lean`, keeping
  existing signatures.
- **State:** one word program that takes the represented sparse system (built from the
  trimmed state, with any accurate sampling magnitudes, `SamplingMagnitudes.ofApprox`,
  frozen in WP1), a local-answer callback (WP3) and a residual provider (WP-E). It runs the
  `Words/Runtime` resident trial with `Engine.FlagRetryAdapter` retries (done) and returns
  the accepted iterate or a rejection.
  - **Correctness:** `Installed.sound` on every success.
  - **Law:** `Installed.almost` at (1/4)^r.
  - **Cost:** all-path work, and a tape advance by the full reservation.
  - **Residual check:** add `retry_test_small` (premise only under lyap ≤ ζ; see plan §6b
    WP4) and use it.
- The local-answer callback is a hypothesis here, with the type of the
  `Words/Runtime/LocalBlock` consumer, so WP3 can be plugged in later.
- **Required runtime generalizations, from the WP3 review. Make them additive; the old
  forms are derived:**
  1. `Runtime.CallSetup.Local`, `mount` and their users (`MountedFunding`,
     `ExactMountedFunding`, `TransactionCost`, `RawSetup/Program`) take
     `CallApprox c k (storedResponse c n approx)` for any response, instead of `grouped`,
     which forces `responseM`/`roundedSolveM`. The old `grouped` form must imply the new one.
  2. Add a **read-only context** to the resident loop (C-BCContext): the cost store, base
     point, linear terms, prices, multiplicities and precision words (including S = 2^b).
     The answer callback gets `Ctx × Selected` and reads only the selected block's slices.
     Never copy the context per draw (`ResidentPlan.md` §1).
  3. Make the slot order agree with the cost family's coordinate order: prove
     `localC c i order = F.cost B` for the order used by `CallSetup.slots`
     (`Oracle.fiberIndex`).
  4. Skip the evaluator on empty blocks.

## WP5 · Exit (`C-BCExitRun`)

- **Interface file:** `AlgoFramework/BlockFlow/Word/Exit.lean`. Allowed paths:
  `Word/Exit*.lean` and `Word/Exit/`.
- **State:** a word region that, at the end of an objective stage:
  1. rounds f to the grid;
  2. runs the forest correction (reuse `MaxFlow/GridWords` forest discovery and repair, and
     `Ipm/Driver/GridExit`);
  3. recovers prices;
  4. evaluates block costs and gradients with the frozen `Word/Eval` evaluator;
  5. forms the outward upper bound (`OutwardCertificateInput.ofApprox`);
  6. accepts iff the bound is ≤ δ, restoring shifts and joined components on output.
- **Correctness** comes from the frozen `grid_exit_correct`, `exit_eval_error` and
  `outward_testOK`: every acceptance certifies `Passes`, a failure supplies the doubling
  invariant (`outward_double_inv`), and acceptance holds at the cap stage. Include cost.
- **Port the pass design** from `Ipm/Nonlinear/Native/{Certificate*,Pricing*}` (plan §6):
  loads, one evaluator pass, a gradient bank, one correction per edge, then the comparison.

## WP4b · Refinement callback (`C-BCRefine`, `C-BCGraph`)

- **Interface file:** `AlgoFramework/BlockFlow/Word/Refine.lean`. Allowed paths:
  `Word/Refine*.lean` and `Word/Refine/`.
- **State:** an instance of the frozen WP2 callback `BlockRefine` (`Word/Controller.lean`),
  built from:
  1. the hierarchy graph call on the trimmed point (`Ipm/Nonlinear/Native/Hierarchy/Prepare/Invoke.invoke_correct`
     and the quantized source `Native/Hierarchy/{QuantizedSource,QuantizeQuality,TapeWindow,WindowReplay}`;
     these are natural-number code and are reused directly);
  2. the frozen WP4 compiled trial (`Word/Trial.lean`: `trialRegion`, `trial_sound`, `trial_law`
     and `trial_cost`), with its answer provider and gather kept as **hypotheses** (WP3
     supplies them at composition);
  3. the rounded readout (`PointData` move and price plans), proved by the frozen WP1
     `rounded_refine_inv` and `refine_accepted_margin34`.
- **Prove** WP2's `BlockRefine.Correct` (an Almost-law to the next `Live` cursor) and
  `Bounded` (all-reply work and draws), with the hierarchy's tape window and the trial's full
  reservation composed on one cursor (`Assembly.md` §"One action is the integration
  boundary"). The risk is the sum of the hierarchy and trial risks.

## WPC · Generalize `Ipm/Nonlinear/Call` to the finite pipeline's trimmed state (D76)

- **Problem.** `Call` (`Ipm/Nonlinear/Call.lean`) fixes `active : ActiveInv d.schedule …`
  (the exact-start schedule) and `trimmed := trimState c.s (multipliers d.R c.s)` (the exact
  trim). WP2's controller runs `scheduleAt d τ` on a rounded trimmed point, so the frozen
  WP3, WP4 and WP4b theorems indexed by `Call` cannot be applied to it.
- **Change.**
  1. Replace the fields `phase`, `steps`, `s` and `active` by a trimmed state `t` together
     with exactly the facts the trial stack uses: `TrimmedInv (costGrad I.totalCost) d.ε t`,
     the center cost bound (`Gval ≤ 20m/ε` at every center of `t.st`), coordinate bounds
     B⁻²⁵ ≤ t.X ≤ B¹⁰, and whatever stage and Γ bounds the dependent lemmas need. Inventory
     them from the about 40 `c.active` and `c.s` use sites first.
  2. Keep `quality` and `reply` (at `t.X`), and define `trimmed := c.t`.
  3. Keep every derived name (`trimmed`, `cuts`, `params`, `valid`, `hyp`, `saddle`,
     `Accepted`, `update` and so on) with the same meaning, so frozen statement texts
     still elaborate.
  4. Add `Call.ofActive`, the old construction from `ActiveInv d.schedule`, exact
     multipliers and a reply, and use it in `Ipm/Nonlinear/Driver.lean` and everywhere
     else the old path builds a `Call`.
- **Must stay building:**
  - `Formalgo.Algorithms.BlockConvexFlow.Checks`, `BlockFlow.Block.Checks`,
    `Formalgo.Algorithms.MaxFlow.Statement`, `MachineTests.PublicMaxFlow`;
  - `BlockFlow.Word.{ProbeSize,Trial,Eval,Controller,Exit,Rounding}`.
- **Allowed paths:** `Ipm/Nonlinear/**`, `Applications/Circuit/Local/**`, `Word/ProbeSize*`,
  `Word/Trial.lean` (proof fixes only, never statement text).
- **Satisfiability:** prove `Call.ofActive` satisfies the new fields. Also state, with a
  `sorry` proof at most, the constructor from WP2's `Live` and `TrimReady`.

## WPN · Computable numbering for the saddle system and graph joins (D78)

- `Ipm/Saddle.lean`:
  1. Add `systemWith (eC : I.Coord ≃ Fin (card I.Coord)) (eP : …) (eB : …)` with the
     current body, using the given equivs instead of `Fintype.equivFin`.
  2. Set `system := systemWith equivFin equivFin equivFin` with identical meaning.
  3. Generalize every lemma about `system` (Saddle, SaddleSupport, SaddleExistence and the
     Refine/Cache users) to `systemWith` for **arbitrary** equivs. Proofs should only use the
     bijection properties. The old lemmas are derived from them.
- Define computable equivs `coordNum`, `cutNum` and `blockNum` from `Impl/BuildData`
  `numC`/`numP`/`numB` composed with `finCongr`, and make `Call.saddle` use
  `systemWith coordNum cutNum blockNum`.
- Do the same for `Digraph.number` in `Block/Components`: add `joinWith` with an explicit
  numbering, and give `restore_certified` for it.
- **Must keep building:** both max-flow theorems, `BlockConvexFlow.Checks`, `Block.Checks`
  and every `BlockFlow.Word.*` module. Frozen statement texts stay unchanged; their hashes are
  re-frozen under D78.
- **Allowed paths:** `Ipm/**`, `Block/**`, `Applications/Circuit/Local/**`, `Impl/BuildData.lean`,
  and `Word/**` (proof repairs only).

## WP4c · Compiled residual estimator (D78)

- **Interface:** `Word/Residual.lean`. State a `VerifiedRegion (fun x : Ctx × Mutable => (x, F x))`
  that evaluates the final F estimates block by block with the frozen WP-E evaluator, with
  floats and a common exponent. Prove that it meets `FinalCheck.PrimalOutward` and
  `PrimalComplete` as used by `Word/Refine.Mount.Valid` (plan §6b WP4), and give its cost.
  Empty blocks are skipped.

## WP4d · Compiled setup and context builder (D78)

- **Interface:** `Word/Setup.lean`. From (cursor, trimmed point, cuts) and the static words,
  build the read-only `Ctx` (WP3's `BlockData`, the CircuitStore reference, and the rate and
  sample words) and WP4's `Head`: block table, primal rows, price table, reset image and
  |F(0)| `SampleWords` via the WP-E evaluator. Prove that they meet WP3's `CtxGood` and the
  `Mount` fields that `Word/Refine` needs, and give the cost: linear in sparse volume, plus
  one evaluator call per block.

## WP2c · Compiled controller steps and guarded stage loop (D78)

- **Interface:** `Word/StageRegion.lean`. Allowed paths: `Word/StageRegion.lean` and
  `Word/StageRegion/*`.
- **Template:** `Impl/Finite/StageWords/` (`Data.lean`, `Penalty.lean`, `Double.lean`,
  `Boundary.lean`, `Controller/{Trim,Readout,ReadoutRegion,Action,ActionRegion,StageLoop,StageRegion}.lean`)
  and `Impl/Finite/ReadoutWords/Pipeline.lean` (already generic in `(n, m, J, L, K)`).
- **State:**
  1. Flat word encoding of `BlockCursor` (phase tag/index/left, `PointWords` for `n, m, J`,
     and `BlockStageWords` with three penalty arrays `flow`, `slack`, `load`).
  2. **Grouped trim region** wrapping `Engine.FixedGridTrim.LowerComplete.{plan,code}` for
     grouped `(m, J, coeff, group, sizes, members)`, updating only flows while preserving
     stored slacks, loads and prices; proved equal to `blockTrimPlan` (`Word/Controller.lean`)
     with explicit cost.
  3. **Boundary region** compiling `boundaryPlan` (`Word/Controller.lean`): penalty
     halve/drop on `BlockStageWords`, and objective exit calling frozen `Word/Exit.exit_region`
     (`Exit.exitRun`), followed by price and `tau` doubling on retry; with explicit cost.
  4. **Rounded readout region** wrapping `ReadoutWords.{plan,code}` (`Impl/Finite/ReadoutWords`)
     for arbitrary `(n, m, J, L, K)`, proved equal to `updatePlan` (`OuterUpdate`) with explicit
     cost.
  5. **Guarded stage loop region** via `Engine.GuardedCountdown.verified`, parameterized by
     an open compiled refinement `VerifiedRegion`, proving exact replay against the block
     controller's `blockStep` (`Word/Controller.lean`) on every metric-fitting trajectory,
     plus all-path cost.
- Keep all scales as input words (rule 6) and show satisfiability (rule 7). Do not edit max
  flow's `StageWords` files.

## WP6 · Composition and publication (`C-BCIO`, `C-BCWidthPlan`, `C-BCFinite`, `C-BCWord`, `C-BCStartup`, `C-BCPrecision`)

- **Interface file:** `AlgoFramework/BlockFlow/Word/Program.lean`. Allowed paths:
  `Word/Program*.lean`, `Word/Program/` and `AlgoFramework/MachineTests/BlockWord*.lean`.
- **Inputs, all frozen and done unless noted:**
  - `Word/Controller` (blockStep and its StageLoop.Contract instance);
  - `Word/Refine` (the compiled supply; proofs in progress);
  - `Word/Exit` (blockExitOf and its contract);
  - `Word/BlockStep` (provider and answer; proofs in progress);
  - `Word/Trial`, `Word/Eval` (circuit_implements) and `Word/Rounding` (StartTau, scheduleAt).
  - **Public targets:** `Formalgo/Algorithms/BlockConvexFlow/{WordSpec,WordConsumer}` (`Witness`).
  - **Template:** `MaxFlow/Public/*` and `MaxFlow/Bridge/*` (Measure, Write, Execute, Read, Allocation, Count,
    Width, Trials), `Algo/LogWordFlow`, `MachineKit/MobileEntry` (domainCertificate) and `MachineKit/Wide`.
- **State (Phase A):**
  1. Codecs: decode WP0's `CircInput` trial into the internal block instance, a `CircuitStore` with
     `Encodes`, and the context words; encode the output. Prove injectivity and charged cost.
  2. Startup: the point lifted exactly onto grid S (one S with `B^260 ≤ S`, `sharpGrid ≤ S`,
     divisible by U²), certified τ0 from U (`StartTau`), and the scale words b, S = 2^b, P, M, K, n
     from R alone.
  3. One compiled program for T-circ: front, then StageLoop over blockStep with the compiled supply and
     exit, then return. Its run, time, tape and width are stated so that they discharge `Witness` for
     `CircInput`. Charges come from the compiled regions' time bounds.
  4. The internal T-core over any `Evaluator`/`Implements`, with T-circ as the circuit instance.
- **Obligations listed in plan §3 WP6 (items 1–5):**
  - derive the charges from the regions;
  - the start exactly on the grid;
  - `Encodes` in slot order;
  - scales as input words;
  - a computable coordinate numbering;
  - rational L;
  - the trial cursor;
  - `Reads` for the compiled answer and evaluator;
  - polylogarithmic W and T in `SupplyBounded`.

## WP7 · Applications (`C-BCTransport`, `C-BCEdge`, `C-BCPower`, `C-BCHigh`, `C-BCPublish`)

- Written after the WP6 interface is frozen.

## Later packages

WP2, WP3, WP4 (the rest), WP5, WP6 and WP7 get their sections here once the WP0, WP1
and WP-E interfaces are frozen. Their scopes are in plan §3 and the task scopes.
