# Block-convex flow on the word RAM: main plan

**This is the main plan (decision D73, 2026-12-21).** Start here.

- It supersedes the earlier route in `briefs/Delivery.md`, `Assembly.md`, `Resume.md`,
  `Completion.md` and `PublicResults.md`. Those are kept only as source references,
  and where they conflict with this file, this file wins.
- [ARCHITECTURE.md](ARCHITECTURE.md) still describes the layers and contracts.
- [PLAN.md](PLAN.md#8-decision-log) keeps the decision log.
- [TASKS.md](TASKS.md) is the board. Design tasks `C-BC*` follow the work packages below.
- Real RAM is retired: `C-BCNative`, `C-BCReal`, `C-BCCircuitReal`.

| Work package | Design tasks |
|---|---|
| WP0 | C-BCSpec, C-BCInterfaces |
| WP-E | C-BCEval, C-BCGrad (E-circ) |
| WP1 | C-BCRound (1a), C-BCStartup (1b), C-BCSeed (1c), C-BCOutward (1d), C-BCPrecision (1e) |
| WP2 | C-BCGeneralize, C-BCTrim, C-BCGraph, C-BCRefine, C-BCStageRun |
| WP3 | C-BCCut, C-BCResponse |
| WP4 | C-BCLayout, C-BCContext, C-BCSampler, C-BCSeed, C-BCCheck, C-BCRetryAdapter, C-BCTrial |
| WP5 | C-BCExitRun |
| WP6 | C-BCIO, C-BCWidthPlan, C-BCFinite, C-BCWord |
| WP7 | C-BCTransport, C-BCEdge, C-BCPower, C-BCHigh, C-BCPublish |

`python3 -B AlgoFramework/BlockFlow/tools/release_plan.py` checks this graph and
prints the designs that are ready. Before freezing any statement, its proof must
be in §6b and checked against the Lean definitions it uses.

## 0. Principles

1. **Word RAM is the only machine target**, including for every application.
   Real RAM is dropped. Its reusable parts are carried over as listed in §6.
2. **Generalize max flow in place rather than mirroring it.** The max-flow finite
   layer is already written over `BlockInstance`. `Ipm/Driver/LinearProblem` is the
   nonlinear `Ipm/Nonlinear/Problem` plus two hypotheses, `linear` and `singleton`.
   They are used at about 30 sites in 12 files of `Impl/Finite`. Remove those
   hypotheses where they are not needed. Replace the three uses that need them
   (refinement map, rounding, singleton trim) with nonlinear versions. Max flow then
   becomes the `LinearProblem → Problem` instance. **Both public max-flow theorems
   must keep building unchanged after every step.**
3. **One numeric discipline, as in max flow.** All solver state lives on fixed grids
   as signed integer numerators in single (polylogarithmic) words. Exact rational
   pairs are used only inside the local search, through max flow's compiled
   `RationalWords` service. The existing wide interpreter turns that machine into a
   logarithmic-word machine. No block-specific multiword arithmetic.
4. **Machine pieces replay existing source methods exactly.** Each new word program
   is proved to compute exactly the value of an existing source definition at ℚ (or on
   grid integers). Correctness and the probability law then transfer from the
   existing theorems; only representation, time and width are new.
5. **One core theorem.** Applications contribute an evaluator and an input map.

## 1. Target theorems (word RAM, operations `[.less, .add, .sub, .mul, .div]`)

These follow `Formalgo/Algorithms/MaxFlow/Statement.lean`: the same quantifier
order, `NearLinear` budgets, and a width companion on the same TD witness.

| Id | Statement | Source |
|---|---|---|
| T-core | For each risk exponent a and each evaluator E meeting the contract (WP-E), there are one program and budgets fixed before the input. On a network with j/U data and a strict start with C(start) ≤ U, every run halts in budget. Every success returns f and p with C(f) ≤ (1+ε)·dual(p)+ε. Rejection probability ≤ max(2,R)^-a. Time Õ(m·L·k²(k²+T)/√ε), words O(log max(N,L)) bits. | Thm 1.1 on finite data. Thm 8.1's finite variant is its circuit case. |
| T-circ | E = rational circuit evaluator, L = 2·d_max, T = O(s_max + k). | Thm 8.1 (word RAM), `CircuitWidth.md` scope |
| T-lin, T-quad | Direct exact evaluators after shifting lower bounds. Restore ∑wℓ in the objective. | §7 |
| T-pow | (∑w·x)^p via a constructed circuit (repeated squaring), L = p. | §7 |
| T-high | Lemma 7.1: adaptive scale search around T-core with the clipped power evaluator. | §7 |
| MF | Both max-flow theorems, unchanged. | regression |

## 2. Pipeline (one compiled program)

```
Measure/Write (max flow) → Front: block codec (new; layout from real-RAM work, §6)
  → Startup: integer schedule from the public scale R = 2·max(N,L) (no data-scale scan)
  → StageLoop.Contract over the generalized max-flow finite controller (WP2):
       penalty: StageData halve/drop                        (max flow)
       refine:  FixedGridTrim grouped trim                  (Engine, already grouped)
                → graph call: invoke_correct + quantized hierarchy (real-RAM work, natural)
                → kernel (WP4): Words/Runtime trial + WP3 block step + retry,
                  exported through the generalized KernelSolver contract
                → rounded readout: PointData (max flow), proof by WP1a
       objective: exit (WP5); retry → double τ                (max flow)
  → Return: restore shifts and components, emit flow and prices (new codec)
  → Width/Time/Trials: max-flow publish route and wide interpreter
```

## 3. Work packages

### WP0 Specification and consumer (manager-reviewed)
- **Public files:**
  - `Formalgo/Algorithms/BlockConvexFlow/WordSpec.lean`: one generic `SolvesNearLinear` (same
    quantifier order as max flow: budgets, bad set, risk ≤ 1/R^a, `Solves`, `HaltsWithin` and
    `wordSize ≤ B·log R` on one TD witness), and `TCirc`, `TLin`, `TQuad`, `TPow`, `THigh` with
    their input types and serializable cost data. No evaluator contract appears in the public files.
  - `WordConsumer.lean`: `Witness.solves`, from an encoded run, halting, acceptance, coverage,
    rarity, the bit budget and width, to `SolvesNearLinear`, with one corollary per result.
  - Test: `MachineTests/BlockWordSpec.lean`, including `not_always_reject`.
- **Internal T-core** (over WP-E) is stated in BlockFlow by WP6 and discharges these
  public results through the consumer.

### WP-E Evaluator contract and providers
- **Contract:** given a block id, a point as signed ratios of width W, and precision b,
  return the value and gradient with weighted error ≤ 2^-b·C.
  The evaluator is a callable `VerifiedRegion` with time T(W,b), bounded output width,
  and caller memory preserved.
- **Providers:**
  - E-circ: adapter around `rationalCircuitEvaluation`, plus the per-block packet gather.
  - E-lin and E-quad: a few lines each, rounded to the WP-E float output format.
    They are accurate rather than literally exact. No circuit construction.
  - E-pow: builds the circuit, then uses E-circ.
  - E-clip: clipped powers.

### WP1 Finite outer mathematics (pure math; dispatch first)
- **a. Generalize `Impl/Finite/OuterUpdate.rounded_active` and the trim rounding**
  from `LinearProblem` to `Problem`. The statement keeps its shape. The linear
  monotonicity step is replaced by the nonlinear perturbation bound of
  NumericalPlan §2.2, using `relative_gradient`, `barrier_transfer` and `cost_transfer`,
  all existing.
- **b. Start from a certified bound:** τ0 from C0 with C(start) ≤ C0 ≤ U.
  Factor `chosenSchedule` over C0.
- **c. Inexact gradients in the built system** (rows from E), including F(0), with the
  error budgeted against the trial premises.
- **d. Outward exit:** the forest-corrected grid flow plus E's error bound gives
  C(f) ≤ (1+ε)·dual(p)+ε on acceptance, and acceptance at the target stage on the good event.
- **e. One conservative schedule:** one grid exponent and one evaluator precision
  b = c·ell, fixed from R. This follows max flow's `sharpGrid` and `dyadicScale` style.
- **Test:** `LinearProblem` instances recover the current max-flow statements.

### WP2 Block finite controller (generalizing only what it imports)
- Write the block `finiteStep` on the `Impl/Finite/OuterController.lean` template,
  phase by phase: penalty halve/drop, refine via the WP4 `FiniteRefine` callback, and
  objective exit/retry/double. Instantiate `StageLoop.Contract`.
- Reuse `StageData`, `PointData`, `OuterMeterLoop`, `ReachableCap`, `StageWork` and
  `Schedule.rank_*`. Wherever an imported lemma takes `LinearProblem` only for typing,
  generalize that lemma to `Problem` with `LinearProblem.toProblem`, so max flow keeps
  building.
- The three linear-only proofs are replaced by WP1 statements: `OuterUpdate.rounded_active`
  (WP1a), the singleton trim (grouped `FixedGridTrim`, §6b Trim) and the outward exit (WP1d).
- A blanket `LinearProblem` to `Problem` refactor of all 26 files is optional cleanup.
- **Test:** a two-stage coupled block instance with a failed exit followed by a τ doubling,
  then the max-flow regression.

### WP3 Selected-block step on words (main new machine piece)
- **Inputs from WP-E (frozen):** the evaluator returns floats, a mantissa plus a stored
  exponent. The worst-case exponent is about Q², so converting it to a ratio is not
  logarithmic. Normalize each gradient by a common binary exponent before forming the cut,
  as in paper §8. `tightRunM_correct` accepts any `ProbeSpec`, so a scaled normal is fine.
- The real oracle answers a representable point with E and any other point exactly, as in
  `herr_of_implements`. Only rational queries are replayed.
- Precision b is fixed from R through `probeAccuracyAt_lower` (C-BCPrecision).
- A word region running `tightSolveM` at ℚ: k-vectors and the k×k shape matrix in
  arrays, a fixed-fuel cut loop, the grid `project`, arithmetic through the
  `RationalWords.Service` region, and domain and gradient through E.
- **Proof:** an exact replay against the source method run at ℚ with
  E as the gradient oracle. Then `tightSolveM_correct` gives the response, using
  `ProbeSpec` from E's accuracy and `probeAccuracy_bounds`. Width comes from
  `RatWidthTrace` (WP1e). The output is `IsApproxBlockResponse` via
  `stored_callApprox`, as local answer words for `Words/Runtime`.
- **Template:** `Impl/Fair/PairWords`, the max-flow precedent for a compiled
  dynamic-precision rational routine.
- **Test:** a singleton block matches the max-flow scalar root within tolerance; a coupled
  2-load block; a probe at the domain guard.

### WP4 Trial kernel (plugged in through the open refinement callback)
- The finite controller already takes its numerical step as an open callback,
  `Impl/Finite/OuterRefineService.FiniteRefine` (cursor and trimmed point in, an optional
  next point out), with contracts `FiniteRefine.Correct` (Almost-law) and
  `FiniteRefine.Bounded` (all-reply work).
- **So:** do not generalize max flow's `KernelSolver`, `AttemptSpec` or `Serialization/*`.
  Block flow supplies its own callback: graph call, then the `Words/Runtime` trial (Setup,
  Context, sampler, transactions, `BoundedAnswer.word`) with the residual check
  (`CombinedWords`, `Reset`, F from E) and retries (`FlagRetry.ownedPlan`, `rawTrialM_run`),
  then the rounded readout.
- **Export:** the block analogues of `Correct` and `Bounded` for that callback.
  `Installed.sound` and `Installed.almost` supply them.
- **Test:** fail then succeed, cursor advance, a coupled block and a singleton.

### WP5 Exit
- Reuse `MaxFlow/GridWords` forest discovery and grid repair unchanged.
- **New:** price recovery and the certificate test, by porting the design of the
  real-RAM pricing pass (§6) onto grid integers with E. Then restore shifts and
  joined components (`Restore`).

### WP6 Composition and publication
- Compose the front, the WP2 loop, WP5 and the return. Reuse `MaxFlow/Public`
  (Count, Allocation pattern, Width), the `Mobile.domainCertificate` route and the
  wide interpreter (`LogWordFlow`). New: the codec read/write and the time sum.

- **Obligations collected from frozen interfaces (WP2, WP-E):**
  1. Derive WP2's `BlockExit` and `BlockRefine` charges from the compiled regions' time
     bounds. The controller layer accepts any charge, so the link has to be made here.
  2. Show the lifted start, including the group loads, is exactly representable on grid S,
     and that the first-stage penalties are exact fractions.
  3. Build a `CircuitStore` satisfying `Encodes` from the localized circuits, with the slot
     order matching `Oracle.fiberIndex`.
  4. Hold S = 2^b and every other scale as input words, computed once from R.
  5. From WP4b: one grid S with `dyadicScale R ^ 260 ≤ S` and `sharpGrid R ≤ S`. Use a
     computable coordinate numbering in place of `Fintype.equivFin`. L must be rational
     (L = 2d for circuits). Bound the trial region's cost at its real tape cursor;
     `trial_cost` does not depend on the cursor.

### WP7 Applications
- One transport lemma for a charged input map, the solver and an answer map on the same tape.
- T-circ, T-lin, T-quad and T-pow are T-core with the corresponding E; T-high is
  `HighGuarantee` around T-core with E-clip.

## 4. Order and critical path

```
WP0 ─┬─ WP-E ─┬─ WP3 ─┐
     │        ├─ WP4 ─┼─ WP2 (final factoring) ── WP6 ── WP7
     └─ WP1 ──┴─ WP5 ─┘
```

- **Start immediately:** WP0, WP1 a–e, and the mechanical part of WP2 (the type
  generalization with max flow still building), with E-lin and E-quad alongside.
- **Critical path:** WP0 → WP4 → WP2 → WP6, giving T-lin end to end (§5b item 4).
  Then WP3, giving T-circ, then WP7.
- **Gate:** WP1a and WP1e checked before the WP2 and WP4 proofs. A failure there changes
  only the grid schedule.

## 5. Stop conditions

- A WP that needs a second sampler, stage proof, retry law or hierarchy should stop.
  Generalize the existing one with its old client building.
- A WP that copies a global array per draw should fix ownership before proving time.
- If WP3 needs more from E than the contract gives, change the contract once,
  keeping E-circ checked.

## 5b. Making the manager's share fit one session (D74)

The manager is the bottleneck: every design, statement freeze and review
passes through one context. The changes below cut the manager's share to a
fixed, small set of reviews. Workers do the rest.

1. **The manager freezes only package interfaces.** Each package exports one interface
   file (see the table below). The manager writes or reviews and then freezes only
   those 9 files, plus the statements derived from §6b.
   Inside a package, a **package owner** (smart tier) splits the work, registers
   and freezes internal proof tasks, and dispatches them. No internal task may
   change the package's interface file. `bf.py check` (build, frozen signatures and
   transitive axioms) is the acceptance gate for internal tasks, so the manager does
   not read their proofs.
2. **Every package gets a self-contained brief** in `briefs/WP*.md`. It contains the
   interface statement, the reused lemmas with their names, the relevant §6b text, the
   allowed files and the acceptance test. Owners need nothing else from the manager.
3. **No edits to max flow's kernel or serialization** (WP4 above). WP2's
   generalization is limited to the files the block controller actually imports.
   Changing `LinearProblem` to `Problem` everywhere is optional cleanup.
4. **Prove an early end-to-end slice:** T-lin, linear edge costs, which uses E-lin with
   k = 1, must compile end to end before WP3 is integrated. It exercises WP0, WP1,
   WP2, WP4, WP5 and WP6 with the scalar block step, so integration errors show up
   while WP3 is still being built. WP3 then replaces the block step, and T-circ follows.
5. **Manager token budget (target):**
   - about 9 interface reviews at about 15k tokens each;
   - about 9 package briefs at about 6k tokens each;
   - about 60 merges and claim updates at about 2k tokens each.

   That is roughly 0.3M tokens. If a review needs more than about 30k tokens, the
   interface is too large and must be split before it is frozen.

| Package | Interface file (frozen by the manager) | Owner tier |
|---|---|---|
| WP0 | `Formalgo/Algorithms/BlockConvexFlow/WordSpec.lean`, `WordConsumer.lean` | manager |
| WP-E | `BlockFlow/Word/Eval.lean` (contract) | smart |
| WP1 | `BlockFlow/Word/Rounding.lean` (§6b statements, verbatim) | any (proofs) |
| WP2 | `BlockFlow/Word/Controller.lean` (block `finiteStep` and `StageLoop.Contract` instance) | smart |
| WP3 | `BlockFlow/Word/BlockStep.lean` (local answer region and `IsApproxBlockResponse`) | smart |
| WP4 | `BlockFlow/Word/Refine.lean` (block `FiniteRefine` with `Correct` and `Bounded`) | smart |
| WP5 | `BlockFlow/Word/Exit.lean` (exit region and outward test) | smart |
| WP6 | `BlockFlow/Word/Program.lean` (one compiled program; discharges WP0) | smart |
| WP7 | `Formalgo/Algorithms/BlockConvexFlow/WordApplications.lean` | smart |

## 6. Carrying over the real-RAM work (`Ipm/Nonlinear/Native`, about 11k lines)

Most of it ported word programs that already exist to real RAM, so the word side
needs the original, not the port.

| Real-RAM modules | Word-RAM use | How |
|---|---|---|
| `Hierarchy/{QuantizedSource, QuantizeQuality, QualitySlack, ApproxFamily, TapeWindow, WindowReplay, GraphReplay, WindowEnvelope, GraphPrice, Prepare/*}` (~1.1k) | WP2 graph call | **Direct.** Natural-number code and mathematics: quantized capacities keep the hierarchy's quality and risk. |
| `HierarchyFloor*`, `Hierarchy/QuantizePass` | WP2 graph call | **Specification only.** On words the floor is one integer division, so it becomes a trivial word pass against the same source definition. |
| `Objective*`, `Load*`, `Pricing*`, `Certificate*` (~1.6k) | WP5, WP-E packet | **Design and invariants.** The pass order: loads, then one evaluator pass, then a gradient bank shared with the certificate pass, then one correction per edge (loops and repeated groups), then the lower-bound comparison. Also the column layout and lookup tables (`ObjectiveLayout`, `PricingLayout`, `CertificateInput`). Restate the invariants on grid integers; the source lemmas (`CertificateRun` equals the mathematical certificate) carry over unchanged. |
| `Startup*`, `Scale*` (~2.3k) | WP1b, WP2 startup | **Integer formulas only:** derived schedule controls, trial count from the risk constant and block width, integer square-root threshold. The data-scale scan is not needed because the word scale is public. |
| `Sampler/*`, `Patch/*`, `Kernel/*`, `Scalar/*`, `SparseRow/*`, `BitWordsRegion`, `CSRRegions`, `ValidationRegion` (~5k) | none | Word originals already exist: `NaturalMassTree`, `FixedGrid.Storage`, `Words/Sampler` and `Update`, `FixedGrid.Dyadic`, `BitWords`, the sparse validation program. Keep only model lemmas such as `Sampler/SelectModel` and `Delta` if a proof needs them. |
| `Formalgo/.../Native*.lean`, `C-BCReal`, `C-BCNative`, `C-BCCircuitReal` | none | Retired. |

## 6b. Verification of the new mathematics (done before any freeze)

Rule: no statement is frozen until its proof is written here and checked against
the Lean definitions it uses. Notation: B = `dyadicScale R`; m, L, 1/ε ≤ B.
Checked facts: X_i ∈ [B⁻²⁵, B¹⁰] (`scheduled_point_bounds`, any J ≤ 50m); center
coordinates ∈ [B⁻¹⁸, B³]; Γ ≥ B⁻¹⁶⁹ (`chosen_gamma_bounds`); ν = 3m.

**WP1a: rounded readout. Verified.** Input: `RefineMargin` at t, which gives
wres ≤ √(mΓ), J(Xs,X) ≤ (5/8)Γ for every center, and G ≤ 34m/ε. `RefineStep`
proves G ≤ 20 + 3 + Γ/5 + 1 ≤ 34 (m/ε) internally and weakens it to 40; expose the 34.
Rounding: Z ≤ X with X−Z < 1/S, so η := B²⁵/S bounds |Z/X−1|; prices within (2D+1)/S, D ≤ B⁸.
- *Positivity:* Z > X − 1/S > 0.
- *Cost:* convexity gives C(Z)−C(X) ≤ ⟨g(Z), Z−X⟩ ≤ η·Σ X_j|g_j(Z)|.
  Then `relative_gradient` (needs 24Lη ≤ 1) and `l1_grad_bound` (Σ|x g(x)| ≤ 5L C(x))
  give τ(C(Z)−C(X)) ≤ η(5L+576L²η)·G(X). Also cᵀ(Z−X) ≤ 0. So G(Z) ≤ 34(1+O(Lη))·m/ε ≤ 40m/ε.
- *Residual:* the exact identity
  Z e(Z,y′) = (Z/X)·X e(X,y) + τZ(g(Z)−g(X)) + k(Z/X−1) + Z·Aᵀ(y−y′)
  (checked by expansion) gives
  wres(Z,y′) ≤ √(mΓ) + 576L²η·40m/ε + 3mη + 3m·B¹⁰(3+B)(2B⁸+1)/S.
- *Progress:* `J_eq`, `barrier_transfer` (U=X, V=Xs), `cost_transfer`
  (H ≤ 2B³⁵ from the coordinate bounds), `relative_gradient`, and `l1_grad_diff_bound`
  with τ·bregman(X,Xs) ≤ J(Xs,X) (both Bregman terms ≥ 0) give
  J(Xs,Z) ≤ (1+4η)(5/8)Γ + η·[24m + 46080B³⁹ + 12L(√(G·J)+J)].
- *Conclusion:* S ≥ B²⁶⁰ makes every excess smaller than its slack ((3/8)Γ, √(mΓ), 6m/ε).

**Trim rounding. Verified, given one representation choice.** Trim changes flows
only (`Trim.trimmed`); slacks and loads are unchanged. Max flow's `Rounded` allows load
and coefficient error. For block flow:
- Store the point and the coefficients exactly. With j/U data and S divisible by U², the
  stored point *is* the decoded state.
- Then loadOf Z = loadOf Y, so g(Z) = g(Y) and the cost term is unchanged.
- The three linear uses in `GridTrim/LowerTrimInv` (`transfer_J`, `weightedResidual_down`
  and `G_down_linear`) need only "equal loads", not "constant gradient".
- This matters because the cost bound G(Y) ≤ 200m/ε has **zero** slack. Rounding loads at
  trim would break it.

**WP1b: start from a certified bound. Verified.** Every use of
`(startStage).tau` is one of three inequalities:
- τ·C(z0) ≤ 1/10 (`StageStart`, `StageCost`);
- τ·5L·C(z0) ≤ 1/2 (`start_residual`, via `l1_grad_bound`);
- τ ∈ [R⁻⁷, 1] (`DataBounds`).

With τ0 = 1/(10L(1+C0)) and C(z0) ≤ C0 ≤ R, the first two hold because τ only gets smaller.
The lower bound holds because 10R(1+R) ≤ R⁷ for R ≥ 2. Round τ0 down to a power of two
(paper §8); this keeps both bounds.

**WP1c: approximate F(0). Verified.** `SamplingMagnitudes` only needs
0 ≤ primal ≤ |F(0)|, and `Accurate e` needs |F(0)| − primal ≤ e. An evaluator value
with error e/2, lowered by e/2 and clipped at 0, satisfies both. The system itself keeps the
exact F, as `stored_callApprox` requires. The change: `Setup` accepts any accurate magnitudes
instead of `ofGrid`'s literal truncation.

**WP4 residual check. Verified at line level; one constant to confirm.**
- It can't be accurate at every live state. Since h ≤ 2√(Γ/m) has no L, a live 1 + h·r
  can approach 0, and a cost like z⁻ᵖ would need Θ(L) bits.
- Required: outward-sound acceptance on every state, and completeness only on the good event.
- **Retry proof (checked):** in `Cap/Stored/Retry.lean`, `Precision.retry_test` uses
  its `accept` premise only in its last bullet, where `hsmall` (Lyapunov ≤ ζ) is in scope.
- **Formalization note:**
  1. Add `retry_test_small` with the premise `∀ z, Inv z → Dom → live → lyap ≤ ζ → test z`,
     using the same proof with the last bullet replaced.
  2. Derive the old lemma from it via `passes_tight`.
  3. Propagate the change through `Words/Runtime/Retry` and `Correct.almost`.
- **Magnitude on the good event:**
  - `passes_factor`'s `hnear` gives |r_c − rs_c| ≤ √(2(1+Y)ζ).
  - The solution's block values are exact responses, so `response_progress` gives
    J(X, point(rs)) ≤ `blockProgress` (polynomial).
  - `Local/Growth.growth L B G` bounds the cost there. Within `Local.radius` =
    1/(24·L·h·(B+2)) of rs, `interior_of_progress` keeps the point interior.
  - So costs and gradients are poly(B), and b0 = O(log R) float bits meet `toleranceHalf`.
- **Constant to confirm:** √(2(1+Y)ζ) ≤ `Local.radius h L blockProgress`. `passes_factor`
  already applies the regional Lipschitz bound on this ball, so the current ζ probably suffices.
  Otherwise shrink ζ by a polynomial factor, which costs only logarithmic trial length (paper §8:
  "decreasing ζ accordingly").

**WP3 probe precision. Verified; one new size lemma.**
- **Shape (checked):** `Applications/Circuit/Local/GuardedAt.circuit_errorAt` proves the float
  circuit service gives |g̃_j − g_j|·z_j ≤ η·C(z) with η = `probeAccuracyAt`, which is exactly
  the `herr` premise of `Cache/Live/Response.grouped_liveAt`. That yields
  `IsApproxBlockResponse` at tolerance ω. Its precision is `liveBitsAt = precisionBits Q η`.
- **Missing lemma (true):** `probeAccuracyAt_lower`, η ≥ B⁻ᶜ on every live state, hence
  `liveBitsAt` = O(log R).
- **Factors checked**, all polynomial or inverse-polynomial:
  - `absCoeff` and `relCoeff` through `absFee`, `marginFactor = 1/(hρ)`, `den = α·h·rate` and
    `displacement = h·R`;
  - `blockRate = 200(bCoef + Σ|F(0)| + Σ m·aCoef)`, bounded at live states by the cutoff
    260·U and `source_caps`;
  - `retained`, `monotoneRadius` and `separationDistance` (min/ratios);
  - `R c = responseBound` (its 2^upCap is ≤ 32(1+Bcut), since `upCap` = halvingsFor + 5);
  - `Local.radius` and `Local.lip` (rational in h, L, B and G);
  - the ellipsoid growth exp(3i/(n+1)²) (`TightSchedule.growth_le`).
- **Inputs to the size lemma:** reuse `Driver/StepSize` (h), `ToleranceSize` (μ and the
  tolerances) and `NoiseSize`.

**WP1d: outward exit. Verified; constants straightforward.**
- `Driver/OutwardCertificate.OutwardCertificateInput` is cost-generic: an interval service per
  gap term and block cost. `bounds` gives total error (2m+K)·η, and `OutwardTest` turns it into
  `Passes` and the doubling invariant. Only `LinearProblem.outward_error` and
  `LinearProblem.outward_testOK` are linear.
- **New:**
  1. The evaluator meets the service. Gap-term error is coeff·|Δg_j|·(u−ℓ) with
     |Δg_j| ≤ η·C/z_j. `ExitMargin` gives loads ≥ an inverse polynomial at exit, and
     C(z(f)) ≤ poly, so each term's error is η·poly(B).
  2. The grid gap: round f *before* the forest correction, as in paper §8, so exact balance is
     kept and the extra ξ·w error falls inside `Nonlinear/Exit/Budget`'s allowance (needs
     1.4·10⁷·B²⁶·ξ, has 10⁴·m³·B⁵⁴·ξ). Price rounding changes each reduced gradient by at most
     (2+coeff)/S. Flow rounding changes gradients via `relative_gradient`.
- **Formalization note:** state `Problem.outward_testOK` mirroring the linear one, with
  `exitGridError` exponent ≈ B⁻¹²⁰. Prove both premises termwise.

## 7. Size

| WP | New Lean (est.) | Difficulty |
|---|---|---|
| WP0 | 1–2k | low |
| WP-E | 1.5–2.5k | low |
| WP1 | 2–4k | medium (statements could be false) |
| WP2 | 2–5k (mostly edits to existing files) | medium |
| WP3 | 3–6k | high |
| WP4 | 2–4k | medium |
| WP5 | 1–2k | low–medium |
| WP6 | 3–5k | medium, mechanical |
| WP7 | 1–2k | low |
| total | **≈ 16–32k**, against ≈ 165k added in the max-flow machine phase | |

That is roughly 10–20% of the max-flow machine effort by volume. About 8 manager
statement files and 25–40 frozen proof tasks.
