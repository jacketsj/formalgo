# BlockFlow architecture (stable reference)

For block-convex flow, the **main plan** is [WORD_RAM_PLAN.md](WORD_RAM_PLAN.md) (D73); it overrides any route below.

This file is the **stable reference** for how the near-linear max-flow formalization is built.
`PLAN.md` holds the decision log (D1–D20…) and status. `TASKS.md` is the board. Change this file only
by a recorded decision in `PLAN.md` that names the section changed and why.

## 0. Goal and principles

Final theorem: exact integral maximum flow, correct with high probability over an explicit random
tape, in Õ(m log U) word-RAM time, as a machine theorem produced by the framework compiler
(`AlgoFramework/MACHINE_TOOLING.md`). Reusable for block-convex flow. The project is also a test and
expansion of the framework.

1. **Informal proof ⇒ composable Lean proof.** Each paper argument becomes one module whose statement
   is a contract of its layer; the paper's proof is the sketch in the frozen statement.
2. **Every layer is a framework abstraction with a contract.** A layer is proved only against the
   contracts of the layer below (services), never against their implementations
   (framework substitution laws: `Method.interpret`/`interpret_link`, `Correct.nest`,
   `Simulates`/`Amortizes`, `Almost.bind`).
3. **Math and machine are separate.** Proofs are mathematical (at ℝ, or generic over the scalar type),
   operations are priced asks. **No machine-level reasoning inside the development** (number
   representation, sizes, growth are compiler/provider work). Structural duties only: compilable
   source form (§6) and no long chains of multiplicative updates (values on grids/dyadics).
4. **Reuse.** Generic math in `Gen`, problem-generic layers parametrized by the instance; max-flow
   specifics only in the top layer and in clearly marked instance lemmas (§5).

## 1. Layer stack

Read bottom-up. Each row: what it is, its framework form, the contract it exports, where it lives.

| # | Layer | Framework form | Exports (contract) | Modules |
|---|---|---|---|---|
| L0 | Framework kernel + compiler | `Method`, `Object`/`Protocol`, `Process`, `Dynamics`, `Correct`, `Bounded`/`Duration`, `Within`, `Almost`, `compile_method`/`derive_machine` | — | `AlgoFramework/Engine`, `MachineKit` |
| L1 | Generic mathematics | Lean theorems (no algorithms) | facts | `Gen/*` (barrier, Bregman Φ, curvature, cut coordinates, forest routing, bisection, dyadic rounding, contraction, uniform functions) |
| L2 | Problem model | definitions + theorems | `BlockInstance`, slice `AX = b'`, stages, `ψ`, `J`, certificate | `Core/*`, `Ipm/Center`, `Ipm/Certificate` |
| L3 | Scalar and oracle services | service contracts (`Protocol`/answer relations), providers | `OpQ` (const/add/sub/mul/div/le), F-evaluation, sampler; cut-oracle contract | `Spec/*`; cut oracle: `Gen/CutCoords` (`CongestionGuarantee`) |
| L4 | Saddle solver | `Object` (solver state) + `Process` (trials, retry) over L3 | **SolveSaddle**: on a saddle system with data rep, returns an iterate with residuals ≤ η or `none`; `P(none) ≤ q^t`; cost bound | math `Rbcd/*`; impl `Impl/*`, `Algo/Solve`, `Algo/Trial`, `Algo/AttemptBound` |
| L5 | IPM refinement step | `Method` over SolveSaddle + L3 | **RefineStep**: `IpmInv(Γ₀ ≤ 9m)` ↦ `IpmInv(Γ₀/2)` (∧ G ≤ 40m/ε) when the solve passes; cost | math `Ipm/Trim*`, `Ipm/Refine*`, `Ipm/StepGlue`, …; impl `Algo/Refine` (`refineStepM`), `Impl/TrimLam` |
| L6 | IPM driver | `Dynamics` on `IpmState` (steps: refine-step, stage change, exit) with `Correct` by `byInvariant(IpmInv)`, `Bounded`; implementation by `Correct.nest` with RefineStep; failure by `Almost.bind`/union bound | **BlockConvexSolve** (P11): feasible f̂ with C(Pf̂) ≤ (1+ε)OPT + δ w.p. ≥ 1 − R^{−c}; cost Õ(m·…) | math `Ipm/StageStart`, `Ipm/Exit*`, `Ipm/CenterBounds`, …; model `Algo/Ipm`, `Ipm/Driver/*`; linear implementation in `Impl/Finite/StageWords/Controller` |
| L7 | Max-flow driver | `Method`: binary search (`searchMax`) whose decision calls BlockConvexSolve on the reduced instance + dyadic rounding | **MaxFlowWith(approx)**: exact max flow value + integral flow + min cut w.h.p.; cost Õ(m log U · quality factors) | `Algo/MaxFlow`, `MaxFlow/*`, `Gen/DyadicRound`, `Gen/BinaryRounding`. Installed search in `MaxFlow/Bridge` |
| L8 | Fair cut | Residual iterations over H with a fixed-capacity approximator | **FairCut** gives a (1+ε)-fair pair on H (D26) | math `Approx/Fair/*` (D26), `Approx/FairPair`, `Approx/AuxGraph` (Lemma 5.5 approximator for H); `Impl/Fair`, `Impl/CMGGame/LocalPublicFair` |
| L9 | Cut-matching | `Process` over sign vectors (D18), each round calls FairCut; `Correct` on `.model`, tail via `Almost` | **CMG** (LRW Thm 5.11 + D19 certificates): R with sparse cut, balanced or mixing, plus boundary certificate flows | math `Approx/CMG*`, `Approx/FlowMatrix`, `Approx/SignProj`, `Approx/Trimming` (shared defs + `cmg_star`); `Impl/CMGGame` |
| L10 | One level / hierarchy | `Recursive` (clustering recursion, LRW §5.4 under D19 and D22) inside a `Dynamics` over levels | **CongestionApprox**: cut family with polylog quality (I1 contract), cuts per vertex ≤ L, Õ(m) cost, w.h.p. | math `Approx/Hier*`, `Approx/HierBalance`; hierarchy model and risk in `Approx/Level`, implementation in `Impl/Hierarchy` |
| L11 | Final composition | `Method`: provide L10 on each requested weighting to L7 | integral flow and equal minimum cut, then compile to word RAM | `Algo/ExactFlow`, `Algo/VerifiedFlow` prove the laws. Compiled verifier in `MaxFlow/Check`. `MaxFlow/Public/Pipeline` compiles the public program, `MaxFlow/Public/Trials` transfers it to the typed trial |

Under D26, level i+1 uses only levels ≤ i in its L8 fair cuts. L11 calls L7
with a provider that can rebuild the hierarchy for each new split weighting.

## 2. Contracts between layers (the abstraction boundaries)

Each contract is a Lean statement form that consumers depend on; providers are interchangeable.

| Contract | Statement form | Provider(s) | Consumer(s) | Status |
|---|---|---|---|---|
| `OpQ` | `Spec/Ops` asks; exact link at ℝ (`link exact`, `Spec/Eval.evalExact`) | exact ℝ provider; machine provider via compiler (§6) | all implementations | done |
| F-eval, sampler, solver state | `Spec/FProvider`, `Spec/Sampler`, `Spec/SolverState` | `Impl/*` objects | L4 | done |
| Cut oracle (I1) | `Gen.CutCoords.SparseGuarantee` on the split graph, singleton cover, quality q and overlap L | `Iface/TreeApprox` (q = nm, baseline, D10); L10 (polylog) | L5 (price representation P7/G5), L7 | baseline quality and cover proved, construction law proved in `Approx/Level/Scale`, instantiated in `Ipm/Driver/HierarchyOracle` |
| SolveSaddle | `Algo/Solve`: `solveVal_passes`, `solveVal_none`, `solveM_within`, `Algo/AttemptBudget.solve_budget` | L4 | L5 | retry bound proved given local controls, linear instance in progress |
| RefineStep | `Ipm/TrimStep.trim_step` + `Ipm/RefineStep.refine_step_inv` + `Ipm/StepGlue.passes_transfer` + `Algo/Refine.refineStepM_spec` | L5 | L6 | `Impl/Finite/StageWords/Controller/RefineRegion` supplies the compiled refinement |
| Stage facts | per stage: center existence + KKT prices, center cost bound, R-bounds (`Ipm/CenterBounds`), stage-start invariant (`Ipm/StageStart`) | L2/L6 math | L6 | linear cost done; see §5 |
| BlockConvexSolve (P11) | feasible f̂, gap ≤ ν/τ + δ/8 ⇒ C(Pf̂) ≤ (1+ε)OPT + δ (`Ipm/Exit.exit_gap`, `Ipm/Certificate`) | L6 | L7 | linear provider, safety and adaptive failure proved in `Ipm/Driver`, linear controller in `Impl/Finite/StageWords/Controller` |
| MaxFlowWith(approx) | exact value + flow (`MaxFlow/Search.searchMax_spec` with `MaxFlow/Decide.decide_sound`) + min cut | L7 | L11 | `MaxFlow/MaxFlowLaw` proves the search result, `MaxFlow/Bridge` installs the search |
| FairCut | `Approx/FairPair.FairPair` on `auxGraph` | L8 | L9 | `Fair.fixedPair_fair` proved, `Impl/CMGGame/LocalPublicFair` supplies the local call |
| CMG | `Approx/CMGAlmost.cmgResultLaw_almost` and `cmgResultLaw_deterministic` | L9 | L10 | model and explicit budget proved for valid policies, `Impl/CMGGame/LocalPublicNodePrice` bounds the compiled game |
| CongestionApprox | `Approx/HierMain` (Thm 4.1 bridge to G5) + level construction | L10 | L11 | `Approx.Level.oracleLaw_almost` proved, `Impl/Hierarchy/GraphRateBounded` bounds the compiled graph service |

## 3. How each upper layer is written (the pattern every new task follows)

* **Mathematical model first:** a `Dynamics` (or `Process`, whose `.model` is a `Dynamics`) whose
  step relation is exactly "a transition justified by a lemma of the math layer". Correctness by
  `Dynamics.byInvariant` (invariant = the paper's invariant, e.g. `IpmInv`), cost by `Bounded`.
  The model never fixes an implementation.
* **Implementation second:** each transition implemented by a lower-layer program whose contract
  implies the step relation (`Correct.nest`; costs via `.counted`/`.certify`). Randomized
  transitions: failure events composed with `Almost.bind` / union bound; never independence unless
  stated.
* **Glue is a symptom.** If a module only converts between two layers' indexings (e.g.
  `Ipm/StepGlue`), the contract between those layers is badly shaped; fix the contract when it is
  next touched rather than adding more glue.

## 4. Paper → module map

| Paper | Content | Module(s) |
|---|---|---|
| block-convex §1.1 | problem, certificate, lower bound | `Core/Problem`, `Ipm/Certificate` |
| §2 L2.1 | center existence, uniqueness, variational bound | `Ipm/Center`, `Ipm/SaddleExistence`, `Ipm/CenterBounds` |
| §2 L2.2 | refinement | `Ipm/Refine`, `Ipm/RefineParams*`, `Ipm/ResParams`, `Ipm/RefineStep` |
| §3 L3.1–3.3 | trimming, gradient bounds, move size | `Ipm/Trim`, `Ipm/TrimStep`, `Gen/Curvature`, `Ipm/MoveSize` |
| §4 | saddle system, price representation, pairing | `Ipm/Saddle`, `Ipm/PriceRep`, `Ipm/CenterMoves`, `Ipm/Infeas`, `Ipm/Pairing`, `Ipm/GBound*` |
| §5 | block solver (two-level sampling, bisection responses, trials) | `Rbcd/*`, `Impl/*`, `Algo/Solve`, `Algo/Trial`, `Algo/AttemptBound` |
| §6 | start, stage changes, precision, exact balance, prices, stopping | `Ipm/Start`, `Ipm/StageChange`, `Ipm/StageStep`, `Ipm/StageStart`, `Ipm/Transfer`, `Ipm/Exit*`, `Ipm/Balance`, `Ipm/CenterGap` |
| §8 | bit bounds | compiler/provider work (D20); not in the development |
| max-flow reduction | reduced instance, decision, rounding, search | `MaxFlow/*`, `Gen/DyadicRound`, `Gen/BinaryRounding` |
| LRW §4 | hierarchy quality (Thm 4.1, L4.2) | `Approx/Hier*` |
| LRW §5.2–5.3 | auxiliary graph approximator (L5.5), fair cuts | `Approx/Aux*`, `Approx/FairPair` |
| LRW §5.4 + App. A | cut-matching | `Approx/CMG*`, `Approx/FlowMatrix`, `Approx/SignProj` |
| LRW App. B | original trimming retired; D19 certificates justify a final fair cut with surviving sinks (D22) | — |
| LRW §5.4 clustering | one level under D19 and D22 | `Approx/Level`, `Approx/Repair` |

## 5. Reuse for block-convex flow

See [BlockStatus](briefs/BlockStatus.md) for the first general results.
`Block/Statement` exposes certificate existence and strong duality.
`Applications/Problem` attaches block costs to a common partitioned
network. The nonlinear stage and exit estimates are in `Ipm/Nonlinear`
and `Block/CorrectedExit`. Exact multidimensional cut bounds are in
`Rbcd/Ellipsoid`. These modules supply individual mathematical estimates.
The following linear providers still serve the max-flow driver.

Generic (reusable as is): L1 `Gen/*`, L2 except instance lemmas, L3, L4 (generic `SaddleSystem`),
the hierarchy and cut-matching math (graph-generic). **Max-flow specific:** L7, the reduced instance.
**Currently linear-cost only (must be generalized for block-convex):** `Ipm/StageStep` (A3d),
`Ipm/StageStart` (A3k), `Ipm/ExitPrices`/`Ipm/Exit` (A3e) take `hlin : costGrad = w`. Rule: L6
consumes these through the "Stage facts" and "BlockConvexSolve" contracts, so the nonlinear versions
can be supplied later as new providers without touching L6–L11. The ellipsoid local solver
(`C-R4b`) is a provider of the L4 block-response contract for blocks of size ≥ 2.

## 6. Machine route (D20)

The installed program is built from `VerifiedRegion` interfaces.
Each region supplies code, a source specification and the charged
work of that code. The hierarchy and numerical stages meet at
`Refine.GraphCall.RealizesAt`. The independent verifier maps the
candidate back to the original edge order.

The final machine uses the natural program produced by the
portable compiler. `Engine/Wide` verifies a binary representation
of each register and memory word. `MachineKit/Wide` connects the
compiled run to this interpreter. The public pipeline builds
its initial state and converts the result to ordinary words
on the same TD machine. See decisions D64–66 and
[`MachineTests/PublicMaxFlow`](../MachineTests/PublicMaxFlow.lean).

### Compiler pilot and design background

The machine theorem comes from the framework compiler. Evidence (in code): high-level `Method`
adapters cover scalar expressions, streams/keyed rows, transactions, loops on ℕ × ℕ, streaming
objects; rich algorithms compile only through hand-written Access programs with representation
proofs. **Decision: route B — extend the framework's high-level compiler** so that our program
forms (Method over services with structured state, bounded index loops, nested calls, `Process`
tapes, `Dynamics` + `Correct.nest`) lower by compiler theorems proved once. Never hand-write
Access-level programs for BlockFlow. Work plan and gate: `PLAN.md` D20. See the [D20 pilot](briefs/CompilerPilot.md) for evidence.
The first checked form is a stateless `Method.foldMaprM` with a read-only
input, an indexed row and a bounded seed and update. Its reverse traversal
uses a Unit provider. Machine tests also cover runtime-sized indexed
natural inputs, nested loops and monadic list construction. The original
trim pilot normalizes to these traversals. Its indexed real scalars still
fail backend lowering, with a checked diagnostic in `MachineTests/MethodLoopPilot`.
The separate native real controller in `MachineTests/NativeRealTrimPilot`
compiles the one-group scan and loop. `MachineTests/FixedGrid` covers
the word arithmetic kernels. `MachineTests/FixedGridTrimPacked` covers
the full packed trim search, `MachineTests/FlowCheck` the independent
flow and cut verifier. See PLAN D28–D30.
Support for a particular layout and scalar type
must be demonstrated by a machine test. Charge all traversal, indexing and
storage, and keep multiplicative depth bounded. PLAN D20 records the gaps
for existing programs, including repeated pure scans in L3a. L3d now has an indexed
replacement in `Impl/Point` (D29).

## 7. Audit of existing work against this architecture (2026-12-19)

| Area | Fits? | Action |
|---|---|---|
| L1 `Gen/*`, L2 `Core/*` | yes | none |
| L4 math `Rbcd/*` | yes | none |
| L4 impl `Impl/*`, `Algo/Solve`, `Algo/Trial` | contract shape yes; compilability unknown | apply the source inventory in PLAN D20 |
| L5 math (`Ipm/*` step lemmas) | yes | none |
| L5 impl `Algo/Refine`, `Impl/TrimLam` | contract yes, indexed real-field lowering open | D20 |
| `Ipm/StepGlue` (A3n) | glue (§3) | reshape SolveSaddle/RefineStep contract to the original indexing when L6 is written |
| L6 driver | model proved | discharge providers and implement by `Correct.nest` |
| Linear-cost IPM lemmas | max-flow only | keep behind the Stage-facts contract (§5) |
| `MaxFlow/Search.searchMax` | pure Lean function | becomes the L7 `Method` (after D20 gate) |
| L8–L11 | laws proved, programs missing | per §1/§3 |
| `Iface/TreeApprox` | yes (baseline provider of the cut-oracle contract) | keep; also the test provider for L5–L7 before L10 exists |
| `PLAN.md` | accreted log | stays the log; this file is the reference |

## 8. Rules for every new task

1. Name its layer and the contract it proves; its statement uses only contracts of the layer below.
2. Pure-math tasks: frozen statement + paper sketch; generic where the argument is generic.
3. Implementation tasks: only after the D20 gate; only supported constructs; scalar operations as
   priced `OpQ` asks; no machine reasoning.
4. Upper layers: model (`Dynamics`/`Process`/`Recursive`) and implementation (`Correct.nest`) are
   separate tasks.
5. A change to a contract (§2) is a decision in `PLAN.md` and an update here.

## 9. Verification path and remaining generalization

The [machine guide](briefs/MachineStatus.md) records the checked
interfaces. Use the smallest interface needed by a new client.

1. `Algo/GuardedTapeFlow` supplies the exact source result, error
   law and recorded charges over the finite tape. This level keeps
   the hierarchy and numerical service contracts independent.
2. `Impl/CMGGame/LocalPublicFair` and `LocalPublicNodePrice` supply
   compact replay and a uniform rate for the physical local game.
   `Impl/Hierarchy/GraphRateBounded` aggregates actual visits.
3. `Impl/Finite/StageWords/Controller` installs the compiled solver
   retry and proves the local refinement allowance. The bridge in
   `MaxFlow/Bridge/WordStepPrice` uses it only at reachable stages.
4. `Algo/WordRAMFlow` composes the original-graph program with a
   public magnitude reserve. `Algo/LogWordFlow` lowers the same
   computation to logarithmic words. Both observations include
   rejected paths and charge the physical input.
5. [The public theorem](../../Formalgo/Algorithms/MaxFlow/Statement.lean)
   uses only the directed edge list, terminals and a string of bits.
   `MaxFlow/Public/Write` initializes the binary bank, `Read` parses
   the output and `Cut` compacts its source labels. `ExtraBudget` prices
   the full uniform-length tape. `Allowance` and `Width` give simultaneous
   bounds for the public interface.
6. The later block-convex goal needs the general block solver
   and nonlinear stage-transfer arguments. The current theorem
   uses the singleton linear instantiation.
