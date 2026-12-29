# BlockFlow: modular formalization plan

**On `block-convex-flow`** follow the [manager guide](COORDINATION.md), [current checkpoint](briefs/Resume.md) and [delivery plan](briefs/Delivery.md). The [decision log](#8-decision-log) records the rationale for changes. D70–D72 cover the generalization and finite circuit scope.

The earlier max-flow plan below records the implementation history. Its branch, task lists and intermediate goals describe the baseline. Use the [live board](TASKS.md) for assignments.

## 0. Goal, roles, scope

**Checked on `near-linear-flow`.** Exact integral maximum flow in near-linear time,
`O(m · polylog(m U))` operations, Las Vegas with failure `≤ m^{-c}`.
It is obtained from the block-convex flow algorithm of
`ref/block-convex-flow.pdf` (called **the paper** below).

**Active target on `block-convex-flow`.** The full block-convex flow theorem (paper Thm 1.1). It
must be assembled from the *same* modules. Hence: **no max-flow-specific
assumption may appear in a shared module.** Max flow is one instantiation:
linear costs, singleton groups, `k = 1`, `L = 1`, `ε = 1`.

**Roles.** The coordinator defines module boundaries, reviews Lean results,
checks frozen interfaces and commits milestones. Independent proof work
uses separate modules. Section 6 documents the earlier distributed harness.

**External sources.** Rely on Wice [Wic26] as little as possible. Only the
following are used, as *statements*, and each gets its own module:
1. A *static congestion approximator* (standard notion, also in RST14,
   LNPS23, LRW25). This is the only genuinely external interface (I1, §3).
2. Its consequence, *static cut coordinates* (paper Eq. (4), [Wic26 L3.2]).
   We prove this ourselves by LP duality (G5). The argument is half a page.
3. *Binary rounding* of a dyadic flow by Euler tours ([Wic26 Lemma C.1]).
   This is folklore. We state and prove it independently (G6).

**Unrelated files.** The untracked files under
`Formalgo/Algorithms/MaxFlow/LLMUnchecked/Code/` (HKPW*, CutOrEmbed*) and
`Formalgo/Algorithms/MinCostFlow/LLMUnchecked/Machine/LangHierScaleDecodeFields.lean`
are leftovers from the old `min-cost-flow` branch and are unrelated. Never
touch, build, import or commit them.

## 1. Fixed decisions (D1–D9)

* **D1 Exact max flow** = reduction (F1) + binary search on the flow value
  (F2) + block-convex solve with `ε = 1` on a decision instance where
  `OPT ∈ {0} ∪ [1,∞)` + exact balance (P9) + binary rounding (G6).
  Why `ε = 1` suffices: with `OPT = 0` the paper's center bound
  `G(X*) ≤ τ·OPT + ν = ν` holds for every `τ`. The `1/√ε` factor never
  appears, and the additive `δ < 1` decides feasibility.
* **D2 Generic core.** Block structure, curvature `L`, arity `k`, oracle time
  `T` and the local block solver are parameters. Max flow plugs in a 1-D
  bisection solver (R4a). The ellipsoid solver (R4b), paper §7 and the
  §8 circuits (word-RAM precision) belong to the machine-level deliverable (Phase B), which is planned, not optional.
  **Machine-level theorem — verified facts (2026-12-19, from MachineKit/Scalar.lean, ScalarBounds.lean,
  Growth.lean, Engine/Scalars.lean, MACHINE_TOOLING.md); design OPEN, see D20 below:**
  * Target: word RAM (decided by the user).
  * The framework compiles a framework proof to a checked machine theorem (`compile_method name from
    (correct (V := T)) using provider`): compilation, layout, control, I/O and the time bound are
    automatic. D12 (implementations generic over the scalar type, scalar operations as priced asks)
    is the shape it consumes.
  * Word-RAM scalars are natural numbers only; every compiled add/mul carries a fits-in-word (`cap`)
    obligation, discharged by the compiler's growth provers for syntactic growth patterns or by
    author-supplied bounds. There is NO real/rational/dyadic scalar representation for word RAM.
  * Unverified: whether the current backends cover our program shapes (arrays, loops, sampling,
    nested Method calls). Never tested on a BlockFlow method.
* **D3 Phase A model.** Operation counting in the framework (`Engine`), over
  an ordered field. Analysis is over `ℝ`, and algorithms are written
  scalar-polymorphically where feasible (current Mathlib spelling:
  `[Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]`). Unit
  cost: field `+ − × ÷`, comparison, array read/write, one fair bit. A
  cost-oracle call costs `T`. **Phase B** (later): a Formalgo machine
  theorem, either RealRAM via `compile_method` or word RAM via paper §8 grid.
* **D4 Randomness.** An explicit random tape `List Bool` is an ordinary
  input, as in `Engine/Randomized.lean`. Results are `Kernel.Randomized`:
  pathwise correctness on every tape (Las Vegas: output is certified or is
  `none`) plus a probability bound on the tape law.
* **D5 Polynomial bookkeeping** uses `BlockFlow.Core.Scale` (§2). "Poly",
  "inverse poly" and "polylog" mean bounds with an exponent uniform over
  all instances, stated existentially (`∃ c : ℕ, ∀ inst, …`).
* **D6 Precision exponents** (ξ, ζ, ω, ρ, b0, …) are algorithm *parameters*
  in a record `Precision`. Correctness theorems say
  `∃ P₀, ∀ P ≥ P₀, …`. The final algorithm takes `P₀` as part of its
  input, a constant-size prefix. This keeps existential exponents
  compatible with a concrete algorithm.
* **D7 Curvature** = `C²` on the open positive orthant plus paper Eq. (2).
  Piecewise-`C²` costs need a later generalization lemma, which does not
  change downstream statements because everything downstream consumes only
  `CurvatureBound` consequences (G3).
* **D8 Cost honesty (Phase A).** An algorithm module provides (a) a Lean
  function, (b) a correctness theorem about that function, and (c) a work
  theorem in framework form: `Kernel.Solves`/`RunsIn`, `Dynamics.Bounded`,
  or `Records`/`Counted` for nested solves. Every primitive action touches
  `O(1)` scalars and `O(1)` array cells. Vector-sized work must go through
  framework traversals (fold/map/forRange/scan) or proved components.
  Review rejects `act`/`pure` bodies that hide non-constant work.
* **D9 Indices.** Vertices `Fin n`, edges `Fin m`, groups `Fin J`, blocks
  `Fin K`. Math vectors are functions `Fin n → ℝ`. Implementations may use
  `List`/arrays with an agreement lemma.

* **D10 Cost discipline (user, 2026-12-18; DeepSeek budget is tight: aim < $5 for
  the rest of the max-flow result).** The manager writes **all statements**
  (no agent statement stage for new modules). The manager writes a **proof sketch**
  for each lemma as a comment (math steps + candidate Mathlib lemmas). Tasks are
  **small** (a handful of lemmas). Runs use `deepseek-flash#low`, 1 attempt,
  30 min, a **$0.05 spend cap** enforced by the dispatcher (it kills the process
  group). Briefs are minimal (task file, sketch, `briefs/common.md`, explicit
  `context_files`). On failure the manager improves the sketch or splits the
  task; it does not blindly retry. Scope is cut to what max flow needs. Generic
  module boundaries are kept, but generic-only content (ellipsoid R4b, k ≥ 2,
  nonlinear curvature uses beyond G3) is deferred.

* **D11 Layered architecture (2026-12-19; user: "work with the proper abstraction layers or
  else everything will go completely haywire"; "do things properly, no side quests").**
  Authoritative for ALL algorithmic work; see §3B. Superseded idea (do not revive): encoding the
  algorithm over integers for `build_all`. The framework handles scalars generically (methods
  over `V`, `compile_method … (V := ℝ)`); machine backends are the framework's business.

* **D13 Nothing is out of scope (2026-12-20, user: "you can't leave pieces of the task out of
  scope").** The deliverable is the unconditional near-linear max-flow theorem. Every piece it
  needs, including the near-linear congestion approximator, is planned, decomposed and
  dispatched like the rest. "Later/optional/separate project" labels are banned in this plan.
* **D14 True target (2026-12-20).** Exact integral max flow, randomized (w.h.p. over an
  explicit random tape), `Õ(m)` operations (times `log U`) — exactly what the paper gives (its
  Lemma 3.2 input succeeds w.p. 1 − N^{-10}). Determinism is NOT a target. The only remaining
  external ingredient is **I1**: a randomized Õ(m) construction of a cut family with polylog
  cuts per vertex and polylog congestion-approximator quality (the hypothesis of G5). Plan for
  I1 (§3C, to write): (i) hierarchy-quality theorem (levels whose clusters mix the previous
  boundary weights + boundary routing ⇒ congestion approximator; LRW Thm 4.1 / HMR Thm 5
  shape; pure math), (ii) one weighted (boundary-linked) expander-decomposition step
  (cut-matching game + trimming + an approximate fair-cut/flow oracle with its own provider,
  e.g. Sherman-style, using the lower levels as approximator), (iii) the level-by-level
  bootstrap with costs and failure probability. Behind the existing contract (G5/P7).
* **D16 Distributed work (2026-12-20, user).** Branch `near-linear-flow` lives on remote
  `origin-slop` (jacketsj/formalgo-slop). `TASKS.md` (generated) shows every proof task and every
  coordination/design task (`C-*`) with state, tier (`smart`/`any`), claims and prerequisites;
  claims are recorded in `tools/tasks.json` (`bf.py run` claims automatically). Protocols:
  `CONTRIBUTING.md` (provers) and `COORDINATION.md` (coordinators). After every merge or claim
  change: `bf.py sync -m …` and `git push`. Papers in `ref/` (block-convex flow; Li–Rao–Wang
  2025, CC BY 4.0) and source excerpts in `briefs/sources/` (licenses in its README).
* **D17 Coordinators and claims (2026-12-20).** The manager (Claude) coordinates all workstreams
  by default, but design tasks stay unclaimed on the board until someone is actively working on
  one (no idle claims blocking others). Partial work from failed runs lives only in local
  worktrees, so before leaving a task open it is saved to `briefs/drafts/<Id>_partial.lean.txt`
  and referenced from `briefs/notes/<Id>.md` (first in the task's `context_files`).
* **D18 Discrete random projections in cut-matching (2026-12-19).** LRW/KRV use a random unit
  vector in ℝⁿ (continuous law); the framework's probability layer is finite/rational. Use
  random sign vectors {±1/√n}ⁿ instead: E[(p(v) − μ)²] = ‖F(v)/d(v) − μ‖²/n exactly, and the tail
  (p(u) − p(v))² ≤ C log n/n · ‖·‖² w.h.p. by Hoeffding (Engine concentration). Same algorithm
  otherwise; constants may change.
* **D19 Trimming retired (2026-12-19).** LRW's trimming (Thm 5.12, App. B) has two gaps:
  (i) Claim B.1 lets the fair flow use R as a conduit (agent counterexample, `issues/X5.resolved.md`);
  (ii) its sources s₀(v) = c(v,R) violate Lemma 5.5's (⋆) (which needs s(C∩A) ≤ β δ_G C; a cut C
  slicing ∂R internally breaks it; LRW only verify the t-part, and our proven `aux_quality` really
  needs the s-part: two-vertex example with a heavy s-edge). LRW v3 is the latest version.
  **Replacement:** each CMG round's fair pair (sources O(φd), so (⋆) holds: `cmg_star`) pushes
  ≥ c/α across every edge of ∂S_t, and flow never re-enters S; path-decomposition pruning keeps the
  paths that start at ∂R edges whose outer endpoint ends in A∖R. Summed over the T rounds this
  certifies: deg_{∂_{G[A]}R}|_{A∖R} routes in G[A] to sinks ≤ 26φT·d with congestion 2T. That is
  what §5.4 uses trimming for: mixing of (d + deg_{∂R})|_{A∖R} in G[A] (Claim B.2's argument with
  this certificate) and (⋄) for the recursive instances (LRW line 280 builds its flow in G[A]
  anyway). B := ∅. Constants change (polylog). To be worked out in C-X6 (one-level design):
  certificate lemma (X4h), mixing extension (X6a), (⋄) for children (X6b).
* **D21 ARCHITECTURE.md is the stable reference (2026-12-19).** Layers L0–L11, each a framework
  abstraction with an exported contract (§1–2); upper layers as `Dynamics`/`Process`/`Recursive`
  models with `Correct`/`Bounded`, implemented via `Correct.nest` (§3); paper→module map (§4); reuse
  plan with linear-cost lemmas behind the Stage-facts contract (§5); machine route = D20 (§6); audit of
  all existing work (§7); task rules (§8); roadmap (§9). Rationale: the plan had become an accreted
  log, upper levels lacked framework abstractions, and composability/compilation were unverified —
  the failure modes of the previous formalization. Changes to ARCHITECTURE.md only via a decision here.
* **D20 Machine-level integration (2026-12-19; route DECIDED, details in progress; gates new
  implementation statements).**
  **Evidence (read in code, not docs):** (a) the framework compiles a proof to a checked word-RAM
  theorem; machine number representation/size/growth are compiler work — the user's directive: NO
  machine-level reasoning inside the max-flow proofs. (b) High-level `Method` adapters today
  (`Engine/MethodCompiler.lean`, `@[method_adapter]`): scalar expressions (`Method.Solves.scalar`),
  streams/keyed rows (`SolvesStream`), snapshot transactions (`Implements`), loops on ℕ × ℕ
  (`OpenIteration`/`Iteration`), streaming objects (`ProtocolCompiler`). (c) Rich algorithms (DFS,
  BFS, shortest hops in `Applications/GraphBuild.lean`) compile only via the low-level Access route:
  a hand-written transaction program over `Array ℕ` (`Engine.Access`) plus a representation proof
  (`Applications/BreadthProof.lean`, 256 lines for BFS). (d) Our implementations are `Method`s over the
  scalar service `OpQ` with list/array traversal, loops (`List.finRange`, `l3a_buildFinArray`), nested
  `Method` calls and `Process` randomness: no existing adapter covers them.
  **Options:** (A) hand-write Access programs + representation proofs per component — REJECTED
  (enormous; machine reasoning inside our development, against the directive); (C) restructure our
  implementations into existing adapter shapes — use only where a shape already fits; insufficient
  alone; (B) extend the framework's high-level compiler so that `Method`-over-service programs with
  our features lower to machine code by a compiler theorem proved ONCE (clients supply no
  representation proofs) — CHOSEN. This is framework work, reusable by every framework algorithm.
  **Work plan (in order; framework tasks run in parallel with pure-math tasks):**
  1. *Feature inventory* (manager): list every program feature our existing Methods use (A2 chain,
     L-series, P4b, Spec/*) — scalar asks, list folds, index loops, array builds, nested calls,
     Process draws, Option/early exit — and map each to adapter coverage. Output: a matrix in this
     section.
  2. *Pilot* (one framework task, smart tier): compile the smallest real BlockFlow method (a scalar
     fold such as P4b's `p4b_sumPhi`, then `trimLamM`) through the nearest adapter; the first concrete
     gap defines the first compiler extension.
  3. *Compiler extensions* (framework tasks, smart tier, each with a general correctness theorem):
     in feature-matrix order, e.g. Method-over-service with structured state (Fields/keyed storage),
     bounded index loops beyond ℕ × ℕ, nested Method calls, `Process` tape input. Each extension is
     validated by compiling the next BlockFlow method.
  4. *Source rules* for all remaining implementation tasks (recorded here as they emerge): which
     constructs are allowed; bounded multiplicative depth (values on grids/dyadics, as in the paper).
  5. *Existing Methods*: re-check each against the rules; rewrite only where a construct is
     unsupported and not worth a compiler extension.
  **Gate:** no new `Method` (implementation) statements until steps 1–2 are done and step 3's first
  extension is designed. Pure-math statements continue meanwhile (P12b, IPM loop math, cut-matching
  T-round analysis, §5.4 level math, C-X3 math).
  **Main risk:** the size of step 3 is unknown until the pilot; it is the largest risk to the
  machine theorem, hence scheduled first.

  **D20 step 1, source inventory (2026-12-20, baseline 0378866a).** The dispatcher in
  `Engine/Adapters.lean` matches the head of the *proof type* before elaborating both
  arguments. A theorem about `Within`, `Ensures` or `evalExact` alone cannot select a
  `Solves` adapter. The baseline registrations are in `Engine/MethodCompiler.lean` and
  `Engine/ProtocolCompiler.lean`. The table follows the actual call graph, including
  bookkeeping performed outside scalar asks. Paths below are relative to BlockFlow.

  | Source | Program features | Closest baseline adapter and remaining work |
  |---|---|---|
  | `Spec/Ops`, `Eval`, `LocalStep`, `FProvider`, `Impl/FEval` | Dependent replies to rational constants, add, sub, mul, div, abs, le, H and inverse H. Sum of scalar and indexed F services, linked to a coefficient lookup and a guarded rational expression. | `Solves.scalar` takes two scalar inputs and one result. Need a service specialization theorem for the linked client, coefficient storage, Boolean branching and a provider with checked precision and range. Exact ℝ evaluation is the reference semantics. |
  | `Impl/TrimLam` (P4b) | Prepare a fraction per list element, recurse on the suffix, then add. Repeated scans under a bounded bisection with early return, then a `finRange` array build. | First test a stateless right fold with captured inputs. The register loop accepts only a pair of naturals returning a natural. Full trimming also needs a nested bounded loop, group offsets and indexed writes. |
  | `Impl/LocalBisect`, `BlockResponse` | Fuel recursion over endpoints, two early-stopping bracket searches and a fixed bisection count. The inner expression calls H and F. | `MethodQuote.loop` needs a general state layout, service calls in the body and priced tests. Growth for doubling and halving belongs to the scalar provider. |
  | `Spec/Sampler`, `Impl/SumTree` | Load weights, build a padded tree by levels, repair ancestors, descend on comparisons. Tree indexed by depth and position, weight vector and tagged responses. | `Object.Realizes.compile` expects a pair of naturals as request, a natural reply, and fixed `Fields` layouts. Need bounded storage for tree and weights, natural index arithmetic and tagged I/O. |
  | `Impl/SolverData`, `SolverPrice`, `SolverOpt`, `SolverBlock`, `SolverObj` | Build and read cached vectors, price prediction, two-level draw with column binary search, row scans, block response and multiple tree updates. Dynamic row lengths and dependent indices. | Streaming objects and `Implements.refines` cover restricted request or snapshot types. Need ragged arrays, mutable indexed updates, nested object composition and constant-time access to cached entries. |
  | `Impl/ResidualCheck` | Row products, scatter-add, coordinate, price and domain scans, early rejection. | Needs bounded loops over stored offsets with early termination and an accumulator array. |
  | `Impl/BuildData` (L3a), `BuildSpec`, `BuildRep/*`, `BuildDataCost` | Numbering via sum types, two incident-edge passes per cut, sparse row/column assembly, sorting, prefix lists, indexing. The other modules specify and analyze the builder. | Keyed rows cover scalar streams. Need cut marks, append buffers, one charged sort per column and materialized offsets. List membership, singleton append and repeated `List.get` cannot be assumed unit work. |
  | `Impl/NewPoint` (L3d) | `foldlM`, `Function.update`, filtering, flattening, grouping by vertex or edge, coordinate and price arrays. | A fold adapter alone leaves the pure scans below. Use sparse crossing events and grouped accumulation before lowering. |
  | `Spec/SolverState`, `Algo/Trial`, `Solve`, `Refine` | `Object.runWith`, tagged requests and responses, `List.ofFn` on a tape of pairs, stop/read, retries, `Option`, residual check, dependent casts, composition of build, solve and update. | Need bounded tape slices, carried object state, proof erasure, tagged results and composition of compiled calls. `Algo/AttemptBound` is analysis. The trial law on finite draws still needs a fair-bit realization. |

  **Work audit.** `Within` counts service calls. In L3d, `cutEvents` filters all
  `2m` halves per cut, and `termsFor` scans an entire pair list per output coordinate.
  Even a family of disjoint singleton cuts can therefore require quadratic traversal.
  In L3a, `l3a_mkOut` closes over lists, including a sorted column function. Lowering
  must share these results. Before either provider is used in a machine bound, prove a
  sparse traversal or a compiler rewrite preserving the result and charge its structural
  work. The A2 theorem `refineStepM_spec` supplies correctness only. Its work theorem
  must compose the actual data-dependent bounds of the three calls.

  **D20 steps 2–3, first design.** The nearest-adapter pilot rejects the linked trimming
  specification. Start with the element/suffix/combine pattern of `p4b_sumPhi`.
  Preserve ask order at the Method level. A reverse traversal may combine one element
  at a time after closing over a *stateless* provider. Prove the equality once, then
  lower the traversal and test both a machine example and the source fold. Separate
  adapter selection, compilation of an indexed loop, and scalar representation in the
  test results. A natural-number example alone does not certify trimming.

* **D22 (2026-12-20). Boundary routing for L10.** Keep the D19 certificates,
  change their use in ARCHITECTURE §§1, 4 and 9. The union certificate permits
  sinks in R, so the proposed mixing inference with B empty fails. See
  [the counterexample and repair](issues/D19-sink-support.md). Use D19 for
  the missing auxiliary *source bound* of a final fair cut. Its flow can use
  all of G[A] but must place sinks on the surviving active set. This avoids
  both gaps behind the retirement of LRW App. B. Budget congestion five for
  boundary routing and a depth factor in simultaneous mixing. The correction
  is a design until the corresponding X5r and X6 theorems pass.
* **D23 (2026-12-20). First compiler extension and model status.** Update
  ARCHITECTURE §§1, 2, 6, 7 and 9 for the L6 model and D20 steps 1–3.
  [Pilot evidence](briefs/CompilerPilot.md) covers both original probes,
  the M1 machine test, and the first surviving failure. This clears the
  design gate for implementation statements. Use source forms exercised
  by machine tests, with an explicit compiler task for every missing
  construct. Keep proof-only models separate from programs. The compiler
  has yet to certify the full trim, refinement and outer drivers.

* **D24 (2026-12-20). Sparse cut oracle and solver estimates.**
  Use `Gen.CutCoords.SparseGuarantee` (G23) for the cut oracle of
  ARCHITECTURE §2. In addition to singleton cover and quality, require
  nonempty cuts and at most L list entries per vertex. The bound counts
  positions so repeated sets cost extra. X1g proves all four properties
  for any enumeration without repetitions of the L-level refinement.
  An edge row sees at most 2L cut columns and one load column. The
  resulting mass and block support bounds survive reindexing.
  `Algo/AttemptBudget` allows padding the step and bit counts, with
  response accuracy set for the actual trial length. Adaptive calls
  need conditional bounds given each current state.

* **D25 (2026-12-20). Conditional hierarchy law.** Use
  `Engine.BinaryLaw` for clustering with two smaller recursive calls.
  Each eligible node consumes a conditional split guarantee. Even a
  failed split is clipped to its parent. Each visit counts vertex
  records and edge incidences. This bounds the total input size by
  (D+1)(n+2m) for one level. `Engine.Dynamics.Sampling` composes the
  resulting laws across valid prefixes. Different levels may emit the
  same cell. Keep those repeated cells when charging overlap. A top
  level with no crossing edges suffices, including on disconnected graphs.

* **D26 (2026-12-20). Replace D15's dependency on L7.** D15 proposed
  passing an auxiliary graph's approximator to the IPM. That interface
  needs an approximator for each new split weighting. The lower
  hierarchy controls only the original auxiliary capacities. See
  `briefs/notes/X3.md` for the replacement design based on a residual
  fair-cut iteration with a fixed approximator. The new model and
  its implementation have separate tasks. Neither is a premise of
  the conditional hierarchy proofs.

* **D27 (2026-12-20). Reachable weights and arbitrary input graphs.**
  Instantiate I1 on the actual trimmed split graph. With B equal to
  two to the power `scaleBits R`, the weights lie in [B⁻²⁵,B¹⁰].
  Use the common multiplier B²⁵, the size parameter B³⁵ and a fresh
  hierarchy per request. `BoundedOracle.mark` records mathematical
  failure in the law. It has no executable test for quality. Implement
  with bounded runs and validate a returned feasible flow and equal
  cut to detect bad runs. For arbitrary input, compact the terminals
  and incident vertex labels to at most 2m+2 vertices. Replace each
  zero capacity edge with a unit loop and erase its flow on return.
  This preserves the edge indices and the capacity of every cut.
  `Algo/ExactFlow` proves the resulting law. The costs of compaction,
  validation, hierarchy construction, and full driver execution still
  require verified implementations.
* **D28 (2026-12-20). Compile a controller before scaling out.**
  The M8 native real controller compiles the repeated P4b bisection
  scan for one group, including input recovery. M9 publishes word
  RAM multiplication and division on a signed fixed grid. Preserve
  separate proofs for their error, range, and machine behaviour.
  For rounded branching, choose an interior acceptance target, bound
  the total error and allow either branch near the target. Track
  intermediate magnitudes and representable step sizes explicitly.
  See `briefs/CompilerPilot.md`.
* **D29 (2026-12-20). Indexed refinement and sparse replay.**
  M11–M12 provide stable scatter, repeated-key ordered transpose,
  reusable marks and vector gathers. L3s1–2 replace the full edge
  scan per cut and the full price list per output coordinate.
  `Point.update_eq` preserves the entire scalar request tree, even
  on malformed lists. `LinearCallInput.refine_within` charges the
  built solver data under the representation postcondition, retaining
  the generic D12 scalar bounds. `normalized_refinement_work` covers
  trim, build, retrying solver and point-update scalar fees, with
  logarithmic exponent 30. Structural traversal, oracle construction,
  tape, stage and exit fees remain separate. X4s1–6 prove sparse
  terminal matching and projection results. Distinguish structural
  fold counts in X4s4 from the D12 service prices in X4s5.
* **D30 (2026-12-20). Independently check returned answers.**
  Check on the compact positive graph. A4j–m verify a fixed TD
  word-RAM checker on raw candidate words. It rejects wrong lengths
  and accepts exactly integral feasible flows and terminal cuts of
  the claimed common value. `MaxFlow.Check.word_verifier` includes
  the code length, two allocations, all scans and physical word
  bounds. A4n lifts the cut by mapping only active labels and erases
  flows on replacement loops. `Algo/VerifiedFlow` proves soundness
  on arbitrary producer outputs. Agreement with the compact model
  on successful draws transfers its probability bound even when
  failed paths emit arbitrary words. The coupling of the full
  executable solver to this model is still required.
* **D31 (2026-12-20). Budget rounding against the final stage.**
  M20 applies the finite trim multipliers and bounds the complete
  machine time by a fixed constant times 1316 m scaleBits(R) on
  canonical active input. Positivity and the B⁻⁴⁰ error estimate for
  S = B⁵² alone do not cover the smallest scheduled Γ. Use a finer
  downward grid, reserve slack in the exact estimates, and prove
  the existing driver invariant at the computed point. G6e3–6
  recover an integral decision flow from a represented exit numerator
  by priced integer scans and Euler orientations. Constructing that
  numerator and compiling the integer passes are separate obligations.
* **D32 (2026-12-20). Recover the cut from just the flow.**
  M21–23 and A4o–t supply a second independent verifier. The producer
  gives a value and an edge table. A virtual residual graph reads
  each edge twice with opposite signs. Indexed adjacency, stack and
  mark tables implement the full traversal. The proof relates both
  directions to residual paths, including on malformed flow inputs.
  `MaxFlow.Check.word_flow_verifier` charges input, traversal and
  verification on every request. On packed graphs its time parameter
  is ≤ 36m+55 for the correct length. The word bound uses the public
  input logarithm for numerically bounded submissions.
  `Algo/VerifiedResidual` transfers the probability bound to a coupled
  flow-only producer. Packing, lifting, and the producer itself
  remain outside this word program.

* **D33 (2026-12-20). Indexed construction before the solver.**
  M24, M31–33 and L3s3–10 replace the repeated membership searches,
  function-update chains, row appends, comparison sorts and final
  list indexing in L3a. Use two marked passes, open reversed buckets,
  a stable simultaneous counting sort, and closed row arrays.
  `Build.data_eq` preserves even the order of requests on arbitrary
  scalar replies. `LinearCallInput.indexed_within` transfers scalar
  fees and `indexed_size` bounds the actual records by incidence
  volume and overlap. Representation of the input tables and the
  full compiled solver still require work.
* **D34 (2026-12-20). Pack and recover at the public graph boundary.**
  M37–41, M44 and A4u–z1 compile the normalization and recovery
  procedures. Two stable digit scans per bit of the public vertex
  bound sort only the 2m+2 terminal and endpoint positions. A linear
  scan assigns exactly the existing canonical rank to duplicates
  and produces an inverse dictionary. `Pack.word_normalization`
  includes input encoding. `Return.word_return` combines normalization,
  verification and recovery, with time parameter
  (log₂(n) rounded down + 1)(10m+28) + 55m + flow.length + 99.
  A proposal here uses the compact positive capacities. A returned
  accepted answer has original flows, with replaced edges zeroed,
  plus the cut as dense flags and an inverse-label prefix. The proof
  works on isolated vertices, loops, parallel arcs and zero capacities.
  `Return.outputs_almost` needs only coupling on successful model
  samples and the compiled specification. The producer remains a
  separate obligation.

* **D35 (2026-12-20). Use an unweighted spanning forest at the exit.**
  G7k proves that the grid slack at this exit covers the subtree
  correction on any spanning forest. Use the DFS postorder of G7l
  directly. No weight comparison or ordering of edges is needed
  here. G7m–n build exact reduced data, repair the numerator,
  check the certificate by integer scans and recover on acceptance.
  Given the two rounded vectors, the traversal budget is at most
  600(b+1)(n+m+1) for b exit grid bits. This does not count
  generating those vectors or establish the final machine width.
* **D36 (2026-12-20). Separate block accuracy from primal trim accuracy.**
  The signed scalar solve uses computed brackets, a finite iteration
  count and explicit hypotheses on errors in the coefficients.
  The B²⁴⁰ trimming result alone cannot justify these hypotheses.
  M53 extends the downward primal result to finer grids, so the
  caller can choose a common precision. Continue to account for
  errors in the price cache and all arithmetic feeding the root.
* **D37 (2026-12-20). Restrict by indexed memberships at each parent.**
  Share a sparse transpose per level. List only the active memberships,
  sort on original position, and retain every nonempty run. Repeated
  restrictions from distinct positions remain separate. The three
  terminals and optional exterior have explicit singleton rows. For
  overlap L and parent A there are at most L|A|+4 output memberships.
  The shared index and local packing charges are separate. X6p7
  charges the local traversal by |A|, L|A| and global key bit length.
  This is an abstract structural charge. The compact graph and the
  transfer of fair answers are separate obligations.

* **D38 (2026-12-20). Pass a numerical input tape to the controller.**
  At a live action the implementation reads cut rows, the scalar
  settings and the trial draws. It computes the trim, system, trial
  states and acceptance checks itself. An adaptive mathematical law
  supplies the tape. The public program composes graph packing, the
  bounded threshold search and residual verification. The verifier
  guarantees soundness for every tape. High probability additionally
  requires the stated input law and exact scalar evaluation.
* **D39 (2026-12-20). Prepay dispatch on every path.**
  The represented scale determines a fixed trim depth. Charge scalar
  requests inside the numerical solve before dispatching them, and
  stop on exhaustion. `Engine.MethodBudget` gives a uniform bound and
  preserves exact linked paths fitting the allowance. Use the quadratic
  lower bound on the number of scheduled actions to recover a per-action
  allowance from the total estimate. The resulting exponent 30 covers
  the entire numerical method's scalar fees. It excludes the input tape
  service, structural work, memory and the cost of scalar implementation.
* **D40 (2026-12-20). Supply numerical tickets online.**
  The open driver asks for data after computing the current split
  weights. A request carries a graph, two weight arrays, scale and
  countdown. No oracle supplies a numerical iterate or a success bit.
  `Algo/OnlineFlow` proves reliability under the conditional service
  model and soundness under arbitrary replies.
* **D41 (2026-12-20). Separate fair bits from hierarchy sampling.**
  `Impl/Sampling` gives each of the hierarchy, settings, scalar and
  binary channels a separate fee. The parameter calculation uses
  dimensions alone. At each live request, the solver generates trial
  tables from independent bits under a prepaid limit. See
  `Engine/UniformPair`, `Engine/UniformTable`, `Engine/DyadicDraw`
  and `Gen/DyadicTape` for the distribution identities.
* **D42 (2026-12-20). Compile one graph front end.**
  Fuse graph packing with capacity statistics and schedule computation.
  The compact dictionary and the header are shared across thresholds.
  `MaxFlow/Front` uses the original label width for radix passes.
  Large isolated labels never enter the IPM dimension.
* **D43 (2026-12-20). Serialize threshold initialization.**
  `MaxFlow/Seed` writes one table in the reduction's edge order,
  including the two bypass directions and their cost and capacity.
  A common denominator of two suffices for the exact initial flow
  and objective. `MaxFlow/Bridge` indexes the table once and proves
  that the recovered arrays induce the original numerical method.
* **D44 (2026-12-20). Distinguish subroutine time from method fees.**
  `Stages.Realized` supplies three independent TD programs with
  input, time and word-size contracts. The driver issues only legal
  threshold requests on any reply path. It checks proposal size,
  value and edge fields before calling the return program. The
  two request trees agree after decoding, including on rejection.
  `seed_bills` bounds the sum of halting times on the adaptive tree
  and separately the structural charge for decoding and setup.
  Linking control and shared storage on one machine remains open.
* **D45 (2026-12-20). Exchange services by their conditional laws.**
  `MaxFlow/Online/ServiceSpec` separates a graph provider's sparse
  guarantee from the numerical plan on a successful draw. Row order
  is arbitrary within each cut. `Algo/ServiceFlow` needs only the
  normalized request dimensions for graph sampling. Settings may
  change if the probability and both prepaid allowances still hold.

* **D46 (2026-12-20). Build the hierarchy behind the graph interface.**
  Keep the rank, grouping, suffix refinement and inverse incidence
  operations in `Impl/Hierarchy`. Start with singletons and extend the
  represented prefix by one level per successful iteration. Separate
  the conditional success proof from the all-reply family size and
  request bills. `Impl/Services` owns the graph scaling, guards and
  conversion back to solver units.
* **D47 (2026-12-20). Compute settings from public dimensions.**
  `Impl/Settings` supplies rational tolerances and an integer schedule.
  Use the rational upper bound on the reduced-instance step parameter
  to avoid a square-root primitive. Bound the sizes of intermediate
  parameters separately from the twelve scalar requests.
* **D48 (2026-12-20). Specialize the service law and replay it.**
  `Algo/ScalarFlow` plugs both concrete providers into the driver.
  `Algo/TapeFlow` replays fair bits from a finite list with a total
  fallback. Fix a common all-path budget before drawing the tape.
  Keep unconditional output soundness separate from probability
  under the exact scalar interpreter.
* **D49 (2026-12-20). Split trial storage by lifetime.**
  Share packed immutable sparse rows and column samplers across steps.
  Initialize mutable coordinates, cache entries and the top heap in
  `Engine.FixedGrid.Storage.Launch`. Prove equality to the finite
  process for each tape before transferring the failure bound.
  Keep word execution, representation and numerical error in separate
  modules. A real residual predicate still needs a finite acceptance proof.

* **D50 (2026-12-20). Measure the eager hierarchy separately.**
  `Impl/Hierarchy/FullMeasure` and `FullMeasureRun` account for
  fair-game rounds, matching and shortcuts in the recursive builder.
  `Impl/Services/EagerHierarchy` exports a size times polylogarithm
  bound on structural work for arbitrary replies. Keep arithmetic
  requests and record visits separate until both have word prices.

* **D51 (2026-12-20). Build the trial environment once.**
  `Engine.EmitRows` and `FixedGridLoadColumns` construct the arrays
  from rows. `FixedGrid.Storage.Begin.compiled` takes primitive
  inputs without preallocated heaps. Only the live arrays change
  across updates. `Engine.BitWords` reads independent paired words
  from the fair tape.

* **D52 (2026-12-20). Certify the executed residual test.**
  `Impl/Finite/KernelSolver` proves soundness and rejection probability
  for the staged integer test on a fixed binary tape. The grid pays
  for the public margin when the sparsity parameter is positive.
  `LinearProgram`, `LinearKernel` and `ReducedKernel` supply a finite
  solver for an active IPM step given a valid sparse cut family.
  Input serialization and interpreting the buffer as a refinement
  remain mathematical maps at this boundary.

* **D53 (2026-12-20). Compile loops with explicit invariants.**
  `MachineKit.QuoteInvariantLoop` accepts a per-iteration proof of
  the size and heap bounds via `IterationBound`. Use it when repeated
  composition of the automatic estimate loses the required word size.

* **D54 (2026-12-20). Carry both costs through the driver.**
  The measured methods return their structural charges. Erasing
  that field gives the previous scalar and explicit-tape methods,
  preserving their probability laws. `Input.full_tape_flow` has
  one near-linear bound for tape length, scalar bill and recorded
  structural work when the scalar price is positive. Guarded sparse
  layout and control charges compose on every exit. The numerical
  solver's physical arrays have their own execution theorem.

* **D55 (2026-12-20). Accept an already trimmed point.**
  The rounded point can differ from the exact trim. Expose
  `TrimmedCallInput` at the trimmed invariant and recover the old
  call by projection. `reducedTrimmed_allowance` bounds one finite
  solver by `solverCoeff a * (n+m) * (scaleBits R)^27`. The input
  layer still owes a word serializer and a certified cut family.

* **D56 (2026-12-20). Retain the environment through a counted loop.**
  `Engine.IndexedController` charges its step at the exact prefix
  value. The answer projection can retain the immutable tables for
  the integer residual test. Use natural verdict words in nested
  calls. `MachineKit.QuoteInvariantProgram` supports sequencing,
  branches, retained fields and reuse of checked code regions.

* **D57 (2026-12-20). Keep immutable retry data distinct from working storage.**
  The retry controller retains the original header and bit tape across
  attempts. Each attempt receives its own working data. Charge the
  duplicate storage and the traversal via `ownedPlan`. The natural
  result flag identifies a buffer only on success.

* **D58 (2026-12-20). Keep the sparse builder order.**
  The cut and incidence lists supplied to an IPM step determine its
  actual sparse arrays. Use `Serialization.concrete` to insert those
  arrays under their representation proof. Signed origins come from
  the closed coefficient formula. Column weights come from differences
  of consecutive prefixes. Neither conversion requires a dense scan.

* **D59 (2026-12-20). Separate rational evaluation from word encoding.**
  `Spec.Mapped` specializes the scalar simulation to deterministic
  casts. It transports successful rational computations through
  adaptive binds. Widths and word costs require additional proofs.
  The header uses checked stackless integer division to compute the
  exact rounded thresholds from the retained parameter fractions.

* **D60 (2026-12-20). Keep the public finite driver independent of the
  provider.** `ProviderFamily.Reliable` lets a provider with size checks
  reuse the same search, packing, verification and replay proofs as
  `installedProvider`. The exact finite tape law accepts any uniform
  bound on the number of requested bits. Finite branching suffices
  for existence of a length. An efficient length must follow from
  the provider and search work bounds.

* **D61 (2026-12-20). Separate arithmetic traces and control.**
  The graph trace bounds every rational argument along the actual
  adaptive run. Price the compiled rational service over that trace,
  including failed branches. The sparse graph controller and a
  representation using logarithmic machine words remain independent
  requirements. The fixed-grid solver has a separate compiled retry
  program over records and a bit tape. Its storage invariant is
  supplied by the serialization proofs.

* **D62 (2026-12-20). Price the same finite program that supplies
  the success law.** `ProviderFamily.efficient` combines a law with
  all-response bounds on structural work, integer and rational
  operations, and random digits. `guarded_tape_flow` installs the
  checked hierarchy and numerical provider. Keep the raw boundary
  word programs separate so the public charge can expose the label
  width of graphs with arbitrarily many isolated vertices.

* **D63 (2026-12-20). Share the shortcut state alias.** The local
  pairing proof and the heap proof originally declared the same
  `StoreWords.WordState` alias in separate imports. The heap proof
  now imports the local definition. The two frozen declaration
  hashes agreed. The X4s107 manifest drops the duplicate entry
  and retains all theorem statements unchanged. For exact replay
  use `ShortcutPipeline.reverseCompiled` so tied queue entries
  are read in the source insertion order.

* **D64 (2026-12-21). Install one concrete program.** The sparse
  front end, guards, hierarchy, numerical refinement, search and
  return verifier use independently checked regions. Their combined
  source charge includes input traversal and rejected paths.
  `WordFlow.Installed.certificate` applies to the same program on
  every graph and risk parameter. It receives a public magnitude
  reserve on its input and has polylogarithmic word width.
  `Algo/WordRAMFlow` is the entry point for this intermediate theorem.

* **D65 (2026-12-21). Lower the program to logarithmic words.**
  `MachineKit.Wide.extract` exposes the bounded natural run of a
  portable certificate. The register set, tape and work memory
  occupy separate ranges in a fixed-stride binary bank. Reads and
  writes cost linear work in the stride. Arithmetic costs polynomial
  work in that stride. The interpreter charges its metered countdown
  and entire input, including blank storage. Its fixed instruction
  table comes from the installed program, before choosing the risk
  parameter. `Algo/LogWordFlow` reads the actual halted output and
  proves the failure bound. The input and output representations are
  defined in `MaxFlow/Bridge/WideInput` and `WideSemantics`.

* **D66 (2026-12-21). Publish a standard Formalgo theorem.** Use
  `Formalgo.Algorithms.MaxFlow.Spec` for the independent definition
  of a directed capacitated network, its edge-list codec and the
  maximum-flow and minimum-cut conditions. The solver receives only
  this graph and a list of independent bits. The list length is
  `(m+1)*A*v^b`, where `v` is the public bit parameter and the constants
  depend on the requested risk. The length cannot depend on the
  connectivity of the input.
  Compiled input and output regions perform all conversions, including
  installing the instruction table and allocating the binary bank.
  The verifier sends one value, edge flows and original cut labels
  on success. Count exceptional tapes directly and expose both
  `SolvableWithin` and a simultaneous logarithmic word bound.

* **D67 (2026-12-21). General block flow.** Preserve the max-flow
  machine theorem. Use the shared `BlockInstance` and the existing IPM
  certificate, gradient and stage contracts. Keep mathematical existence
  separate from the work of finding a solution. See the
  [block guide](briefs/BlockStatus.md) for module boundaries and gaps.

* **D12 Honesty by construction (2026-12-19).** Every implementation (`Object`/`Method` in
  `Impl/`) is generic over an *opaque* scalar type `V` (no arithmetic instances) and asks the L0
  shape interface `OpRet V` for every scalar operation (`Spec/Ops`). Pure Lean code cannot do
  scalar arithmetic, so `Method.Within (opFee hCost)` is an honest count. Correctness is proved
  at `V = ℝ` after `Object.link exact` (exact replies carry their defining equations);
  `Within.link` transfers cost. Request/response types are generic in `V` (spec at `ℝ`).
  Agent-written definitions are listed in the task's `agent_defs` (value hash not checked;
  types and all theorem statements still frozen). TODO after A1a: make `Spec/SolverState`'s
  `Resp` generic in `V` the same way.

* **Manager checklist for cost statements (2026-12-20, after L3a issues ×2):** a generic cost
  bound (`Within`, quantified over arbitrary inputs) must charge the length of EVERY input list
  or array the method scans (incidence lists, group members, cut lists, rows, …), not only the
  ones that are bounded under the `Rep` hypothesis. Under `Rep` these sums become `O(n + m)`.
  **And every cost term must be near-linear as stated:** charge sums of actual sizes (e.g. cut
  volume `Σ_k Σ_{u∈C_k} deg u`), never products like `maxDegree × total size` (fixed in L3a/L3d,
  2026-12-20). Per-operation fees may use per-row maxima only when those are polylog.

## 2. Shared definitions written by the manager (frozen)

| File | Content |
|---|---|
| `Core/Scale.lean` | `PolyIn`, `InvPolyIn`, `PolylogIn`, `NearLinear` and closure lemmas. Scale `R ≥ 2`. |
| `Core/Precision.lean` | Record of precision exponents, its order, `max`. |
| `Core/Graph.lean` | `Digraph n m` (tail/head `Fin m → Fin n`), incidence `∂`, net inflow, cut boundary weight. |
| `Core/Problem.lean` | `BlockInstance` (graph, `ℓ<u`, demand `b`, `group : Fin m → Fin J`, `coeff > 0`, `block : Fin J → Fin K`, cost oracles), loads `z(f)`, `Feasible`, `cost`, `OPT`, scale `R`, curvature hypothesis reference. |
| `Core/Oracle.lean` | Cost-oracle interface: value and gradient at positive inputs, price `T`. |
| `Core/System.lean` | Paper §2: `X = (f,s,z)`, operator `A`, `b'`, multiplicities `k_i`, `ν = 3m`, `G`, `ψ`, residual `e = ∇ψ − Aᵀy`, weighted residual, `J`. |

## 3. Module map

Difficulty: S = small, M = medium, H = hard. "Paper" cites the section.
Every module lives in `AlgoFramework/BlockFlow/<Path>.lean`, namespace
`BlockFlow.<Path>`. A wave may start once its dependencies are frozen.
Proofs may start before upstream proofs are finished.

### G: generic math and graph tools (no flow-IPM knowledge; reusable)

| Id | Path | Contract (informal; exact statement frozen in file) | Deps | Diff |
|---|---|---|---|---|
| G1 | `Gen/Breg.lean` | Paper §4 H, Φ, Bregman D. `H` odd, piecewise linear, `H(2^j−1)=j`. `Φ' = H`. Eq. (7): lower bound `D(x,y) ≥ ‖x−y‖²/(2(1+max‖·‖))`. Inverse perturbation `‖H⁻¹(H y + l) − y‖ ≤ 2(1+‖y‖)‖l‖` for `‖l‖ ≤ 1/4`. Scalar facts `\|x\|/2−1 ≤ D(0,x) ≤ 2\|x\|`, `D ≤ ‖x−y‖²/2`. Three-point identity for D. | Scale | M |
| G1c | `Gen/BregCompute.lean` | Evaluate `H`, `H⁻¹` on 𝕜 by binary search over powers of two. `O(log R)` comparisons for inputs in `[−R^c, R^c]`. Work theorem. | G1 | S |
| G2 | `Gen/Barrier.lean` | `j(t)=t+1/t−2 ≥ 0`, `\|1−t\| ≤ j(t)+√j(t)`, relative coordinate bounds from `Σ k_i j(X_i/X*_i) ≤ Γ`, Cauchy–Schwarz forms used in paper L3.1 and L3.3. | — | S |
| G3 | `Gen/Curvature.lean` | Def `CurvatureBound L C` (D7). Paper L3.2: `‖x∘∇C(x)‖₁ ≤ 5L·C(x)` and `‖x∘(∇C(x)−∇C(v))‖₁ ≤ K(L√(C(x)D_C(x,v)) + L·D_C(x,v))`, plus `max_{\|t\|≤1/(4L)} g(t) ≤ 3g(0)`. Linear costs satisfy it with `L=1`. | — | M |
| G4 | `Gen/AffineCenter.lean` | Generic barrier minimization on an affine slice: strictly convex `ψ = G − Σ k_i log X_i` on `{AX=b', X>0}` with bounded feasible set and a positive feasible point has a unique minimizer and multipliers `∇ψ(X*) = Aᵀy*`. Includes the variational inequality of paper L2.1. | — | H |
| G5 | `Gen/CutCoords.lean` | **Our proof** of static cut coordinates from a congestion approximator, by LP duality and level sets (≈ [Wic26 App. A.2]). In: connected weighted undirected graph and a cut family `𝒞` with the approximator guarantee `optH(d) ≤ q·max_{C∈𝒞}\|d(C)\|/w(∂C)`. Out: every potential `P = c·1 + Σ_i (y_i/W_i)1_{S_i}` with `Σ\|y_i\| ≤ q·Σ_e w_e\|P_u−P_v\|`. Pure math, existence only. | Graph | M |
| G6 | `Gen/BinaryRounding.lean` | Dyadic flow with denominator `2^j`, integral bounds, integral net inflows and integral costs ⇒ integral feasible flow, same net inflows, no larger cost. `j` rounds of Euler-tour cycle flipping, `O(m)` each. Algorithm and work theorem. | Graph | M |
| G7 | `Gen/ForestRouting.lean` | Maximum spanning forest (Kruskal + union-find, or a framework heap), then route a zero-sum-per-component demand exactly on the forest. Bound: each forest-edge change ≤ (sum of fundamental-cut corrections). Algorithm and work. | Graph | M |
| G8 | `Gen/Bisection.lean` | Monotone bisection on an ordered field to tolerance in `O(log(range/tol))` steps. Also the integer ceiling and `⌈log2⌉` by doubling and comparison. Reuses `Engine/Library/BitLength`, `Division` where possible. | Scale | S |
| G9 | `Gen/FairBranch.lean` | Take a branch of rational/field probability `p` with fair bits: interval halving, abort after `t` bits, failure `≤ 2^{-t}`. The law is exact on the non-abort event. | `Engine.Randomized` | S |

### R: randomized block-coordinate solver for a regularized saddle system (no flows)

Abstract data, called `SaddleSystem`: price index `Fin p`, blocks
`i : Fin q` with dimension `d_i ≤ k`, matrix `M` with absolute column sums
`≤ 1` and row sparsity `s`, vector `g`, block-separable monotone `F`
(`F_i` depends only on `r_i`, and is the gradient of a convex function on
an open convex domain `Dom_i`), and parameter `µ ∈ (0,1]`. The system is
paper Eq. (5): `g + Mᵀr + µH(v) = 0`, `F(r) − Mv + µH(r) = 0`.

| Id | Path | Contract | Deps | Diff |
|---|---|---|---|---|
| R1 | `Rbcd/System.lean` | Defs: `SaddleSystem`, solution, residuals, rates `P_j`, `R_i` (paper §5), prediction `v̂_j`, one exact step (price step / block step with correction), Lyapunov `E`. Existence and uniqueness of the solution (paper §4 "Eliminating v…"). | G1 | M |
| R2 | `Rbcd/OneStep.lean` | Paper L5.2: from any state with `E` finite, exact local solves give `E[E⁺] ≤ (1 − µ/W₀)E`, with the inexact variant `+ ρ`. Pure probability over the explicit sampling law. | R1, G1 | H |
| R3 | `Rbcd/Sampler.lean` | Paper L5.3 "Sampling": three-leaf-type tree over `Engine/Library/MassTree` and G9. Block `i` is drawn with probability exactly `R_i/B'`, plus a dummy leaf. Updates in `O(polylog)` per price step and `Õ(k)` per block step. | R1, G9 | M |
| R4 | `Rbcd/LocalSolve.lean` | **Interface** `LocalSolver`: given block `i`, state and tolerance `ω`, returns `r_i'` with residual of paper Eq. (6) `≤ ω`, within price `cost(k, T, log(1/ω))`. Lemma: an `ω`-inexact step is within `poly·ω` of the exact step (strong monotonicity). | R1 | M |
| R4a | `Rbcd/Bisect1D.lean` | `LocalSolver` instance for `d_i = 1` by G8 bisection. **Max-flow path.** | R4, G8 | S |
| R4b | `Rbcd/Ellipsoid.lean` | `LocalSolver` instance for `2 ≤ d_i ≤ k`, central-cut ellipsoid (paper §5.2). Not used by the max-flow theorem (all blocks are singletons there); required for the general block-convex theorem. | R4 | H |
| R5 | `Rbcd/Stopping.lean` | Paper L5.3 "Stopping": cutoff `B`, horizon `K`, Markov ⇒ trial succeeds w.p. `≥ 1/2`, `O(log R)` repetitions, final residual check. Uses `Engine/StoppedDrift`, `Decay`. | R2 | M |
| R6 | `Rbcd/Solver.lean` | Assembly. `Kernel.Randomized` solver for Eq. (5) to residual `µ/R²`, work `Õ(m·k·cost/µ)` given size hypotheses (`‖g‖₁+‖F(0)‖₁`, `E₀`, solution norm `≤ S`), polynomial local smoothness hypotheses (as explicit fields, discharged by P6) and a `LocalSolver`. | R3–R5 | M |

### P: the paper's interior-point layer for block-convex flow (generic)

| Id | Path | Contract | Deps | Diff |
|---|---|---|---|---|
| P1 | `Ipm/Certificate.lean` | Paper §1.1: `dual(p) ≤ OPT` and the certificate value `𝒞 ≤ dual(p)`. Lower-bound shift preserves everything. Computing `𝒞` is `O(m)` + oracle calls. | Problem | S |
| P2 | `Ipm/Center.lean` | Paper L2.1 for `System`: instance of G4. Center exists, is unique and has prices `y*`. `G(X*) + Σk_i Z_i/X*_i ≤ G(Z) + ν`. Coordinate bounds from it. | G4, System | M |
| P3 | `Ipm/Progress.lean` | `J` identity (paper §2) and its consequences: relative closeness, the polynomial bounds when `J = O(m)`. | G2, G3, System | S |
| P4 | `Ipm/Trim.lean` | Paper L3.1: per-group `λ` by bisection with `2z ≤ q ≤ 3z`. `J` grows by `O(Γ)`, residual by `O(√(mΓ))`, `G` does not increase. Algorithm `Õ(m)`. | P3, G8 | H |
| P5 | `Ipm/MoveSize.lean` | Paper L3.3: `‖W⁻¹(X*−X)‖₁ = O(√(mΓ))`, `‖WAᵀ(y*−y)‖₁ = O(L√(mΓ/ε))`. | P3, G3 | M |
| P6 | `Ipm/Smoothness.lean` | Paper §5.2 "Size of local solutions" and "Local smoothness": polynomial bounds on local minimizers and the Eq. (5) solution, and local Lipschitz gradients on inverse-poly balls. Supplies R6's smoothness fields. | G3, P2 | H |
| P7 | `Ipm/PriceRep.lean` | Paper L4.1: build `Q` with `M = WAᵀQ` (column sums ≤ 1, polylog row sparsity) and Eq. (4) with `β = polylog`, from (i) edge splitting (balance + capacity → graph balances), (ii) a `CutRepresentation` provider for graph rows, (iii) load-price columns `1/(4z_j)` using `Pf ≤ 3z`. Also integer weight rounding (distortion ×2). | G5, I1 | M |
| P8 | `Ipm/Refine.lean` | Paper L2.2 (whole proof of §4): choose `h`, `α`, `µ`. Map an approximate solution of Eq. (5) to `X'`, `y'` with `J ≤ Γ/2`, residual `≤ √m·Γ/2`, `G(X') ≤ 200m/ε`. Composes P4 → P7 → R6. | P4–P7, R6 | H |
| P9 | `Ipm/Balance.lean` | Paper §6 "Exact balance": `f̃ = u f/(f+s)`, route `b − ∂ᵀf̃` on a max spanning forest (G7). Strict feasibility for `ξ ≤` explicit bound. Exact rational arithmetic. | G7, P3 | M |
| P10 | `Ipm/Stages.lean` | Paper §6: initial point, `c`-halving and `τ`-doubling stage transitions, preservation of L2.2 hypotheses, precision `J ≤ ξ²` ⇒ price error, final certificate gap `≤ ν/τ + δ/8`, stopping rule Eq. (8). | P1, P2, P3, P8 | H |
| P11 | `Ipm/Theorem.lean` | Paper Thm 1.1 in the Phase A model, assembled: `Kernel.Randomized`, failure `≤ R^{-c}`, work `Õ(m L k²(k+T)/√ε)`, generic over `LocalSolver` and `CutRepresentation`. | all P, R | M |

### I: interfaces with replaceable providers

| Id | Path | Contract | Diff |
|---|---|---|---|
| I1 | `Iface/Congestion.lean` | **Interface** `CongestionApproximator`: randomized construction on a connected graph with integral weights of total `W`. Laminar-or-not cut family, `≤ polylog` sets per vertex, guarantee of G5's hypothesis w.p. `≥ 3/4`, work `Õ(m)`. Amplification by union of `O(log R)` calls (our proof). The only external result. | M |
| I1t | `Iface/TreeApprox.lean` | Baseline provider: max-spanning-tree fundamental cuts. Deterministic, `q ≤ m`, sets per vertex `≤ n`. Polynomial, *not* near-linear. Proves the pipeline end to end. | M |
| I1n | `Iface/NearLinearApprox.lean` | Near-linear congestion-approximator construction (polylog quality, polylog cuts per vertex, Õ(m) time). **IN SCOPE (user, 2026-12-20): nothing may be left out.** Construction to be chosen and decomposed (see §3C). | H+ |
| I2 | `Iface/CutRep.lean` | `CutRepresentation` = output shape of G5 with lists, built from any I1 provider (G5 + amplification + crossing lists). | M |

### F: max flow instantiation

| Id | Path | Contract | Deps | Diff |
|---|---|---|---|---|
| F0 | `MaxFlow/Statement.lean` | Final public statement (manager-written, frozen): integral max flow on `Digraph` with `ℕ` capacities, `s ≠ t`, Las Vegas, work `≤ C·m·log^c(m·U+2)`, failure `≤ m^{-c'}`, conditional on an I1 provider with near-linear work. Unconditional polynomial corollary via I1t. | Graph | S |
| F1 | `MaxFlow/Reduction.lean` | Given `F`, build a block instance: original edges in a zero-cost group, a bypass `s→t` and auxiliary imbalance edges with linear cost 1, strictly interior `f⁰`. `OPT = 0` iff max flow `≥ F`. Integral data ⇒ `OPT ∈ {0} ∪ [1,∞)`. `R = poly(m U)`. Projection back to `G`. | Problem | M |
| F2 | `MaxFlow/Search.lean` | Binary search on `F ∈ [0, mU]` with P11 at `ε = 1`, `δ = 1/4`. Exact value `F*`, and for `F*` a flow with aux+bypass usage `≤ δ`. | F1, P11 | S |
| F3 | `MaxFlow/Integral.lean` | Remove the residual aux usage on the forest (P9), then G6 with cost `−1` on a merged return arc ⇒ integral flow of value `F*`. | P9, G6 | M |
| F4 | `MaxFlow/Theorem.lean` | Proves F0 from F1–F3, P11 and the work arithmetic. | all F | S |

### Reuse from the old `min-cost-flow` branch (pre-framework; mathematics only)

Copied read-only (as `.lean.txt`, not built) into `briefs/legacy/`. Give them to agents
via `context_files` and ask for a **port** onto our definitions. Their code and machine
layers are not reusable. Map:

| Old file | Use for | What it has |
|---|---|---|
| `Math/Rounding` (+ `Math/Scaling`) | G6, F1, F3 | dyadic circulation rounding by odd-edge cycle cancellation (0 sorry); integral circulation from a cost `< −OPT+1` on a dummy-star network |
| `NearLinearSPDHG/Duality` | P7, F1, P10, G2 | `splitReduction` (edge splitting) + equivalence; `starAugment`/`starInitCapFlow` (interior start); `tau_doubling_exact/inexact`; `ratio_bounds_of_sym_le_tenth` |
| `NearLinearSPDHG/OuterRounding` | P9, P10 | τ-doubling schedule, primal feasibility recovery, integral rounding |
| `NearLinearSPDHG/DetLaminarExist`, `DetTreePrecond` (not copied yet) | I1, I1t | existence of polylog well-linked laminar cut-trees; tree preconditioner (existence only) |

## 3B. Layered architecture (D11): every algorithmic piece lives in exactly one layer

The math layer (M) is the 48 proved modules: statements about values. They never mention cost,
providers or machines. Algorithm-shaped `def`s there (`bisect`, `searchMax`, `sampledStep`,
`blockProcess`, `attempt`) are **specifications**. Cost claims are made only in layers A/W/P,
through framework interfaces. Hand-rolled cost is forbidden.

| Layer | Contents | Framework interface | Dir |
|---|---|---|---|
| M  math | value lemmas (done) | none | Core Gen Ipm Rbcd Iface MaxFlow |
| S  service contracts | question type + reply subtype carrying exactly the facts the client uses | `Method` reply types `R : Q → Type`, `Candidate`/`Verdict` | `Spec/` |
| A  client algorithms | programs written against S, correct for EVERY admissible reply | `Method.Ensures/Solves`, `Dynamics.Correct/Tracks/Duration`, `Process` + `Law` (randomness), `Correct.nest`, `Almost.bind` | `Algo/` |
| W  work | per-call fees + loop durations → total charged operations | `Method.Within`, `Dynamics.Bounded`, `Duration.amortize`, `Records`/`Counted` | inside `Algo/` |
| P  providers | concrete implementations of each S contract with prices (and private state/credit) | `Provider`, `Pricing` (`Provider.fixed`), `Protocol`/`Object` for persistent structures | `Impl/` |
| B  machine | compiled machine theorem | `compile_method`/`build_all` | deferred: needs framework backends (Real RAM currently compiles only tiny scalar expressions); NOT our work |

**Services (S).**
* S1 `Spec/LocalStep`: one block's local problem → a response within relative tolerance `η` of
  the exact block response (R4/P6b notions). Provider: bisection (P6b brackets + step counts).
* S2 `Spec/CutOracle`: congestion-approximator queries (the I1 contract, as used by P7/G5).
  Provider: near-linear construction I1n (IN SCOPE, §3C); tree baseline I1t only as a pipeline test.
* S3 `Spec/Round`: dyadic flow → integral flow, same balances, within bounds, cost not larger
  (contract = G6 theorem). Provider: Euler-tour rounding (G6 math).
* Randomness is NOT a service: draws are the `Process` alphabet `Ω` with a `Law`.
  Sampling data structures (O(log) per update) are provider-side state for the block process.

**Clients (A), each proved for all admissible replies:**
* A1 `Algo/Solver`: block `Process` with any `resp` meeting S1 (needs M-task **R5i**: drift and
  trial tail with inexact responses), stopped trials + retries (R5c/R6), residual extraction
  (R6a). Contract: an approximate saddle solution at the accuracy Lemma 2.2 consumes; failure
  probability ≤ q. Work: steps per trial (Process.path fees) × per-step charge.
* A2 `Algo/Refine`: one refinement step (trim, saddle system, A1, update). Contract: Lemma 2.2's
  conclusion (P8/P8d).
* A3 `Algo/Ipm`: outer `Dynamics` over IPM states; invariant via `Tracks` (J ≤ Γ, stage data),
  exit via certificate (P1/P10e), step count via `Duration`; nests A2 by `Correct.nest`.
* A4 `Algo/MaxFlow`: decision (A3 + exact balance P9 + S3 rounding, certificate otherwise) and
  the value search (F2 math) as a `Method`; failure probability by union bound.

**The tower (each level proved only against the contracts of the level below; pure Lean
computation inside a `Method`/`Object` is NOT charged by the framework, so every operation
whose cost matters is an `ask` to a priced service):**

| Level | Piece | Interface | Price |
|---|---|---|---|
| L0 | scalar ops on `V` (`+ − × ÷`, compare), each a reply subtype `{z // z = a*b}` etc. (pattern: `Applications/PortableMethod`) | `Method` services, `Provider.stateless … .event 1` | 1 |
| L0 | `H`, `H⁻¹` evaluation (G1c kernels), cost-function oracle `F` (linear costs: O(1)) | services | O(log R), O(1) |
| L1 | weighted sampler: abstract state = weights; ops `set i x`, `draw u` (threshold index) | `Protocol` spec; sum-tree `Object` over L0 `Realizes` it | O(log n) |
| L1 | sparse incidence caches (`Mᵀr`, rates) | reuse `Applications/Incidence` over L0 | O(touch) |
| L2 | solver state: abstract state `(r, v)`; ops `option u`, `price j`, `blockData i`, `block i r'`, `read` — replies/successors exactly `sampledStep`/`priceStep`/`blockStep` | `Protocol` spec (S4); `Object` over L1+L0 `Realizes` it | O(touch·log) per op |
| L2 | local step (S1): block data → `ω`-inexact response | `Method` over L0 + F (bisection, R4/P6b) | O(log(R/ω)) per 1-D block |
| L3 | A1 solver trial: loop of draws over L2; randomness via `OpenIteration.sample` → `Process` = `blockProcess resp'`; tail bound R5i; retries R6 | `OpenIteration`, `Process`, `Law` | K·(op price) |
| L4 | A2 refine, A3 IPM (`Dynamics` + `Correct.nest`), A4 max flow (`Method`), S2 cut oracle, S3 rounding | as above | Õ(m) total |

Highest-risk piece first (as the framework's scope note recommends: "one sparse update, its
cached implementation and its cost agree"): **L2 solver state**, then L1 sampler, then L3.

**Order:** S1–S3 + R5i statements → A1 → A2 → A3 → A4 (each: contract-level correctness, then W
work) → providers P (bisection, tree oracle, rounding, sampling structure; sparse caches reuse
`Applications/Incidence.lean`). Before each A/P module, the manager reads the relevant
framework example (`Applications/NestedEstimates`, `OracleDescent`, `PortableMethod`,
`Incidence`, `Engine/RandomDynamics`) and puts it in the brief.

## 3C. I1: the congestion approximator (D14)

Target: randomized Õ(m) construction of a cut family, polylog cuts per vertex, polylog quality
(routability form), success w.h.p. Construction: Li–Rao–Wang 2025 bottom-up (source LaTeX
downloaded; §3–4 saved in `briefs/sources/LRW25_sec3_4.tex.txt`), chosen because its inner flow
calls use the levels already built as the approximator (no recursion on other solvers).

| Id | Module | Content |
|---|---|---|
| X1 | `Approx/Hierarchy.lean` (defs) + `HierRefine` (X1a, Cl. 4.3–4.4), `FlowFacts` (X0, subflow/truncation = Subcl. 4.9/4.11 general), `HierPush` (X1b, Subcl. 4.10), `HierBalance` (X1c, Cl. 4.8), `HierStep` (X1d, Lem. 4.6), `HierMain` (X1e, Lem. 4.7/4.5/4.2, Thm 4.1, bridge to G5) | One-shot X1 failed ($0.15, little progress) → split per lemma. X0, X1a running. |
| X2 | `Approx/AuxGraph.lean` (statement written, waits on X1e) | LRW Def 5.3 auxiliary graph `G[A,γ,s,t]`, Fact 5.4, Lemma 5.5 (pseudo ⇒ true approximator for H). Math. |
| X3 | `Approx/Fair/*` | D26 supersedes D15. Use fixed-capacity cut constraints and a residual fair-cut iteration. See `briefs/notes/X3.md`. |
| X4 | `Approx/CutMatching*.lean` (C-X4, manager) | LRW Thm 5.11 (App. A). Decomposition: **X4a** flow matrices (A-commodity routability with congestion; composition with matching flows; row sums preserved); **X4b** Lemma `set-R` (charging argument: δ_{G[A]}R_t ≤ φ d(R_t) + φ d(A)/(6T), d(R_t) ≤ 0.6 d(A)); **X4c** Lemma A.2 small potential ⇒ mixing (Claims `sum-Ft`, `sum-Ft-2`) — design notes: split (i) entrywise closeness |F(u,v) − d(u)μ(v)| ≤ θ from ψ ≤ ζ (d ≥ 1) and (ii) mixing with congestion 4T/φ + 1 given closeness θ small enough that the leftover demand is ≤ 1/n² per vertex; (ii)'s last step needs G connected with capacities ≥ 1 (route the leftover on a spanning tree); also the cut-flow inequality Σ_{u∈A_t, v∈R} F(u,v) ≤ (T/φ) δ_{G[A]} R from routability; **X4e fix:** `round_cut` bounds only the new removal d(S_t ∩ A_{t−1}); the assembly feeds X4b with
  S'_t := S_t ∩ A_{t−1} (same unions R_t). **Assembly caveat (X4c):** `fm_mixes` needs `G` connected with all capacities ≥ 1; instantiate it
  on the induced subgraph of the support component as its own `Digraph` (re-indexed), not with
  `indCap` (zero capacities). Weights: pad `d` with 1 outside the commodity set `{v ∈ A : d v > 0}`
  (integral capacities give d ≥ 1 on it). **X4d** partition step (RST14 Lemma 3.3, deterministic given the projection); **X4e** fair-cut call ⇒ S_t, f_t properties (uses X5a, X2, trim_star-style (⋆)); **X4f** matching from f_t and flow-matrix update; **X4g** expected potential drop Ω(ψ/log n) with discrete projections (D18; KRV Lemma 3.4 replaced by sign-vector second moment + Hoeffding) and the T-round assembly with failure probability. |
| X5 | `Approx/Trimming.lean` | LRW Thm 5.12 (App. B). |
| X6 | `Approx/Level.lean` | LRW §5.4 clustering recursion: one new level satisfying the Thm 4.1 invariants w.h.p. (Thm 5.1, Claims 5.13–5.17). |
| X7 | `Approx/Build.lean` | L = O(log nW) levels (Claim 5.2), the cut family, cuts per vertex ≤ L, total cost Õ(m), failure probability. Implementations under D12. |



* **Wave 0 (manager):** `Core/*`, frozen statements for G1–G9, R1, I1, F0.
* **Wave 1 (parallel, independent):** G1, G1c, G2, G3, G5, G6, G7, G8, G9,
  P1, I1t, F1. None of them needs the IPM.
* **Wave 2:** G4, R1, R3, R4/R4a, P2, P3, I2.
* **Wave 3:** R2, R5, P4, P5, P6, P7, P9.
* **Wave 4:** R6, P8, P10, F2, F3.
* **Wave 5:** P11, F4, I1n (near-linear congestion approximator, §3C), Phase B; R4b for the general block-convex theorem.

Critical path: G4 → P2 → P6 → R6 → P8 → P10 → P11. Start G4 and draft P6
early; they are the analytic risks.

## 5. Task protocol

Each task is one module, with exactly one owner at a time.

1. **Statement stage.** The manager writes, or an agent drafts from this
   plan, the module's definitions and theorem statements with `sorry`
   proofs. The manager reviews against the paper and the downstream needs
   in this plan. Check quantifier order, uniform exponents (D5) and that
   hypotheses are exactly what callers can supply. Then the manager
   **freezes** it: the declaration headers are recorded in
   `BlockFlow/frozen/<Id>.txt` by `tools/freeze.py`.
2. **Proof stage.** A DeepSeek agent fills the proofs. It may add private
   helper lemmas in the same file, or in `<Path>/Aux*.lean`. It may not
   change frozen headers.
3. **Acceptance** (`tools/check.py <Id>`): the module builds; frozen
   headers are byte-identical; no `sorry`, `admit`, `axiom`, `native_decide`
   or `implemented_by`; `#print axioms` on every frozen theorem shows only
   `propext`, `Classical.choice`, `Quot.sound`; and D8 cost review for
   algorithm modules.
4. **Statement issues.** If an agent believes a frozen statement is false
   or unprovable, it stops and writes `BlockFlow/issues/<Id>.md` with a
   counterexample or the reason. The manager revises and re-freezes, and
   records the change in the decision log.

5. **Framework issues.** If the AlgoFramework lacks something or misbehaves, the
   agent writes `BlockFlow/issues/<Id>-framework.md` (with a minimal example) and
   works around it if that is cheap. The manager then dispatches a framework task
   (`FW<k>`) whose allowed paths are inside `AlgoFramework/Engine/...`. It must keep
   `lake build AlgoFramework` and existing users building. Framework changes are
   reviewed with extra care, because they are shared by everything.
6. **Briefs are minimal** (D10, superseding the earlier rich-brief rule). They
   contain the task file with its sketches, `briefs/common.md`, and only the
   framework files named in `context_files`. Recurring problems seen in
   transcripts go into `briefs/common.md`.

## 6. Harness

* **Agent.** OpenCode v2.6.4 (`~/.local/bin/opencode`), provider DeepSeek
  (key from `DEEPSEEK_API_KEY`, never committed), model chosen at launch.
  Non-interactive: `opencode run --auto --format json --model deepseek/<m>`.
* **Tools for the agent.** `lean-lsp-mcp` 0.33 (pipx) as a local MCP;
  the `lean4-skills` instruction pack (its `prove`/`autoprove` workflows
  keep headers immutable); `rg`. The Lean feedback that counts is `lake build`
  and `lake env lean` (OpenCode's own LSP timeouts are unreliable for Lean).
* **Isolation.** One git worktree per task under `../formalgo-wt/<Id>`,
  with `.lake` copied by reflink. Permissions: edits only inside the
  module's own paths. The task brief has: this plan's row, the frozen
  file, the relevant paper section text, the framework guides it should use,
  and the protocol in §5.
* **Dispatcher** `tools/dispatch.py`: create worktree → write brief →
  run OpenCode with a step/time budget → run `check.py` → on pass, the
  manager reviews and merges into `near-linear-flow`; on fail, retry
  with diagnostics up to N times, then escalate to the manager.
* **Logs.** `BlockFlow/runs/<Id>/<attempt>/` (gitignored): brief,
  transcript JSON, check output.

### 6.1 Operating the harness (all from the repository root)

```
python3 AlgoFramework/BlockFlow/tools/bf.py status
python3 AlgoFramework/BlockFlow/tools/bf.py freeze <Id>      # after reviewing statements
DEEPSEEK_API_KEY=... python3 AlgoFramework/BlockFlow/tools/bf.py run <Id> \
    [--model deepseek/deepseek-v4-pro] [--attempts 3] [--minutes 90]
python3 AlgoFramework/BlockFlow/tools/bf.py check <Id> [--wt ../formalgo-wt/<Id>]
python3 AlgoFramework/BlockFlow/tools/bf.py merge <Id>       # copy accepted files back
```

* Tasks: `tools/tasks.json` (`title`, `stage` = statement|proof, `modules`,
  `allowed` globs, `paper`, `guides`). Extra per-task brief: `briefs/<Id>.md`.
  Brief template: `tools/brief_template.md`. Paper text: `briefs/paper.txt`.
* Freezing: `tools/Sig.lean` imports the built module and prints, per
  declaration, a hash of the type (and of the value for non-theorems) and its
  transitive axioms. `frozen/<Id>.tsv` stores them. The check compares hashes,
  so it does not depend on source text. Tested: it catches changed statements,
  `sorryAx`, edits outside allowed paths.
* Worktrees: `../formalgo-wt/<Id>`, detached at `HEAD`, `.lake` copied by reflink
  (btrfs), the manager's uncommitted `BlockFlow/` tree and `lakefile.toml`
  synced in with a digest snapshot (`.bf-synced`). OpenCode config
  (`opencode.json`) is generated per task with edit permission only on allowed
  paths; `lean-lsp` MCP is verified connected. The lean4 skill is installed at
  `~/.config/opencode/skills/lean4` (full pack at `~/.local/share/lean4-skills`).
* Model: **`deepseek/deepseek-flash#low` (V4.1 Flash 1214, low reasoning effort) by default** ($0.15 in,
  $0.60 out, $0.003 cached per M tokens). Do **not** use `deepseek-v4-pro`: it is
  older, worse than V4.1 Flash, and about 4× more expensive (user, 2026-12-18).
  Default: 2 attempts.
* After a PASS, the manager reviews the diff (D8 cost honesty, faithfulness),
  then runs `merge` and re-freezes downstream if needed.

## 7. Risks

1. **Polynomial bookkeeping explosion.** Mitigated by D5/D6 and `Core/Scale`
   closure lemmas. Agents must not invent explicit exponents unless asked.
2. **Paper gaps.** The paper is terse at L2.2, §5.2 smoothness and §6
   precision. Expect statement issues at P6, P8 and P10. Budget a review
   round for each.
3. **G4 in Mathlib.** Lagrange multipliers on affine constraints may need
   a hand proof (orthogonal complement of `ker A`).
4. **Cost honesty in Phase A.** D8 review until Phase B compiles it.
5. **The near-linear congestion approximator (I1n)** is a large separate
   project. The headline theorem is conditional on I1 until it is done.
   This is stated openly in F0.

## 7.1 Status (update as work proceeds)

**2026-12-21. Main plan: [WORD_RAM_PLAN.md](WORD_RAM_PLAN.md) (D73).** The word RAM
is the only machine target, for the general theorem and every application.
- **Route:** generalize the checked max-flow finite machine in place (`LinearProblem`
  becomes `Problem`). The selected-block step becomes a compiled `tightSolveM`, and
  costs come through one evaluator contract.
- **New mathematics:** verified on paper against the Lean definitions (§6b) before any freeze.
- **Older status entries below** are history. Where Completion, Delivery or Resume
  conflict with the main plan, the main plan wins.

**2026-12-22 UTC. Shared completion plan.** See [Completion](briefs/Completion.md)
for the release criteria, reuse map and review procedure. The
[board](TASKS.md) separates the numerical transition, projected trial,
hierarchy, evaluator, stage assembly, encodings and applications.
BCF167–175 and BCF178 cover the quantized hierarchy, bounded tape
window, graph cost and compiled represented circuit evaluator, plus
sampler construction. The general integer sampler contract is BCF176.
The public arithmetic results, compiled fragments and end-to-end
max-flow theorem have different scopes. See [BlockStatus](briefs/BlockStatus.md).

**2026-12-21. General block flow.** [Public theorem](../../Formalgo/Algorithms/BlockConvexFlow/Statement.lean)
and [application guide](briefs/BlockStatus.md). BCF1–149 cover the output law,
Boolean tapes, balanced exits, adaptive hierarchy and numerical retries.
`blockConvexFlowInNearLinearWork` combines random bits and all field
requests from startup through certification. `blockConvexFlowProgram`
also allows empty blocks. The power, edge and circuit applications
have public arithmetic programs. `nativeCircuitObjective` evaluates
a whole family of cost circuits and the gradient in real RAM memory.
The native scalar service dispatches all nine operations. Its summed
instruction bound applies to every tape. The circuit price checker
has standard output and halting proofs. The full RAM bound remains open.
Run `lake build Formalgo.Algorithms.BlockConvexFlow.Checks BlockFlow.Block.Checks MachineTests.PublicMaxFlow`.

**2026-12-21. Public max-flow theorem on ordinary inputs.**
Start at [Statement.lean](../../Formalgo/Algorithms/MaxFlow/Statement.lean)
and [Spec.lean](../../Formalgo/Algorithms/MaxFlow/Spec.lean). The
[public program](MaxFlow/Public/Pipeline.lean) performs the input and
output conversions on the TD word RAM. See the
[machine guide](briefs/MachineStatus.md) for the proof route, exact
tape budget, risk statement and regression commands.

**2026-12-21. Intermediate theorem for a prepared interpreter state.**
Start at [`BlockFlow.MaxFlow.log_word_ram_flow`](Algo/LogWordFlow.lean)
and its [machine specification](MaxFlow/Bridge/WideSemantics.lean).
For each fixed risk exponent the logarithmic-word program runs in
`(m+1) * C * (Pack.labelBits P+1)^d` steps on every prescribed tape.
Its decoded answer is an integral maximum flow and matching minimum
cut or a rejection with probability at most `1/(m+1)^a`.
The [machine guide](briefs/MachineStatus.md) gives the encoding,
scope, theorem dependencies and build commands. The general
block-convex target, including R4b, remains separate.

### Historical milestones

**Progress on 2026-12-20.** See ARCHITECTURE and the board for current contracts.

* `Algo/ExactFlow` proves `Input.exactLaw_sound` and
  `Input.exactLaw_almost`. For arbitrary natural capacities, distinct
  terminals and m edges the law supplies an integral maximum flow and
  an equal minimum cut except with probability at most (m+1)⁻ᵃ. This
  is the mathematical model. It uses noncomputable choices and a ghost
  failure event for bad hierarchy samples.
* A3, P12 and I1d–e compose the linear IPM with fresh hierarchy calls
  and a strict margin. A4c–h add reduction, cached threshold search,
  residual reachability and input normalization (D27).
* X3, X4, X5r, X6 and X7 provide the fair pair, game, repair, level
  and hierarchy models. I1a–c supply the internal auxiliary requests
  from lower levels, discharging the conditional fair policies (D26).
* I1f–i bound response counts and the trim and saddle contributions
  across the search. The exponent 30 in `hierarchy_search_core_work`
  covers those two contributions only. Hierarchy construction, the
  remaining driver operations, verification and all storage and
  compilation costs need separate bounds.
* D29 extends the fee bound to the full scalar refinement.
  A3sz5–8 and A4i give the finite-grid exit margin, outward
  acceptance and dyadic recovery. G6e1–2 give the executable
  orientation and its correctness for even-net subgraphs.
* M1–M20 compile traversal tests, the exact one-group real trim,
  and the packed variable-group trim on word RAM with active-state
  time and word estimates. See `briefs/CompilerPilot.md`.
* A4j–n and M17 give the compiled checker and checked-output
  law (D30). M21–23 and A4o–t add flow-only verification with
  compiled residual traversal (D32). G6e3–6 supply integral recovery
  from a represented exit grid. G7b–j supply charged postorder
  discovery and integer subtree routing, plus Kruskal selection
  given a descending weight order.
* M25–30 prove the original trimmed driver invariant for a downward
  primal update on the B²⁴⁰ grid under the stated input rounding
  and linear-gradient hypotheses. M34–36 implement the signed dyadic
  regularizer maps. L3s3–10 give the indexed builder (D33).
* X4s7–16 close the sparse game model, including tape-by-tape
  agreement with the dense process, deterministic projection cuts,
  and service fees for projection replay and scalar selection.
* M37–41, M44 and A4u–z1 give compiled sparse graph packing and
  original-label answer recovery (D34). A compact flow proposal
  is required. The complete solver, whole-program finite precision
  and machine costs remain open.
* L3s11–12 connect represented solver frames to the refinement
  model tape by tape, including the law of the visible point arrays.
  G7k–n give the represented exit from numerator vectors (D35).
* M46–53 cover signed block response and finer primal grids (D36).
  The response theorem assumes the coefficient error bounds.
* X4s17–23 give the D12 decomposition and matching calculation from
  fair-flow data and indexed masks. X6p1–7 cover incident-graph
  transport, packed results, support transfer and the represented
  local cut list with its traversal charge (D37).
* A3c3, L3s13–17 and A4s1–14 give the represented controller, graph setup, grid
  exit, adaptive search and guarded solver (D38–39). See
  `Algo/BudgetedFlow` for `budgeted_flow`, `cappedM_sound` and
  `cappedM_within`. The scalar fee bound holds even on malformed
  tickets. Success uses an adaptive input model with real settings.
* M54–64 cover the compiled block solve, the guard and the rounded
  trial analysis. The local rounded response, price and sampler
  contracts still have to be maintained by actual solver memory.
  X4s24–26 transfer the game guarantee through the fair service.
  X6p8–15 cover the sparse per-parent work. X5s1 starts the
  represented repair computation.
* D40–44 give the current driver in `Algo/GatedFlow`.
  For fixed error exponent and scalar cost, `gated_flow` gives
  soundness on all replies, the success law under the specified
  services, and a request bound of
  `C*(m+1)*inputBits^31 + 7480*inputBits^3*(c+u)`.
  The variables c and u price a graph sample and a settings request.
  The word programs are in M65–90 alongside the finite solver work.
* X3s1–14 and X6p16–23 supply concrete fair providers for the
  represented level. `Impl/Level/PublicLevel` gives the exact-service
  success theorem for a valid prefix, and `PublicWork` bounds the
  scalar and bit bill for arbitrary replies. `StructuralBounds`
  accounts for the recursion's packing and label scans. Building
  the complete hierarchy and supplying it to the solver are separate.

* D46–49 supersede the remaining provider assumptions in the above
  service milestones. `Input.tape_flow` gives exact answers on success,
  rejection probability at most `1/(m+1)^a` and a common scalar request
  and tape bound `C*(m+1)*inputBits^d`. It assumes exact scalar evaluation
  for the probability claim. See [MachineStatus](briefs/MachineStatus.md)
  for the separate machine proofs and outstanding obligations.

* D50–53 give a measured graph builder and a finite solver kernel.
  `Impl.Finite.reduced_kernel` bounds rejection by `(1/4)^r` for
  `r` retries and implies refinement correctness on success.
  `reduced_bitCount` identifies its public tape allocation. This
  covers one prepared call under the sparse cut guarantee.

**Historical handoff (2026-12-19).**
* **ARCHITECTURE.md written (D21) — read it first; it is the stable reference.** Next work follows its
  §9 roadmap: D20 framework track in parallel with L6 model (IPM driver `Dynamics`), L9 model
  (cut-matching `Process`), L10 level math. Every new task obeys §8.
* **FIRST: D20 work plan steps 1–2** (feature inventory of our Methods vs. compiler adapters;
  pilot compile of `p4b_sumPhi`/`trimLamM`), then design the first compiler extension (route B:
  extend the framework's high-level compiler; never hand-write Access programs). Pure-math work
  continues in parallel.
* Board: ~120 tasks done (see TASKS.md). Spend so far ≈ $10 (deepseek-flash only).
* **IPM (C-A3):** the loop step is proved deterministically: A3b trim (IpmInv at Γ₀ ≤ 9m ↦ J ≤ 5Γ₀,
  wres ≤ 12√(m·5Γ₀)), A3c refine (↦ IpmInv at Γ₀/2, plus G ≤ 40m/ε), A3k stage starts (first stage,
  halve c, drop c, double τ ↦ IpmInv at Γ = 9m), A3e1/A3e2 exit balance and prices, A3e3 exit
  certificate (C(Pf̂) − 𝒞 ≤ ν/τ + δ/8), A3m center bounds and A3n (solver's accepted iterate →
  A3c's hypotheses, through the reindexing) are all DONE. **Next for C-A3:** the loop assembly A3f-loop (`Algo/Ipm.lean`): framework `Dynamics`
  (Tracks/Duration/Correct.nest) composing A2 `refineStepM` (its spec gives `solveVal`), the trim
  implementation P4b (`trimLamM`), A3b/A3c/A3k per step, stage schedule (halve c until cᵀX ≤ 1,
  drop c, double τ until the certificate test passes or τ ≥ 8m/δ), exit via A3e3; cost and union
  bound over all solver calls (`solveVal_none` with the per-attempt bound from P12a + P12b).
  Loop-supplied hypotheses of A3c/A3k/A3e3 to discharge there: center existence + KKT prices per
  stage (Center/P2), center cost ≤ 2ν+1 (phase 1, `center_G_le_start`) / ≤ 20m/ε (phase 2,
  `center_G_le_opt` + stopping rule), P ≤ 3z after trimming (P4b `trimLamM_spec`), the congestion
  guarantee of the cut family at the current point (I1/G5), R-bounds (A3m).
* **Claims at handoff:** none held by the manager (C-A3, C-P12, C-X4 released; C-X5 done = D19).
  Pick up from the notes here.
* **C-P12 (open):** P12b = discharge P12a's region hypotheses for the max-flow saddle
  system at an IPM state (solution size + margin, respFun bounds, Lipschitz constant); uses A3m.
* **Congestion approximator (C-X4/C-X5):** every per-round cut-matching lemma is proved (X4a–h,
  X4e2, X4g1–3, X5 `cmg_star`). D19: LRW trimming retired (two gaps), replaced by the per-round
  certificates (X4h). **Next:** C-X4 assembly = the T-round cut-matching algorithm as a framework
  `Method` over sign-vector draws (D18) calling the fair-cut oracle (C-X3), with potential
  decrease (X4g3) → small potential w.h.p. (Markov over T = O(log² nW) rounds) → mixing (X4c);
  then C-X6 one level (LRW §5.4 with D19: certificate flows instead of trimming; claims for
  mixing of (d + deg_∂R)|_{A∖R} and (⋄) for children), C-X7 hierarchy, C-X3 (fair cut via our
  max flow, D15) after C-A4.
* **C-A4 started (max-flow driver):** A4a `Gen/DyadicRound` (exact dyadic rounding of a strictly
  feasible real flow, forest repair) DONE; A4b `MaxFlow/Decide` (`decide_sound`: objective < 1/2
  ⇒ integral flow of value F, else no real flow — i.e. `SoundDec` for `searchMax`) DONE. Remaining for C-A4: the driver `Method` (search × IPM loop), margin θ
  for A4b from A3e1's strictness (0 < f̂ < cap with relative margin), and the work/failure bounds.
* **Critical path:** A3f-loop → C-A4 (max-flow driver: decision via P11 at ε = 1, δ = 1/4 + exact
  balance + rounding + `searchMax`) → C-X3 → cut-matching assembly → C-X6 → C-X7 → C-FIN.
* **Lessons (process):** build-gate every statement before freezing (a freeze on a non-building
  file silently does nothing); when changing a frozen statement whose proof is merged, sorry the
  proof on main, freeze, and give the agent its old proof in the worktree with a note (cheap
  reruns, ≈ $0.01–0.02); check LRW claims before freezing (several are false as stated: X4d
  partition, X4e d(S_t), trimming).


* (Pause over; resumed 2026-12-19 07:36.) **Former manager pause:** the user asked for light manager work only until about 2026-12-19 01:31 MST (manager usage limit; soft rule — some budget remains). Until then, prefer merging results and small fixes over new statements or sketches.


* **Proved (merged into the main checkout, check PASS), 26 modules:** C0, G1, G1c, G2, G3,
  G4, G5, G6, G7, G8, G9, G10, P1 (§1.1), P2 (L2.1), P3 (J), P4 (L3.1), P5 (L3.3), P7 (L4.1),
  P8b1 (§4 progress inequality), P8c (saddle construction), P9 (exact balance), R2 (L5.2),
  R4, F1 (max-flow reduction), F3a (integral recovery), I1t (tree baseline approximator),
  P8a (existence for Eq. (5)/(6)), P8ai (refinement system has a potential), P8b2 (moves to
  the center, J pairing), P8b3 (explicit progress bounds), P8b4 (new-point bounds, G
  expansion, price pairing), P8 (Lemma 2.2 explicit form). [32]
* **Also proved:** G11 (threshold selection), P8d (Lemma 2.2 arithmetic: J ≤ Γ/2), R5 (drift of
  the sampled method), G12 (stopped contraction), R5b (size bounds). [37]
* **Also proved:** R6a, R5c (one trial tail), P6a (F Lipschitz), P6b (1-D brackets). [41]
* **Also proved:** P10ab (start point, center cost bounds), P10c (exact-center stage changes). [43]
* **Proof stage running:** G13 (K draws = one uniform function, for retry), P10e (certificate gap
  ≤ ν/τ),
  P10d (precision transfer, LINEAR COSTS ONLY: J = barrier part, J ≤ ξ² ⇒ |X/U − 1| ≤ 2ξ,
  J(V,X) ≤ (1+4δ)J(V,U) + 8δν).
* **Next (manager):** R6 = repetition: a trial (Ω_trial = Fin K → Fin D, uniform) succeeds unless
  stopped or E ≥ ζ (R5c via G13); `Process.retry_none` gives failure q^t; on success R6a gives
  residuals ≤ η. Then P11 (Theorem 1.1 for linear costs: stages loop + union bound + certificate),
  F2 (binary search over F with P11 at ε = 1), F4 (final max-flow theorem).
* **Scope note (D10):** precision transfer for general convex costs (continuity of the Bregman
  part) is deferred to the block-convex result; the max-flow path only needs linear costs. Old note for P6b: (explicit
  1-D brackets for linear costs: a = min 0 ((B/(RQ')−1)/h), b = 2^(⌈Q⌉+1), Lipschitz
  1 + Bh/(R(1+ha)²); phi1 has this form when gC is constant).
* **P10 split (stages, §6):** P10ab (written); P10c = stage changes (halve c / drop c / double τ:
  new residual ≤ c·U/2 or ν, new J ≤ 2ν+1 or ν, G at most doubles), stated for exact centers;
  P10d = precision transfer (J ≤ ξ² ⇒ point/prices within poly·ξ of center ⇒ bounds change by
  ≤ 1); P10e = final certificate gap ≤ ν/τ + δ/8 after balance (P9) and P1; P10f = stopping (8).
* **Still to write:
  R6 assembly (trials + repetition + inexact solves), P10 (stages), P11, F2, F4.
* **Next:** R6 = from E ≤ ζ to residual ≤ η (Eq. (7): D lower bound ⇒ |r − r*|, |v − v*| small
  ⇒ residuals small via local Lipschitz of F — needs P6-type smoothness hypothesis), trial
  repetition (independent trials, success ≥ 1/2 each), and the inexact local solves (R4
  approx_close: error enters as ρ). Then P10 stages, P11, F2, F4.
* **Next R statements:** R5b = instantiate G12 for the block method: cutoff on Σ|r|+Σ|v|,
  lemmas (i) totalRate ≤ poly(cutoff) given a row-sum bound on M (needs hypothesis
  ∀ c, Σ_j |M c j| ≤ s — the system field col_sum alone does not bound rates), (ii) crossing ⇒
  lyap ≥ T (via D lower bound), (iii) ρ bound: lyap after any option ≤ poly(cutoff, solution
  norm); then R6 = small lyap ⇒ small residuals, plus repetition and the local-solve error.
* **R-layer plan (current):** each step draws x uniform on Fin D (D = 2^t fair bits), selects
  a price/block/idle by G11 thresholds on the current rates (`sampledStep`). R5 drift:
  E[E⁺] ≤ (1 − µ/B')E + (1/D)Σ_k(E_k + E). Next R5b: instantiate G10 over K steps with a cutoff
  (stop when Σ|r|+Σ|v| exceeds B) to get the probability of reaching E ≤ ζ; then R6 = residual
  ≤ η from E ≤ ζ (via D lower bound, Eq. (7)) and repetition.
* **Then:** P8d (parameter arithmetic: h ≈ √(Γ/m), α ≈ βL/√ε, µ = κ/(α⌈log R⌉³), η ≤ µ/R² ⇒
  J ≤ Γ/2, residual ≤ √mΓ/2, plus the G bound via G_expand + price_pairing_bound), R3/R5/R6
  (solver supplying η-approximate solutions with probability), P10 (stages), P11, F2, F4.
* **Next (manager):** P8 assembly = Lemma 2.2 itself: choose h, α, µ, η and combine P4 (trim),
  P8b2/P8b3/P8b4, P5, P7 into J ≤ Γ/2, residual ≤ √m Γ/2, G ≤ 200m/ε, given an approximate
  solution with residual η (the solver R6 supplies it).
* **Next (manager):** P8b3 = constants of Lemma 2.2 (J(X') ≤ Γ/2 from P8b1 + P8b2 + P5 + Phi_le
  with h ≈ √(Γ/m), α ≈ βL/√ε, µ = κ/(α⌈log R⌉³)); then residual/G bounds; then P8 assembly.
* **Remaining (manager writes statements):** R3 sampler; R5 stopping (instantiate G10);
  R6 solver assembly; P6 smoothness; P8a existence of Eq. (5)/(6) solutions; P8 refinement
  (L2.2); P10 stages (§6); P11 Theorem 1.1; I1/I1t/I2 congestion approximator interface,
  tree baseline and cut representation; F2 search; F3 integral rounding; F4 final;
  algorithms with honest work bounds: G6b, G7b, P4b, plus the Phase A kernel for the whole
  method (largest remaining engineering item).
* **Frozen without proofs:** R1 (definitions only).
* **Design notes for the R layer:** R1 is definitions only. Existence of solutions of
  Eq. (5) and Eq. (6) is a P-layer obligation (new task **P8a**: existence for the
  concrete system, paper §4 "Eliminating v…" and §5.2 "Size of local solutions").
  R2 states Lemma 5.2 deterministically:
  `Σ P_j E(price j) + Σ R_i E(block i) ≤ (W₀ − µ) E`.
* **Next to write (manager):** R3 (sampler), R4/R4a (local solver interface + 1-D
  bisection), R5 (stopping/probability), P4 (trim), P5 (move size), P7 (price
  representation), G6b/G7b (algorithms on framework constructs).
* **Spend:** about $2.9 total (about $1.6 of it wasted on V4 Pro before D10).
* **Workflow per task:** review the draft (`tools/stmts.py <file>`), then
  `bf.py accept <Id>` (merge, proof stage, freeze, push to the worktree). Add
  `-- Sketch:` comments in the main checkout, copy the file into the worktree, then
  `bf.py run <Id> --cap 0.05`. On a cap or failure: reset broken proofs to `sorry`,
  `bf.py merge`, improve the sketches, rerun.
* **Next:** review G6 (give legacy `Rounding.lean.txt` and `Scaling.lean.txt` as
  `context_files`), G4 (critical path), G5, G7, G9, G1c, P1. Then write the R1/P2/P3
  statements myself (D10).

* 2026-12-19 (D11 work): merged P10d, G13, R6, F2 (48 modules proved). Integer pilot G6b
  cancelled (superseded by D11). New: `Spec/Ops` (L0 scalar services, frozen, no proofs),
  `Spec/SolverState` (S4 protocol + A1 trial client; task **A1a** running),
  `Rbcd/Inexact` (task **R5i** running). Next: L2 `Object` realizing `solverSpec` (split:
  sampler tree L1, caches via Incidence/Incremental, bisection response L2d, assembly),
  then A2–A4.
* R5i merged (inexact responses). Sampling redesign (faithful to paper §5.2 leaf table):
  block rates R_i are never maintained; two-level sampler `sel2` (G14, count error
  (D+1)(L+2)) + general-selection drift/tail (R5g). The solver protocol's `opt` must switch
  from `select` to a selection parameter (`sel2` with draws `Fin D × Fin D`) after A1a.
  L2d (bisection Method, manager-written) dispatched.
* 2026-12-19 late: A1a merged (trial client = block process; request count). Re-runs left
  running when the manager hit its usage limit: L1s (sum tree; cost proof done, correctness
  nearly), L2d (bisection; cost proof nearly, correctness open; log runs/L2d-rerun.log),
  (G14, R5g since merged: PASS). L1s hit its cap twice (~$0.19): diagnose before rerunning. On resume: check each with `bf.py check <Id>`, merge passes; then generalize
  `Spec/SolverState` (`opt` takes a selection parameter, `Resp` generic in `V`) and write the
  L2 solver-state Object.
* 2026-12-20: L2d, G14, R5g merged. Solver protocol refactored to a general selection rule
  (`genProcess`) and `Resp` generic in `V` (task A1b; old proofs in
  briefs/drafts/SolverState_v1_proofs.lean.txt). Block response = bracket search (doubling up,
  halving down to `lo`) + bisection, fixed caps (L2e implementation; G15 math: valid bracket
  and ω-root when caps reach the right signs). Still needed for near-linearity: a P-level
  lemma that on the trial region the caps can be O(log R + log 1/ω) (bounds on rhs, A/R, B/R
  of the scalar block equation, via P6b `phi1_linear`). L1s re-running (2 errors left).
* 2026-12-20 (cont.): merged L1s, A1b, L2e, G15. L2 split: L2a state layer (SysData + agent
  state/Rep/build/stop/read; running), then L2b price, L2c option draw, L2f block step
  (statements written + registered; freeze & dispatch after L2a merges), then assembly
  (Object.via from per-op specs + Within). G16 (log caps for the linear-cost block equation)
  running (log runs/G16.log; no notification). Remaining after L2: instantiate caps/bounds on
  the trial region (P-level), A1 solver theorem (probability + work), A2–A4.
* L2a merged (RepSt amended with the sum tree's STTreeInv); G16 merged. Running: L2b, L2c,
  L2f (per-op), G17 (client-against-Object run: cost + correctness; framework-level).
  Registered, waiting on deps: L2g (Impl/SolverObj assembly), A1c (Algo/Trial: one trial =
  build + run; output = genProcess run; cost build + (3|xs|+1)·maxFee).
* L2b, L2c, L2f merged (L2c found Rep lacked sorted column lists: added `StrictMono colBlk`).
  G17 merged. L2g (assembly) running; A1c next.
* A2c merged (solve with retries).
* **A2 design (refinement step, contract = P8 `refine_explicit` inputs):** pieces, each a
  priced method over `LRet` (D12) with a spec at ℝ:
  (a) `buildSysDataM`: sparse `SysData` of `Ipm.Saddle.system X y st gC 𝒞` from the IPM state
      and cut lists (cost O(N + p + Σ|cut lists|));
  (b) `residualCheckM`: decides `∀ j |priceResidual| ≤ η ∧ ∀ c |primalResidual| ≤ η ∧ Dom`
      exactly (cost O(N + p + nnz));
  (c) `solveM`: up to t attempts of `trialRun` + check; returns `some (r,v)` only if the check
      passed; P(none) ≤ q^t via R6 `repeat_trials` with the per-trial bound
      (trial_tail_general + R6a residual extraction + caps lemma G16 at the P level);
  (d) `newPointM`: `X' = moved X h r`, `y' = movedPrices …` (cost O(N + Σ|cut lists|)).
  P-level obligations still open: region bounds Y, ε-closeness of `respFun` (G16 + P6b
  `phi1_linear` + R4 `approx_close`), totalRate ≤ B' on the region, per-trial ζ and K.
* L3b merged (exact residual check). L2g re-running after a helper-name clash (shared tip
  added: helpers private or task-prefixed).
* **Indexing bridge (needed before A2(a)):** `Ipm.Saddle.system` indexes coordinates/columns/
  blocks through `Fintype.equivFin` (noncomputable, unspecified), so no implementation can
  produce its `SysData`. Plan: `Ipm/SaddleIndex.lean` defines `systemE` with explicit
  equivalences (coordinates `Fin m ⊕ Fin m ⊕ Fin J`, columns `Fin |𝒞| ⊕ Fin J`, blocks) and a
  transfer lemma: residuals (and `Dom`) of `systemE` at `(r, v)` equal those of `system` at
  the permuted vectors; then P8 `refine_explicit` applies to the implementation's output.
  Max-flow instance has `block := id` (singleton blocks: 1-D solver suffices).
* 2026-12-20 (cont.): merged L2g (solver Object), A1c (one trial = single priced method),
  R7 (reindexing bridge: implementation targets `reindex (system …) σ`), L3b. F provider:
  G18 (`withF` substitution lemma, running), P11a (closed form of F for linear costs,
  running), L3c (8-op evaluator, running). Next A2 pieces: (a) build `SysData` + F
  coefficients from the IPM state and cut lists under explicit numbering; (c) solve with
  retries; (d) new point; then P-level region bounds/caps for the max-flow system.
* Merged G18, P11a, L3c (F provider complete). A2(a) statement written (Impl/BuildData.lean,
  task L3a, registered; waits for R7e `reindexE` onto explicit index types, running).
* R7e merged. Running: L3a (build SysData + F coefs), L3d (new point), A2c (solve with
  retries: `solveM`/`solveVal` = Process.retry over attempts; soundness; P(none) ≤ q^t; cost).
  Next: A2 assembly (one refinement step: build → solve → new point; P8 via reindexE transfer),
  P-level per-attempt bound q for the max-flow system (region bounds, caps G16 via F_closed,
  rates ≤ B', ζ/K choice, R6a residual extraction), then A3 IPM loop and A4 max flow.
* A2 (one refinement step) statement written + registered (waits on L3a/L3d). L3a/L3d cost
  statements fixed to cut volume (near-linear audit); both re-running (L3d: 2011 lines, local
  proof errors only).
* 2026-12-20 (cont.): L3a (3479 lines, both main theorems open after ~$0.6) restructured:
  `buildDataM` + helpers frozen in `Impl/BuildData.lean`; cost → `Impl/BuildDataCost.lean`
  (L3c, running); correctness → generic exact evaluator `Spec/Eval.lean` (G20, running) +
  five component modules `Impl/BuildRep/{Coord,Rows,Cols,Scalars,Coefs}.lean` (L3r*, after G20)
  + assembly `Impl/BuildDataRep.lean` (L3r). L3d merged. A2 waits on L3r.
* Merged since: G20 (exact evaluator), L3c (build cost), L3rCoord, L3rCoefs, X0 (flow
  decomposition: subflow/truncate), X1a, X1b. Running: L3rRows/Cols/Scalars (re-runs), X1c.
  Queue: L3r assembly → A2; X1d → X1e → X2. Then: P-level per-attempt bound, A3 IPM loop,
  A4 max-flow driver (parametrized by the approximator; outputs flow + min cut for D15),
  X3 (fair cut via our own max flow), X4 cut-matching, X5 trimming, X6 level, X7 build.
* 2026-12-19 evening (resume): X1e done (LRW Thm 4.1 + bridge to G5 complete). X2 (Lemma 5.5)
  split into X2a (terminals), X2b (Claim 5.6), X2c (contraction), X2d (direct routing) +
  assembly X2 (all frozen; X2a–d running). L3rRows/L3rCols re-running from drafts. C-P12 claimed
  by the manager: part 1 = P12a `Algo/AttemptBound.lean` (generic per-attempt bound, region
  bounds as hypotheses; running); part 2 (to write) = P12b discharging the region hypotheses for
  the max-flow saddle system (P6 bounds, P6b `phi1_linear`, P11a `F_closed`, G16 caps, R4
  `approx_close`, rates ≤ B').
* P12a statement fixed before proof: its Lipschitz hypothesis `hlip` originally quantified over
  all region points, which is undischargeable (F blows up at the domain boundary); now only within
  √(2(1+Y)ζ) of the solution (what R6a needs; P6a `F_lipschitz` applies there given the solution's
  margin θ). **Manager checklist addition:** every hypothesis of a generic theorem must be checked
  for dischargeability by the intended instance before freezing.
* **P12b scope (C-P12 part 2, manager):** for the max-flow saddle system at an IPM state satisfying
  the A3 invariants (Pos, trimmed, J ≤ Γ, polynomial bounds R on X, y, c, τ), produce all
  hypotheses of P12a with explicit polynomial Y, s, B', Bcut and polylog caps nUp/nDown/nBis:
  solution bounds and margin θ (paper §5.2 "Size of local solutions", P8a, P5 move sizes), F
  Lipschitz near the solution (P6a), respFun closeness (G16 `caps_root` + P6b `phi1_linear`/P11a
  `F_closed` + R4 `approx_close`), Dom preservation of respFun (G16 lower end > lo), response and
  price bounds on the region, rates ≤ B'. Read paper §5.2 before writing.
  **Ordering (2026-12-19):** the paper only says "polynomially bounded"; P12b's explicit bounds
  depend on the IPM state invariant maintained by A3. First fix `Inv R` in C-A3 (Pos, trimmed,
  J ≤ Γ, |X|, 1/X, |y|, c, τ, G(X) ≤ R), then split P12b: (1) solution size + margin θ, (2) respFun
  closeness via G16 with caps O(log R), (3) rates ≤ B', choice of Bcut/ζ/K (paper: K =
  ⌈(B'/µ)⌈log₂(32S/ζ)⌉⌉, ρ ≤ ζ/(32K), failure ≤ 1/2 per trial), (4) assembly giving q ≤ 1/2.
* P12a done (generic per-attempt bound). X2a, X2b done; X2c/X2d statement issues (missing
  `0 ≤ sw, tw`) fixed and re-running.
* **C-A3 design note (manager, in progress).** State `(X, y, st, Γ)` with `st = (τ, c)` a stage.
  Invariant `IpmInv`: `Pos X`, `OnSlice X`, `Γ ≤ 50 m`, and for the (unique, P2) exact center `Xs`
  of `st`: `J(Xs, X) ≤ Γ` — the algorithm never computes `Xs`. Steps:
  (i) *refine*: trim (P4; λ by bisection, implementation P4b under D12), A2 `refineStepM` with
  `h, α, µ, η` from P8d, on success `J ≤ Γ/2` (P8 `refine_explicit` via R7e transfer + P8d
  `J_halves`), Γ ← Γ/2; on failure (prob ≤ q^t, P12) the run aborts;
  (ii) *stage change* when Γ is small: halve `c` (P10c `halve_c`), then drop `c` (`drop_c`), then
  double `τ` (`double_tau`), each followed by the precision transfer P10d `transfer_J` (linear costs)
  to re-establish `J(Xs', X) ≤ Γ'` for the new center; (iii) *start*: P10ab `liftStart`,
  `startStage`, `start_J` (J ≤ ν + 1); (iv) *exit*: after the last τ-doubling, P10e `center_gap`
  + P9 exact balance + certificate (P1). Counting: O(log R) refinements per stage, O(log R)
  stages (paper §6). Framework form: outer `Dynamics` with `Tracks` for `IpmInv` and `Duration`,
  nesting A2 via `Correct.nest`; probability by union bound over all attempts. `Inv R` for P12b:
  `IpmInv` + explicit bounds `|X|, 1/X, |y|, c, τ ≤ R` derived from `J ≤ Γ` and center bounds
  (P10ab `center_G_le_start`, Lemma 3.2 curvature).
  **A3 module plan** (each a frozen statement file, math first, then the Dynamics):
  A3a `Ipm/LoopState.lean`: `IpmState` (X, y, stage, Γ) and `IpmInv` (above); uniqueness/existence
  of the stage center from P2. A3b `Ipm/TrimStep.lean`: trim (P4 Lemma 3.1) preserves `IpmInv`
  up to the P4 constant and yields `Hyp.trimmed`; P4b implementation (λ bisection, D12).
  A3c `Ipm/RefineStep.lean`: a passing solve (A2c `solveVal_passes`) + R7e transfer + P8
  `refine_explicit` + P8d `J_halves` ⇒ `IpmInv` with Γ/2 for the new point (needs the congestion
  guarantee of the cut family from I1/G5 as a hypothesis). A3d `Ipm/StageStep.lean`: the three
  stage changes (P10c) + transfer (P10d) re-establish `IpmInv` for the next stage. A3e
  `Ipm/Exit.lean`: final stage ⇒ certificate gap (P10e) and exact balance (P9). A3f
  `Algo/Ipm.lean`: the loop as framework `Dynamics` (Tracks/Duration/Correct.nest), cost and
  union-bound failure probability.
  **A3a written** (`Ipm/LoopState.lean`, definitions only): `IpmInv` also carries
  `weightedResidual ≤ √(mΓ)` and `G(X) ≤ 200m/ε` because P8d `J_halves` consumes them.
  **Open questions before freezing A3c (check dischargeability first):** (1) new residual bound
  ≤ √(m·Γ/2) from P8's third conclusion (needs |r| bounds from its second conclusion; estimate
  ≈ 3κ√(mΓ)/ℓ² — plausible); (2) G(X') ≤ 200m/ε at the new point — find or prove a lemma relating
  G to J and the center (P3 `Progress`, P10ab `center_G_le_start`); if not derivable, weaken the
  invariant/J_halves hypothesis accordingly. **(2) path found:** `Ipm/NewPoint.lean` (P8b4, line
  ~138) bounds G(X') ≤ G(Xs) + Σ ys·(AX' − rhs) + …, and P10ab `center_G_le_start` /
  `center_G_le_opt` bound center costs by 2ν + 1 (paper §6 "Center costs"); combine.
  **Correction (2026-12-19):** A3a's invariant no longer requires `X` on the slice (the moved point
  is only approximately feasible; P8 never requires it; P9 restores exact feasibility at the end).
  **G(X') analysis for A3c (open):** `G_expand`: G(X') ≤ G(Xs) + ⟨ys, AX'−rhs⟩ + Σk(X'/Xs−1) + J.
  Since Xs is on the slice, ⟨ys, AX'−rhs⟩ = ⟨Aᵀys, X'−Xs⟩ = ⟨∇ψ(Xs), X'−Xs⟩ (zero residual), whose
  barrier part −Σk(X'/Xs−1) cancels the third term, leaving ⟨c + τ∇C(z*), X'−Xs⟩ ≤
  max_i|X'_i/Xs_i − 1| · ⟨∇G(Xs), Xs⟩; bound ⟨∇G(Xs), Xs⟩ by O(G(Xs) + ν) (convexity/curvature,
  Lemma 3.2) and max|·| ≤ 2√Γ-ish (P3 `rel_close`, P10d `ratio_close`); with G(Xs) ≤ 2ν+1 this
  should give G(X') ≤ 200m/ε for ε ≤ 1. **Verified (A3g done, `Ipm/GBound.lean`):**
  G(X) ≤ 3ν + 1 + 3Γ ≤ 200m given J ≤ Γ, G(X*) ≤ 2ν+1 and |⟨y*, AX − b'⟩| ≤ Γ. **Consequence for
  `IpmInv`:** replace the conjunct `G ≤ 200m/ε` by a primal-infeasibility conjunct from which A3g
  derives it; center prices may be non-unique, so phrase it via what P8's price residual controls
  (Qᵀ(AX' − b') through `colQ`; P9 exact balance at the end). **Key identity (derived
  2026-12-19):** with M_ck = X_c (Aᵀ colQ_k)_c and X' = X + h·X∘r (on the domain),
  priceResidual_k = ⟨colQ_k, AX' − b'⟩/h + µ·H(v_k), so |⟨colQ_k, AX' − b'⟩| ≤ h(η + µ|H(v_k)|):
  the new point's infeasibility is small against every price column. Via P7 (price representation
  with ℓ1 bound β) ⟨y*, AX' − b'⟩ = Σ_k coef_k ⟨colQ_k, AX' − b'⟩, bounded given a bound on the
  cut coordinates of y* — this discharges A3g's pairing hypothesis. Formalized as A3f (done). **Correction (2026-12-19):** the pairing bound is
  O(βLmµh log R/ε) ≤ m/ε (paper §4), NOT ≤ Γ; A3g's `hfeas ≤ Γ` is too strong for small Γ, so A3h adds
  `G_le_of_J_pf` (G ≤ 3ν+1+2Γ+Pf; with ν=3m, Γ≤50m, Pf≤m/ε this is ≤ 200m/ε) and `pairing_bound`
  (|⟨y, AX'−b'⟩| ≤ (4+4q)·wnorm(X,y)·max_k|⟨colQ_k, AX'−b'⟩|). wnorm(X, y*) from `price_move_le`.
  A3c assembly = A2 output + solver residual (w.h.p.) + refine_explicit + J_halves + A3f + A3h.
  **Trim-then-refine (2026-12-19, revised; current):** the paper's Lemma 2.2 step trims first (L3.1),
  which inflates the bounds; a step that only halves cannot absorb that. Loop step: IpmInv at
  Γ₀ ≤ 9m →(A3b `trim_step`) J ≤ 5Γ₀, wres ≤ 12√(m·5Γ₀) →(A3c at Γ = 5Γ₀ ≤ 45m) IpmInv at Γ₀/2
  (and G ≤ 40m/ε). A3j: `moveBv_le12`, `J_tenth`, `res_tenth`. Each stage starts at Γ = 9m.
  IpmInv's residual bound is 2√(mΓ) (halving c at a stage start adds up to cᵀX/2 ≈ 3m + 1/2,
  more than √(m·9m)); trim: 2 + 18 + √3 + √15 ≈ 25.6 ≤ 12√5 ≈ 26.8.
  **Phase 2 (c = 0, τ doubling):** center cost only ≤ τ·OPT + ν ≤ 20m/ε (§6), so A3c assumes
  G(X*) ≤ 20m/ε (both phases) and concludes G(X') ≤ 40m/ε; a τ-doubling lands at ≤ 80m/ε
  (A3h2 `G_le_of_J_gen`).
  **Exit (A3e1–3, 2026-12-19):** A3e1 balance (closeness from J ≤ ξ², blend, exact balance on a max
  spanning forest), A3e2 reduced gradients (center elimination τg* = 1/f* − 1/s* + coeff·k/z*;
  |g − g*| via Aᵀ(y − y*)), A3e3 `exit_gap`: feasible f̂ with C(Pf̂) − 𝒞 ≤ ν/τ + δ/8 when
  10⁴m³R³ξ ≤ δτ/8. **Shared obligation (A3m, next):** polynomial center bounds R per stage (center
  coordinates ≥ 1/R from Lemma 2.1 with Z = X⁰, capacities and coefficients ≤ R) — used by A3e3
  and by P12b's region bounds.
  **Stage start (A3k, done):** from an end-of-stage state (J ≤ ξ² against the old center U with
  KKT prices), per change: J via A3d (`stage_transfer` + jump; (1+8ξ)(2ν+1) + 16ξν ≤ 9m for
  ξ ≤ 1/52); residual: halving c adds ≤ cᵀX/2 ≤ (1+2ξ)(ν + 1/2) (X within 2ξ of U multiplicatively;
  cᵀU ≤ G(U) ≤ 2ν+1), dropping c similar, doubling τ with y ↦ 2y gives ≤ 2·wres + ν; G: halving and
  dropping decrease G, doubling at most doubles it. A3d's lemmas use a constant gradient
  `fun _ => w` (linear cost = the max-flow case); the block-convex generalization needs nonlinear-C
  versions (record for C-B/C-FIN scope).
  **A3c frozen (2026-12-19)** as the deterministic `refine_step_inv` (given residuals ≤ η); needs
  A3i (`wnorm_le`, `phi_sums`, `res_halves`). Parameter choice: ℓ = max(100, ⌈log₂(1+300m)⌉)
  (ℓ ≥ 100 makes κ = 10⁻⁴ suffice for the residual and pairing bounds). Loop obligations recorded
  as A3c hypotheses: per stage, the center exists, has KKT prices, and G(X*) ≤ 2ν+1
  (`center_G_le_start` covers start-phase stages; later stages: to be supplied by A3e/loop);
  P ≤ 3z at X (from the trim step A3b); |Coord| ≤ 3m (J ≤ m). A3d (stage changes: transfer + J
  jumps ≤ ν / 2ν+1) running. Then A3c's statement: IpmInv s + Hyp + congestion
  guarantee + P8d parameters + a `Passes` iterate of `sysE` ⇒ IpmInv of the moved point with Γ/2.
* 2026-12-19 night: dispatched A3g (done), A3d, A3f, P4b, X5a, X4b, X4a (C-A3, C-X4, C-X5 claimed
  by the manager; X5 trimming statements registered, waits on X5a).
* L1s (sum-tree sampler under D12) dispatched; R5i re-run after statement fix (missing `hε`).

## 8. Decision log

* D84 (2026-12-22). Fixed degenerate `n = m = 0` counterexample in `WordSpec.KCommodityData` (caught by WP7c before proving `tKCommodity`): when `n = m = 0`, `k * n + k * m = 0` erased `k` from both `KCommodityData.N` and `KCommodityInput.size`, leaving `R = 32` and `size = 32` constant while `sections` had length `Θ(k)`. Fixed by including `+ d.k` in `KCommodityData.N` and `d.k + d.k * d.n` in `KCommodityInput.size` (so `k ≤ R` and `k ≤ size` unconditionally without restricting inputs).

* D83 (2026-12-22). Split `WP7b` into `WP7b` (`High.lean`: `highSolverRegion` + `tHigh`) and `WP7c` (`Multi.lean`: `tKCommodity` + `tKMultiflow`) running in parallel against frozen `High.highSolverRegion`. Exposing the compiled small-word `VerifiedRegion` `highSolverRegion` lets `Multi.lean` compose pre- and post-processing regions (including `TKMultiflow`'s exact `λ`-rescaling and edge scattering) at the `VerifiedRegion` level before `CoreRawLoader.trial_tdWordRAM`, avoiding black-box `TDWordRAM` wraparound issues.

* D82 (2026-12-22). Two surgical interface fixes discovered during WP6-Refine and WP7a Phase B proofs:
  1. **WP4d (`Word/Setup.lean`):** Fixed silent `Prod.instLE` typo in `Setup.Fine.reply`/`cap` (`x.ctxScalars.2.2.1.1` and `x.ctxScalars.2.2.1.2` instead of `x.ctxScalars.2.2.1` and `x.ctxScalars.2.2.2`, matching `BlockStep.WordsFine`), and exposed `out.ctx.1.2.2.2.1.length = c.saddle.q ∧ out.ctx.1.2.2.2.2.length = c.saddle.N` in `Setup.Meets` for `copyFullCtx_region`.
  2. **WP6 (`Word/Program/Core.lean`):** Added `coreWitnessPost` and `tCorePost` composing a compiled small-word output post-processor `postRegion : VerifiedRegion post` before `AlgoIR.compileTD_sound` (with `coreWitness` as the `Prod.snd` special case), cleanly discharging `TMinCost` and `TKMultiflow` without black-box `TDWordRAM` wraparound virtualization.

* D81 (2026-12-22). Pre-proof WP6 interface audit fixes across `Word/Program/{Types,Startup,RefineRegion,Core,Program}.lean` (Protocol Rules 6 & 7):
  1. `CoreProvider` (`Types.lean`): relaxed `H_le` from `(R + 2)` to `(R + 2) ^ d_H` (for `circuitExponent Q ~ Q^2` in `CircInput` and `PowInput`), and added `size_le_R` and `encode_len` needed by `trial_inputMetric_le` and `coreWitness`.
  2. `WideSeeds` & `SeedsValid` (`Types.lean`, `Startup.lean`): added `hierGameExp`, `smallSum`, `baseScale`, and hierarchy seed equations (`hierBudget_eq`, `hierWidthPow_eq`, `hierGameExp_eq`) plus `+ W₀` in `unit_ge` so Stage 1 & Stage 2 scale widths are bounded even when `C_w = 0`.
  3. Non-circular `metricCap` (`Startup.lean`, `RefineRegion.lean`, `Core.lean`): added `wideStartup_metric_le` bounding `inputMetric (wideStartup inp).2` in terms of `inputMetric (x, s, xs) + w.baseScale` (excluding `w.metricCap`) and replaced the self-referential `inputMetric (wideStartup inp) + 2 ≤ w.metricCap` precondition.
  4. `ExitStaticMatch` & `mkExitParams` (`Types.lean`, `Startup.lean`, `RefineRegion.lean`, `Core.lean`): fixed `wideCheckPrep_idempotent` (and Stage 1/2 link) to equate all 9 non-`collapse` fields of `Exit.Static` (not only `graph`) and share exact polynomial `mkExitParams`, `mkStepScales`, `mkResScales`, `mkFineScales`.
  5. `CfgValid` & `StageWordsBounded` (`Startup.lean`, `RefineRegion.lean`): exposed `CfgValid`, universal `C_price` in `wideStartup_spec`, `StageWordsBounded`, existential `C_w` in `refine_region`, `ci.net.n` (matching `wideStartup_region`) in `stage1_region`, `Lden_le : Lden ≤ net.U ^ 2` in `CoreInstance`, `mkResScales` precision `(4 * w.unit, w.Z^4, M_res = w.Z^7)` for `Residual.Fine.accuracy`, and `w.unit`-independent `C_price` bound in `refine_region`.

* D80 (2026-12-22, user-requested). Public word-RAM specification (`WordSpec.lean`, `WordConsumer.lean`, `MachineTests/BlockWordSpec.lean`) extended before freezing WP6:
  1. Added independent additive accuracy `delta : ℕ` (`1 ≤ delta ≤ U`, `δ = delta / U`) to `NetData` and `AcceptsDual I ε δ`, so `TCirc`, `TLin`, `TQuad`, `TPow`, `TMinCost`, and `TSquareOverLinear` deliver `(1 + ε)OPT + δ` with purely logarithmic `1/δ` dependence (via `log R`, while `solverSize` only depends on `√(U/eps) = √(1/ε)`).
  2. Added the four additional user-requested word-RAM applications: `TMinCost` (signed-cost min-cost flow), `TSquareOverLinear` (convex perspective `z_1^2 / (z_2 + c)` for directed spectral cuts), `TKCommodity` (`(1+ε)` minimum-congestion `k`-commodity flow), and `TKMultiflow` (`(1-ε)` maximum `k`-multiflow).

* D79 (2026-12-22). Interface soundness fixes discovered during Phase B verification (WP4e, WP3Rb, WP4d):
  1. **WP4e (`Word/Params.lean`):** `Params.Input` previously carried small exponents `ell` and `floor`, making `params_region` provably uninhabited (Rule 6: a `VerifiedRegion` cannot output exponential values in `inputMetric`). Fixed by replacing `ell` with the startup scale word `B = 2 ^ scaleBits d.R` (with `gammaDen` capped by `max 1 (B ^ 169)`) and `floor` with `floorScale = 2 ^ floor`, updating `Input.size` to `Nat.size`, and adding `reads_scheduleAt`.
  2. **WP3Rb (`Word/BlockStep/Region/Loop.lean`, `Region.lean`):** `blockStep_of_kernels` and `blockStep_region` omitted `[Loader S] [Layout.MetricBound S]`, making composition with `E.region` unprovable on decoupled `Layout`/`Code` instances. Added `[Loader S] [Layout.MetricBound S]` to `blockStep_of_kernels`, `blockStep_region`, and `provider_region` (matching `Exit.exit_region`, `Trial`, and `Refine`).
  3. **WP4d (`Word/Setup.lean`):** `Setup.Numbered` gained `coord`/`block` (on `Oracle.coordAt`/`blockAt`, proved unconditionally by WPN), and `Setup.Fine` strengthened `grid_fine` to `2 * 2^(A*(j+1)*scaleBits R) ≤ x.n` and `fineMargin` to `4 * decode x.fine.2.1 ≤ 1 / x.n` so both `Meets` and `SampleWords.small` hold even for unbounded `I.K`.

* D78 (2026-12-22). Findings from WP6 Phase A, and their owners.
  1. **WPN.** The saddle numbering (`Fintype.equivFin` in `Ipm/Saddle.system`) and
     `Digraph.number` are arbitrary choices, so no fixed program can be proved to lay out
     tables in their order.
     - Fix: introduce `systemWith num` and keep `system := systemWith Fintype.equivFin`, so
       max flow is unchanged. Generalize the lemmas over any numbering. `Call.saddle` uses an
       explicit computable numbering built from `numC`, `numP` and `numB`. `Digraph.number`
       gets the same treatment.
  2. **WP3 cost bounds are strengthened** rather than weakening the public `solverSize`.
     - `solve_width`'s width becomes poly(w + B + 2^fuelH + log₂(size+2)), with no size factor
       inside the exponent.
     - `stepWork`'s exponentiated factor drops `(size+2)`.
     - `provider_region`'s gather cost becomes linear in block size.
     - Why it is true: after D77 every operand lies on a common grid, and sums over n terms
       add only log n bits.
  2b. **WPN scope (approved option 1).** WP4R's `CallAccepts`, `primalWords` and
     `priceWords` are restated on the computable numbering. Explicitly worded generic theorems
     get `_with` siblings, and their old texts stay available. Def bodies on the call path
     change so that `Call.saddle = Raw.systemOf` still holds.
  3. **New packages:**
     - WP4c: a compiled residual estimator meeting `Mount.Valid` outward/complete.
     - WP4d: a compiled setup builder for (cursor, trimmed point, cuts) → Ctx and Head.
     - WP2c: compiled controller steps (trim, boundary, readout).
     - WP6 handles m = 0 and uses `blockExitWords`.

* D77 (2026-12-22). The WP3 probe rounds the gradient to the common grid 1/P before the norm
  and the cut, and the root cap becomes min(tightRootCap, log₂ K + rootBits).
  - **Why:** the WP3 Region worker measured with `#eval` that exact per-member barrier
    denominators make the norm's bit length grow linearly with block size (1370 bits at
    size 128). A VerifiedRegion's values must be polynomial in its input, so no region can
    hold them. This is paper §8 and NumericalPlan §4: one common grid between steps.
  - **Consequences:** `Slack` gains an (l+2)/P rounding term. `CtxGood` and `packet_sizes`
    require packets only on occupied blocks, because the trial skips empty blocks (found by
    the Sizes worker, with a Lean-checked obstruction).

* D76 (2026-12-22). `Ipm/Nonlinear/Call` is generalized to an arbitrary trimmed state with
  TrimmedInv, the center cost bound and coordinate bounds. The old exact-start, exact-trim
  form becomes `Call.ofActive`.
  - **Why:** found independently by the WP3 and WP4b reviews. The frozen trial theorems are
    indexed by `Call`, which fixed `d.schedule` and the exact multipliers, so they could not
    be applied at the finite controller's certified schedule and rounded trimmed point.
  - **Owner:** package WPC. Frozen statement texts are unchanged; hashes are re-frozen
    afterwards with this decision cited.

* D75 (2026-12-21).
  - WP-E interface `Word/Eval.lean` frozen as task WPE1.
  - T-core is internal, over `Evaluator`/`Implements`. The public word statements are
    the concrete applications.
  - WP3 normalizes float gradients by a common exponent before cutting.

* D74 (2026-12-21). The manager's share is cut to fit one session ([WORD_RAM_PLAN §5b](WORD_RAM_PLAN.md)).
  - **Interfaces only:** the manager freezes only 9 package interface files and the §6b
    statements. Smart-tier package owners split, register, freeze and dispatch internal
    tasks, with `bf.py check` as the acceptance gate.
  - **Briefs:** each package gets a self-contained brief in `briefs/WP*.md`.
  - **WP4:** plugs in through the existing open callback `FiniteRefine`, so max flow's
    `KernelSolver`, `AttemptSpec` and `Serialization` are not generalized.
  - **WP2:** generalizes only the lemmas the block controller imports.
  - **Early slice:** T-lin (k = 1) must compile end to end before WP3 is integrated.

* D73 (2026-12-21, user-approved). [WORD_RAM_PLAN.md](WORD_RAM_PLAN.md) is the main plan.
  - **Target:** word RAM only. Real RAM is retired (`C-BCNative`, `C-BCReal`,
    `C-BCCircuitReal`); `Ipm/Nonlinear/Native` stays in the tree, unextended.
  - **Theorems:** one core theorem over a word-RAM evaluator contract. Circuits (Thm 8.1),
    linear and quadratic edges, weighted powers and high powers are instances.
  - **Route:** generalize max flow's finite layer in place instead of mirroring it. Both
    max-flow theorems must keep building.
  - **Design requirements from verification (§6b):**
    1. Expose G ≤ 34m/ε from `RefineStep`.
    2. Store the point and the coefficients exactly (S divisible by U²), so trim never
       changes loads.
    3. Make the residual check sound everywhere but complete only on the low-Lyapunov
       event (`retry_test_small`).
    4. Add the size lemma `probeAccuracyAt_lower`.
  - **Design graph:** rescoped to the WP map. New tasks: `C-BCRound`, `C-BCOutward`,
    `C-BCGeneralize`. `release_plan.py` was updated to check it.

* D72. The user approved simplifying the finite circuit statement. This supersedes D71's large-degree investigation. Use the ordinary explicit tape for all supported circuits. Bound word size logarithmically in the maximum of the public data scale and the formal output degree. Every stored gate degree must fit the maximum output degree. The polynomial-degree case follows by a lemma on the same witness. [CircuitWidth](briefs/CircuitWidth.md) explains the revised scope and the two independent future improvements. Preserve the full real circuit result and other applications. Retire C-BCDegree without claiming it was proved.

* D71. Design against the [existing compiler and max-flow interfaces](briefs/MaxFlowPort.md). Separate contract registration, checked implementation and integration into the consuming theorem. Give each contributor a disjoint module and a consumer test as in [Resume](briefs/Resume.md#allocation-of-work). The ordinary numerical reservation scales with curvature, so isolate the finite large-degree decision at the solver's residual contract. [CircuitWidth](briefs/CircuitWidth.md) records the proof required before selecting that implementation. This decision leaves the stable architecture intact.

* 2026-12-22 UTC. D70 follows the max-flow review process for the
  general theorem and applications. Freeze consumer statements before
  assigning proofs. Split the board by the service required. C-BCWord
  and C-BCReal share stage and input obligations. Neither publication
  requires the other. The existing integer graph and selection programs
  are the first choices. A different hierarchy can meet the original
  quality and probability contracts without reproducing its output
  distribution. See [Completion](briefs/Completion.md).

* 2026-12-21: Install the local hierarchy sampler for the public tape.
  Use the same dyadic parameters on both sides of the success proof.
  Reuse the singleton layout for the gradient at the trimmed point.
  Restore the original block partition before taking numerical steps.

* 2026-12-21. D69 replaces G3's global C² assumption with the
  paper's C¹ and finite-piece condition along each positive segment.
  The high-power theorem now uses the exact tangent continuation in §7.
  G3 retains the smooth calculus as an independent special case.

* 2026-12-21. D68 uses one capped solver for the main statement and
  all applications. The component reduction preserves the edge indices
  even when one block couples edges in different components. The
  instrumented law erases to the same distribution. BCF45 and BCF48
  now use the BCF53 deterministic stage-end action.

* 2026-12-21. D67 updates ARCHITECTURE §5 with the general modules.
  The branch starts at `fe22bdd1`. BCF1 adds four first-order lemmas
  while preserving the earlier signatures. BCF3 factors the network
  constructor out of `Weights.problem` to share it with circuits.
  BCF5 removes an unnecessary decidable equality argument from the
  determinant lemma. The task board separates the remaining driver,
  regularity, local solver and application work.

* 2026-12-21. D66 readability revision groups the four constants into
  two uniform `NearLinear` budgets and names both optimality predicates.
  Updated the MP11 client witnesses for the changed binders and added
  `expanded` to recover the previous bound with all four constants.
  The five instructions, exceptional event and simultaneous word
  guarantee are unchanged.

* 2026-12-21. D66 adds the public network and random tape codec,
  explicitly bounds the number of bits using only the edge count
  and bit scale, and charges initialization and output conversion.

* 2026-12-21. D64–65 record the installed program and the binary
  lowering. Updated ARCHITECTURE §§1–2, 6 and 9 to point to the
  verified implementations and their public contracts. The earlier
  audit in §7 remains a dated record of the starting point.

* 2026-12-20. D57–59 cover retry ownership, sparse representation
  and integer serialization. Updated the §9 roadmap in ARCHITECTURE.

* 2026-12-20. D54–56 document the measured tape driver, represented
  trim interface and composition of counted loops.

* 2026-12-20. D50–53 cover hierarchy measurements, solver storage,
  the reduced integer kernel and loop invariants.

* 2026-12-20. D46–49 implement the graph and settings providers,
  pin down finite tape replay and separate trial storage by lifetime.

* 2026-12-20. D25 fixes the recursive and adaptive probability model.
  D26 retires the proposed L8 dependency on an L7 solve with static cuts.

* 2026-12-20. D22 records the failure of surviving sink support and a
  final fair-cut repair. D23 opens the implementation design gate with
  explicit compiler tests. D24 links the cut family to the rate budget.

* 2026-12-18: **Harness incident.** The frozen hash of a definition covered its proof
  fields, so F1's filled-in `reduced` proofs were falsely rejected. Fix: `tools/Sig.lean` now
  erases proof subterms before hashing definition values, and every task was re-frozen.
  During the re-freeze, `freeze` pushed main copies into worktrees, overwriting finished
  agent work in F1, P9, P8b1 and P8c's issue file. Recovered: P8b1 (replayed its edits from
  the OpenCode DB with `tools/replay.py`: PASS, merged) and P8c's issue text (from the DB).
  F1 and P9 are re-run (about $0.13 lost). `freeze` no longer touches worktrees; only
  `accept`/`push` do. P8c issue (correct): `priceResidual_eq` needed the domain hypothesis
  `r > −1/h` (my clamping of `moved` broke it off-domain); fixed and re-frozen.
* 2026-12-18: **P8 (Lemma 2.2) split.** P8c = construction of the R1 saddle system from
  (X, y, 𝒞, h, α, µ), with residual identities (dispatched). P8a = existence of solutions of
  Eq. (5) and of exact block responses Eq. (6) for that system. P8b = the progress argument
  (approximate solution ⇒ J ≤ Γ/2, residual ≤ √m Γ/2, G ≤ 200m/ε). P8 = the assembly
  trim → construct → solve → update. Soundness fix found while writing P8c: block locality
  of the true (fderiv-based) cost gradient only holds on positive load vectors, so
  `GradLocal` is restricted to positive z. `moved` uses factor 1 off the domain, so it is
  always positive (unchanged on the domain). G7, G10, P4, P7 PASS.
* 2026-12-18: **Max-flow route simplified (F1–F3).** (1) The decision for target `F` needs no
  max-flow/min-cut theorem. Solver cost `≤ δ` means F is feasible, certified by rounding.
  Otherwise the P1 certificate gives `OPT ≥ (cost − δ)/2 > 0`, hence infeasible by
  `not_feasible_of_lower_bound`. (2) No separate removal of auxiliary flow: binary rounding
  (G6) runs on the whole reduced network with integral costs (aux 1, original 0). Cost never
  increases, so the integral result has cost `< 1`, so 0 auxiliary flow, so a flow of value
  F (`flow_of_integral`). F3 is therefore: P9 exact balance on the reduced instance (with
  dyadic grid rounding, paper §8 'Output') → G6 → `flow_of_integral`. (3) The reduced
  instance: original edges cost 0; aux `s→v`, `v→t` for every v, plus `s→t`, `t→s`, cost 1,
  capacity `Ubig`. `start` is explicit. Zero-capacity edges are removed in F4. F0 part 1
  (`MaxFlow/Problem.lean`) and F1 were written and dispatched.
* 2026-12-18: **R5 design.** The randomized solver run is a framework
  `Engine.Stochastic.Process` whose draws are fixed-length fair-bit strings. The step function
  turns bits into a price/block choice from the current rates (sampler R3, G9 thresholds),
  and the selection error (≤ 2^{-t} per choice) goes into ρ. The potential is
  φ = E·[not crossed cutoff], which is 0 on stopped states. The contraction comes from R2 with
  the dummy leaf (W₀ ≤ B'). The new generic module **G10** (`Gen/Contraction`) gives
  `E[φ_K] ≤ (1−κ)^K φ₀ + Kρ` and the Markov tail, over the framework's `Law`/`Process`.
  The crossing probability is a second application with a supermartingale. R2 PASS
  (2 passes, $0.17 total).
* 2026-12-18: G6 and G7 split. The math parts stay (G6 = dyadic rounding existence,
  ported from legacy; G7 = forests, cut property, routing, fundamental-cut bound). The
  executable algorithms with work bounds move to new tasks **G6b, G7b**, to be designed
  by the manager on real framework constructs. The agent drafts are saved in
  `briefs/drafts/`. Reason: G7's draft defined a `Kernel` whose run relation asserted
  the cost (cost by fiat); G6's was an unverified fuel state machine. A rule against
  hand-built cost-asserting kernels is now in `briefs/common.md`. G4 PASS ($0.10),
  G2 PASS, G8 PASS. P2 and P3 statements written by the manager and dispatched.
* 2026-12-18: D10 cost discipline adopted (user: $30 is far too much). Spend so far
  $2.52 total (about $1.6 wasted on V4 Pro). Harness: low effort, 1 attempt, $0.05
  cap, minimal briefs. Manager writes statements and proof sketches.
* 2026-12-18: PolylogIn gets a constant factor (C0 agent found two false lemmas).
  G3 proofs PASS ($0.12). G1 statements accepted and frozen.
* 2026-12-18: switched all agents from V4 Pro to V4.1 Flash (user: Pro is worse and
  costlier). The first wave-1 attempts on Pro cost about $1.6 and were stopped.
* 2026-12-18: `BlockInstance.group_nonempty` added (an empty group's load would
  be forced to zero, incompatible with the barrier). C0 re-frozen.
* 2026-12-18: Plan v1. D1–D9 adopted (user: modular, eventual block-convex
  result, minimize reliance on Wice, notes must survive compaction).
