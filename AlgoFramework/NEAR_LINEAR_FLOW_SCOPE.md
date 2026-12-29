# Scoping near-linear maximum flow in Formalgo

17 December 2026 · Layer 1 at `106a0e2` · flow branch at `59e9c44`

**Start with one sparse update and an explicit error budget.** For the simplified
algorithm, first demonstrate that a single mathematical update, its cached
implementation and its cost agree. A full proof can then iterate that result.
The final compiler step already works for the flow branch's input types and
running-time formula. The substantial risks are finding a cheap implementation
of the update, proving its accuracy over a phase and meeting the target's
determinism requirement.

I used the local simplified SPDHG writeup (`doc_f027c2ddcd1d`, §§3–4) as a
concrete stress test. The choice of simplified result remains open. I tested
an approximate FTRL alternative independently. Neither test commits the
framework to a particular optimizer or data structure.

## How a large argument can use the shared interfaces

The original audit below is a snapshot of component obligations. For a
theory proof, start with the mathematical update and the guarantee that its
caller actually consumes. The [nested estimate](Applications/NestedEstimates.lean)
gives a checked example of the division of labor.

1. Keep an admissible move, an invariant, and a numerical bound on the
   evolving error in the outer proof. The estimate can depend on an accuracy
   promise. State constraints such as integrality at the step that uses them.
2. Prove a solver supplies such a move using `Dynamics.Correct`, a
   `Method.Ensures` contract, or a protocol for state that persists across
   requests. If a cache survives an update, carry its state through
   `Method.interact` or the outer state. A new call to `Protocol.observe`
   starts a new session.
3. Attach a local charge only for a resource theorem. A bound on total
   movement can pay for refreshes using `Duration.amortize`. The solver
   proofs and outer estimate meet at `Correct.nest`. A projected answer
   proof can forget those charges completely.
4. For randomized choices, prove the invariant on supported outcomes.
   Account for invalid answers separately via `Almost.bind`. This discrete
   rule needs a conditional guarantee at the actual chosen input.

These laws leave the substantive estimates for a particular method explicit.
They do not establish that dropping a final exactness step preserves any
given error tolerance, running time, or determinism guarantee. A machine
theorem would also need a justified interpretation of its charged operations.

## What actually checked

The five linked files are standalone Lean audits in this directory. All 12 public
theorems checked in the original checkout. Their axiom reports contain only
standard Lean axioms. They establish the implications below. They leave the
premises that depend on the eventual solver explicit.

| Test | Result checked | Remaining obligation |
| --- | --- | --- |
| [FlowTargetAudit](FlowTargetAudit.lean) | On the dependent graph input and output types, a source time proof transfers to the exact *shape* of `WordRAMBound`. | Supply a program, execution, correctness relation, polynomial cap and cost bounds. The test parametrizes the relation and mirrors the flow branch's ordered-pair encoding locally. |
| [FlowFTRLAudit](FlowFTRLAudit.lean) | For arbitrary decisions and losses, an approximate prefix minimizer gives a regret bound with separate stability and oracle error terms. | Prove the particular objective supplies stability and that an efficient update meets its error budget. |
| [FlowWakeAudit](FlowWakeAudit.lean) | Proves a closed form on each affine segment, monotonicity of the threshold predicate, binary search, and a correct first wake or miss sentinel. | Supply exact comparisons or a proof that tolerances preserve the algorithm's inequalities, and implement the search on the chosen target. |
| [FlowRefreshAudit](FlowRefreshAudit.lean) | At most `T * B` charged coordinate refreshes when total movement per step is bounded by `δ * B`. Forced resets are allowed. | Prove the movement bound up to stopping and account for forced updates and heap operations separately. |
| [FlowCostAudit](FlowCostAudit.lean) | Local potential inequalities telescope over arbitrary segments. A dyadic rebuild schedule costs at most `setup + levels * N * unit`. | Exhibit the local inequalities or rebuild frequency and work for the actual data structure. |

From the repository root, run `lake env lean AlgoFramework/FlowWakeAudit.lean`
or substitute another filename. The tests use the completed Layer 1 checkout.
No flow-branch checkout or edits to the human-reviewed library are needed.

## Follow-up on a sparse update

[Incidence](Applications/Incidence.lean) implements signed scatter over any
additive commutative group. It proves equality to the list incidence product,
including parallel arcs, self-loops and zero coefficients. Replacing a
coefficient adds its difference at the two endpoints. A sequence of valid
edits preserves the exact cache and leaves other vertices untouched.
The access model charges two logical reads and two writes per occurrence
or edit. The proof uses no order, division, integrality or word size.
Lowering that abstract group to a concrete target requires a representation.

The [priority queue contract](Engine/Priority.lean) now has a
[logarithmic-comparison implementation](Engine/Leftist.lean). It permits
ties and duplicates and removes a single minimum occurrence. This makes
lazy invalidation possible. A flow application still needs a bound on stale
entries, and the present key type is natural numbers.

## Start at the target

Write `N = n + m + 1`, `L = Nat.log 2 U + 1` for maximum capacity `U`.
The local `min-cost-flow:Formalgo/Algorithms/MaxFlow/WordRAM.lean` target asks
for a single algorithm with worst-case time `N * f(N) * L`, where for every
natural `k`, eventually `f(N)^k ≤ N`. It requires an integral, feasible optimum
on valid distinct terminals, and halting on every encoded input. This permits a
subpolynomial graph factor. A polylogarithmic graph factor would be stronger.

The prototype uses `AlgoIR.solvableWithin_of_supported` with that entire expression
as the budget. The compiler produces a constant `C` independent of the input.
Absorb it into `g(N) = C * f(N)`. For each `k`, both `C^(2k)` and `f(N)^(2k)` are
eventually at most `N`. Multiplying the two bounds proves `g(N)^k ≤ N`.
This avoids assumptions about a polynomial capacity bound in the graph size.
A second factor of `L` cannot be hidden this way. A bound with a single
`1 + log(m U)` for positive `m,U` can use a graph-only logarithm times `L`.
Handle empty graphs and zero capacity before using positive logarithms.

Keep three size measures explicit. Graph size controls the subpolynomial factor.
The magnitude of input numbers also enters the compiler's `inputMetric`.
The source cap must cover array identifiers and all intermediate values.
The fact that an approximation converges says little about the latter.

## Two high-value algorithm tests

### Approximate FTRL

Let `F_t(u) = R(u) + ∑_{i<t} loss_i(u)`. Require the output `x_t` to satisfy
`F_t(x_t) ≤ F_t(u) + δ_t` for every feasible comparator. The feasible set can
be a subtype. No differentiability, uniqueness, graph encoding or implementation
of minimization is needed for the client theorem. For a fixed comparator, the
regret through step `T-1` is at most

```text
R(u) - R(x_0)
+ ∑_{i<T} (loss_i(x_i) - loss_i(x_{i+1}))
+ ∑_{i≤T} δ_i.
```

The final approximate leader contributes an error too. With uniform tolerance
`ε` this part costs at most `(T+1) ε`. For an eventual paper, check whether the
oracle promises objective error, gradient residual, or a relative guarantee.
A proof converting its guarantee is needed before applying this theorem. Also
check that the objective is a fixed regularizer plus cumulative losses.
Changing regularizers need an extra variation term or a different analysis.
The first difficult lemma is a stability bound whose proof uses only quantities
the implementation can afford to maintain.

### Lazy updates and sampling

The simplified SPDHG writeup uses an affine recurrence while a gradient stays
fixed. Write it as `x(k+1) = a + r * (x(k) - a)` with `0 ≤ r ≤ 1`.
A gradient change starts a new segment. The old cache can remain valid.
The unsigned distance to that cache can **decrease** first. The correct search
predicate is that the distance has reached the threshold. When the segment
starts strictly inside the band this predicate is monotone. An entry already
at the threshold should be refreshed before starting the search.

The checked search uses `Nat.log 2 (T + 1) + 1` levels for indices `0…T`,
and returns `T+1` when no wake occurs. There is at most one predicate call per
level. This handles a constant trajectory and an unreachable threshold.
A possible real-arithmetic implementation uses a shared table of powers
`r, r², r⁴, …` and repeated squaring. With exact arithmetic and suitable index
operations, evaluating each candidate from its bits gives an estimated
`O(log²(T+2))` arithmetic cost per search. This estimate has no machine proof.
Use a phase horizon independent of capacity magnitude if that extra logarithm
must be absorbed solely into the graph factor.

For the heap charge, take potential `∑ j, |θ_j - cache_j|`. A paid reset
removes at least `δ` potential. A forced reset may remove less and never
increases the potential at the current coordinate value. To apply the result,
there must be at most one paid reset per coordinate per step. Charge any
stale queue entries separately, or maintain one indexed heap item per coordinate.
A bound on the number of pops alone cannot justify a scan of all coordinates.

The local writeup also uses weighted sampling, signed-entropy functions and
a scalar prox. Its high-probability phase result and verification procedure
require a random source and a probabilistic runtime statement. Repeating a
verified trial does not by itself give deterministic worst-case halting.
Formalgo's real RAM provides comparison and four arithmetic operations.
It has no random choice, logarithm or hyperbolic sine instruction. Exact wake
search only addresses one of these issues. A numerical implementation must
also certify the sampling law, prox errors, cache comparisons and final check.

## What to reuse from the two existing routes

Paths below are relative to `Formalgo/Algorithms/MaxFlow/LLMUnchecked` on
`min-cost-flow`. The review inspected the source at that revision. It did not
rebuild its unfinished working tree.

- **FTRL and dynamic cuts.** `FinalFromTreeCut.maxFlowInAlmostLinearTime_of_treeCut`
  already reduces the existing machine target to `TreeCutBundle`. The bundle
  includes the old language's procedures and resource conditions. Reusing
  the whole route means supplying that bundle. A different optimizer can
  reuse individual mathematics without inheriting the old procedure layout.
  `Code/IO` gives useful encoding checks, with input length `n+2m+5` and
  output length `n+2m+3` under its conventions.
- **Deterministic multirate analysis.** In `NearLinearSPDHG`,
  `LazyEval.totalRefreshes_le_grad_variation` relates events to variation.
  `DetMultiRateMP.total_steps_amortized_le` needs a partition and bounds for
  the exceptional steps. Prove those premises on actual traces before using
  them for time. `GhostAudit.phaseParams_ghost_absorption_false` is a useful
  warning against importing an unqualified one-step inequality.
- **Exactness.** `DetEndToEnd.det_unconditional_exact_maxFlow` concludes
  existence of a flow under hypotheses including an optimal-value bound,
  a split-instance witness, central points and initialization estimates.
  Its conclusion supplies neither an executable trajectory nor a step count.
  `DetExactRounding.det_exact_mcf_from_approx` separates a cost gap and
  a balance defect and concludes existence of an integral solution under
  its assumptions. Extracting and costing actual recovery is additional work.

## Recommended proof order

| Difficulty | Deliverable | Evidence to require before expanding |
| --- | --- | --- |
| Low | Final time transfer, telescoping and abstract oracle error | Covered by the prototypes. Instantiate the selected parameters. |
| Moderate | Sparse incidence products and representation | Product and cache agreement are checked. Choose the coefficient representation and lower the scatter operations. |
| Moderate to high | One cached update and priority queue | Show exact or bounded-error agreement, invalidation on gradient changes, a local cost bound, and a trace satisfying the pop hypotheses. |
| High | One optimization phase | Establish stability or contraction, stopping, numerical error and total touches along the same run. Ensure verification and initialization are charged. |
| High and algorithm-dependent | Full theorem | Reconcile randomness with the target, handle all inputs, compose phases with a single capacity logarithm and justify any exact recovery. |

For approximate real flow, first decide whether the output must conserve flow
exactly. A small balance defect alone can leave a broken path. The earlier
[portability probes](PortabilityAudit.lean) include that counterexample and a
conditional reduction from a feasible integral provider with a cut-gap bound.
They make the provider, a scale estimate and feasibility explicit. Dropping
boosting is justified only if the remaining output satisfies the chosen
approximation relation. The next substantive test should use the selected
simplified algorithm's own update, including its error and touch bounds.
