# Designing Formalgo for small, independent proofs

The [current results](RESULTS.md) include the graph machine proofs,
tree analysis and LP clients. The [earlier benchmarks](BENCHMARKS.md)
retain the iteration compiler experiments and original replay evidence. See [Engine](Engine/README.md) for the backend extension points.

17 December 2026 · Working prototype over Layer 1 at `106a0e2`

**Current entry point.** [Machine tooling](MACHINE_TOOLING.md) shows how to
generate a checked time theorem from a mathematical proof, register alternative
implementations and run the timed client tests. The staging prototypes below
explain the underlying design experiments.

**Use a separate compiler for each recurring transformation.** Give the algorithm
author a mathematical state, a fixed program over named operations, an invariant,
and a work measure. Give the implementation author one obligation per operation.
A fresh pair of eyes should be able to check the local obligations without
reading the whole optimizer. The key test is whether changing an implementation
forces a change to its client's proof.

[First-pass results](TRIAL_RESULTS.md) include the failures. The current prototype
is useful for experiments. I would keep its interfaces provisional. Several clients
still require manual reasoning about single transitions, and a general compiler
from arbitrary Lean functions to RAM instructions would be unsound without
additional evidence of implementability.

## The user-facing boundary

An author proves `Staging.Solves A body init observe valid work`. This statement
in [Source](Staging/Source.lean) mentions no codec, heap, operation list, bit
width, or polynomial restriction. It exhibits a successful source execution with
a valid answer within the abstract work bound. The current existential statement
suffices for deterministic targets with a forward simulation of every permitted
source run. For nondeterministic specifications, prove the client's postcondition
for every allowed outcome before instantiating a particular implementation.

The linker chooses a [Backend](Staging/Backend.lean). Its `link` theorem takes
the source proof, well-formedness of the emitted program, and a polynomial
bound for that target. It returns one word RAM algorithm for the entire input
family. The last two obligations are good candidates for generated certificates.
[Word](CompilerLab/Word.lean) already discharges both for all expressions in one
small stream language. A fixed expression is the only argument to `Word.linear`.

**Use a simpler entry point whenever possible.**

| Starting point | What the author supplies | What the checked code derives |
| --- | --- | --- |
| Mathematical loop | Invariant, local progress and charges | [Work](CompilerLab/Work.lean) and [Kit](Staging/Kit.lean) give full-run correctness, fuel and work |
| Stateful component | Concrete state, abstract state, representation, one local proof and optionally a potential | Outputs for arbitrary command sequences, final representation and total charge |
| Arithmetic expression | Typed expression tree, data, primitive meaning | Scalar RAM code and time, or a packed natural stream program and its width and time proofs |
| Approximate computation | Input bounds and a local rounding contract | [Accuracy](CompilerLab/Accuracy.lean) derives a forward-error radius and a comparison when its margin suffices |
| Randomized trial | Fresh-bit choices, explicit work, an accept/reject rule | Exact bit-tape law, probability and work composition, bounded retry |
| A new representation or lowering | Operation replacement programs, guard mapping and a state relation with credits | [Composition](Staging/Composition.lean) derives control-flow simulation and composition with the next pass |

## What the compiler actually proves

The [open program](Staging/Rules.lean) has four constructors, for actions,
sequencing, branches and loops. All domain-specific meaning is in the types of
operations and guards and their interpretations. An action can lower to a
whole structured program. The current guard interface maps to a single target
guard. An expensive predicate needs an explicit preceding computation or a
new proof of its evaluation cost. Each actual guard check costs one unit.

A pass with multiplier `k ≥ 1` proves two local properties.

1. A source guard on related states has the same outcome on the target.
2. An action with cost `n` and initial credit `c` produces a related target
   state with credit `d` in `m` steps, where `m + d ≤ k*n + c`.

The simulation induction is shared. For two passes, the multiplier is
`k₂*k₁` and the combined credit is `k₂*c₁ + c₂`. This scaling matters when
a data structure spends credits in units of an intermediate language. The
assembled code is definitionally specified by fixed operation replacements.
`Pass.lower_comp` proves that the two ways of generating it agree.

[Jobs](Staging/Jobs.lean) lifts a finished loop to this program syntax.
The fuel is evidence that the loop finishes. It is absent from the generated
program. [Bridge](Staging/Bridge.lean) proves that the target interpretation
executes as AlgoIR with the same step count. [Compile](Staging/Compile.lean)
connects initialization, final extraction, and the existing verified compiler.
The [integration trial](Trials/Integration.lean) exercises the whole implication
for arbitrary clients and two valid passes. The proof is conditional on both
providers. No BFS or LP machine implementation follows from it alone.

### What to generate, what to check

Use an ordinary generator to propose layout, register allocation, loop fusion,
specialization, precision and proof terms. Supply a small local checker or prove
a reusable structural theorem for the transformation. Only accept an optimization
when the resulting term checks in Lean. The generator can be replaced freely.
Avoid giving an algorithm proof a dependency on a particular tactic's success.

- **Arithmetic.** [Source](CompilerLab/Source.lean) separates symbols from their
  meaning. [ScalarRAM](CompilerLab/ScalarRAM.lean) emits straight-line programs
  and proves their standard tape behavior, one instruction per node plus halt.
  Integer and real targets share the proof. [Lower](CompilerLab/Lower.lean)
  recursively bounds every natural intermediate. Inspecting final instructions
  determines multiplication and division support independently. [Smoke](Trials/Smoke.lean)
  checks the restricted and multiply-only extensions by kernel computation.
- **Data.** A packed layout has to account for duplicates, omitted contributions
  and access order. [Sparse](CompilerLab/Sparse.lean) proves an exact finite sum
  when stored indices are distinct and omitted contributions vanish. The
  running time is linear in stored rows. Constructing the input layout remains
  separately chargeable. Floating-point reordering needs its own error proof.
- **Work.** A `Job` can assign a price to any mathematical operation. It cannot
  establish the price of that operation on a physical machine. The pass must
  implement it under the price contract. A variable-cost service should expose
  its size-dependent charge, or a potential accounting for that variation.
  Multipliers are uniform. An extra logarithmic factor cannot disappear into
  a constant simply by changing the interpretation of a primitive.
- **Code generation.** `Program` is finite syntax, but its operation type can
  still contain arbitrary Lean values. Export to a machine requires a fixed
  lowering and proof. Treat `Classical.choose` in computational positions as
  an outstanding service. A noncomputable proof or ghost potential is fine.
  The [Dijkstra trial](Trials/Dijkstra.lean) illustrates the former distinction.

## Randomness is optional

[Coin](CompilerLab/Coin.lean) is a semantics of bounded fair-choice trees.
An observation sees both answer and work. Sequential composition therefore
preserves correlations, even when the next operation depends on the answer.
[Replay](CompilerLab/Replay.lean) proves that execution consumes only the bits
it needs, the continuation begins at the first unused bit, and averaging over
any sufficiently long uniform prefix reproduces the exact rational expectation.
The proof does not require a probabilistic axiom.

[Sample](CompilerLab/Sample.lean) proves the finite uniform law for k flips.
Out-of-range indices reject explicitly. [Retry](CompilerLab/Retry.lean) gives
failure probability `p^n` for n independent attempts using fresh choices, a
worst-case bit and work budget, and an expected-work recurrence. The
[three-outcome example](Trials/RandomIndex.lean) proves probability
`(1-4^(-n))/3` for each valid answer and `4^(-n)` for rejection.

A tree is a mathematical model of one bounded run. Expanding it into a program
can take exponential space. Generate compact control flow with a bit-source
interface instead. An actual randomized RAM theorem still needs the random
source, its law and price, and a choice of worst-case, expected or tail bound.
A bounded rejection sampler can fail. An unbounded Las Vegas algorithm needs
a separate termination and integrability argument. Neither yields deterministic
worst-case `SolvableWithin` merely by existentially selecting a favorable tape.

## Decision for the next design iteration

1. Keep the source contract, local pass simulation and optional credit relation.
   Use `Backend.link` at the boundary. Keep algorithm files free of compiler
   imports when the source proof suffices.
2. Generate routine control flow and side conditions before adding more
   mathematical interfaces. The cases that slowed agents down included rewriting
   a result under a match, spending terminal credits, and distinguishing a finite
   enumeration from a noncomputable choice. The generic [Kit](Staging/Kit.lean)
   addresses fixed prices and result extraction. It does not automate arbitrary
   mathematical invariants.
3. Require a fresh test to instantiate a nontrivial stateful pass through to a
   machine. The current full machine examples cover arithmetic and streams.
   Representation changes, recursion, allocation, and stateful service calls
   still need general provider implementations.
4. For flow, separate the update equation, sparse execution schedule, numerical
   contract and convergence theorem. The useful reusable interface is a local
   progress inequality plus charged accesses and permitted error. Check the
   eventual paper against that interface before choosing a data structure.
   See the [flow feasibility proofs](NEAR_LINEAR_FLOW_SCOPE.md).

The prototype is in `AlgoFramework/`. It adds no imports to Formalgo. For
a clean check run `python3 verify_lab.py` here, with `FORMALGO` pointing to a
built checkout if desired. It builds the prototypes into a fresh temporary
directory, checks the frozen module hashes and audits public theorem axioms.
