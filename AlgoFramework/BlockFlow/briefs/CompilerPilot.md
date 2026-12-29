# D20 compiler pilot

**Historical experiment log.** Later entries supersede early failures. Use [the compiler map](MaxFlowPort.md) for current interfaces and [the checkpoint](Resume.md) for open work.

## Existing adapter probe

`Impl/TrimLam.lean` defines the private `p4b_sumPhi`. It accepts an `IpmIn V n m J L K`, a scalar `l`, and a list of edge indices. For a nonempty list it makes five scalar requests to obtain the first term, recurses on the suffix, then makes one addition request. The empty list requests zero. `p4b_sumPhi_spec` proves the mathematical result under `link exact`; `p4b_sumPhi_within` bounds the requests by `1 + 6 * es.length`. `trimLamM` additionally uses group iteration, bisection, Boolean branching, and finite function construction.

`MachineTests/MethodFoldPilot.lean` accesses the existing declarations through Lean's `open private … from` facility without editing them. It provides an exact-real `Provider OpR Unit` and wraps the existing fold theorem in `Method.Solves` (`pilotFold`). `pilotTrim` wraps `trimLamM_spec` with its original representation and bisection hypotheses in the postcondition. `pilotTrimEval` also gives a closed, naturally indexed `Method.Solves` request for the unchanged `trimLamM`, using the existing `link_exact_eval` theorem.

The probes with the original adapters (`import Engine.MethodCompiler`) were

```lean
#method_check (pilotFold (n := 1) (m := 2) (J := 1) (L := 0) (K := 1)) using pilotProvider
#method_check (pilotTrimEval (n := 1) (m := 2) (J := 1) (L := 0) (K := 1)) using pilotProvider
```

Both failed at adapter selection with `Engine.Method.Solves.scalar rejected the implementation` and an application type mismatch. `Method.Solves.scalar` has source type `V × V → Method R V`. The actual fold source type is `IpmIn ℝ n m J L K × ℝ × List (Fin m) → Method OpR ℝ`; the trim source returns a finite function from a structured input and iteration count. The stream, transaction, iteration and object adapters expect other source predicates and were not candidates for these `Method.Solves` proofs. The fixed dimensions only made this a closed elaboration request.

## First general compiler extension

The extension uses the modern `Kernel.Solves` and `build_all` path. It adds a bounded read-only reduction of a structured input through a stateless service.

- `Engine/MethodFold.lean` defines `Method.foldMaprM`, in order element method, recursive suffix, combination method. `foldMaprM_link` commutes it with service reduction. `Provider.execute_foldMaprM` proves that a stateless provider closes the source to an ordinary right fold. The equality concerns results. Request order may be observable to a stateful provider, so such a provider is excluded by the theorem type.
- `Engine/CapturedRightFold.lean` extends the indexed-right-fold technique to a collection selected from a read-only context. The proof records the processed suffix and retained context using `Kernel.meets_forRange`. The cost is `2 * length + 5` abstract kernel units, paying for tests, updates, initialization and projection. The general `capturedRightFold` covers empty lists even for an uninhabited element type. `capturedRightFoldRows` specializes the read to the existing backend's default-element access primitive. The loop never selects the default.
- `Engine/MethodFoldCompiler.lean` supplies `Method.Solves.foldMapr` and the registered `Method.Solves.foldMaprRows` adapter. It exposes the complete seed and per-element closure to the proof-producing normalization pass. The backend must establish the machine action charge, representation and growth before publishing a certificate.

`Method.Within` counts oracle requests. It does not account for arbitrary pure input computations, which is why the new theorem has its own bounded traversal and uses the machine compiler to check the actions. The current backend accepts default-element row reads, so the registered adapter has an `Inhabited A` instance for its list element type. The unrestricted semantic adapter is available explicitly. The machine action parser currently rejects an arbitrary `match` over an optional lookup.

## Positive machine test

`MachineTests/MethodFold.lean` gives a client over an exact dependent multiplication/addition service, with input `List Nat × Nat × Nat`. Its proof asserts a right fold with a captured multiplier and seed. `build_all` compiles it from that proof and a stateless provider. It publishes the checked word, integer and real machine theorems with the original mathematical postcondition and the kernel cost `2 * length + 5` plus the standard input charge. All three `#machine_check` checks report standard axioms only. The integer and real targets encode this **natural-valued** client.

## Real P4b at the new boundary

`MachineTests/MethodFoldPilot.lean` proves `fold_source`, an equality of the original private `p4b_sumPhi` and the generic fold, for all dimension parameters and opaque scalar types. `pilotFoldNormalized` transports the original correctness proof through that equality and `foldMaprM_link`. The row-read adapter can then normalize this source with the exact provider. The normalized kernel shown by `#method_check` is

```text
(Algorithm.capturedRightFoldRows (fun x => x.2.2)
  (fun x a s =>
    x.1.coeff a * x.1.flow a /
      (1 + x.2.1 * (x.1.coeff a * x.1.flow a)) + s)
  (fun _ => 0)).kernel.Solves
  (fun x r => r = BlockFlow.Impl.p4b_phiList x.1 x.2.2 x.2.1)
  (fun x => 2 * x.2.2.length + 5)
```

This succeeds at the adapter/normalization boundary, including the actual scalar division in P4b. The subsequent `build_all` request fails with the checked diagnostic `Fin 2 has dependent or logical fields. Use a Domain for its data`. The next concrete gap is captured by `#guard_msgs` in the test. No P4b machine theorem is published. Representing finite indices, coordinate functions and nested list fields is still needed. The existing function frontend in `MachineKit/FunctionPlans.lean` has indexed-input and domain-presentation passes that may be reusable. Native exact real operations (especially division), word representation, and bit bounds remain compiler/provider work.

`trimLamM` has only the original adapter failure at this milestone. Lowering nested calls, bounded bisections and finite function output are later extensions. The first extension does not change frozen BlockFlow source or mathematical statements.

## Reproduce

From the repository root:

```bash
lake build +Engine.MethodFold +Engine.CapturedRightFold +Engine.MethodFoldCompiler
lake env lean AlgoFramework/MachineTests/MethodFold.lean
lake env lean AlgoFramework/MachineTests/MethodFoldPilot.lean
```

Repeat the original adapter selection diagnostics after the extension by appending these temporary commands to a local copy of the pilot test:

```lean
open BlockFlowCompilerPilot
#method_check (pilotFold (n := 1) (m := 2) (J := 1) (L := 0) (K := 1)) using pilotProvider
#method_check (pilotTrimEval (n := 1) (m := 2) (J := 1) (L := 0) (K := 1)) using pilotProvider
```

The registered row-fold adapter will additionally reject the original unnormalized source shape. `Method.Solves.scalar` still gives the same mismatch. The pilot test itself is expected to exit successfully because its final backend rejection is checked explicitly.

## Indexed input frontend

`Engine/MethodFunctionCompiler.lean` closes a solved method to an ordinary function via `Method.Solves.function` or the dependent-element `Method.Solves.foldMaprFunction`. The certificate frontend reuses `AnswerPlan.adapt`, `IndexedFold.present`, the ordinary function planner, and `Domain.Presents.solves`.

`MachineTests/MethodFunction.lean` uses a record with a runtime dimension `n`, coordinate function `Fin n → Nat`, and list `List (Fin n)`. Its noncommutative update `2 * weights i - accumulator` makes traversal order observable. The checked word, integer and real theorems hold for every `n`, including zero, and charge input encoding and linear traversal. The test also compiles a fixed `List (Fin 0)` input. `Domain (Fin 0) Nat` cannot have a total decoder, but the whole collection can be encoded using `Inclusion.index 0` followed by `Inclusion.list`. Both the empty index list and zero-coordinate function have empty encodings. Only the whole input needs an inhabitant. A growing runtime dimension should be a natural field of the input indexing later fields, retained by the record-to-sigma and family encodings.

The same frontend applied to the P4b fold (`MachineTests/MethodFunctionPilot.lean`) reaches this later rejection:

```text
the operation source.1.10 entry * source.1.11 entry /
    ({ cauchy := ↑1 } + source.2.1 * (source.1.10 entry * source.1.11 entry)) +
  state still refers to an index of the source type
```

The current family read recognition in `MachineKit/FiniteIteration.lean` (`dim?`) accepts natural and Boolean entries. Native real arithmetic and families of reals need scalar representation/provider work. Arbitrary exact real values cannot be encoded in a finite word, and even exact rational intermediates require bit growth control (a sum of fractions with pairwise coprime denominators can have a product denominator). The natural-valued machine tests do not solve that issue.

## Bounded method loops, standard monadic folds, and the full trim source

`Engine/MethodLoop.lean` defines `Method.iterateM` on arbitrary state and proves its link law, uniform request-cost bound and closing equations for a unit-state provider. `Engine/MethodFold.lean` contains the shared `Provider.unit_execute_bind` and `unit_execute_foldMaprM` lemmas. `Engine/MethodLoopCompiler.lean` registers the checked normalization equations. `MachineTests/MethodLoop.lean` compiles a nested traversal in which every outer bounded method iteration calls a method right fold on a variable-length input list. All three machine targets publish the original postcondition and a cost accounting for the outer and inner loops.

`Engine/MethodListFold.lean` proves the analogous closing and linking laws for Lean's standard `List.foldlM` and `List.foldrM`. `Engine/MethodListFoldCompiler.lean` registers them, the loop/fold link laws, and `Method.link_ite` for branches. `MachineTests/MethodListFold.lean` compiles a finite-coordinate result constructed by updating indexed cells in a monadic left fold. Its public output uses `Domain.coords 3 Nat` to report the original mathematical function, with work linear in the input index-list length.

`MachineTests/MethodLoopPilot.lean` checks the complete original P4b source. Test-only equalities identify its frozen recursive functions with the corresponding generic traversal forms (`foldMaprM`, `iterateM`, `foldrM`, `foldlM`). The equations preserve request order even for a stateful service. With the exact unit-state provider, the normalizer proves `trimClosed`: the original `trimLamM` postcondition for a closed function with **no residual `Method` or `Provider.run`**. It consists of the group fold, price-sum fold, threshold test, bounded bisection with nested fraction-sum fold, and final `Function.update`. The full trim compilation now fails at the representation stage with the precise checked diagnostic:

```text
the operation (source.1.coeff entry * source.1.flow entry + state).1 still refers to an index of the source type
```

The original source and mathematical proof are untouched. Complete source normalization of trimming is achieved; its word-RAM representation and bit complexity are still open. Replace the checked exact-real rejection diagnostics by positive machine tests when the corresponding representation work is implemented.

Additional reproduction commands from the repository root:

```bash
lake build +Engine.MethodFunctionCompiler +Engine.MethodLoopCompiler +Engine.MethodListFoldCompiler +MachineTests.MethodFoldPilot
lake env lean AlgoFramework/MachineTests/MethodFunction.lean
lake env lean AlgoFramework/MachineTests/MethodFunctionPilot.lean
lake env lean AlgoFramework/MachineTests/MethodLoop.lean
lake env lean AlgoFramework/MachineTests/MethodListFold.lean
lake env lean AlgoFramework/MachineTests/MethodLoopPilot.lean
```

## Native scalar presentation milestone

`MachineKit/ScalarLeaf.lean` registers the notion of a native scalar leaf, with natural, Boolean and real defaults and an extensibility attribute. `FiniteIteration` uses that interface for coordinate-family reads; `IndexedFold` chooses the identity inclusion for a leaf rather than exposing its Lean implementation record. The genuine P4b fold now has a checked `Domain.Presents` proof on a tuple of natural index lists, nested index lists, real-valued coordinate lists, and real scalar fields. The represented step contains `Coordinates.read` of the coefficient and flow lists, exact real multiplication, addition, division, and the accumulator. No finite index of the mathematical source remains. The next diagnostic is the natural planner's `MachineKit.Control.Layout` failure on that mixed real/natural input (the old planner tries to decompose real cells as Cauchy quotients). The full trim probe advances past the initial real family read but still has a source index inside the continuation of its nested fold and branch; its exact updated diagnostic is checked in `MethodLoopPilot.lean`.

The portable natural-valued real target continues to be subject to its original arithmetic restrictions. Native real execution needs a direct real-data machine backend, which is being developed separately.

## Native real indexed fold

The separate native backend in `Engine/NativeRealScalar.lean` and
`Engine/NativeRealFold*.lean` now compiles indexed scalar right folds to
`Formalgo.RealRAM.withDivision.semantics.SolvableWithin`. The checked
instruction graph uses real-valued cells, direct arithmetic instructions,
and actual load/store instructions. Address checks require exact
natural-valued reals. A run executes each scalar expression node once
per selected index, loads each coordinate with two instructions, and
charges the reverse scan, tests, final store, and halt. The input can
have a runtime dimension and repeated or arbitrarily ordered indices.
Both empty dimensions and total division at zero are covered.

`NativeRealFoldView` retains the original structural representation in a
suffix of the explicitly specified tape layout. The checked
`source_roundTrip` and `coding_roundTrip` theorems recover the original
input and the appended stream. A source with table width `w` uses a fixed
register/scratch prefix followed by `n*w` real cells, one natural-valued
cell per selected index, and the original encoded data. The time bound
`sourceWork` includes the length of this complete encoding in addition
to the instruction count. Standard tape coding initializes the encoded
input; packing from other existing machine representations would require
a separate copying/layout conversion theorem.

`build_native_real` is a source certificate compiler for a right fold over
a finite index list. It recognizes arithmetic operations, a direct
input field or a closed initial accumulator, coordinate reads, scalar
parameters, and closed program constants. Its expression evaluator on
the projected input is checked against the full original source; the
source correctness proof supplies the unchanged requested postcondition.
The checked theorem's `sourceWork` argument displays the generated view
and structural domain for audit with `#machine_check`.

`MachineTests/NativeRealFoldCompiler.lean` compiles a genuine method
with runtime dimension, division and order-sensitive subtraction, including
unused original input fields. The original P4b fold has a positive
machine theorem in `MachineTests/NativeRealFoldPilot.lean`. The audited
view of `realFoldMachine` is

```lean
fun source =>
  { n := 2
    rows := fun entry column =>
      [source.1.coeff entry, source.1.flow entry].getD column.val 0
    order := source.2.2
    parameters := fun parameter => [source.2.1].getD parameter.val 0
    initial := 0
    retained := [] }
```

The retained source suffix is supplied by `sourceCoding`, using the
entire original indexed-input domain. Its projected view contains no
precomputed scalar arithmetic. The expression compiler emits the product,
scaled product, denominator addition, division, and accumulator addition.
The theorem retains the original source input and postcondition
`r = p4b_phiList x.1 x.2.2 x.2.1`, with standard axioms only.

```bash
lake build +MachineTests.NativeRealFold +MachineTests.NativeRealFoldCompiler +MachineTests.NativeRealFoldPilot
lake build +MachineTests.MethodFunctionPilot +MachineTests.MethodLoopPilot
```

The earlier portable tests continue to fail at their checked native-data
representation diagnostics. The native theorem establishes exact
unit-cost real machine semantics, while word/integer scalar encodings,
precision and intermediate-value growth remain open. The complete
trimming method still requires a controller with mutable parameters,
scalar branches, bounded iteration and a finite-coordinate output code.

## Native real bounded controller and complete singleton-group trim

The framework now has verified native-real register actions in
`Engine/NativeRealControl*.lean` and `Engine/NativeRealAction*.lean`.
Every action carries a finite instruction graph, an ordinary mathematical
state transition, and a charged instruction count. Its execution theorem
preserves the immutable row table, selected index list, metadata and
retained source payload. A scalar assignment and branch may change
registers, and a repeated scan installs its seed and resets its cursor
and guard in three instructions. A protected real-valued countdown
executes exactly its initial natural floor many iterations; for a
natural input converted to a real, this is exactly the source count.
The counter test and decrement are actual machine instructions.
A mathematical iteration-view theorem relates a changing register state
to the original source state and its invariant.

`Engine/NativeRealController{Quote,Plan,Equations,Compiler}.lean` reifies
the bounded controller form: an initial indexed reduction compared
against a scalar threshold, an early scalar result, or a bounded
two-real-coordinate iteration whose step compares another reduction
on the same dataset and selects a new pair. It uses simultaneous
assignment through two temporary registers. It accepts an ordinary real
result or a singleton real-coordinate family, either of which has an exact
one-cell real output code. The reifier constructs proofs of the initial
state, protected counter and static source parameters, iteration-state
equation, final projection, scalar comparison, and the original result
equation. It does not assume that arbitrary source fields or computations
can be precalculated as part of the input view.

`MachineTests/NativeRealAction.lean` checks repeated scans under a
protected countdown. `MachineTests/NativeRealControllerCompiler.lean`
checks a separate dynamic-dimension source with both state coordinates
updated, an input threshold and scalar result. The actual complete
singleton-group P4b trimming method compiles through
`MachineTests/NativeRealTrimPilot.lean`:

```lean
build_native_controller realTrimMachine from trimClosed
#machine_check realTrimMachine
```

The generated ordinary machine theorem has actual native real division
and the postcondition

```lean
fun p lam => lam = BlockFlow.Spec.evalExact (BlockFlow.Impl.trimLamM p.1 p.2)
```

for the full original `IpmIn ℝ 1 2 1 0 1 × Nat` input and
`Fin 1 → ℝ` output. The retained input uses the original structural
record domain; the generated read-only table and register initialization
are visible in the checked theorem. The table contains only the coefficient
and flow coordinates. The index list is the singleton group's original
members. Five mutable registers hold the two endpoints, two
simultaneous-update temporaries and the natural iteration count;
the remaining two scalar parameters are the original group's load and
group size. The scalar initialization is a list of zeros, the input
count, load and group size. Neither the midpoint nor any quotient is
precomputed by the input representation. The controller's work includes
the actual scans, scalar expression instructions, branches, countdown
steps, output store, halt and complete input encoding length. The
published theorem has standard axioms only.

```bash
lake build +MachineTests.NativeRealAction +MachineTests.NativeRealControllerCompiler +MachineTests.NativeRealTrimPilot
```

This concrete trim theorem has fixed dimensions and one group. The generic
controller itself permits a runtime row-table dimension and arbitrary
index-list length; the separate compiler regression exercises that.
Covering a variable number of groups requires a shared coefficient/flow
table, flattened member-index slices with group offsets, indexed group
metadata reads and result stores, and a group loop charging each member
traversal. No per-group duplication of the entire table is justified by
the current theorem.

The native real target establishes exact arithmetic semantics. It does
not imply a word-RAM trim theorem: arbitrary reals do not have finite
word codes, and exact sums of general rational fractions can have
denominators with bit length linear in the number of selected terms.
The next word-realization tasks are independent of the native theorem.
They need a finite scalar representation, checked word-size and
intermediate bounds, division and quantization error laws, and source
postconditions robust to ambiguous comparisons. The original exact
`OpR` correctness proof cannot be discharged by approximate replies.

## Word-only natural arithmetic and fixed-grid scalar kernels

`MachineKit/WordDispatch.lean` now publishes `build_word` from the same
natural IR certificates, with the exact original source and result
domain codes and the existing polynomial word-size/growth proof.
The explicit word operation set includes natural floor division.
The word command locally selects primitive division and remainder,
retaining the scalar expression for the growth analysis. The default
`build_all` continues
to choose the existing software quotient for its common arithmetic
targets. The static word support theorem uses the verified lowering's
operation-support law. The growth analysis can bound a quotient or
remainder by its numerator, including zero divisor and
magnitude-reducing iterations.

`MachineTests/WordDispatch.lean` checks actual TD word RAM theorems for
the quotient of natural inputs, a variable-size indexed division fold,
and a represented finite-function output. The scalar quotient has
constant work before encoding overhead, and the indexed fold has
linear traversal work. The test also forces a native-division certificate
through the common target dispatcher and checks its explicit rejection.
The earlier natural and native-real machine tests pass unchanged.

`Engine/FixedGrid.lean` gives a signed scalar representation as natural
positive/negative parts of an integer numerator with common grid
resolution `1/S`. It uses the existing canonical signed-integer domain,
with explicit natural formulas suited to the compiler. Addition,
subtraction and comparison are exact on the common grid; multiplication,
division and rational constant conversion truncate toward zero back to
the grid. Division by represented zero produces exactly zero.
`FixedGridError` proves a strict absolute error less than one grid unit
for each rounded operation on the represented values whenever `S>0`.
`FixedGridBounds` bounds the pre-truncation cross products and the
scaled division numerator. A single operation's intermediate envelope
is polynomial in the scale and component magnitudes. The TD certificate
checks that this growth fits its selected word width. Canonical output
has a numerator magnitude controlled directly by its decoded-value cap.

`FixedGridApprox` is the additional error relation between a mathematical
real and its finite representation. It proves the addition/subtraction
error sum, multiplication perturbation and one-grid-unit error,
division error with an explicit nonzero denominator margin, and
comparison soundness when error enclosures are separated.

`MachineTests/FixedGrid.lean` uses `build_word` to publish actual TD
word RAM theorems for signed grid multiplication and division. Their
result postconditions concern canonical finite representations and
the stated real-value absolute error; the quotient theorem also
preserves totalized zero division. These are constant-operation
kernels on a chosen finite grid, including the integer quotient
computations. Negative numerators, negative denominators and a
noncanonical numerator pair representing zero are covered.

```bash
lake build +MachineTests.WordDispatch +MachineTests.FixedGrid +Engine.FixedGridApprox +Engine.FixedGridBounds
lake build +MachineTests.MethodFunction +MachineTests.MethodLoop +MachineTests.MethodListFold +MachineTests.MethodFunctionPilot +MachineTests.MethodLoopPilot +MachineTests.NativeRealFoldPilot +MachineTests.NativeRealTrimPilot
```

These kernels establish the finite arithmetic and local error laws.
A complete word-RAM BlockFlow solver additionally needs explicit
range and accuracy budgets, the grid choice bounded polynomially in
the original instance scale, and correctness under rounded branch
decisions. The P4b threshold test should use an interior target with
error margins and a grid-safe upper endpoint; a boundary comparison at
exactly the mathematical threshold is not stable under arbitrary
approximation. The current exact native-real trim theorem remains
valid independently.

## Rounded nonnegative trim with a checked word machine

The approximate grid trim retains the original mathematical group-load
contract. `Engine/NonnegativeFraction.lean` bounds the sensitivity of
`p/(1+lambda*p)` and its list sum in both the row product and the
parameter. For a nonnegative grid denominator `S>0`,
`Engine/FixedGridFraction.lean` computes the coefficient/flow product
from the two finite input numerators and performs the scaled fraction
with two further roundings. Its sum error bound is
`rows.length * (ep + (1+M)/S)`, where `ep` encloses the represented
product error and `M` caps the represented product.

`Engine/GridBracket.lean` proves the integer midpoint and bracket
invariants and width bound. `GridBracketRobust` needs only correct
accepted/rejected endpoint enclosures, so comparison ambiguity within
an interval is allowed. `FixedGridTrim.choose_good` uses the threshold
`2*sumNumerator <= 5*loadNumerator` (ties accepted) and a downward
rounded upper endpoint `S*S*rows.length/loadNumerator`. The true load
`z>0` is enclosed by the grid load in `[z, 1.1*z]`. Each of the total
sum estimation error, the one-grid-index width contribution, and the
exact-halving width contribution is at most `z/8`. Under these
assumptions the decoded multiplier is nonnegative, its product with `z`
is at most the number of rows, the resulting true sum is at most `3*z`,
and whenever the multiplier is positive the sum is at least `2*z`.
The zero branch and empty lists are included.

The first word compiler probe failed at the moving midpoint
`lo+(hi-lo)/2` because a separate prepared quotient plan lost the
relationship between the lower endpoint and its increment. The word
planner now leaves native division in the scalar expression. Software
division plans remain selected for the common-operation targets.
`ScalarBounds.room?` proves that dividing or taking a remainder of an
increment with an existing room bound preserves the bound. The new
`MachineTests/GridBracket.lean` iterates a midpoint toward a fixed
upper endpoint and checks the resulting machine theorem and bound.

`Engine/FixedGridTrimWord.lean` publishes `Engine.FixedGridTrim.compiled`
from the actual `chooseIndex` source, using `build_word`. The input is
`Nat × Nat × Nat × List (Nat × Nat)` (grid denominator, upper load
numerator, bisection count, coefficient/flow numerator pairs). The
machine theorem retains both exact finite output equality and the
conditional real approximation guarantee above in its result predicate.
Both the initial fraction sum and the inner fraction sum in every
bisection step are compiled from source. `MachineTests/FixedGridTrim.lean`
checks the TD word RAM theorem, empty and threshold-tie cases, and a
positive multiplier computed by bisection.

`BlockFlow/Ipm/GridTrim/Contract.lean` proves that all groups satisfying
these representation and precision assumptions yield the actual
`Trim.Admissible` predicate and original upper-load bound. Its input
agreement uses the original `IpmIn Nat` coefficient and flow fields,
with each member list enumerating its group exactly once.
`GridTrim/Rounded.lean` derives the product accuracy from simple
coordinate rounding: coefficient and flow errors at most `1/S`,
and the load rounded upward by at most `1/S`. `GridTrim/ScaleBounds.lean`
selects `S = B^52` where `B = dyadicScale R`. The bounds in
`GridTrim/Active.lean` use the actual driver's active-state facts
(coefficient ≤ B, flow ≤ B^10, group sum ≤ B^12, load ≥ B^-25,
edge count ≤ B) to discharge every precision inequality. It chooses
`75*scaleBits R + 3` halvings from the public data scale, at most
`78*scaleBits R` for R≥2, and establishes the actual `Driver.TrimOK`
contract. No evaluation of the true group-load ratios is needed to
choose this depth.

```bash
lake build +MachineTests.GridBracket +MachineTests.FixedGridTrim +MachineTests.WordDispatch +MachineTests.FixedGrid
lake build +BlockFlow.Ipm.GridTrim.Active
```

The word theorem currently executes one group at a time. The finite
representation agreement and its polynomial precision are checked for
all groups, but arranging the runtime collection of groups and output
indices into a single machine computation is a separate compiler step.
The representation premise does not execute arbitrary real rounding;
maintaining that premise through the complete numerical driver also
requires further work.

## Runtime batched trim over shared indexed storage

The batch input has one grid denominator and one bisection depth, a load
numerator list, a shared coefficient/flow numerator-pair table, and
`Segments` cumulative ends with one flattened member-index payload.
Group count and row counts are runtime values. The arithmetic source
reads a group member index and uses it to select the two original words
of the shared table. It never constructs the per-group list of products
or duplicates the coefficient/flow table. Its mathematical `argument`
view retains the row list only in the specification.

A direct map over a list of variable-length groups failed because the
ordinary flat-row codec requires a fixed row width. Switching to shared
segmented storage exposed two smaller generic indexed-frontend gaps.
`IndexedFold` now represents natural `List.range` whose length depends
on encoded list fields, and projections of total `List.getD` reads of
pair values. `MachineTests/IndexedRange.lean` checks both changes in a
word machine computing a selected column. The original natural and
native-real machine tests still build.

Unconstrained automatic inference of the entire batch produced a large
state-dependent aggregate growth expression. The compositional
`Engine/GridBracketPlan.lean` instead accepts a certified Boolean test
subroutine and a price depending only on its immutable parameter. It
proves a full bounded bisection plan with explicit per-test and loop
cost. `Engine/FixedGridTrimIndexed.lean` proves that the indexed fraction
sum and trim equal their original list-based source, for arbitrary row
observations. `FixedGridTrimIndexedPlan` builds a range fold for the
fraction sum and uses the reusable grid search plan. A group with `k`
member observations and depth `nb` has work `(nb+1)*(2*k+13)+5`.

`Engine/FixedGridTrimBatchWord.lean` uses `Algorithm.tabulate` to allocate
the result list once and fill each group entry via the indexed plan.
The actual checked TD word RAM theorem `Engine.FixedGridTrim.Batch.compiled`
retains the `List.Forall₂` guarantee of the single-group `Valid` predicate,
so the universal mathematical approximation contract holds for each
corresponding output. For the sum `v` of clamped group row lengths and
`J` load words, its certified plan work is
`(nb+1)*(2*v+13*J)+11*J+5`; the machine theorem includes the standard
input charge once. Malformed offset tables are totalized and their actual
row visits are charged even when they overlap. `MachineTests/FixedGridTrimBatch.lean`
checks the theorem, different groups reading distinct table positions,
a positive trim, an empty group, and zero groups.

The actual BlockFlow encoding in `BlockFlow/Ipm/GridTrim/Batch.lean`
uses one coefficient/flow pair per original edge and one member index per
member-list entry. The group order determines output positions and the
stored member order determines every row observation. `batch_argument`
proves equality with the original `rows` view at each group, and
`active_batch_good` transfers any `Batch.Valid` output to the actual
active driver's `TrimOK` under the coordinate-rounding premise.
`Engine/FixedGridTrimBatchCost.lean` proves the canonical visit count and
exact serialized input word count. `GridTrim/BatchCost.lean` uses the
actual member partition to obtain `v=m`, input length `3*m+2*J+6`, and
the total machine budget (before its uniform implementation factor)
`(nb+1)*(2*m+13*J)+3*m+13*J+12`. At the active-state public depth this is
at most `1300*m*scaleBits R` for R≥2 and m≥1.

```bash
lake build +MachineTests.IndexedRange +MachineTests.FixedGridTrimBatch +BlockFlow.Ipm.GridTrim.BatchCost
```

The runtime batch is now a single word machine with shared read-only
input and one allocated output array. The driver must still maintain the
finite scalar rounding relation and the segmented input representation.
The input encoding counts the structural offsets, member indices and
numerators, and the cost includes reading that code. Forming or updating
that representation within a larger machine needs its own charged
composition theorem.

## Word width and charged cumulative offsets

`Engine/WordMetric.lean` proves the standard natural-code metric upper
bound from the individual word caps and encoded length. It also relates
this metric directly to `TDAlgorithm.wordSize`. In
`BlockFlow/Ipm/GridTrim/Metric.lean`, the actual rounded active-state
numerators are at most B^63: their decoded values are at most B^10
plus one grid unit, with S=B^52. The member indices, cumulative ends,
list lengths, depth, denominator and full serialized length also fit
B^64. Thus the input metric is at most `2^(64*scaleBits R)` and the TD
word size is at most `width + scale*(64*scaleBits R + 1)`, where the
compiled algorithm fixes `width` and `scale`. This links the compiler's
checked polynomial intermediate-growth proof to the original data scale.

`Engine/SegmentPacking.lean` provides a faithful length-table plus
flattened-payload domain for arbitrary nested rows, including empty
rows. `packPlan` computes cumulative ends via a single prefix scan,
charges `lengths.length+3`, and retains the original payload. Its
correctness on the length-table encoding is a checked equation to
`Segments.encode`. `MachineTests/SegmentPacking.lean` publishes an
actual word theorem on the original mathematical nested-list type.

`SegmentPackingBounds` proves that clamped rows from computed ends
never collectively visit more than the payload length. It gives a
closed expression for the sum of the first k clamped row lengths,
including malformed lengths and extra requested rows.
`FixedGridTrimBatchPacked` composes the prefix scan and batch plan in one
word machine, with the depth, shared coefficient/flow table and member
payload retained throughout. The resulting `packedCompiled` theorem has
work `lengths.length+3 + (nb+1)*(2*payload.length+13*J)+11*J+5`
before input overhead. It guarantees the same groupwise robust trim
contract after formation of the end table. The durable test
`MachineTests/FixedGridTrimPacked.lean` checks variable group counts,
empty groups and a malformed length table whose row visits are clamped.

`FixedGridTrimBatchPackedMetric` proves that the length-table input
metric is bounded by the corresponding end-table metric, since each
length is bounded by its end and the code length is preserved.
`BlockFlow/Ipm/GridTrim/Packed.lean` establishes the actual active-state
`TrimOK` contract for the composed packing and trim machine. The exact
canonical total budget adds J+3 to the preceding batch budget and is at
most `1304*m*scaleBits R`. Its word-size bound is unchanged.

```bash
lake build +MachineTests.SegmentPacking +MachineTests.FixedGridTrimPacked +BlockFlow.Ipm.GridTrim.Packed
```

The structural representation still supplies the member ordering and
flattened payload, with the original coordinate numerators. The machine
now computes the cumulative ends itself. It does not assume arithmetic
combinations of numeric inputs have been prepared, and it charges the
length scan, all member visits, and one read of the complete input code.
Maintaining the rounded coordinate relation through later IPM moves and
refinements remains the next numerical-composition problem.

## Applying the finite trim multiplier to the point

`Engine/FixedGridTrimApply.lean` evaluates the exact rational update
`f/(1+lambda*a*f)` of three nonnegative common-grid inputs using a single
final floor quotient. For denominator S and integer numerators L, A, F,
the returned numerator is `S*S*S*F / (S*S*S + L*A*F)`. The intermediate
natural products have polynomial magnitude and the compiler verifies
all word fits. The error against the decoded triple is less than one
grid unit. For a mathematical positive coefficient `a`, the update is
nonexpansive in `f` and the coefficient error is bounded by
`(f/a)*|aRepresented-a|`, uniformly in the nonnegative multiplier.
Thus its complete error against the exact mathematical flow update at
the same decoded multiplier is at most `1/S + ef + (f/a)*ea`.

`FixedGridTrimApplyWord` is a checked TD word RAM theorem for the entire
variable-size edge update, with one additional edge-to-group index
column to select the corresponding multiplier. Each flow update uses
only the original row pair and that multiplier, and the output array is
allocated once. `FixedGridTrimCompleteWord` composes the counted-input
prefix scan, the robust batch trim and the per-edge application in one
word machine, returning both the group multiplier list and updated flow
list. It retains the shared original table between passes and has
additional application work `3*m+7`. `MachineTests/FixedGridTrimComplete.lean`
checks both machine theorems, the zero-multiplier branch, zero coefficient
and flow, and an actual nonzero trim followed by its update.

`BlockFlow/Ipm/GridTrim/ApplyBounds.lean` uses the actual active-state
coefficient reciprocal bound `1/a ≤ B`, flow bound `f ≤ B^10`, and exact
trimmed-point lower bound `B^-25`. At S=B^52, the rounded output flow
is positive, no greater than the original represented flow, and differs
from the exact trim under the same decoded multipliers by at most
B^-40 (and relative error B^-15). `GridTrim/Complete.lean` transfers
both returned arrays to these statements and the original `TrimOK`
contract. `GridTrim/CompletePoint.lean` decodes the entire rounded
lifted point by retaining the original rounded slack and load
coordinates. With a one-grid-unit slack-rounding premise, every
coordinate is positive and has the same absolute and relative error
bounds. `GridTrim/CompleteCost.lean` gives the input size `4*m+2*J+7`,
total budget at most `1316*m*scaleBits R` on the canonical active-state
input, and the same TD word-size estimate as before.

```bash
lake build +MachineTests.FixedGridTrimComplete +BlockFlow.Ipm.GridTrim.CompletePoint +BlockFlow.Ipm.GridTrim.CompleteCost
```

The exact `TrimOK` predicate is established for the selected
multipliers. The computed point is related quantitatively to the exact
trimmed point. The driver refinement invariant for this rounded point
requires perturbation estimates with the remaining stage accuracy
budget. In particular the final scheduled Γ is much smaller than the
B^-40 absolute update tolerance, so further refinement composition
will require a finer grid and explicit reserved margins.

## Conservative grid trimming and the refinement invariant

The finer grid `sharpGrid R` has denominator B^240. The previously
proved rounded-input contract and robust search depth remain sufficient
on every grid whose denominator is at least B^52 (`GridTrim/Finer`).
An accepted multiplier also gives the stronger group upper bound
23z/8 (`Engine/FixedGridTrimMargin`, `GridTrim/UpperMargin`). This
leaves room to decrease the represented load by rounding.

`Engine/FixedGridLower` and `FixedGridTrimLowerApply` give one-sided
lower enclosures. The flow update first increases the represented
coefficient numerator by one and takes the saturated predecessor of
the flow numerator. The final quotient rounds down. Consequently the
represented new flow is bounded above by the mathematical trimmed
flow, with absolute error at most `3/S + (f/a)*2/S`. Slack and load
use saturated predecessors. At S=B^240 the active-state coordinate
bounds make all these lower enclosures strictly positive, with
absolute error at most B^-227 and relative error at most B^-202.

The exact trim itself admits tighter potential and residual estimates
(`ProgressMargin`, `SharperTrimInv`). Retaining the quadratic term in
the Cauchy estimate bounds its potential increase by twice the barrier
budget and gives J ≤ 3Γ; its weighted residual is at most
19√(mΓ). For a constant cost gradient, `LinearPerturb` proves that
coordinatewise downward perturbation cannot increase the stage cost,
and the weighted residual grows by at most the relative perturbation
times the stage barrier coefficient bound. `PrecisionMargins` shows
this increase fits the actual scheduled Γ budget. With the existing
potential transfer estimate and the strict group upper bound, the
resulting lower point satisfies the original `Driver.TrimmedInv` with
its existing budget 5Γ (`LowerTrimInv`, `SharpTrim`). Coefficients
and mathematical group identity are retained from the input; slack
rounding has its own one-grid-unit premise. The new point admits
exactly represented flow, slack and load numerators on the same grid.

`Engine/FixedGridTrimLowerWord` and `FixedGridTrimLowerComplete`
compile all four output arrays in one actual TD word RAM execution:
chosen group multipliers and conservative flow, slack and load
updates. The machine prefix-packs the counted member table, runs
variable-J robust trim, and appends the one-sided output scans.
`GridTrim/SharpWord.active_sharp_word_inv` establishes the original
refinement invariant for the decoded machine output on the canonical
active-state input, under the original active-state and rounding
premises and constant gradient. It derives the exact finite choice and
output equations from the compiled machine postcondition. The
physical input code length is `5*m+2*J+8`; `SharpCost` gives the
complete budget at most `1328*m*scaleBits R`. `SharpMetric` bounds
every input word and the full code length by `2^(252*scaleBits R)` and
the chosen TD word size by `width + scale*(252*scaleBits R+1)`.

```bash
lake build +MachineTests.FixedGridTrimLower +BlockFlow.Ipm.GridTrim.SharpMetric
```

The regression checks an actual nonzero trim followed by conservative
updates, with zero and saturated predecessor cases and empty arrays.
The trim boundary carries the original stage and price data as
mathematical state. This yields a checked rounded primal point with
the original trimmed invariant; the subsequent scalar-response and
price arithmetic still require finite numerical implementations and
error propagation through the refinement driver.

## Finite dyadic regularizer and inverse

The paper's regularizer H is piecewise affine with dyadic breakpoints
and integer values. `Engine/Library/CappedPower` supplies a generic
constant-state plan for `min cap (2^e)`. It stops on exponent exhaustion
or cap saturation. Two certified prices for the same kernel are
`2*e+3` and `2*(log2 cap+1)+3`; the latter is logarithmic in the
explicit cap even if an out-of-range exponent is enormous. The update
uses saturated natural subtraction to implement clipped doubling,
so the machine's checked intermediate word growth is polynomial for
all finite inputs.

`Engine/FixedGridDyadic` evaluates H on signed numerator pairs. It
finds the actual branch j by `ratioLength (|numerator|+S) S`, computes
the capped dyadic power, and performs a single quotient to obtain
`floor((|numerator|+S)/2^j) + j*S - S` before restoring the sign.
For Hinv the branch is the integer quotient `|numerator|/S`; its
integer slope makes `2^j*(|numerator|+S-j*S)-S` exact on the grid.
The inverse receives an explicit natural cap. A too-small cap
saturates the finite operation and the exact inverse postcondition
requires its stated cap premise.

`FixedGridDyadicPlan` compiles both operations to actual word RAM,
composing the preexisting quotient-logarithm plan and the capped
power plan. Forward work is `4*j+9` and inverse work is
`2*(log2 cap+1)+6`, before input overhead. `Gen/BregGrid/Regularizer`
proves the forward one-unit error against the actual BlockFlow H,
and the exact inverse equality under an adequate cap. It also
proves H is nonexpansive using the existing scalar Bregman bounds.
For a represented argument within e≤1/4 of H(y), a supplied cap
at least `2*(1+|y|)` suffices for the inverse branch. The resulting
inverse value differs from y by at most `2*(1+|y|)*e`, using the
original Hinv perturbation theorem. `Gen/BregGrid/Word` specializes
the checked TD word RAM theorems to these actual real-law
postconditions, including the finite output equations.

```bash
lake build +MachineTests.CappedPower +MachineTests.FixedGridDyadic
```

The durable regressions include zero, shared breakpoints, interior
truncation, negative and noncanonical numerators, and a saturated
inverse cap. The forward and inverse have finite polynomial-growth
execution contracts. Their integration into the scalar-response
kernel still needs a rounded open-barrier equation, robust search,
polynomial caps and quantitative propagation into the driver budget.

## Finite scalar block response

`Engine/FixedGridRational` computes `(A-B/(1+h*t))/R` from signed
common-grid coefficients. The actual arithmetic forms the exact
unscaled inner denominator `D=S^2+h_num*t_num`, then the signed
numerator `A_num*D-B_num*S^2` and denominator `R_num*D`. A single
final quotient rounds onto the grid. `FixedGridEquation` composes
this rational arithmetic with the dyadic H evaluator and an exact
subtraction of the represented right side. The complete scalar
observation has two grid-unit truncations. `RealQuotientBounds` and
`Gen/BregGrid/ScalarEquation` bound its error against the actual
mathematical `phiS` using separate positive denominator margins
and explicitly bounded coefficient errors.

`Engine/GridRoot` proves robust sign bisection with uncertain endpoint
observations and an explicit final grid spacing term.
`FixedGridEquationSearch` applies it to a signed lower numerator and
nonnegative integer span, computing every observation internally.
`FixedGridEquationBracket` also computes the initial bracket itself:
two capped powers provide the positive dyadic endpoint and the
negative endpoint rounded toward zero using the represented h.
The complete execution theorem `autoCompiled` composes both bounded
power calls, the exact finite bracket construction, and the bounded
bisection with the scalar observation. It never requires a caller to
supply the result of an arithmetic observation or a computed bracket.

`Gen/BregGrid/BracketRounding` bounds the actual negative endpoint
error by `δ=1/S+e/α²`, where e bounds coefficient rounding and both
true and represented h are at least α. The positive endpoint is
exact under its power cap. `BracketRegion` uses the analytical
up/down cap conditions of the original scalar solver. If
`h*δ ≤ 1/(2*2^nDown)`, the computed bracket remains above both
barrier poles and its lower endpoint's residual is bounded by the
Lipschitz constant times δ. The bisection result has strictly
positive mathematical denominator and absolute root residual at most
`evalError + endpointError + L*(span/2^nBis+1)/S`.
`ScalarWord.scalar_word` is the actual TD word RAM theorem with
this mathematical contract and the exact finite output equation.

`Rbcd/Scalar/GridResponse` transfers a valid machine response to the
original `IsApproxBlockResponse` predicate with its original magnitude
bound, provided the computed residual fits the original tolerance.
Its bracket conditions follow from the mathematical trial rate and
up/down caps and explicit finite rounding and precision premises.
`Gen/BregGrid/ScalarPrecision` gives an error-scale coefficient P
such that the entire residual is bounded by `P*q+2*L*T/2^nBis`,
where q bounds both the grid unit and the already accumulated
coefficient error. `ScalarPrecisionBounds` proves P≤14M^7 and
L≤2M^5 when the true coefficient and trial magnitudes and the
reciprocals of all denominator margins fit a common scale M.

`Driver/ScalarGridSettings` and `Driver/ScalarGridResponse` use the
actual driver data and trial caps, with B=dyadicScale R. Taking
M=B^(4k+100), reference error q=B^(-62k-2160), power cap B^(4k+99),
and depth `(58k+2058)*scaleBits R` suffices for the original
root tolerance (at least B^(-34k-1454)). The physical common grid
can be any denominator S≥B^(62k+2160), allowing additional precision
for the arithmetic that computes the coefficients. These larger
precision settings are independent of the current exact response.
`scalarGrid_conditions` discharges the finite root's bracket and
residual premises, and `scalarGrid_response` returns the original
approximate block response under the stated coefficient-error
relation. The earlier trim grid is considerably coarser than this
scalar response's conservative precision bound.

`FixedGridEquationMetric` proves the input code has exactly fifteen
natural words. Given its metric at most 2^b, the complete work bound
including input is `4*(b+1)+(nBis+1)*(12*b+31)+32`.
`Driver/ScalarGridMetric` bounds the code metric on canonical
coefficients by B^(g+4k+101) for physical denominator at most B^g,
where g≥62k+2160, using the actual coefficient magnitude and rounding
bounds. The chosen TD word size is at most
`width+scale*((g+4k+101)*scaleBits R+1)`.

```bash
lake build +MachineTests.FixedGridEquation +BlockFlow.Ipm.Driver.ScalarGridMetric
```

The durable tests check actual evaluator, supplied-bracket,
computed-bracket, and real-contract TD word theorems with standard
axioms only. The finite examples give zero, positive and negative
responses, and exercise the totalized zero-grid/zero-cap case.
The scalar parameter encoding still requires approximating the
current block rate and right side from the actual state. Computing
these values, the predicted and corrected prices, and extending the
trial perturbation budget to the rounded price and sampling updates
are outstanding numerical-composition steps.

## Finer trim boundary and finite sparse price arithmetic

The same conservative trim program operates on any S≥B^240.
`GridTrim/FinerLowerPoint`, `FinerLowerInv` and `FinerWord` retain
its original one-sided perturbation bounds and the frozen fivefold
`TrimmedInv`; they use only monotonicity of the grid errors and the
already established exact trim margins. Its full work remains
at most `1328*m*scaleBits R`. `FinerMetric` bounds its input metric
by B^(g+12) for S≤B^g, so a finer common grid remains within the
logarithmic TD-word model.

`Engine/FixedGridDot` accumulates signed sparse dot products and
weighted absolute rate sums on the squared grid using exact natural
numerator arithmetic. Each row supplies its coefficient, current
value for the rate, and observed value for the dot product. Sign
normalization is performed after accumulation. `FixedGridDotPlan`
provides a checked word theorem and a generic indexed-view plan.
`FixedGridDotError` retains the data errors of both sums without
per-term quotient rounding. `FixedGridDotCache` proves that replacing
one row's contributions maintains the exact finite totals, including
natural subtraction for the nonnegative weight. Its local replacement
is also compiled. This permits cached column sums Mᵀr and colB to be
maintained without traversing an entire column at every price prediction.

`FixedGridPrice` composes the exact reduction and H evaluator with
one final quotient for the rate-normalized residual. It provides
checked word programs for a predictor, the block rate/right side,
and a signed price correction. `FixedGridPriceCached` evaluates the
same finite predictor from the two cached totals, with work
`4*log2(|parts of v|+S)+9+2*(log2 cap+1)+8`, independent of column
length. `FixedGridPriceError` proves the scaled-numerator formulas
and one-unit quotient error. `Gen/BregGrid/LocalPrice` bounds the
actual exponent, predicted price, rate and block right side from
explicit header error and separate dot/weight cache errors. The
inverse branch cap is explicit and the output amplification uses
the already proved inverse perturbation law. `PriceCorrection`
provides the corresponding error for a single supported matrix
entry relative to the exact correction of the selected approximate
primal response. `PriceWord` publishes the actual TD word RAM
theorems with these real contracts.

`Rbcd/Scalar/GridPrice` aligns these expressions with the actual
singleton-block `predict`, `blockRate`, scalar right side and
`blockStep`. Its sparse row relation uses the original represented
row order and the existing support/injectivity facts. It proves
that the finite rate and right side, combined with the original
barrier parameters, satisfy the scalar equation coefficient-error
premise. The final global numerical state and sampling process
still require composition of these local kernels and an explicit
perturbation allowance for the rounded price corrections.

```bash
lake build +MachineTests.FixedGridPrice +BlockFlow.Rbcd.Scalar.GridPrice +BlockFlow.Ipm.GridTrim.FinerMetric
```

The durable price tests include signed cancellation, exact cache
replacement, empty support, a nontrivial predicted price,
computed rate/right side, and positive and negative corrections.
All published machine theorems are checked for standard axioms only.
## Composed sparse scalar block solver

`Engine/FixedGridBlockData` computes each supported row's predicted
price from its cached column totals, accumulates the row dot product
and weighted current-price sum, and evaluates the rate and scalar
right side. `FixedGridBlockSolve` then constructs the barrier
coefficients and calls the finite scalar bracket/bisection kernel.
The predictor and root are internal evaluations; neither is a supplied
arithmetic result. `Gen/BregGrid/BlockWord` publishes the composed TD
word RAM theorem with the exact finite answer and scalar contract.

`Rbcd/Scalar/GridBlockRows`, `GridBlockCoeffs` and `GridColumn` align
these operations with the actual singleton-block system. A cached
column pair equals the exact integer reductions of its finite data,
including unchanged coordinates. Each row record supplies its
coefficient, current price, static price offset and the column cache.
The resulting observations satisfy the quantitative sparse row law.
The proof of the cache relation uses the conceptual full column; the
local evaluation reads only the two cached numerators. Establishing
that invariant initially and preserving it through all sparse writes
remain necessary for the whole solver.

With M=B^(4k+100), the working error q0=B^-(106k+3286) pays the
nested predictor error 16384 M^6 q0 and the accumulated scalar
coefficient error 4096 M^5 times that prediction error. The latter
is at most the earlier scalar reference allowance B^-(62k+2160).
`BlockGridSettings`, `BlockGridArithmetic` and `BlockGridCall`
establish the coefficient approximation and the original
`IsApproxBlockResponse` at the original local response tolerance.
The grid may be finer and the predictor inverse cap is B^(4k+102).
The public current-price numerator cap is B^(g+4k+101), for a
physical denominator S≤B^g.

`Engine/FixedGridBlockMetric` proves that a record list of length n
has input code length 9n+18 and, for input metric at most 2^b, local
work at most n(6b+41)+8b+67+(nBis+1)(12b+31).
`BlockGridMetric` instantiates b=(2g+12k+304)scaleBits R, using a
common word envelope for the squared-grid caches, scalar parts,
row count and public caps. Canonical signed parts and an explicit
record/header fit premise are retained, with separate cache and
scalar fit lemmas. The bound is on a local call with its flattened
record list supplied. A global sparse memory gather/scatter, cached
state initialization, and sampler-dependent repetition still need
separate realization and work proofs.

```bash
lake build +MachineTests.FixedGridBlockSolve +BlockFlow.Ipm.Driver.BlockGridMetric
```

The durable test evaluates a nonzero cached predictor row, then the
rate 600 and right side 0.001, then the root numerator 1 at denominator
1000. It also covers empty row support. All three machine checks use
standard axioms only.

## Rounded local drift and stopped trial

`Engine/FixedGridRound` specifies signed static truncation towards
zero and an outward cap ceiling, with sub-unit errors. These are
mathematical boundary encodings of the real data, not word operations
on arbitrary real inputs. `Rbcd/Scalar/GridSampler/Data`, `Error`,
`Count` and `Encoding` reuse the original two-level count theorem on
a sampling-only system of truncated magnitudes. Truncating cannot
create support or increase total rate. The rounded cap is at least
the true cap. The resulting count law, against the original option
weights, adds at most D² times the uniform rate/cap error to the
original (D+1)(L+2) count error. In the public grid settings the rate
error is at most 1024 M^4 q0 and the weighted extra sampling error is
at most 2^36 M^7 q0.

`Gen/BregGrid/CorrectionPrecision` bounds the finite correction's
exponent and price errors. `Driver/GridPriceStep` uses the same
approximate primal response on both sides of the comparison, so
there is no trajectory approximation premise. With qref the scalar
reference precision, a supported correction has error at most
64 M^3 qref, and a cached price prediction satisfies that same
bound. `GridLyap` and `GridPriceStep` therefore bound the potential
error over the whole price vector by 512 M^5 qref. Both this term
and the extra sampling error are at most half of the original local
allowance. The original scalar response and sampling errors keep
their existing allowances, draw bits and iteration count.

`GridResponseRegion` proves the usual local closeness and updated
price bounds for any finite response obeying the original root
residual/magnitude contract. `GridDrift` combines these with the
rounded selection and price error. `GridTrial` applies the existing
stopped contraction to an update with the local domain and drift
laws. Its failure probability stays below 1/4 with K times the
per-step noise at most ζ/16; the original proof had slack.
`GridAttempt` instantiates this with the public truncation and the
squared-grid cap ceiling and proves the stop-or-gap tail under the
original trial budget. The finite response and price functions are
currently supplied as local contracted views. Realizing the actual
integer sampler, cache writes, sparse memory, complete stopping and
residual test, and projecting the finite process to these views
remain separate tasks.

```bash
lake build +BlockFlow.Ipm.Driver.GridAttempt
```

## Finite numerical trajectory and maintained sampler tree

`GridBlockEncoding`, `GridColumnExact` and `GridBlockFinite` derive the
coefficient and corrected-price contracts from primitive static
truncation and decoded dynamic grid data. The signed price numerator
cap cannot clip a canonical dynamic price within the public state
bound. The finite column cache is the exact signed dot numerator and
weighted squared-grid sum; `GridSampler/CacheUpdate` proves that a
coordinate replacement preserves this invariant, without scanning the
column. Off-support columns remain unchanged. `GridFiniteStep`
discharges all response and price contracts for the actual finite
source and preserves canonical dynamic prices. `GridProjectedTrial`
transfers stopped contraction through a state representation.
`GridFiniteTrial.finite_trial_tail` proves the quarter stop-or-gap
bound for the actual finite reference process, with no supplied
approximate response or rounded-price function. `GridPasses` and
`GridFiniteAcceptance.finite_trial_failure` convert this to failure
probability at most one quarter for the original residual predicate.
The reference trajectory uses the rounded two-level selection law;
it describes the exact arithmetic views of a finite implementation.

`Engine/FixedGridUpdates` compiles both the cached predictor/write and
the supported block correction/write list. The updated cache and
price/column leaf weights are exact integer computations at the
selected finite primal response. `FixedGridLeaves` and
`GridSampler/Leaves` align the three squared-grid integer leaf types
with the actual rounded selection system. `Engine/FixedGridBlockTransition`
then composes the nested block predictor, scalar root, retained
computed rate, and sparse corrected-price/cache/leaf output in one
local word program. The projected row list is built within the
charged program. `FixedGridBlockTransitionWord` publishes the
machine theorem (an approximately eight-minute compiler elaboration
in the measured build). `GridTransition.finiteTransition_eq` proves
that its output is exactly the finite reference step's new primal,
new supported prices, exact column caches and leaf numerators.

The composed input has eleven words per supported row and eighteen
additional words. `FixedGridBlockTransitionMetric` gives total work
at most n(12b+77)+8b+80+(nBis+1)(12b+31) for metric at most 2^b.
`FixedGridBlockTransitionMetricInput` reuses the earlier response
metric: with the new column index and coefficient sum bounded by the
same cap, the composed metric is at most twice that cap. Thus the
additional primitive fields require at most one extra metric bit.

The generic `Engine/NaturalMassTree` uses flat heap storage and the
exact integer ticket ceiling for the original threshold rule. The
descent clamps the heap address on malformed inputs and visits h
levels on a complete height-h tree. `NaturalMassTreePlan` compiles it
with internal work 2h+6. `Gen/NaturalSampler.select_eq_threshold`
proves exact agreement for any common positive denominator, including
zero padding and idle draws. `SparseNaturalSampler.select_compressed`
proves that removing zero-weight entries in the original order
preserves selection, allowing actual compact columns with some
truncated entries equal to zero. `GridSampler/Selector` instantiates
both the top-tree and compact-column query at the actual rounded
weights and cap.

`NaturalMassTreeUpdate`, `NaturalMassTreePath` and
`NaturalMassTreeUpdateModel` prove that a point replacement changes
exactly the ancestor sums and preserves the complete tree invariant.
The actual indexed writes are compiled in `NaturalMassTreeUpdatePlan`
with internal work 2(h+1)+6. `NaturalMassTreeLoad` allocates once and
loads the original weights by checked point replacement, with work
2N+5+m(2(h+1)+10) for N padded leaves and m original entries.
`NaturalMassTreeBatch` keeps one mutable heap across an ordered
sequence of point changes, including repeated writes, and charges
m(2(h+1)+10)+5 for m requests. `GridTreePatches` and `GridPriceTree`
show the actual emitted block and price writes preserve the exactly
represented finite-state sampler leaves. The standalone TD calls
also pay their standard physical input/output code costs; their
internal indexed work bounds must be composed in shared storage
before claiming an overall sparse running time.

```bash
lake build +MachineTests.FixedGridUpdates +MachineTests.FixedGridBlockTransition +MachineTests.NaturalMassTree
lake build +MachineTests.NaturalMassTreeUpdate +MachineTests.NaturalMassTreeBatch
lake build +BlockFlow.Ipm.Driver.GridFiniteAcceptance +BlockFlow.Ipm.Driver.GridPriceTree
lake build +Engine.FixedGridBlockTransitionMetricInput
```

The durable machine tests cover the nested nonzero root and retained
rate, corrected prices and exact cache/leaf writes, empty support,
zero-weight leaves and repeated prefixes, nonintegral ticket ceilings,
idle intervals, tree allocation and repeated point replacements.
The published machine theorems are checked for standard axioms only.

The finite arithmetic trajectory and the local sparse arithmetic/
sampler interfaces are now connected by exact representation laws.
An actual global packed-memory solver still needs the sparse
record gather/scatter and shared heap/controller composition, exact
integer stopping-norm maintenance, bit-driven repeated transitions,
charged static real-to-rational/grid data construction and final
finite residual-checker integration. The original residual predicate
is proved on the decoded finite trajectory; an outward finite
certificate test must consume that result through its own proved
interface. The local word theorems and their metrics do not by
themselves publish a word theorem for the whole adaptive driver.
