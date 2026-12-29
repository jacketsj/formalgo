# From a mathematical proof to a machine theorem

## Shared targets

Write the source proof with [Engine.Basic](Engine/KERNEL.md). In a separate
build module, use the same request as the
[checked pipeline](Applications/ServiceCompositionBuild.lean).

```lean
import Applications.ServiceComposition
import MachineKit.QuoteProgram
open ServiceComposition

build_all result from pipeline
#machine_check result.word
#machine_check result.integer
#machine_check result.real
```

The command elaborates the named proof, selects the frontend registered
for its conclusion, and checks an implementation of that exact source.
For a kernel, the conclusion has a constant multiple of
`budget x + (words x).length + 1`. The input term pays for decoding.
The output bound follows from the sizes of the blocks in the same
execution. Internal calls share the resident representation.

The portable natural-number path uses a common arithmetic fragment with
comparison, addition, truncated subtraction and multiplication. The word
backend verifies polynomial growth. The integer and real targets represent
the same natural values exactly with explicit framed encodings. These are
statements about natural-valued inputs and outputs. Native real inputs and
arithmetic require a separate scalar interpretation. Natural floor division
and remainder cannot silently use exact real division.

To extend the kernel language, prove a [bounded expansion](Engine/Expansion.lean)
or an equality of kernels, then give the theorem the `kernel_expansion`
attribute **in the build layer**. The registration is indexed by the
operation being implemented. Ambiguity and recursion cycles are rejected.
The mathematical module stays independent of the compiler.

## Locating a failed build

First check the source on its own. For a function request, add these
options locally in the build module to see the last completed stage.

```lean
set_option trace.MachineKit.phases true in
set_option trace.MachineKit.plan true in
build_all verified within time for result from ok
```

* Input representation and planning connect the function to a program.
  A remaining free source variable can mean that an indexed field or
  a case analysis still lacks a translation law.
* Checking the time estimate compares the plan's charge with the public
  bound. Inspect which counts depend on the state or a previous answer.
* Compiling the implementation checks the storage and control operations.
  A failed speculative route may be followed by a successful one.
* Publication checks the resulting certificate and exposes the three
  conclusions. Missing names after a rejected request are secondary errors.

The phase trace reports milliseconds and heartbeats when a stage succeeds.
A heartbeat limit bounds elaboration work. It says nothing about the
running time of the algorithm. Keep the original estimate when diagnosing
a failed translation. For small compiler examples see [decision scopes](Bench/DecisionTree.lean)
and [reads under binders](Bench/BoundReads.lean).

## Input representations

A [domain](Engine/Domain.lean) lets a public input `A` have a representation
`X`. Supply the two functions and the law `decode (encode x) = x`. Compose
them with `prod`, `list` and `comp`. The statement `p.SolvesOn d goal time`
asks about `p` only on encoded inputs, keeps `goal` on the original domain
and charges `time` on the representation. The theorem uses that particular
encoding even when `A` has another code elsewhere in the same file.

[Segments](Engine/Segments.lean) represents variable-length rows using
cumulative ends and one list of entries. The
[boundary check](Bench/DomainBoundary.lean) derives the ordinary
two-index lookup claim on nested lists. The encoding is part of the
input convention. Converting a different resident value inside an
algorithm would require its own paid operation.

### Preserving costs across representations

For a stateful service, the public charge can depend on the entire
request history. A proof `h : PricedSimulation ...` already supplies
`PolynomialIn List.length h.work`. If the compiler stores each request
in a different type, the internal charge becomes
`fun xs => h.work (xs.map decode)`. The length bound transfers through
`PolynomialIn.map`. The published theorem keeps `h.work` and its precise
sum of operation costs. Algorithm authors need no extra annotation.

When extending the compiler, distinguish the observations needed to
implement a step from the functions that describe its cost. An operation
can be unfolded for implementation while its charge stays abstract.
[CanonicalTime](MachineKit/CanonicalTime.lean) passes the registered
`charge_atom` names to [the representation pass](MachineKit/PackedStep.lean)
when translating a budget. Preserve those names through projections,
input decoding and branches. Expanding a named charge to a fold can
prevent Lean from finding the size theorem attached to the name.

The [regression check](Bench/ChargeTransport.lean) puts a local charge
inside an arithmetic expression over requests with optional fields. Run
`lake build +Bench.ChargeTransport` from the repository root. The check
requires the original cost in all three target statements.

## Other source interfaces

**New in the [algorithm trials](BENCHMARKS.md)**. The same command now
accepts recurrence proofs through a registered backend. See
[the recurrence](Bench/Recurrence.lean), [its machine theorem](Bench/Compiled.lean)
and the [comparison client](Bench/Compare.lean). Run `python3 -m Bench.verify`
for the combined build, dependency audit, compiled replays and LP checks.

The author supplies the algorithm and its mathematical correctness proof. For
a supported source, the remaining command is

```lean
derive_machine fast from correct
```

Lean publishes a theorem named `fast` about the author's specification.
The command prints the machine, bound, and origin of the proof. It checks
transitive axiom dependencies against `propext`, `Classical.choice` and
`Quot.sound`. The prototypes are separate from the reviewed library. They are
LLM-generated and have not had human review.

## Compiling open methods

Start in [the author guide](Engine/ABSTRACTIONS.md) for mathematical work.
The build file imports `Engine.MethodCompiler` and the author's source.
The general command is `compile_method name from proof using implementation`.
Each successful build publishes a checked machine theorem. For instance,
[one client](Applications/PortableMethod.lean) uses only `Mul` and `Add`.
Its [two builds](Applications/PortableMethodBuild.lean) are

```lean
compile_method integers from (correct (V := ℤ)) using product
compile_method reals from (correct (V := ℝ)) using product
```

The provider's scalar type is inferred. The instruction set, representation,
and final bound are inferred by the backend. The compiler checks the
computation obtained by plugging in the provider. A zero price on a
`Plan.event` cannot turn provider arithmetic into free instructions.
An abstract call count is useful for choosing a data structure. It does
not supply an implementation.

| Source proof | Selection in the build file | Current backend |
|---|---|---|
| `Method.Solves` | `using d` | IntegerRAM or RealRAM on binary expressions over two scalar inputs with `+` and `*` |
| `OpenIteration.Solves` | `using d`, or `compile_batch` | WordRAM recurrence on a pair of naturals with scalar output and a supported time bound |
| `a.model.Correct` for a deterministic recurrence | `using time` for the same implementation | Register backend with independent proofs of correctness and duration |
| `a.model.Correct` for an open recurrence | `using time` where the type of `time` identifies the provider | Same register backend with a provider-specific bound |
| `Method.SolvesStream` | `using d`, or `compile_rows` for independent states | A fixed-width global stream or rows of fields |
| `Method.Implements` | `using d` | Snapshot reads and updates in the transaction language |
| `Object.Realizes` | Import `Engine.ProtocolCompiler` and use `compile_object` | Streaming object with a separate provider state and a public `.linear` corollary |

The [storage examples](Applications/MethodStorage.lean) exercise global,
keyed and transaction compilation. The [protocol example](Applications/HistoryBuild.lean)
exercises two state types, composition and adaptive replacement. For a
fixed layout, `compile_scalar`, `compile_loop`, `compile_stream` and
`compile_transaction` explicitly select the corresponding adapter.
A stream may have insufficient storage, and a physical row address may
be invalid. The public guarantees then specify zero outputs.
`Method.keyedGoal_valid_iff` relates encoded physical requests to logical
keys. `Object.linear` handles the initial storage reservation for an object.

### Extend one boundary

1. **A new kind of program.** Define the mathematical object and its
   proof without importing the compiler. In the build module mark the
   program type `[method_source]`. This lets normalization discover
   definitions returning it, including through reducible type aliases.
2. **A new proof interface.** Supply an ordinary `@[method_adapter]`
   theorem with two explicit arguments, first the source proof and then
   the implementation or analysis selecting it. Name the source predicate
   in the type of the first argument. Implicit parameters and instances
   can depend on either argument. The conclusion must be consumable by
   `derive_machine`. Mark each closed implementation argument with
   `exposeCode`, including any function binders. Leave the public claim
   unmarked. See [the independent protocol adapter](Engine/ProtocolCompiler.lean).
3. **A new helper or primitive.** Use `[method_inline]` on a helper the
   build should unfold, or `[method_rewrite]` on an equality eliminating a
   primitive. The proof produced by [normalization](Engine/MethodQuote.lean)
   is used to transport the adapter theorem by equality. Give rewrite rules
   a terminating orientation. A library can localize the attributes.
4. **A new backend.** Use the existing `machine_frontend` or
   `machine_lift` interface if the executable language changes. The
   [dispatcher](Engine/Adapters.lean) does not inspect any particular
   program layout or the positions of code in the theorem.

When several adapters apply, select one explicitly with
`compile_method name from (adapter proof implementation)`. To inspect
the input to the backend, use `#method_check proof using implementation`.
A residual helper points to a normalization issue. A fully expanded
expression outside the target language needs a backend rule or a different
implementation. Neither case is a reason to put word widths into a
mathematical specification.

These are compilers for particular executable languages. Arbitrary Lean
recursion, exact real transcendental functions and randomized machine
instructions do not follow from the generic proof interfaces. The
mathematical statements and their substitution laws still apply.

## Try it

From `AlgoFramework/` run

```bash
./machine MachineTests/Map.lean
./machine MachineTests/Routes.lean
./machine --fresh
python3 MachineTests/report.py
```

The first two commands build the local imports on demand. A client file can
also live in another directory. The runner recognizes one ordinary import per
line for the local namespaces and uses the built Formalgo checkout at
the repository root by default. Set `FORMALGO` to select a different checkout.
The fast path caches local oleans by checkout and checks modification times.
Use `--fresh` for validation. It invokes Lake for the external dependencies,
then builds local modules in an empty temporary directory with warnings
treated as errors. With no client arguments it checks every MachineTests file.

## What the author writes

For a complete implementation contract no additional theorem is needed.

```lean
import MachineKit.Derive
open MachineKit

def update (i x old : ℕ) := if old < i*x + x then old + x else old
derive_machine fast for spec update
```

The generated theorem has the following type with `Formalgo` open.

```lean
∃ C : ℕ, (tdWordRAM [.less, .add, .sub, .mul]).SolvableWithin
  (spec update) (fun p => C * length p)
```

An input consists of a capacity and a list of index-payload pairs.
`length p` is capacity plus number of requests plus one. Starting with
zeroes, the machine returns the updated cell after each request. An invalid
address returns zero and changes nothing. The cost includes initialization,
reads, writes, invalid requests and the output stream. The constant can depend
on the fixed update. It cannot depend on the input.

For a separate mathematical contract, import [Model](MachineKit/Model.lean)
in the proof file. A theorem of either of these forms works.

```lean
theorem correct (p : Input) : target.valid p (run update p) := by ...
theorem correct' : Refines (spec update) target := by ...
```

Import that file alongside `MachineKit.Derive` and write
`derive_machine fast from correct`. See the [split proof](MachineTests/Math.lean)
and its [compiler invocation](MachineTests/FromProof.lean). The
[full map example](MachineTests/Map.lean) proves equality with an independent
function-valued store on every request stream. The array representation
invariant is explicit in that proof. The author incurs no separate time,
instruction, encoding or word-size goals.

## How implementations are selected

1. A local or imported `@[machine_rule]` can name a `Refines A B` proof or a
   machine theorem. Selection works backwards from the requested contract.
   The [resolver](MachineKit/Rules.lean) infers parameters by matching the
   target's named head and checking definitional equality. It composes the
   refinements before transferring the bound. Each rule can appear once on a
   path. Ambiguity, unresolved premises and cycles are errors. Scope choices
   with `attribute [local machine_rule] myProof` or remove a choice with
   `attribute [-machine_rule] myProof`.
2. Built-in compilers recognize the contracts below. [Reflection](MachineKit/Reify.lean)
   inlines ordinary helpers and local lets. Lean checks the compiled meaning
   against the actual function. A mistaken expression, step count or operation
   list cannot establish the advertised theorem by conversion.
3. [Discovery](MachineKit/Discover.lean) indexes imported public closed
   `SolvableWithin` results by specification. A unique matching theorem is
   reused. Supply a precise theorem goal with `by machine_lookup` to select
   a particular machine and bound. For indexed updates with an explicit
   operation set use `by machine_store`. Run `#machine_check name` to audit a
   standalone result. It checks the conclusion shape and axiom dependencies.
   Inspect the printed contract and bound for the actual guarantee.

[Selection tests](MachineTests/Rules.lean) compile through two mathematical
refinements, swap in a registered implementation and select a cheaper
implementation for a response-count contract. Only the last client can
discard the cell contents. Its operation list drops multiplication.
[Negative tests](MachineTests/Reject.lean) exercise missing operations,
unsupported growth, missing implementations, conflicts, cycles and rejection
of abstract work. [Lookup tests](MachineTests/Reuse.lean) also reject a
quadratic goal for a cubic result.

| Source | Supported operations | Generated result |
| --- | --- | --- |
| `spec f` | Keep the old value, replace it with e, add e, branch on old < e. Expressions e use index, payload, + and * | TD Word RAM, linear in capacity plus requests |
| `rows f` | Sum an expression over pairs of naturals | TD Word RAM, linear in pairs |
| `CompilerLab.Sparse.spec f` | Same expression with the packing conditions in [Sparse](CompilerLab/Sparse.lean) | TD Word RAM, linear in supplied records. Dense-to-sparse conversion is outside the input contract |
| `scalar f` | + and * over two integers or two reals | Integer RAM or Real RAM, one step per expression node plus halt |

The [local compiler](MachineKit/Rule.lean) proves an increment bound and
instruction cost by induction. The [loop](MachineKit/Loop.lean) uses that
bound to cover repeated writes even to a single cell. The [driver](MachineKit/Stream.lean)
proves the layout and polynomial envelope. [Compilation](MachineKit/Compile.lean)
links the result to Layer 1. A store update such as `old * old` is outside this
growth analysis. Reading two independent cells, allocating a tree node and
extracting a minimum also need other implementations.

## What happened with Dijkstra

With Formalgo's statement imported, this is a complete client.

```lean
import Formalgo.Algorithms.ShortestPaths.Statement
import MachineKit.Derive
open Formalgo.Algorithms.ShortestPaths NNReal

derive_machine distances for singleSourceShortestPaths ℕ
derive_machine realDistances for singleSourceShortestPaths ℝ≥0
```

Both commands reuse [existing theorems](../Formalgo/Algorithms/ShortestPaths/Statement.lean)
with time `c * (E + V * Nat.log 2 V) + c`. The guarantee assumes a connected
undirected simple graph and a valid source. The timed [Routes](MachineTests/Routes.lean)
client proves a weaker specification by a five-line proof and carries over
the machine theorem. It checks that the source label is zero and every walk
bounds its endpoint label from above. That consequence alone does not prove
shortest-path optimality.

[The directed trial](Trials/Dijkstra.lean) permits unreachable vertices and
uses a different representation and output. Its noncomputable minimum and
abstract work accounting remain outside this compiler. A compiler for that
source would need a way to enumerate the graph, maintain candidate keys,
extract a minimum, charge updates and represent unreachable outputs. An
imported theorem about the connected contract cannot discharge those
requirements. The current rule system composes guarantees on the same
input and output types. It does not synthesize data conversion or execution
of a new chain of subroutines.

## Timed first submissions

| Client | Model | Dispatch to submission | Lean | Checked result |
| --- | --- | ---: | ---: | --- |
| [Quota](MachineTests/Quota.lean) | GPT-6.2 Sol | 26 s | 2 s | Full indexed run and a first-response guarantee |
| [Score](MachineTests/Score.lean) | GPT-6.1 Terra | 13 s | 2 s | Four targets from one polymorphic definition |
| [Routes](MachineTests/Routes.lean) | GPT-6.2 Sol | 25 s | 2 s | New guarantee using the existing graph solver |
| [Map](MachineTests/Map.lean) | GPT-6.2 Sol | 29 s | 1 s | Entire response list agrees with a functional map |

All four first submissions passed. Times are UTC wall-clock differences
rounded to the resolution of the recorded seconds, including agent startup.
These are small trials chosen to exercise supported paths. They do not
estimate one-shot success for arbitrary algorithms. The first three use
the first frozen frontend. The fourth follows the addition of scoped
implementation rules and helper inlining. [The report](MachineTests/report.py)
verifies both snapshots and compares each client with its saved submission.
The [earlier broad trial](TRIAL_RESULTS.md) is a separate measurement.
