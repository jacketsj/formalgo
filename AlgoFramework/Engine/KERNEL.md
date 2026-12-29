# A proof that survives implementation changes

Start with `import Engine.Basic` and `open Engine`. The source file states
a mathematical result and a price in terms of its own input. The proof can
use ordinary Lean functions, mathematical histories, and relations. Only the
parts of a definition that actually compute a result have to be implemented.

For a compact reference without solved algorithms, see
[Writing an algorithm proof](WRITING.md).

## Ordinary functions

The [inner product source](../Applications/InnerProduct.lean) proves a fold
equals a sum. Its entire connection to the implementation is the line
`build_all automatic for value from agrees` in a
[separate file](../Applications/InnerProductBuild.lean). The compiler
abstracts every occurrence of `value xs` in `agrees xs` into the same
result variable. It then checks a plan for computing that value. The
summation on the other side is only part of the specification.

An `Algorithm f` combines a kernel, a work bound and the proof that it
computes `f`. Supply a particular plan with `build_all chosen from agrees
using serial`. Combinators such as `thenDo`, `prepare`, `first` and `map`
compose both the plans and their prices. Use `congr` when the chosen
implementation agrees with the original function by a theorem. None of
these choices change the mathematical statement.

The planner understands ordinary list folds and maps, `Kernel.scanResult`,
iteration `step^[n] initial` and folding over `List.range n`. The last
one iterates the indices directly. Captured parameters are inferred
from the function body. See [captured parameters](Captured.lean) and
[fixed-length iteration](Iterate.lean) for their compositional laws.

For example, the [grouped reduction](../Applications/Grouped.lean)
uses two nested folds on lists and proves their value by rewriting twice.
The [build](../Applications/GroupedBuild.lean) requests a price linear
in the number of groups plus the number of entries. Empty groups also
consume time. The source never constructs offsets for the groups.

For a subroutine call with an explicit budget, use [Kernel.call](Call.lean).
The compiler finds a plan for the function and checks its cost against the
declared price. This works inside larger operations and repeated calls.
[WorkEstimate](WorkEstimate.lean) gives the comparison rules.

## A loop with a mathematical time estimate

`p.RunsIn goal time` hides a single constant factor and an additive
constant. It is backed by the exact work of `p.Solves`. Use
`Kernel.runs_recurrence_action init test next answer invariant rank`
for an update that takes constant work. The proof has three parts.

1. Establish the invariant on the initial state.
2. While the test holds, preserve it and strictly decrease the rank.
3. On exit, use it to prove the specification of the returned value.

Both the invariant and the rank can use the original input. The initial
rank becomes the time estimate. For a nontrivial subroutine, the
[other recurrence rules](Recurrence.lean) accept a single call theorem
or an amortized charge. Use `RunsIn.thenDo` to include a later estimate
bounded in terms of the original input. `build_all result from proof`
takes either kind of work theorem.

## Transfer an argument about all legal moves

[PathBudget](PathBudget.lean) bounds a sum of charges over every finite
prefix. A change of implementation can restrict the allowed moves with
`Refines`. Use `.add` to combine bounds on different fees and `.amortize`
to transfer one using credit. Two extra imports support longer estimates.

* [FamilyBudget](FamilyBudget.lean) prices many kinds of events on the
  same path. The set of kinds and their weights can depend on the input.
* [GeometricBudget](GeometricBudget.lean) derives a bound from real
  progress, logarithmic growth or decay. The inexact variant shifts the
  potential by a slack term. The logarithm is used only in the proof.

[RealizeDynamics](RealizeDynamics.lean) uses the budget in a loop.
`Budget.realize` asks the step proof to produce any allowed successor.
The progress argument is shared by all such choices. `Budget.actions`
specializes to constant-work updates.

## One operation, many clients

The short route for a deterministic operation is
[Protocol.summarizes](Operation.lean). In the
[repeated requests source](../Applications/Repeated.lean) the entire
proof is the empty case and one update equation. Its
[build](../Applications/RepeatedBuild.lean) uses the same proof for one
stream, two operations in series, and the optional library's
[table of independently updated instances](Library/Table.lean).

In [the example](../Applications/ServiceComposition.lean), the public
specification allows a client to refer to the entire history of requests.
To implement it with just one number, give its summary on an empty history
and show how it changes when a request arrives. Histories are newest first.

```lean
def peak : Component Nat Nat Nat :=
  Component.simple id (fun x => (max x.1 x.2, max x.1 x.2))

def greatest (seed : Nat) (xs : List Nat) := xs.foldr (fun x old => max old x) seed

def maxima (seed : Nat) : Protocol Nat Nat (List Nat) :=
  .history (fun xs v => v = greatest seed xs)

theorem peak_ok : peak.Provides maxima (fun _ => 1) (fun _ _ => 1) :=
  Component.summarize id (fun x => (max x.1 x.2, max x.1 x.2)) greatest
    (answer := fun seed xs v => v = greatest seed xs)
    (fun _ => rfl) (fun _ _ _ => ⟨rfl, rfl⟩)
```

A `Component P I O` takes a construction input of type `P`, handles
requests of type `I`, and replies with values of type `O`. A theorem
`d.Provides spec setup fee` is the public contract. For each construction
input `x`, it gives the behavior `spec x`, the startup price `setup x`,
and a price `fee x i` for request `i`. A provider may retain credit from
earlier calls. The construction price covers the initial credit.

* Use `componentProof.refine` to change the public model. Prove the new
  operation is allowed whenever the old one was.
* Use `left.pipe right` to feed each reply into the next service. The
  right-hand fee may depend on the construction input. Its bound must
  apply to all intermediate replies.
* Use `componentProof.batch` for a stream with request-dependent fees.
  `componentProof.uniform` simplifies a uniform charge to a product with
  the number of requests.
* Use `componentProof.interact` when the client chooses its next request
  after seeing the previous reply. Give a client invariant, a potential,
  the update for **any** permitted reply, and the exit argument. The
  invariant may mention the logical state of the service.

For instance, a one-step delay followed by the maximum has a single proof
for the whole stream.

```lean
def previous := Component.function (id : Nat → Nat) (fun x old : Nat => (old, x))

theorem pipeline :
    (previous.pipe peak).batch.Solves
      (fun x => ((Protocol.function x.2.1 (fun i old => (old, i))).pipe
        (maxima x.2.2)).accepts x.1)
      (fun x => 2 + 6 * x.1.length + 2) :=
  ((Component.function_ok id (fun x old : Nat => (old, x))).pipe peak_ok).uniform
```

The two setup calls cost two units. Each request pays one unit for each
operation, three for passing the request and the replies, and one for
the loop test. Two final units pay for exit and returning the result.
A replacement with the same contract can reuse the caller's proof.

## Pick a local proof rule

A `Kernel A B` describes a computation from `A` to `B`. A bounded
successful run on `x` has type `p.Meets x post budget`. A result for
every input has type `p.Solves goal time`. For relations with more than
one possible answer, this is an existence guarantee. Use universal
observations or `p.Computes f` when a client needs facts about every run.
A `Computes` theorem alone does not prove a run exists.

| Written argument | Reusable proof |
|---|---|
| Perform a fixed expression | `Kernel.solves_act` and a pointwise fact |
| Maintain an invariant along prefixes | `Kernel.solves_fold` or `solves_fold_on` for a fact about the remaining input |
| Produce one answer per element | `Kernel.solves_scan` with the consumed and emitted prefixes |
| Maintain an indexed invariant | `Kernel.meets_forRange` |
| Each iteration decreases a rank | `Kernel.meets_rank_loop` |
| A subroutine consumes a variable amount of credit | `Kernel.meets_loop_of_meets` |
| A changing witness is needed only in the proof | `Kernel.meets_loop_with_witness` |
| Price depends on a subroutine's answer | `Solves.thenDo` or `Meets.thenBudget` |
| The answer is part of a larger state | `Solves.map`, `Solves.first`, `Solves.second` |
| Create an array for later use | `Kernel.allocate`, `Solves.allocateThen` |
| Use temporary storage | `Kernel.localArray` |
| Prove a data structure operation with credit | `Kernel.Serves` |
| Prove a numerical invariant or duration separately | [Dynamics and recording connections](KernelBridge.lean) |

Call `refine` on a solution to take a mathematical consequence, and
`bound` to advertise a simpler upper bound. Calls with a public interface
usually need just their public proof. The [composition guide](COMPOSE.md)
covers changes to the set of legal replies, counts other than work,
and random choices.

## What the implementation proof must supply

A kernel action costs a unit in the mathematical account. The target
proof must justify a constant price independent of the input. A call to
an arbitrary Lean function, a recursive traversal inside an action, or
a semantic existence proof cannot supply that justification by itself.
Use a proved component or a traversal for variable amounts of work.

The build file is separate. [ServiceCompositionBuild](../Applications/ServiceCompositionBuild.lean)
imports the source and uses `build_all compiled from pipeline`. The three
conclusions are available as `compiled.word`, `compiled.integer` and
`compiled.real`. The common bound includes the input encoding once.
See [the target guide](../MACHINE_TOOLING.md) for the supported operations,
encodings and the distinction between natural and native scalar arithmetic.

## Extending an implementation without changing the argument

Choose the law by the direction of the representation map.

| Change | Law |
|---|---|
| Same inputs and results, possibly different cost | [Expansion](Expansion.lean) bounds the work by a fixed multiple |
| A value has a canonical representation | [Recode](Recode.lean) transports a run to that representation, including its inputs |
| A representation has hidden information | [Projection](Projection.lean) lets any implementing state expose the public result and retain private storage |
| Each request may change an abstract state in several legal ways | [Protocol.Refines](Protocol.lean) and [Component.Provides](Component.lean) carry the relation across calls |

These laws compose through sequencing, products and loops. They are for
authors of implementations and new reusable programming constructs.
Algorithms built from existing constructs do not need to invoke them.
