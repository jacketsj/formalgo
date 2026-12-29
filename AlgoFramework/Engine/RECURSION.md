# A recursive call with a saved frame

Import `Engine.RecursiveDecision`. Define a single recursive decision
function `step : X → Decision X F Y`, returning either
`Decision.done y` or `Decision.next arg frame`. In the second case,
the recursive argument is `arg`, and the saved frame supplies the
information needed by `resume : F → Y → Y` when the child returns.

The local correctness theorem is a `Decision.Contract`. Its two
fields can be supplied by proofs of the following form.

```lean
import Engine.RecursiveDecision

open Engine

def localContract {X F Y : Type}
    (step : X → Decision X F Y) (resume : F → Y → Y)
    (valid : X → Prop) (post : X → Y → Prop) (rank : X → Nat)
    (terminal : ∀ x y, valid x → step x = .done y → post x y)
    (continuation : ∀ x a frame, valid x → step x = .next a frame →
      valid a ∧ rank a < rank x ∧
        (∀ y, post a y → post x (resume frame y))) :
    Decision.Contract step resume valid post rank :=
  { done := terminal, next := continuation }
```

The postcondition `post x y` describes admissible results of an
invocation at `x`. In the continuing case, the local proof establishes
the child's input promise, the strict decrease in rank, and the
postcondition of the resumed result for any admissible child result.

## Mathematical function

The function is `Decision.eval step resume rank x`. It evaluates with
`rank x + 1` decisions available, including the terminal decision.
The result type requires an `Inhabited` instance for the bounded
evaluator's zero-fuel fallback. On valid arguments the contract proves
that this fallback is never needed.

```lean
example {X F Y : Type} [Inhabited Y]
    {step : X → Decision X F Y} {resume : F → Y → Y}
    {valid : X → Prop} {post : X → Y → Prop} {rank : X → Nat}
    (h : Decision.Contract step resume valid post rank)
    {x : X} (hx : valid x) :
    post x (Decision.eval step resume rank x) :=
  h.correct hx
```

The equations `Decision.eval_done hs` and `h.eval_next hx hs` state
the result for each kind of decision, where `hs` is the equality
describing that decision. The theorem `h.fuel_stable hx hn hm` shows
that any two fuel bounds strictly greater than the rank give the same
result.

## Recursion plan

The adapter `Recursion.ofDecision step resume` supplies the stop, base,
child, frame, and combine operations to the existing recursion theory.
It needs `Inhabited X`, `Inhabited F`, and `Inhabited Y` for projections
unused in one of the two decision cases.

```lean
example {X F Y : Type} [Inhabited X] [Inhabited F] [Inhabited Y]
    {step : X → Decision X F Y} {resume : F → Y → Y}
    {valid : X → Prop} {post : X → Y → Prop} {rank : X → Nat}
    (h : Decision.Contract step resume valid post rank) :
    (Recursion.ofDecision step resume).plan.RunsFor valid post rank :=
  h.runsFor
```

- `h.solves` proves the recurrence equations, validity and rank decrease
  for the mathematical evaluator.
- `h.meets hx` gives the postcondition at work at most
  `4 * rank x + 5`. `h.solves.meets hx` gives equality to the
  mathematical evaluator at the same work bound.
- `h.meetsWithFrames hx` starts and ends with an empty supplied stack
  and costs at most `4 * rank x + 3`.
- For a contract with `valid := fun _ => True`, `h.algorithm` is an
  `Algorithm (Decision.eval step resume rank)`.

The work bound counts kernel operations of descent, base conversion
and unwind. Each operation may use a projection of the decision,
so the bound models a constant number of such operations per frame.

## Represented recursions

The same local proof supports other representations. Given a concrete
recursion `q` and a compatibility proof

`rep : (Recursion.ofDecision step resume).Represents q input frame output`,

apply `rep.meets h.solves related hx` for a valid abstract argument and
related concrete argument. The result satisfies the output relation
to the mathematical evaluator. When frames have interpretations that
depend on the state, use the analogous
`Recursion.PersistentRepresents` theorem. The variants
`meetsWithFrames` and `meetsKeepingWithFrames` allow reuse of the
concrete frame stack and persistence of prior frame meanings.

## Choose a single child of a binary tree

For a recursion that follows at most one child per node, import
`Engine.TreeDecision`. A `TreeRecursion α P F Y` has node labels
of type `α`, a varying parameter `P`, continuation frames `F`,
and result type `Y`.

```lean
import Engine.TreeDecision

open Engine

def traversal {α P F Y : Type}
    (leaf : P → Y)
    (node : P → α → BinaryTree α → BinaryTree α → TreeDecision P F Y)
    (resume : F → Y → Y) :
    TreeRecursion α P F Y :=
  { leaf := leaf, node := node, resume := resume }
```

At an empty tree the result is `leaf p`. At a node with label `a`
and children `l` and `r`, define `node p a l r` to return one of
`TreeDecision.done y`, `TreeDecision.left next frame`, or
`TreeDecision.right next frame`. The last two decisions recurse on the
selected child using parameter `next` and apply `resume frame` to its
result. For a path update, the frame can contain the node label, the
unvisited child, the direction and any extra information for
reconstructing the parent. No input representation is involved in
these decisions.

The function `q.eval p t` is defined by structural recursion on the
tree `t`. Its mathematical equations are `q.eval_nil p` and
`q.eval_node p a l r`. It requires no inhabited instances or fuel.

```lean
example {α P F Y : Type} {q : TreeRecursion α P F Y}
    {valid : P → BinaryTree α → Prop}
    {post : P → BinaryTree α → Y → Prop}
    (h : q.Contract valid post) {p : P} {t : BinaryTree α}
    (hv : valid p t) :
    post p t (q.eval p t) :=
  h.correct hv
```

The four fields of `q.Contract valid post` are the local cases of this
induction. In each case the premise includes validity of the current
input.

- `leaf` supplies the postcondition for the empty tree.
- `done` supplies the postcondition under the equality describing an
  immediate node result.
- `left` and `right` supply validity of the selected child with its
  new parameter, and prove that any admissible child result yields the
  parent's postcondition after applying the saved frame.

Height strictly decreases in either continuing case. The theorem
`h.decision` constructs the general decision contract, including this
rank decrease, from these four local cases.

For the associated plan, provide `Inhabited P`, `Inhabited F`, and
`Inhabited Y`. The input to `q.recursion` and `q.algorithm` is the
pair `(p, t)`. The plan has work at most `4 * t.height + 5`, or
`4 * t.height + 3` using an existing empty frame stack.

```lean
example {α P F Y : Type} [Inhabited P] [Inhabited F] [Inhabited Y]
    (q : TreeRecursion α P F Y) :
    Algorithm (fun x : P × BinaryTree α => q.eval x.1 x.2) :=
  q.algorithm

example {α P F Y : Type} [Inhabited P] [Inhabited F] [Inhabited Y]
    {q : TreeRecursion α P F Y}
    {valid : P → BinaryTree α → Prop}
    {post : P → BinaryTree α → Y → Prop}
    (h : q.Contract valid post) :
    q.recursion.plan.RunsFor (fun x => valid x.1 x.2)
      (fun x => post x.1 x.2) (fun x => x.2.height) :=
  h.runsFor
```

The theorem `q.solves` gives equality to the structural evaluator for
all inputs, independent of a desired postcondition. For a specific
input promise, use `h.solves`. Both are recurrence proofs accepted by
`Recursion.Represents` and `Recursion.PersistentRepresents` so they can
be combined later with a concrete representation of trees and frames.
