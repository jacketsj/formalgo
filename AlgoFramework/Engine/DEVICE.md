# Recursive data structures

Use `import Engine.Basic` and `open Engine`. State your data structure
as ordinary mathematical values. List and tree operations include pattern
matching, taking a subtree or tail, and constructing new nodes. Keeping
an existing value costs constant time even when it appears more than
once. Storage, sharing and recursion stacks are private.

## State and observations

Use `List α`, `BinaryTree α`, tuples of those, or lists of lists
and lists of trees. All persistent structures in a state currently share
one label type α. Use naturals or fixed products of naturals for the
simplest labels, requests and replies. Initial roots are empty. Ordinary
fields may have other initial values. `match` can inspect lists and trees
inside both expressions and procedures. For a variable-length computation,
use the following recursion interface.

## One recursive subproblem

```lean
abbrev q : Recursive A B where
  step x := ...  -- .done answer, or .recur child fun z => expression using z
  rank x := ...  -- a natural number
  decrease x := by ...
```

Use `abbrev` for a concrete recursive description. This lets `simp`
reduce a call's charge directly to the formula in the rank field.
For an opaque procedure pass its cost contract to the caller.

The last field is `(q.step x).Below q.rank (q.rank x)`.
`simp` discharges immediate returns and changes a recursive branch into
`q.rank child < q.rank x`. Use `cases` or `rcases` on the arguments,
then `split` for conditions or `by_cases h : ...` and `simp [h]`.
For a decision under `Below`, the rules `Equation.below_ite` and
`Equation.below_cond` send both branch obligations to the simplifier.
For instance, after constructor cases try
`simp [Equation.below_ite, BinaryTree.height] <;> omega`.
`BinaryTree.height` is zero on `.nil` and
`max l.height r.height + 1` on `.node a l r`.
`simp [BinaryTree.height]` and `omega` handle the inequalities.

`q.eval x` is the mathematical result. If a specification `answer : A → B`
gives the exact value, substitute it for the recursive call once.

```lean
theorem correct (x : A) : q.eval x = answer x := by
  refine q.eval_eq answer ?_ x
  intro a
  -- (q.step a).plug answer = answer a
  -- Split a into cases, then simp [q, answer, h] in each case.
```

`plug` replaces `.done b` by `b` and `.recur c g` by `g (answer c)`.
No induction is needed. For a specification with several arguments use
`refine q.eval_eq (fun a => answer a.1 a.2) ?_ (u,v)`.

For direct induction, keep the procedure named. Simplifying with `[q]`
unfolds the record inside recursive calls and can hide a matching
hypothesis. Instead use the equations supplied by the induction rule.
For a hypothesis `e : q.step x = .recur c g`, `q.eval_recur e` is
`q.eval x = g (q.eval c)`. Similarly `q.eval_done e`.
Use structural induction or

```lean
  induction x using q.induct with
  | done x b e => ...          -- e : q.step x = .done b
  | recur x c g e ih => ...    -- e : q.step x = .recur c g, ih at c
```

Inside `decrease` the declaration being defined is unavailable. Use
`simp` with the branch condition and the rank definition only.

For a tuple, match its components directly, e.g. `match x.1, x.2 with`.
Use the original field `x.1` or `x.2` to pass an unchanged argument
into a recursive call. A recursive argument may refer to existing
subtrees. New nodes can be built in answers, including return expressions.
The result type must have a default value. Standard scalar, tree and
product types have one.

## Keep the precise cost of an operation

Suppose `g : Growth rel update size inc` and you have proved

```lean
law : ∀ i s m, rel s m → (op i s).Ensures fun y k =>
  rel y.1 (update (m,i)).1 ∧ k ≤ price i s
```

For a service with no reply (`O = Unit`) the entire remaining argument is

```lean
  refine g.transitions initial law ?_
  intro i s
  -- show price i s ≤ size s
```

For arbitrary replies use `g.actions` with the extra conjunct
`y.2 = (update (m,i)).2` just before the cost inequality. Keep the
actual price in `law`. The coarse growth bound only controls how
large intermediate states can become. For a different scale,
`g.reprice a b (fun s => rfl) (by omega)` uses a named bound equal
to `a * size s + b` and any growth at least `a * inc`.

## Prove a public contract

For a procedure with two arguments, package the program input as
`A × B` and state the contract on the arguments separately. Choose
`pre : A → B → Prop` and `post : A → B → C → Prop`.
This form keeps the mathematical names of the arguments through
successive calls, including in numerical bounds.

```lean
theorem correct : q.Correct₂ pre post := by
  apply Recursive.verify₂
  intro a b hab
  -- split a or b into constructors, or select a branch with h
  -- simp [q, h]
```

A direct return leaves `post a b result`. For a call on `(u,v)` with
continuation `use`, the goal `Equation.Return ...` has two parts.

```lean
  refine ⟨?_, ?_⟩
  · -- show pre u v
  · intro y hy
    -- hy : post u v y
    -- show post a b (use y)
```

The rule keeps the result and the induction hypothesis together even
for pairs and conjunctions. Name the precondition and postcondition.
Simplify the procedure and the branch test first. The rest of the
argument can use `correct a b hab` for the fact about `q.eval (a,b)`,
`correct.call hab` for the same fact paired with its charge, or
`apply correct.bind` to use the call in a larger procedure.

A procedure can also have a **pair of outputs**. Use
`post : A → B → C → D → Prop` and state
`q.Correct₂ pre (Recursive.pairPost post)`. Start the proof with
`apply Recursive.verifyParts` and the same arguments as above.
At a call use `apply correct.bindParts`, discharge the precondition,
then `intro l r h`. The hypothesis is `post a b l r`. This keeps
estimates on l and r in the same form as the arithmetic in a client.
For an existing postcondition on the pair as a whole, `bindPair`
instead gives `post a b (l,r)`. When using numerical projections
of such a hypothesis use `dsimp only at h₁ h₂` to reduce the pairs
before arithmetic.

For a single argument, including an entire record, use
`valid : A → Prop` and `post : A → B → Prop`.

```lean
theorem correct : q.Correct valid post := by
  apply Recursive.verify
  intro x hx
```

The same two cases apply. For a precondition that is always true,
use `fun _ _ => True` or `fun _ => True` as appropriate.

## Combining operations

Use `q.call x : Charged B` for a call inside a larger procedure.
`simp` knows `(q.call x).value = q.eval x` and
`(q.call x).cost = q.rank x`. Ordinary `do` notation adds the charges
of the calls actually made. `pure` covers an expression of constant
cost. Its additional charge is zero. Conditions can use `if`.

```lean
def op (i : I) (s : S) : Charged (S × O) := do
  let a ← first.call (i, s)
  let b ← second.call (a, s)
  pure (newState b, reply a b)
```

Use the subroutine contracts below to avoid naming the evaluations
or expanding a sequence of nested costs. `p.Ensures P` means
`P p.value p.cost`.
Given `h : p.Ensures P`, the rule `h.bind` takes a proof for the
remaining computation assuming `P a k` and adds k to its cost.
`h.weaken` changes a postcondition by implication.

## Composing public bounds

When a call costs at most a public bound, use `p.Within P a`.
It means that the answer satisfies P and the call costs at most a.
Each call adds only its stated bound to the running total. The proof
receives the answer and the guarantee, without a cost variable.
For instance, these calls may choose the next input using past answers.

```lean
namespace CallBounds
open Engine

variable {A B C : Type} {p : Charged A} {f : A → Charged B}
    {g : A → B → Charged C} {R : A → Prop} {S : A → B → Prop}
    {T : C → Prop} {a b c : Nat}

example (first : p.Within R a) (second : ∀ x, R x → (f x).Within (S x) b)
    (last : ∀ x y, S x y → (g x y).Within T c) :
    (do let x ← p; let y ← f x; g x y).Within T (a+b+c) := by
  apply first.bind
  intro x hx
  apply (second x hx).bind
  intro y hy
  apply (last x y hy).finish
  · exact fun _ h => h
  · omega
end CallBounds
```

For `h : q.Correct₂ pre post` use
`refine (h.within ?_).bind ?_`. First prove the precondition, then
`intro y hy` for the continuation. The same works for a unary contract.
Use `refine (h.within ?_).finish ?_ ?_` for a final call. Its last
two goals are the implication between result predicates and the
total cost inequality. At a `pure` return use
`rw [Charged.within_pure]` and prove the two conjuncts.
The optional final argument in `p.Within P a spent` records the amount
already charged. Leave it out when stating each independent contract.

Use `PricedSimulation.within` with the initial model, a growth bound
and a `Within` proof for one request. The result predicate is
`fun y => rel y.1 (update (m,i)).1 ∧ y.2 = (update (m,i)).2`
and the bound is `size s`. For unit replies use
`PricedSimulation.withinTransition`, which omits the reply equality.
The resulting stream theorem retains the actual charges of the calls.

## Using a subroutine in another proof

For a program `op` written with `do`, keep the result and its
postcondition together. If the first call is
`let y ← q.call x`, the rule is the same for either contract.

```lean
  unfold op
  apply correct.bind
  · -- valid x
  · intro y hy
    -- hy : post x y
    -- continue with the rest of the program
```

Use `apply` so Lean reads x directly from the call. Each use adds
`q.rank x` to the remaining cost. `split` handles a branch, and
`rw [Charged.ensures_pure]` exposes the result and total charge at a
return. Keep claims about returned values separate from the arithmetic.
In the arithmetic goal use `simp only [q, ...] at h₁ h₂ ⊢` to reduce
rank definitions and tuple projections before `omega`.
A typical proof using two calls and a final pair of obligations is

```lean
  unfold op
  apply firstCorrect.bind
  · exact firstPre
  intro a ha
  apply secondCorrect.bind
  · exact secondPre ha
  intro b hb
  rw [Charged.ensures_pure]
  constructor
  · -- use ha and hb for the meaning of the result
  · -- use bounds from ha and hb for the sum of charges
```

Use `rw [Charged.ensures_pure]` before splitting the goals. This
keeps the exact postcondition, including trivial equalities that
`simp only` would rewrite to `True`. For inspecting a simple expression
directly, `Charged.bind_cost`, `Charged.bind_value`, `Charged.pure_cost`
and `Charged.pure_value` are simplification rules.

## A complete service

Give a public mathematical state M and an update function
`update : M × I → M × O`. Write `spec := Protocol.action initial update`.
The model may use arbitrary functions, sets and histories. Its update
never needs an implementation. A general `Protocol I O M` can also
describe several legal outcomes.

If the concrete state S determines a model via `view : S → M`, one
local proof gives the theorem for every finite request sequence.

```lean
theorem ok : PricedSimulation start op spec (fun s m => view s = m) size growth := by
  refine PricedSimulation.ofView view ?_ ?_
  · -- view start = spec.initial
  · intro i s
    unfold Charged.Ensures
    -- With out = (op i s).value, show
    -- spec.step i (view s) out.2 (view out.1) ∧
    --   (op i s).cost ≤ size s ∧ size out.1 ≤ size s + growth
-- build_all verified from ok
```

The step of `Protocol.action` is `(view out.1, out.2) = update (view s, i)`.
Try `simp [spec, Protocol.action, op, view, update, size, h]` after
selecting a branch by h. Include `funext_iff` in the `simp` list for
function-valued components of the view, so that simplification can see
both sides applied to an argument. For a collection of objects priced by f,
`ListWork.peak f xs` is zero on `[]` and reduces by `simp` to
`max (f a) (ListWork.peak f rest)` on `a :: rest`. Use `omega` for
inequalities between maxima, lengths and heights.

If an invariant is needed, put it into a general relation
`rel : S → M → Prop` together with the interpretation.

```lean
theorem ok : PricedSimulation start op spec rel size growth := by
  refine ⟨?_, ?_⟩
  · -- rel start spec.initial
  · intro i s m h
    -- h : rel s m
    unfold Charged.Ensures
    -- write p for op i s, out for p.value
    -- (∃ n, spec.step i m out.2 n ∧ rel out.1 n) ∧
    --   p.cost ≤ size s ∧ size out.1 ≤ size s + growth
-- build_all verified from ok
```

For an action, `spec.step i m o n` means `(n,o) = update (m,i)`.
`size : S → Nat` is any upper bound on the operation's price, for
example a constant multiple of node count plus a constant.
`growth : Nat` bounds its increase per operation.
The complete theorem `ok.runs` gives `spec.accepts` for any request
sequence. `ok.work_eq` identifies the time with `perform.work start op`,
one unit per request plus each exact charge along the logical state
trajectory. Intermediate values can influence later charges.

## Separate an abstract update from its cost

When the specification is `Protocol.action init update` and the model
is a relation, there is another convenient rule.

```lean
theorem ok : PricedSimulation start op spec rel size growth := by
  apply PricedSimulation.action
  · -- rel start init
  · intro i s m t hs ht
    -- hs : rel s m, ht : rel t (update (m,i)).1
    -- show size t ≤ size s + growth using only the abstract update
  · intro i s m hs
    -- (op i s).Ensures fun y k =>
    --   rel y.1 (update (m,i)).1 ∧ y.2 = (update (m,i)).2 ∧ k ≤ size s
    -- use subroutine contracts as above or unfold Charged.Ensures
-- build_all verified from ok
```

If replies carry no information, for instance `Unit`, apply
`PricedSimulation.transition`. The last proof then needs exactly
`rel y.1 (update (m,i)).1 ∧ k ≤ size s`. The state model after
every call still has to agree with the abstract specification.

If `size s = a * measure s + b`, use
`refine Growth.affine (size := measure) (step := d) ?_ a b` in the
second goal before introducing the variables. Show an increase of at
most d in measure. The derived growth is `a * d`. Independent estimates
combine via `h.add g` and `h.max g`. The bound on size is separate from
the actual work, which is still the sum of charges incurred by each call.

For an adaptive caller use `correct.install (ok.adapt pay)`.
[Adaptive clients](ADAPTIVE.md#install-a-verified-data-structure)
also covers amortization and the local rule without a growth bound.
