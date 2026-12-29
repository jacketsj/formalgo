# Fixed-state proofs and local tactics

For the general three-model workflow, start with [the two-file example](../START.md).
This guide covers the specialized `Engine.Author` interface.

Start a single-file client with these two lines.

```lean
import Engine.Author
open Engine
```

From `AlgoFramework/` run `./machine MyFile.lean` to check a client
and build its local dependencies. For a complete working example run
`./machine Applications/Window.lean`. The [same source tree](../Applications)
contains the other checked clients.

For a portable library use `import Engine.Steps` in the mathematical file.
Only the build file needs `import Engine.RuleCompiler` for `derive_machine`.

## Try a one-line proof first

For a fold, recursion, or sweep, try `by prove_steps [impl, spec]`
using the actual names of the definitions to unfold. For an inline spec just
list the implementation. This tries the goal itself as an invariant,
a moving boundary for pointwise sweep results, local reasoning, prefix
induction, and structural induction. Lean checks every step.
For data structures go directly to `model_by` or `relate_by` below.
If more mathematics is required, use the individual tactics below to see
the remaining goals.

Remove any fallback tactics when the first line closes all goals.
The suite treats unused tactics as warnings and checks clients with
warnings promoted to errors. See [measured examples](../Applications/AUTHORING.md).

## Loops

Write the ordinary `xs.foldl f start`, `Nat.repeat f n start`, or `f^[n] start`.
With the loop visible in the goal, use

```lean
  maintain
  all_goals establish [f]
```

This uses the goal as the invariant, with the loop expression replaced by
a variable. Or write `maintain (fun state => ...)` for a stronger invariant.
The goals are initialization, one step, and (for an explicit invariant)
the final implication. The fold step gets membership in xs automatically.
`establish [defs]` introduces binders, simplifies, and tries arithmetic and
congruence. It leaves hard goals open. Add relevant definitions and lemmas
inside the brackets. Use `establish []` if you need none.

When the conclusion relates a fold to the input itself (length, sum,
reverse, filter, another fold), try the single line
`by_prefix xs with [f, otherDefs]`. This works by appending a new element
to a common prefix. It leaves only unsolved obligations.

For example, the complete [matched exercise](../Applications/AssistedA.lean)
after importing Engine.Author is

```lean
def charge (state : ℕ × ℕ) (price : ℕ) : ℕ × ℕ :=
  if price ≤ state.1 then (state.1 - price, state.2 + price)
  else (0, state.2 + state.1)

theorem exact_total (balance : ℕ) (prices : List ℕ) :
    prices.foldl charge (balance,0) = (balance - prices.sum, min balance prices.sum) := by
  by_prefix prices with [charge]
```

## Fixed-size data structures

For a state S that is a natural number or any fixed tuple of naturals,
write the mathematical transition directly. The capacity is supplied
by the caller. All components start at zero. If capacity is below the
number of components every answer is zero. For a different policy use
the explicit representation interface below.

```lean
def update : Transition (ℕ × ℕ) := fun _ x p => (p.2, (x, p.1))
derive_machine efficient for stream update
```

The arguments are key, payload, previous state. Return the response and
next state. Use the same arithmetic and conditional fragment as below.
The compiler infers the layout. For a separate build import `Engine.Stream`
in the source and `Engine.StreamCompiler` in the build file.

## Mutable state

`s : Cells` is a finite map. Use `s.size`, `s i`, `s.set i x`, `Cells.empty n`.
Empty maps read as zero and out-of-range writes have no effect.
Arbitrary mathematical maps can have any initial values, even outside
their size. No out-of-range values are observable on actual encoded inputs.

* `def impl : Rule := fun key payload s => (answer, newMap)`
  runs once per request, from an initially empty map.
* `def impl : Sweep := fun i s => (nextKey, newMap)` runs while i ≠ 0
  for at most the initial map size in steps. `impl.result i s` is the final map.
* Use nested `if` with =, ≠, <, ≤, ∧ or ∨, numerals, min, max, `-` one, /, %, or
  `Access.advance limit value` (increment if below limit) in compiled code.
  For simultaneous changes write `(s.set i (s j)).set j (s i)`.
  An explicit `let t := s.set i x` lets you read the new value via `t i`.
  The last write wins on equal keys.
  The separate mathematical specification can use arbitrary Lean.

For a data structure define an independent abstract state S,
`start : ℕ → S` (given capacity), `step : ℕ → ℕ → S → ℕ × S`. Then

```lean
theorem correct : impl.Implements start step := by
  model_by (fun s => ...state extracted from s...) with [impl, start, step]
derive_machine fast from correct.refines
```

If only reachable states have the desired properties use
`relate_by (fun n s a => ...) with [impl, start, step]` in place of
`model_by`. Here n is the initial capacity, s is the map and a is the
abstract state. Include `s.size = n` in the relation when needed.
This also helps when a state is meaningful only above a minimum capacity.

For a sweep define `P (i : ℕ) (s : Cells) (j y : ℕ) : Prop` on initial
key, initial map, arbitrary output key and final value. Then

```lean
theorem correct : impl.Ensures P := by
  prove_steps [impl, P]
derive_machine fast from correct.refines
```

For an explicit sweep invariant, replace the tactic with

```lean
  intro i s j
  unfold P
  -- Introduce any input assumptions here.
  maintain (fun k t => ...invariant at key k and current map t...)
    decreasing_by (fun k t => ...rank...)
  all_goals establish [impl]
```

Rank is optional. With rank the postcondition may assume k = 0.
Show initial rank ≤ s.size, and strict descent on nonzero keys.
Without rank the result must follow at any stopping point. Using
`maintain` alone works for properties already true of the initial map and
preserved by every step. For the precise operational behavior alone,
`derive_machine fast for impl.spec` suffices.
