# Selecting a pending item

Import `Engine.Basic` and `open Engine`. Use ordinary Lean definitions.
A client may select a pending item by minimum natural key while leaving
the choice among ties unspecified. The state of the data structure is
private. Supply the key, initialization, transition and final observation.

```lean
-- key : A → Nat
-- start : I → Charged (S × List A)
-- step : I → S → A → Charged (S × List A)
-- finish : S → B
-- valid : I → Prop, goal : I → B → Prop
-- inv : I → S → List A → Prop, bank : I → S → Nat
-- allowance : I → Nat
def work := schedule.estimate Nat.log2 start allowance
theorem ok : (prioritize key start step finish).RunsFor valid goal
    (schedule.estimate Nat.log2 start allowance) := by
  refine schedule.fundedFor inv bank ?_ ?_ ?_ ?_
  · intro i hi
    -- inv i (start i).value.1 (start i).value.2 and initial bank ≤ allowance i
  · intro i s xs ys h perm
    -- h : inv i s xs, perm : xs.Perm ys. Show inv i s ys.
  · intro i hi s a rest h low
    -- h : inv i s (a :: rest), low : ∀ b ∈ rest, Pool.byKey key a b
    -- t := step i s a. Show inv i t.value.1 (rest ++ t.value.2)
    -- and Issued (bank i) s t.
  · intro i hi s h
    -- h : inv i s []. Show goal i (finish s).
-- build_all verified within work from ok
```

Use `.RunsIn goal` and `schedule.fundedAll` to omit the validity predicate
and its proofs. The set of legal inputs needs no separate sample.
Here `Pool.byKey key a b` means `key a ≤ key b` by definition.
The step returns **only newly issued items**. A `Charged A` has fields
`value : A` and `cost : Nat`. Use `.free (s, [])` to issue nothing and
`.pay items.length (next, items.map f)` to issue a mapped batch. A table
initialized with `List.replicate n v` costs n. Use ordinary `if` and
split the proof with `by_cases e : ...`, `simp only [step, if_pos e]`
or `simp only [step, if_neg e, Charged.free, List.append_nil]`.
If needed unfold `Charged.pay`.

The initial allowance is credit for the caller's future work. A step
must pay at least its output length and spend at most its bank decrease.
Use `exact Issued.skip` for a skipped step, and `apply Issued.map`
for a mapped batch. The latter leaves
`bank i s = items.length + bank i next`.
Let n equal the initial item count plus the allowance. The estimate is
the one-time setup price plus `n * (Nat.log2 n + 1)`. Selection and
insertion costs are included.

To include a count of comparisons between selected keys, add
`-- build_count usage for keyComparisons from ok` below your theorem.
The count refers to the linked supplier's trace. It is checked against the
same work estimate and the same output as the client result.

The general induction and accounting rules are in [LOCAL.md](LOCAL.md).
