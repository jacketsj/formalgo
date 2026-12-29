# Traversals and local writes

Use `import Engine.Basic`, `open Engine`. The program is an ordinary
loop. The proof can use a mathematical list of events, even when
the program only has a cursor. The list is absent from the program.

## When the input has a mathematical description

Write `events : I → List A → Prop` for a valid description of the input.
State the desired answer as `post : I → List A → O → Prop`, using the
whole list directly. The input promise is existence of a description.
The output theorem covers *every* valid description. They need not be unique.
If a predicate has a short name, use `unfold events at hx` to use
its underlying lemmas by dot notation, or use `abbrev` for the name.

```lean
-- start : I → S        active : S → Prop
-- move : S → S         finish : S → O
-- work : I → Nat       inv : I → List A → List A → S → Prop
theorem ok : (Kernel.recurrence start active (Kernel.act move) finish).RunsFor
    (fun x => ∃ xs, events x xs)
    (fun x y => ∀ xs, events x xs → post x xs y) work := by
  refine Kernel.traceAll events post inv ?_ ?_ ?_
  · intro x xs hx
    -- hx : events x xs
    -- prove xs.length ≤ work x ∧ inv x [] xs (start x)
  · intro x done a rest s hx hs
    -- hx : events x (done ++ a :: rest)
    -- hs : inv x done (a :: rest) s
    -- prove active s ∧ inv x (done ++ [a]) rest (move s)
  · intro x done s hx hs
    -- hx : events x done    hs : inv x done [] s
    -- prove ¬ active s ∧ post x done (finish s)
-- build_all verified from ok
```

The invariant only needs to describe the changing state. The rule
maintains the connection with the original input and discharges the
universal quantifier. `done` and `rest` are the processed prefix and
remaining suffix. `simp [List.append_assoc, List.reverse_append]` handles
the boundary moving one step. With an unchanged set of possible writes
use `indices (done ++ rest)` in the invariant.
The exact bound in `Kernel.recurrence_trace` is two units per visit plus
three for initialization, the final guard and observation.

For an arbitrary input promise `valid` and an answer condition independent
of the trace, use [the general trace rule](#the-general-trace-rule) below.

## A path in a table of successors

Use `List A` for the table. `xs.set i v` replaces one entry. Use
`(xs[i]?).getD default` to read it. Natural numbers have default zero.
For a pair of numbers use `row.1` and `row.2` for projections.
`Trail xs next stop p nodes` says that starting at p and following
`next : A → Nat` visits exactly the entries in nodes before reaching stop.
The entries are distinct, in bounds and different from stop. For a
table consisting only of successor indices take `next := id`.

| Given | Conclusion |
| --- | --- |
| `Trail.nil` | `Trail xs next stop stop []` |
| `h : Trail xs next stop p []` | `h.empty : p = stop` |
| `h : Trail xs next stop p (a :: rest)` | `h.head : p = a`, `h.active : a ≠ stop`, `h.inside : a < xs.length`, `h.fresh : a ∉ rest` |
| Same h | `h.tail : Trail xs next stop (next ((xs[a]?).getD default)) rest` |
| `h : Trail xs next stop p nodes` | `h.nodup`, `h.length_le : nodes.length ≤ xs.length` |
| `k : Trail xs next stop p other` | `h.unique k : nodes = other` |

A path through a modified table can often be obtained from a local law.
With `h : Trail xs next stop p nodes` and `fresh : i ∉ nodes`,

* `h.set fresh v` proves `Trail (xs.set i v) next stop p nodes`.
* `h.prepend v active inside fresh link` proves
  `Trail (xs.set i v) next stop i (i :: nodes)` given `active : i ≠ stop`,
  `inside : i < xs.length`, and `link : next v = p`.
* `h.frame size agree` gives `Trail ys next stop p nodes` given
  `size : ys.length = xs.length` and `agree : ∀ j ∈ nodes, ys[j]? = xs[j]?`.

* `h.boundary : i ∉ done` when `nodes` is `done ++ i :: rest`.
* `h.preserve edit apart` gives `Trail ys next stop p nodes` for
  `edit : ChangedOnly xs ys keys` and `apart : Disjoint keys (indices nodes)`.

## Protecting independent observations

`ChangedOnly xs ys keys` means that `ys` has the same length as `xs`
and every entry outside `keys : Set Nat` is unchanged. `indices nodes`
is the set of elements of a list of naturals. Membership simplifies by
`simp`. For `h : ChangedOnly xs ys keys` use

* `ChangedOnly.refl xs keys` for unchanged tables.
* `h.set hi v : ChangedOnly xs (ys.set i v) keys` for `hi : i ∈ keys`.
* `h.length : ys.length = xs.length`, `h.same i hi : ys[i]? = xs[i]?`
  for `hi : i ∉ keys`.
* `h.disjoint hd : ∀ i ∈ region, ys[i]? = xs[i]?` for
  `hd : Disjoint keys region`.
* `h.trans k` composes changes in the same region.
  `h.union k` allows a second region and gives their union.

For membership in a path, `List.nodup_append.mp h.nodup` gives
`left.Nodup ∧ right.Nodup ∧ ∀ a ∈ left, ∀ b ∈ right, a ≠ b`
when the path is `left ++ right`.
Alternatively `List.mem_append`, `List.mem_cons` and `List.mem_reverse`
allow direct rewriting. Destructure product states with `rcases` before
using `subst` on an equality between a field and an index.

## The general trace rule

Use simple functions on fixed inputs and mutable state.

```lean
-- start : I → S        active : S → Prop
-- move : S → S         finish : S → O
-- valid : I → Prop     goal : I → O → Prop     work : I → Nat
-- inv : I → List A → List A → S → Prop
theorem ok : (Kernel.recurrence start active (Kernel.act move) finish).RunsFor valid goal work := by
  refine Kernel.traceFor inv ?_ ?_ ?_
  · intro x hx
    -- hx : valid x
    -- ∃ xs, xs.length ≤ work x ∧ inv x [] xs (start x)
  · intro x done a rest s hs
    -- hs : inv x done (a :: rest) s
    -- active s ∧ inv x (done ++ [a]) rest (move s)
  · intro x done s hs
    -- hs : inv x done [] s
    -- ¬ active s ∧ goal x (finish s)
-- build_all verified from ok
```

`done` and `rest` describe the processed prefix and remaining suffix.
Carry the meaning of their concatenation in the invariant when it is
needed at exit. `simp [List.append_assoc]` handles moving the boundary.
For a promised input the build uses the promise in `RunsFor`. There is
no need for a separate example input. The trace rule includes the
setup, final observation and two actions per visit. Its exact underlying
bound is available as `Kernel.recurrence_trace`.
