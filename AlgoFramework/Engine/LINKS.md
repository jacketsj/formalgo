# Evidence, maps and changing order

Use the setup, local steps and credit rules from [LOCAL](LOCAL.md).
All definitions here belong to `Engine.Basic`. Open `Engine PartialMap`.
These three families of mathematical facts are independent.

## Evidence for a least closed set

An `Evidence K W` specification p consists of `seeds : List (K × W)`
and `issue : K → List (K × W)`. For a predicate C on keys and witnesses,
`p.Derivation C k` has two inductive cases. A pair (k,v) in the seeds
with C k v suffices. A derivation for a, membership (k,v) in p.issue a
and C k v also suffice. Thus

* `p.Derives k` uses the constantly true predicate.
* `p.Supported m k` checks `m k = some v` **at every step**, including the seed.
* `p.Complete m` means `∀ k, m k ≠ none ↔ p.Derives k` and
  `∀ k, m k ≠ none → p.Supported m k`. This can be a postcondition.
* `p.Preserves P` means `(∀ x ∈ p.seeds, P x.1) ∧
  ∀ k, P k → ∀ y ∈ p.issue k, P y.1`.
  Given `valid : p.Preserves P` and `d : p.Derives k`,
  `Evidence.Preserves.key valid d` proves `P k`.

`p.Pending m q` records supported entries, justified candidates and
coverage of all seeds and consequences of present entries. Here
`m : K → Option W` can be `cells s` on an optional table s.

* `Evidence.Pending.blank p n` gives this for `cells (List.replicate n none)` and p.seeds.
* Given `h : p.Pending m (x :: xs)`, `h.head : p.Derives x.1`.
  `h.discard present` gives the invariant for xs if `present : m x.1 ≠ none`.
* Given `put : Insert m m' x.1 x.2`, `h.prepend put` gives it for
  m' and `p.issue x.1 ++ xs`. Use `h.append put` for the opposite order.
  `h.insert put contents` accepts any new sequence with that membership.
* `h.required live rule missing` proves `(k,v) ∈ q` from
  `h : p.Pending m q`, `live : m a ≠ none`, `rule : (k,v) ∈ p.issue a`
  and `missing : m k = none`. For a mapped list, use
  `List.mem_map.mpr ⟨_, membership, rfl⟩` after giving the rule's type.
* At the empty sequence, `h.complete` gives `p.Complete m`.

## Link relations

`put := cells_insert s k v inside fresh` proves
`Insert (cells s) (cells (s.set k (some v))) k v` from
`inside : k < s.length` and `fresh : cells s k = none`.

`Above m a b` means zero or more links from b following m to a.
`Above.refl m a` proves reflexivity. Given `put : Insert m m' k v`,
`h.mono put.extendsMap` transports any old Above fact to m', and
`put.lift h` turns `h : Above m a v` into `Above m' a k`.

`ComparableOn R m` means for all present a and b related by R,
`Above m a b ∨ Above m b a`. Use `ComparableOn.blank R n` initially.
For `hc : ComparableOn R m`, `hc.insert put sym localProof` gives it
for m' where `sym : ∀ a b, R a b → R b a` and
`localProof : ∀ a, m a ≠ none → R a k → Above m a v`.
Give the symmetry law explicitly quantified endpoints, as above.

## Sequence order

`OrderedBy key R q` means pairwise R on keys, earlier item first.
`OrderedBy.single _ _ _` handles a singleton. For `h : OrderedBy key R (x :: xs)`,
`h.tail` handles xs. `h.first refl hy` gives `R (key x) (key y)`
from `refl : ∀ k, R k k` and `hy : y ∈ x :: xs`.

To prove `OrderedBy key T (items.map f ++ xs)`, use
`refine h.prependMap items f c ?_ ?_ ?_ ?_`. The four premises are
`∀ i ∈ items, key (f i) = c`, `T c c`, `∀ ⦃a b⦄, R a b → T a b`
and `∀ ⦃b⦄, R (key x) b → T c b`. The analogous `h.appendMap`
uses `T b c` in the last premise.
