# Balances and certificates

Use `import Engine.WithIncidence` and `open Engine Engine.Incidence`.
The library supplies balance identities and a search of labeled rows.
The caller chooses which directions are enabled and how to use a witness.

Given a finite edge type E and a vertex type V with decidable equality,
write `g : Incidence V E := ⟨src, dst⟩` and use natural functions
`c x : E → Nat` for upper bounds and current values.
`h : g.Transports c s t x q` records both the bounds and the
net vector equal to `transfer s t q`, with signed quantity q.
`h.source hst`, `h.sink hst`, and `h.internal v hvs hvt`
give the individual balances. For finite V, recover the whole fact by
`Transports.of_conservation hst bounds source other`.

* `Transports.zero g c s t` initializes all values to zero.
* `h.scale k c' larger` multiplies every coordinate and q by k,
  given `larger : ∀ e, k * c e ≤ c' e`.
* `h.augment walk d distinct fits` transfers d along the directions
  in `walk : g.Walk s p t`, giving quantity q+d.
  Supply `distinct : (p.map Prod.fst).Nodup` and
  `fits : ∀ a ∈ p, d ≤ slack c x a`.
* For a finset S, `hs : s ∈ S` and `ht : t ∉ S` use
  `h.weak_duality S hs ht` for `q ≤ g.crossing c S`.
  If `closed : ∀ a, g.tail a ∈ S → 0 < slack c x a → g.head a ∈ S`,
  use `h.eq_crossing_of_closed S hs ht closed` for equality.
  `h.optimal_of_closed S hs ht closed` gives both comparisons against
  all alternatives. `h.optimal_of_eq_crossing S hs ht eq` takes
  equality instead.

## Getting a path or a closed set

Open `Engine.Library.Frontier`. Store labeled outgoing directions in
`r : Rows A` (a list of lists). A label can store a destination number,
edge number and orientation. The representation predicate
`ha : Adjacency g key arc r dest` has four fields.

* `inj` and `size` say that vertex numbers `key v` are distinct and below
  `r.length`.
* `endpoints` identifies the row and destination of each occurrence
  with the keys of the tail and head of `arc a`.
* `covers` says every direction occurs in the row of its tail.

Choose any mathematical condition `enabled d` and a Boolean test
`use a`. Prove
`ok : ∀ u a, a ∈ row r u → (use a = true ↔ enabled (arc a))`.
The implementation uses only the row data and the test.

```lean
let m := navigate r dest use (key s)
have h : Navigation g key arc enabled s m r.length := ha.navigate enabled use ok s
```

For a target with `ht : marked m (key t)`, define
`xs := route m (key s) (key t)`. Obtain
`⟨walk, distinct, live, short⟩ := h.path t ht` for the walk along
`xs.map arc`, distinct edge numbers, enabled labels and the length
bound. If the target is unmarked, use `h.root` and `h.closed` on
`{v | marked m (key v)}`. For an invariant on every marked vertex,
use `h.induct base step v hv`.

The search starts with one mark and inspects at most one row entry
or finishes one row per step. Its horizon is
`r.length + r.flatten.length`, and `h.length` gives the table size.
Tracing follows at most `m.length` parent links. Choose a test with a proved cost,
and include the work to prepare its inputs and process the result.

Use this interface even if the set of labels might be empty. The
source has no incoming label. If the labels have a default value, the
lower-level `explore` and `trace` also work, with
`ha.search (enabled := enabled) (use := use) ok s` for their certificate.

## Distances, balances and changing sets

For minimum distances, use `ha.levels (enabled := enabled) (use := test) ok s`.
The result `h : LevelSearch …` describes `Library.Levels.compute dest test (r, key s)`.
Use `h.root` for the source, `h.closed` for one edge, and `h.reachable walk live`
for a whole walk. For a finite label `hd`, `h.attained hd` gives a witness
and `h.least hd walk live` compares it with another walk. `h.lt_card hd`
bounds a finite label. `h.absent v` characterizes missing labels.

For changing edge vectors, `TransferState.Valid.move` preserves bounds and
updates the signed balances of just the two endpoints. `eq_flip_of_new_slack_pos`
identifies a newly available direction. Even without conservation,
`sum_net_eq_crossing_of_closed` computes the net over any closed subset.
`exists_short_slack_walk_to_pos_net bounds neg` gives a positive-slack
walk of fewer than `Fintype.card V` directions from a vertex of negative
net to one of positive net. Net means outgoing minus incoming.

Keep the list of ready items and its mathematical predicate separate.
`ActiveSet.Valid.updatePair` changes membership at two keys.
`ActiveSet.potential_balance_pair` reduces the change in total weight to
their contributions. `ScanCursor.Passed.restrictLocal` lets a test change as
long as every rejected entry before the cursor stays rejected. Use
`ScanCursor.family_scan_balance` and `ScanCursor.family_reset_balance` to
pay for successive scans and restarts from one sum of remaining lengths.

An indexed search can also appear directly in a computation. For example,
`ScanCursor.scan xs (fun a => label a ≤ k) i` uses the current value of
`k` and resumes at `i`. Its inferred charge is `2 * (j - i) + 3` with
`j` the returned index. No call to `drop` or traversal of the preceding
prefix is needed. The compiler supplies a default for the stored element
type. The source theorems have no such requirement.

`scan.missed lo hi hj` rules out a hit at `l` from `i ≤ l`, `l < j` and
`l < xs.length` alone. To identify an alternative indexed implementation
use `scan.eq_seek` with agreement only at valid positions. A past-the-end
start returns that start unchanged.

For a family of constraints `h (tail e) ≤ h (head e) + cost e`,
use `DifferenceConstraints.Feasible`. Apply `.extend` to check only the
newly enabled constraints. After increasing one label,
`.update_increase_iff` leaves only outgoing constraints to check.
`.new_tight_of_increase` localizes new equalities, and `Tight.reverse_lt`
gives strict slack in the reverse direction for positive costs.

`ActiveSet.potential_count_gain_le_list changed` bounds the increase in
the number of enabled indices. Show each newly enabled index belongs to
`changed`. Duplicates are harmless. Use `potential_gain_le_list_uniform`
when each increase is bounded by a common fee and `potential_loss_one`
when one contribution falls and all others are nonincreasing.

## A full pass and a bound on its repetitions

`Sweep.complete step P I xs z initial preserve install keep` proves
`P (xs.foldl step z) ∧ ∀ a ∈ xs, I a (xs.foldl step z)`. The local
premises are `∀ z a, P z → P (step z a)`,
`∀ z a, P z → I a (step z a)` and
`∀ z a b, P z → I b z → I b (step z a)`. Only use `complete_of_mem`
if a proof also needs membership in `xs`.

`iterate_by_drift f start good done m p B init preserve closed limit advance hn`
concludes `good (f^[n] start) ∧ done (f^[n] start)`.
Here `init : good start`, `preserve : ∀ s, good s → good (f s)`,
`closed : ∀ s, good s → done s → done (f s)`,
`limit : ∀ s, good s → m s ≤ B` and `hn : 2 * B + p start ≤ n`.
The local premise `advance` takes `s`, `good s` and `¬ done s` and asks for

```lean
m s ≤ m (f s) ∧ p (f s) + m s ≤ p s + m (f s) ∧
  (m s = m (f s) → p (f s) < p s)
```

## Choosing entries

`Extremum.best xs item score seed` returns one candidate of greatest
score, including `seed` as a candidate. Use
`Extremum.le_best item score seed ha` for `ha : a ∈ xs`, and
`(Extremum.best_le_iff item score seed).2 ⟨init, all⟩` for an upper bound.
`Extremum.minimumD xs allow cost fallback` gives the least eligible cost,
or `fallback` on empty input or when no entry qualifies.
`Extremum.minimumD_le allow cost fallback ha ok` bounds it by `cost a`.
`Extremum.minimumD_attained allow cost fallback hex` takes
`hex : ∃ a ∈ xs, allow a` and returns a witness, membership, eligibility,
and equality in that order. The dual operations are `maximumD`,
`le_maximumD` and `maximumD_attained`. Each takes one pass and the
predicate and score may depend on caller data.

## Local updates and distance bounds

For `z : TransferState V E`, `hv : TransferState.Valid g c z`, the fields
`hv.1` and `hv.2` are coordinate bounds and `z.balance = g.inflow z.vector`.
Here `g.inflow x i = -g.net (fun e => (x e : Int)) i`. Initialize with
`TransferState.ofVector g x` and `TransferState.ofVector_valid g c x hx`.
`g.net_nonpos_of_zero_out x v hz` requires `hz : ∀ e, g.src e = v → x e = 0`.
`z.send g c a` moves the minimum of available positive balance and slack.
Use `hv.send a` for validity and `z.send_nonneg g c a P hz` to preserve
`∀ i, P i → 0 ≤ z.balance i`. Other local facts are

* `z.send_balance_le g c a i h` for `h : i ≠ g.head a`.
* `z.send_exhausted g c a ne pos` for `ne : g.tail a ≠ g.head a` and
  `pos : 0 < (z.send g c a).balance (g.tail a)` gives zero new slack on a.
* `z.send_slack_le g c a b h` gives nonincreasing slack for `h : b ≠ flip a`.

`L : g.UnitBounds enabled h` means
`∀ a, enabled a → h (g.tail a) ≤ h (g.head a) + 1`.
`L.extend` only checks newly enabled directions. `L.raise v k le out`
checks `h v ≤ k` and `∀ a, enabled a → g.tail a = v → k ≤ h (g.head a) + 1`.
`L.short walk live` bounds the difference strictly by the vertex count.
For `enabled := fun a => 0 < slack c x a`, use
`L.to_supply (r := r) bounds positive nonpos` where
`positive : 0 < g.inflow x u` and `nonpos : ∀ v, v ≠ r → g.net (fun e => (x e : Int)) v ≤ 0`.
It gives `h u < h r + Fintype.card V ∧ ∃ a, g.tail a = u ∧ 0 < slack c x a`.

## Selecting an active entry and changing its priority

The functions `Priority.priority live h v`, `Priority.winner xs item seed live h`
and `Priority.peak xs item seed live h` use priority `h v + 1` when `live v`,
zero otherwise. The winning entry and its priority are defined even if
the list is empty. A decidable predicate can be an `abbrev`.
Use `Priority.priority_pos_iff` and `Priority.priority_eq_zero_iff` to move
between the tests and the underlying predicate.

Given `cover : ∀ v, live v → ∃ a ∈ xs, item a = v`, use
`Priority.le_peak xs item seed live h cover v` or
`(Priority.peak_zero_iff xs item seed live h cover).mp hz v`.
`Priority.peak_le xs item seed live h H bound` gives a bound of `H+1`
when `bound : ∀ v, h v ≤ H`.

`Priority.monotone_drift xs item seed live h k hk` takes
`hk : ∀ v, h v ≤ k v`. It gives the three facts
`sum h ≤ sum k`, `peak k + sum h ≤ peak h + sum k` and
`sum h = sum k → h = k`, with all sums over the finite type.
Use `le_update_self_iff.mpr` for one coordinate. No coverage proof
is required here.

For a family of upper bounds write `open Engine.DifferenceConstraints`.
When `L : g.UnitBounds enabled h`, the identical proposition
`F : Feasible g.tail g.head (fun _ => (1 : Nat)) enabled h := L`
gives the following operations. Set
`k := limitAt xs g.tail g.head (fun _ => 1) enabled h v`.
This takes the least eligible outgoing upper bound, retaining `h v` if
there are none. `F.le_limitAt (v := v) (xs := xs)` proves `h v ≤ k`.
`F.set_limitAt (v := v) complete` preserves feasibility, given
`complete : ∀ a, a ∈ xs`. To prove a strict increase use
`F.lt_limitAt hex complete strict` with `hex : ∃ a, g.tail a = v ∧ enabled a`
and `strict : ∀ a, g.tail a = v → enabled a → h v ≠ h (g.head a) + 1`.

## Reading a search result

For the identity label map, `ha.mem_listing flat a` gives `a ∈ xs`
from `flat : xs = rows.flatten`. Use `ha.mem_flatten a` directly on the
flattened rows. For `nav : Navigation g key arc enabled s marks n`,
return `indicator key marks` and reason about `region (indicator key marks)`.
Use `nav.binary v`, `nav.root_mem`, `nav.region_closed` and
`nav.notMem L gap`, where `gap : h v + Fintype.card V ≤ h s`.
The corresponding fact for the underlying table is `nav.excluded L gap`.

When keys are `Fin.val`, write `∀ v : Fin n, ...` so Lean knows the
bound before elaborating `indicator Fin.val marks v`. The table itself
contains no vertex count. For a marked vertex, `simpa using hmark`
converts the mark to region membership using `mem_region` and
`indicator_eq_one`. The same conversion works under negation.
Avoid unfolding the membership test and the implementation of the table.

`Levels.compute` is a noncomputable mathematical definition. A source
using it can use a `noncomputable section`. The separate implementation
request still has to establish the computation and its cost.
When using a variable predicate `enabled` with `decide` supply
`[DecidablePred enabled]` or make its decidable definition reducible.
Once a transport and a closed separating set are available,
`trans.eq_crossing_of_closed S hs ht closed` gives equality and
`trans.optimal_of_eq_crossing S hs ht eq` gives both optimality claims.

## Finishing a priority iteration

Use `Priority.settle` when a round can change which items are active and
then increase their labels. A proof describes the **whole round** `step`.
There is no need to define a second state for the intermediate point.
Write `live s v` for activity and `height s v` for the label, bounded by
`B`. List entries can repeat. Only active items need to occur.

```lean
  exact Priority.settle xs item seed live height start step Good B
    initial_good step_good cover bounded nondecreasing sweep progress enough
```

* `cover s hs v hv` finds an entry for an active item. `bounded s hs v`
  and `nondecreasing s hs v` are the coordinate bounds and monotonicity.
* `sweep s hs` compares the two active sets **with the old labels on both**.
  The maximum priority cannot increase. Newly active items are allowed.
* `progress s hs pos same` assumes that the old peak was positive and
  stayed equal under that comparison. Exhibit one coordinate that rose.
* `enough` proves `2 * (Fintype.card V * B) + B + 1 ≤ n`. The conclusion
  supplies `Good` and inactivity of every item after `n` rounds, including
  rounds that began with no active item.

When height changes and activity changes interact differently, use
`Priority.monotone_drift` or `iterate_by_drift` directly. All three
results are about the mathematical iteration. The sum of labels is
only used in the proof and never has to be calculated by the program.

## Distances under changes to the set of allowed steps

Use `g.DistanceBounds enabled label` for distances **from** a source.
The inequality is `label (g.head a) ≤ label (g.tail a) + 1`. Reverse
the orientation for distances to a fixed destination. The predicate
`g.DistanceTight enabled label a` includes enabledness and equality.

Given `bounds : g.DistanceBounds enabled label` and a walk `hw` whose
directions satisfy `he`, use `bounds.along hw he` for the length
bound, and `bounds.eq_iff hw he` to pass between equality and a walk
of tight directions. To reuse the labels after an update prove
`∀ a, enabled' a → ¬ enabled a → g.DistanceTight enabled label (flip a)`.
Then `bounds.preserve h` gives the new bounds and
`DistanceBounds.tight_iff h a` identifies the remaining tight steps.
Use `bounds.length_lt_after h oldLength hw he none` when the old
distance was attained and the surviving tight steps admit no walk.
For an edge-distinct move, `new_slack_reverse_tight cap x p d hn tight`
supplies the update hypothesis.

## Working directly with walks and distances

* `Walk.nil_iff` turns a walk on `[]` into endpoint equality.
  `Walk.cons_iff` splits off the first step. `Walk.append_singleton_iff`
  splits off the last and keeps its endpoint equation explicit.
  `hw.snoc a ht` appends a direction with `ht : g.tail a = v`, where
  v is the endpoint. `hw.exists_step hne` produces an outgoing direction
  from the start when the endpoints differ.
* Open `Engine.Library.Frontier`. Write
  `m := Library.Levels.compute dest test (r, key s)` and
  `d := LevelSearch.distance key m`. This reads
  `PartialMap.cells m (key v)` with fallback `Fintype.card V`.
  For `h := ha.levels (enabled := enabled) (use := test) ok s`,
  `h.distance_root` and `h.distance_bounds` give `d s = 0` and
  `g.DistanceBounds enabled d`. Use `h.distance_lt_card_iff v` to
  characterize reachability and `h.distance_attained_of_lt hv` for an
  attaining tight walk given `hv : d v < Fintype.card V`.
  For any enabled walk from s use `h.distance_le_length hw he` and
  `h.distance_eq_length_iff hw he` for comparison and equality.
  For a computable test of tightness use the explicit conjunction
  `enabled a ∧ d (g.head a) = d (g.tail a) + 1`.
