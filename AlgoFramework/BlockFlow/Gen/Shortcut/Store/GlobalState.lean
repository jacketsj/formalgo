import BlockFlow.Gen.Shortcut.Store.Select
import BlockFlow.Gen.Shortcut.Eliminate

/-!
# Indexed global elimination state

A Boolean table records remaining vertices. The live-degree queue has
a maintained length, and cumulative counters track pairings, skipped
incidences, pushes, pops and key comparisons. The finite active set and
live-record list are used only in the refinement relation. The algorithm
checks one active cell per notification and writes one cell on each
elimination.
-/

namespace BlockFlow.Gen.Shortcut

open Finset Engine.Priority

variable {V : Type*} [DecidableEq V] [Fintype V]

abbrev heapQ (V : Type*) := Leftist.queue (snapshotKey (V := V))

abbrev heapM (V : Type*) := Leftist.meter (snapshotKey (V := V))

/-- State of the indexed elimination with a leftist minimum-degree queue. -/
structure GlobalStore (V : Type*) where
  store : ArcStore V
  active : V → Bool
  remainingCount : ℕ
  heap : (heapQ V).Rep
  queueLen : ℕ
  pairs : ℕ
  skipped : ℕ
  pushes : ℕ
  pops : ℕ
  charge : ℕ

namespace GlobalStore

/-- The active-set observation of the Boolean membership table. -/
def activeSet (s : GlobalStore V) : Finset V := univ.filter fun v => s.active v = true

-- Sketch: Membership of the reference finite set is the indexed active bit.
omit [DecidableEq V] in
theorem mem_activeSet (s : GlobalStore V) (v : V) : v ∈ s.activeSet ↔ s.active v = true := by
  simp [activeSet]

/-- Reference state of the mathematical elimination dynamics. -/
def logical (s : GlobalStore V) : State V := ⟨s.activeSet, s.store.view, s.pairs⟩

/-- Representation invariant of the global indexed state. -/
structure Valid (s : GlobalStore V) : Prop where
  store : s.store.Valid
  count : s.remainingCount = s.activeSet.card
  queue : (heapQ V).Valid s.heap
  queueLen : s.queueLen = ((heapQ V).contents s.heap).length
  cover : SnapshotCover (Q := heapQ V) s.active s.store.degrees s.heap
  accounting : s.queueLen + s.pops = s.pushes

/-- Create one current snapshot for each still-active endpoint notification. -/
def notifications (active : V → Bool) (degrees : V → ℕ) (touched : List V) : List (Snapshot V) :=
  (touched.filter active).map fun v => (v, degrees v)

-- Sketch: Filtering the notifications and mapping each retained vertex once
-- cannot increase the length of the list.
omit [DecidableEq V] [Fintype V] in
theorem notifications_length_le (active : V → Bool) (degrees : V → ℕ) (touched : List V) :
    (notifications active degrees touched).length ≤ touched.length := by
  simpa [notifications] using List.length_filter_le active touched

-- Sketch: A still-active touched vertex supplies a current snapshot.
omit [DecidableEq V] [Fintype V] in
theorem mem_notifications (active : V → Bool) (degrees : V → ℕ) {touched : List V}
    {v : V} (ha : active v = true) (ht : v ∈ touched) :
    (v, degrees v) ∈ notifications active degrees touched :=
  List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨ht, ha⟩, rfl⟩

/-- Commit an elimination of the selected vertex, inserting only notifications
from its local pairing loop. The selected vertex becomes inactive before
the notifications are filtered. -/
noncomputable def commit (s : GlobalStore V) (sel : SelectResult (heapQ V))
    (loc : ArcStore.LocalRunResult V) : GlobalStore V :=
  let active := Function.update s.active sel.vertex false
  let xs := notifications active loc.store.degrees loc.touched
  let batch := (heapQ V).pushAllMeasured (heapM V).push xs sel.queue
  ⟨loc.store, active, s.remainingCount - 1, batch.1,
    s.queueLen - sel.pops + xs.length, s.pairs + loc.pairs, s.skipped + loc.skipped,
    s.pushes + xs.length, s.pops + sel.pops, s.charge + sel.charge + batch.2⟩

/-- One global step uses the maintained queue length, then the local degree
bound. Optional failure is unreachable on balanced, valid states. -/
noncomputable def step (s : GlobalStore V) : Option (GlobalStore V) := do
  let sel ← takeLiveFuel (heapM V) s.active s.store.degrees s.queueLen s.heap
  let loc ← ArcStore.runLocal s.store sel.vertex
  pure (s.commit sel loc)

-- Sketch: One false write removes exactly the selected active-set member.
theorem commit_activeSet (s : GlobalStore V) (sel : SelectResult (heapQ V))
    (loc : ArcStore.LocalRunResult V) :
    (s.commit sel loc).activeSet = s.activeSet.erase sel.vertex := by
  ext v
  rw [mem_activeSet, mem_erase, mem_activeSet]
  change Function.update s.active sel.vertex false v = true ↔
    v ≠ sel.vertex ∧ s.active v = true
  by_cases he : v = sel.vertex <;> simp [he]

end GlobalStore

-- Sketch: The leftist heap operation counts key comparisons. Queue length
-- monotonicity turns the local comparison bound into a bound at a size cap.
omit [DecidableEq V] [Fintype V] in
theorem heap_pop_bound {cap : ℕ} {q : (heapQ V).Rep} {x : Snapshot V}
    {r : (heapQ V).Rep} {c : ℕ} (hq : (heapQ V).Valid q)
    (hcap : ((heapQ V).contents q).length ≤ cap)
    (hp : (heapM V).pop q = some (x, r, c)) : c ≤ 2 * (cap + 1).log2 :=
  (Leftist.pop_comparisons snapshotKey hq hp).trans
    (Nat.mul_le_mul_left 2 (Queue.log2_succ_le hcap))

-- Sketch: Likewise each measured insertion takes at most one plus the
-- logarithm of the queue size cap plus one key comparisons.
omit [DecidableEq V] [Fintype V] in
theorem heap_push_bound {cap : ℕ} (x : Snapshot V) (q : (heapQ V).Rep)
    (hq : (heapQ V).Valid q) (hcap : ((heapQ V).contents q).length ≤ cap) :
    ((heapM V).push x q).2 ≤ 1 + (cap + 1).log2 :=
  (Leftist.push_comparisons snapshotKey x q hq).trans
    (Nat.add_le_add_left (Queue.log2_succ_le hcap) 1)

end BlockFlow.Gen.Shortcut
