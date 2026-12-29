import BlockFlow.Gen.Shortcut.Store.Slots
import BlockFlow.Gen.Shortcut.Degree

/-!
# Indexed live adjacency and degree representation

Retain lazy incoming/outgoing stacks of allocated handles at each vertex.
Deletion marks a record dead but need not search a neighbor's stack.
The incidence-degree table counts live records only. Inserting and
deleting a record updates just its two endpoint cells and its handle;
logical live-list and stack-membership facts certify these operations.
No cost is assigned to the logical view itself.
-/

namespace BlockFlow.Gen.Shortcut

variable {V : Type*} [DecidableEq V]

/-- The two endpoint directions of an arc: false is outgoing, true incoming. -/
def Arc.endpoint (a : Arc V) (dir : Bool) : V := if dir then a.head else a.tail

/-- Indexed arc storage, lazy incidence stacks, and live-degree table. -/
structure ArcStore (V : Type*) where
  slots : SlotTable V
  adj : Bool → V → List ℕ
  degrees : V → ℕ

namespace ArcStore

/-- Start with an empty slot table, empty stacks, and zero degrees. -/
def empty : ArcStore V := ⟨.empty, fun _ _ => [], fun _ => 0⟩

/-- Logical representation of all live arc occurrences. -/
def view (s : ArcStore V) : List (Arc V) := s.slots.view

/-- Live-table and adjacency invariant. Dead handles may remain in stacks,
with no coverage obligations. No handle outside the allocation range occurs. -/
structure Valid (s : ArcStore V) : Prop where
  stack_bounds : ∀ dir v i, i ∈ s.adj dir v → i < s.slots.next
  stack_nodup : ∀ dir v, (s.adj dir v).Nodup
  coverage : ∀ i < s.slots.next, ∀ a, s.slots.get i = some a → ∀ dir v,
    i ∈ s.adj dir v ↔ a.endpoint dir = v
  degrees_eq : ∀ v, s.degrees v = degree s.view v

-- Sketch: Every invariant clause is vacuous or zero on the empty store.
theorem valid_empty : (empty (V := V)).Valid := by
  constructor
  · intro dir v i h; simp [empty] at h
  · intro dir v; simp [empty]
  · intro i hi; simp [empty, SlotTable.empty] at hi
  · intro v; rfl

/-- Increment the two endpoint cells. If the endpoints coincide, both incidences
are counted, though the live store used by elimination contains no loops. -/
def incDegree (d : V → ℕ) (a : Arc V) : V → ℕ :=
  let d' := Function.update d a.tail (d a.tail + 1)
  Function.update d' a.head (d' a.head + 1)

/-- Decrement both endpoint cells after marking a live arc dead. -/
def decDegree (d : V → ℕ) (a : Arc V) : V → ℕ :=
  let d' := Function.update d a.tail (d a.tail - 1)
  Function.update d' a.head (d' a.head - 1)

-- Sketch: Expanding the two writes gives one increment per matching endpoint.
theorem incDegree_eq (d : V → ℕ) (a : Arc V) (v : V) : incDegree d a v = d v + a.incidence v := by
  unfold incDegree Arc.incidence
  by_cases ht : a.tail = v <;> by_cases hh : a.head = v <;>
    simp [Function.update_apply, ht, hh, Ne.symm]

-- Sketch: Similarly the two decrements subtract the number of matching
-- endpoint incidences; truncated natural subtraction handles even zero values.
theorem decDegree_eq (d : V → ℕ) (a : Arc V) (v : V) : decDegree d a v = d v - a.incidence v := by
  unfold decDegree Arc.incidence
  by_cases ht : a.tail = v <;> by_cases hh : a.head = v <;>
    simp [Function.update_apply, ht, hh, Ne.symm] <;> omega

/-- Allocate a new live handle and prepend it to its two incidence stacks. -/
def insert (s : ArcStore V) (a : Arc V) : ArcStore V where
  slots := s.slots.insert a
  adj := fun dir => Function.update (s.adj dir) (a.endpoint dir)
    (s.slots.next :: s.adj dir (a.endpoint dir))
  degrees := incDegree s.degrees a

/-- Mark a live handle dead and decrement its endpoint cells.
The selected record a is the value read from that handle. -/
def erase (s : ArcStore V) (i : ℕ) (a : Arc V) : ArcStore V where
  slots := s.slots.erase i
  adj := s.adj
  degrees := decDegree s.degrees a

-- Sketch: Inserting a handle prefixes its record in the logical view.
theorem view_insert (s : ArcStore V) (a : Arc V) : (s.insert a).view = a :: s.view := SlotTable.view_insert _ _

-- Sketch: Erasing a handle removes exactly its live occurrence from the view.
theorem view_erase_perm (s : ArcStore V) {i : ℕ} {a : Arc V} (hi : i < s.slots.next)
    (ha : s.slots.get i = some a) : s.view.Perm (a :: (s.erase i a).view) :=
  SlotTable.view_erase_perm _ hi ha

-- Sketch: A fresh handle is larger than all previous stack entries and is
-- added once at each relevant direction. Current older records retain their
-- memberships. The two explicit degree writes match the added view record.
theorem valid_insert {s : ArcStore V} (h : s.Valid) (a : Arc V) : (s.insert a).Valid := by
  constructor
  · intro dir v i hi
    by_cases hv : v = a.endpoint dir
    · subst v
      simp only [insert, Function.update_self, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact Nat.lt_succ_self _
      · exact (h.stack_bounds dir _ i hi).trans (Nat.lt_succ_self _)
    · have hm : i ∈ s.adj dir v := by simpa [insert, Function.update_of_ne hv] using hi
      exact (h.stack_bounds dir v i hm).trans (Nat.lt_succ_self _)
  · intro dir v
    by_cases hv : v = a.endpoint dir
    · subst v
      simp only [insert, Function.update_self, List.nodup_cons]
      refine ⟨fun hin => (Nat.lt_irrefl _ (h.stack_bounds dir _ _ hin)), h.stack_nodup _ _⟩
    · simpa [insert, Function.update_of_ne hv] using h.stack_nodup dir v
  · intro i hi b hb dir v
    by_cases hn : i = s.slots.next
    · subst i
      have hab : a = b := Option.some.inj ((s.slots.get_insert_self a).symm.trans hb)
      subst b
      by_cases hv : v = a.endpoint dir
      · subst v; simp [insert]
      · have hnot : s.slots.next ∉ s.adj dir v := fun hm => (Nat.lt_irrefl _ (h.stack_bounds dir v _ hm))
        simp [insert, Function.update_of_ne hv, hnot, Ne.symm hv]
    · have hi' : i < s.slots.next := by change i < s.slots.next + 1 at hi; omega
      have hget : s.slots.get i = some b := (s.slots.get_insert_old a hi').symm.trans hb
      by_cases hv : v = a.endpoint dir
      · subst v
        simp only [insert, Function.update_self, List.mem_cons, hn, false_or]
        exact h.coverage i hi' b hget dir _
      · simp only [insert, Function.update_of_ne hv]
        exact h.coverage i hi' b hget dir v
  · intro v
    rw [view_insert, show degree (a :: s.view) v = a.incidence v + degree s.view v from rfl]
    change incDegree s.degrees a v = _
    rw [incDegree_eq, h.degrees_eq, add_comm]

-- Sketch: Erasure leaves every stack unchanged, making the removed handle
-- stale. Any remaining live handle differs from that handle and retains its
-- previous membership and value. The degree decrements remove precisely the
-- two incidences of the erased record.
theorem valid_erase {s : ArcStore V} (h : s.Valid) {i : ℕ} {a : Arc V}
    (hi : i < s.slots.next) (ha : s.slots.get i = some a) : (s.erase i a).Valid := by
  constructor
  · exact h.stack_bounds
  · exact h.stack_nodup
  · intro j hj b hb dir v
    have hne : j ≠ i := by
      intro he
      subst j
      have hz : (s.slots.erase i).get i = none := s.slots.get_erase_self i
      change (s.slots.erase i).get i = some b at hb
      rw [hz] at hb
      contradiction
    have hb' : s.slots.get j = some b := (s.slots.get_erase_other hne).symm.trans hb
    exact h.coverage j hj b hb' dir v
  · intro v
    have hp := degree_perm (s.view_erase_perm hi ha) v
    change degree s.view v = a.incidence v + degree (s.erase i a).view v at hp
    change decDegree s.degrees a v = degree (s.erase i a).view v
    rw [decDegree_eq, h.degrees_eq, hp]
    omega

/-- Insert a batch of records, using reverse insertion order to preserve the
logical record sequence in the view. -/
def insertAll (es : List (Arc V)) (s : ArcStore V) : ArcStore V := es.foldr (fun a s => s.insert a) s

-- Sketch: Every insertion prefixes its record in the view and preserves order
-- of the remaining occurrences.
theorem view_insertAll (es : List (Arc V)) (s : ArcStore V) : (insertAll es s).view = es ++ s.view := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    change ((insertAll es s).insert a).view = a :: (es ++ s.view)
    rw [view_insert, ih]

-- Sketch: Each individual insertion preserves the store's representation invariant.
theorem valid_insertAll (es : List (Arc V)) {s : ArcStore V} (h : s.Valid) : (insertAll es s).Valid := by
  induction es with
  | nil => exact h
  | cons a es ih => exact valid_insert ih a

-- Sketch: Every record in the batch uses one fresh allocated handle.
theorem next_insertAll (es : List (Arc V)) (s : ArcStore V) : (insertAll es s).slots.next = s.slots.next + es.length := by
  induction es with
  | nil => simp [insertAll]
  | cons a es ih =>
    change (insertAll es s).slots.next + 1 = s.slots.next + (a :: es).length
    rw [ih]; simp [Nat.add_assoc]

end ArcStore
end BlockFlow.Gen.Shortcut
