import BlockFlow.Gen.Shortcut.Store.GlobalRun

/-!
# Initialize the indexed sparse-elimination service

Insertion of the original records initializes their stacks and degree
cells. Each designated vertex is activated once and contributes one
current snapshot. A duplicate-free list supplies the initial remaining
count and the comparison budget for the queue seed.
-/

namespace BlockFlow.Gen.Shortcut.GlobalStore

open Finset Engine.Priority

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Set the active cells of listed elimination vertices. -/
def activate (vs : List V) : V → Bool :=
  vs.foldr (fun v active => Function.update active v true) fun _ => false

-- Sketch: A cell is true exactly when a listed vertex writes it.
omit [Fintype V] in
theorem activate_eq (vs : List V) (v : V) : activate vs v = true ↔ v ∈ vs := by
  induction vs with
  | nil => simp [activate]
  | cons w vs ih =>
    change Function.update (activate vs) w true v = true ↔ v ∈ w :: vs
    by_cases he : v = w <;> simp [he, ih]

/-- Seed the degree queue after building the indexed record table. -/
noncomputable def start (vs : List V) (es : List (Arc V)) : GlobalStore V :=
  let store := ArcStore.insertAll es ArcStore.empty
  let xs := vs.map fun v => (v, store.degrees v)
  let heap := (heapQ V).pushAllMeasured (heapM V).push xs (heapQ V).empty
  ⟨store, activate vs, vs.length, heap.1, vs.length, 0, 0, vs.length, 0, heap.2⟩

-- Sketch: Insertion preserves the list order, and the active cells match the
-- original vertex list. The initial surgery count is zero.
theorem start_logical (vs : List V) (es : List (Arc V)) :
    (start vs es).logical = State.start vs.toFinset es := by
  have he : (start vs es).activeSet = vs.toFinset := by
    ext v
    rw [mem_activeSet, List.mem_toFinset]
    exact activate_eq vs v
  have ha : (start vs es).store.view = es := by
    change (ArcStore.insertAll es ArcStore.empty).view = es
    rw [ArcStore.view_insertAll]
    exact List.append_nil _
  change State.mk (start vs es).activeSet (start vs es).store.view 0 = State.mk vs.toFinset es 0
  rw [he, ha]

-- Sketch: Each seeded vertex has a current snapshot in the queue. Unique
-- vertices give the correct active cardinality, while queue length follows
-- from its insertion-only initialization.
theorem start_valid (vs : List V) (es : List (Arc V)) (hn : vs.Nodup) : (start vs es).Valid := by
  let st := ArcStore.insertAll es ArcStore.empty
  let xs := vs.map fun v => (v, st.degrees v)
  have he := (heapQ V).pushAllMeasured_eq (heapM V).push (heapM V).push_eq xs (heapQ V).empty
  have hb := (heapQ V).pushAll_spec xs (heapQ V).empty_valid
  have hs := start_logical vs es
  refine ⟨ArcStore.valid_insertAll _ ArcStore.valid_empty, ?_, ?_, ?_, ?_, by simp [start]⟩
  · have ha := congrArg State.remaining hs
    change (start vs es).activeSet = vs.toFinset at ha
    rw [ha, List.toFinset_card_of_nodup hn]
    rfl
  · change (heapQ V).Valid (((heapQ V).pushAllMeasured (heapM V).push xs (heapQ V).empty).1)
    rw [he]
    exact hb.1
  · change vs.length = ((heapQ V).contents
      (((heapQ V).pushAllMeasured (heapM V).push xs (heapQ V).empty).1)).length
    rw [he]
    have hh := hb.2.length_eq
    simpa [xs, (heapQ V).empty_contents] using hh.symm
  · intro v hv
    change activate vs v = true at hv
    change (v, st.degrees v) ∈ ((heapQ V).contents
      (((heapQ V).pushAllMeasured (heapM V).push xs (heapQ V).empty).1))
    rw [he]
    exact hb.2.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr
      ⟨v, (activate_eq vs v).mp hv, rfl⟩))

-- Sketch: Seed insertion pays one handle and two stack cells per record.
theorem start_resources (vs : List V) (es : List (Arc V)) :
    (start vs es).store.slots.next = es.length ∧ (start vs es).store.adjSize = 2 * es.length := by
  change (ArcStore.insertAll es ArcStore.empty).slots.next = es.length ∧
    (ArcStore.insertAll es ArcStore.empty).adjSize = 2 * es.length
  rw [ArcStore.next_insertAll, ArcStore.adjSize_insertAll, ArcStore.adjSize_empty]
  simp [ArcStore.empty, SlotTable.empty]

-- Sketch: The seed has one insertion per vertex and never exceeds the
-- number of seeded items in length. Apply the measured batch cost theorem.
omit [Fintype V] in
theorem start_charge (vs : List V) (es : List (Arc V)) :
    (start vs es).charge ≤ (1 + (vs.length + 1).log2) * vs.length := by
  let st := ArcStore.insertAll es ArcStore.empty
  let xs := vs.map fun v => (v, st.degrees v)
  have he := (heapQ V).pushAllMeasured_eq (heapM V).push (heapM V).push_eq xs (heapQ V).empty
  change (((heapQ V).pushAllMeasured (heapM V).push xs (heapQ V).empty).2) ≤ _
  rw [he]
  have h := (heapQ V).pushAllCost_le (fun x q => ((heapM V).push x q).2)
    (capacity := vs.length) (unit := 1 + (vs.length + 1).log2) heap_push_bound xs
    (heapQ V).empty_valid (by simp [xs, (heapQ V).empty_contents])
  simpa [xs] using h

end BlockFlow.Gen.Shortcut.GlobalStore
