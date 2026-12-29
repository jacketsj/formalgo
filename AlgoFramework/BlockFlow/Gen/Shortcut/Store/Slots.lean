import BlockFlow.Gen.Shortcut.Arc

/-!
# Fresh arc handles and a logical live-record view

The sparse elimination provider keeps an indexed table of optional arc
records. New records receive fresh monotonically increasing handles;
removed handles are marked dead and never reused. The reverse-handle
order view is a mathematical observation, not a scan performed on each
operation. Inserting a record makes it the first logical occurrence;
erasing a live handle removes exactly that one occurrence even when
parallel records have equal endpoint and amount data.
-/

namespace BlockFlow.Gen.Shortcut

variable {V : Type*}

/-- Indexed record table with a fresh handle counter. -/
structure SlotTable (V : Type*) where
  next : ℕ
  get : ℕ → Option (Arc V)

namespace SlotTable

/-- No handles allocated yet. -/
def empty : SlotTable V := ⟨0, fun _ => none⟩

/-- Insert at the fresh handle. -/
def insert (s : SlotTable V) (a : Arc V) : SlotTable V :=
  ⟨s.next + 1, Function.update s.get s.next (some a)⟩

/-- Mark a handle dead without reusing it. -/
def erase (s : SlotTable V) (i : ℕ) : SlotTable V := ⟨s.next, Function.update s.get i none⟩

/-- Logical live-record sequence, read newest handle first. The execution
need not enumerate this list until the final record extraction. -/
def view (s : SlotTable V) : List (Arc V) := (List.range s.next).reverse.filterMap s.get

-- Sketch: The empty handle range has no live records.
theorem view_empty : (empty (V := V)).view = [] := rfl

-- Sketch: A fresh insertion is readable at its allocated handle.
theorem get_insert_self (s : SlotTable V) (a : Arc V) : (s.insert a).get s.next = some a := by
  simp [insert]

-- Sketch: All previously allocated handle entries are unchanged by insertion.
theorem get_insert_old (s : SlotTable V) (a : Arc V) {i : ℕ} (hi : i < s.next) :
    (s.insert a).get i = s.get i := by
  simp [insert, Function.update_of_ne (ne_of_lt hi)]

-- Sketch: Erasing marks exactly that entry dead.
theorem get_erase_self (s : SlotTable V) (i : ℕ) : (s.erase i).get i = none := by simp [erase]

-- Sketch: Entries at other handles are unchanged by erasure.
theorem get_erase_other (s : SlotTable V) {i j : ℕ} (h : j ≠ i) :
    (s.erase i).get j = s.get j := by simp [erase, Function.update_of_ne h]

-- Sketch: Filter-map membership is equivalent to a witness at an allocated
-- live handle, independent of the logical order of the range.
theorem mem_view (s : SlotTable V) (a : Arc V) : a ∈ s.view ↔ ∃ i < s.next, s.get i = some a := by
  simp [view, List.mem_filterMap, List.mem_reverse]

-- Sketch: The reversed range gains its new handle at the head. The fresh
-- slot contains a, and none of the older slots change.
theorem view_insert (s : SlotTable V) (a : Arc V) : (s.insert a).view = a :: s.view := by
  unfold view
  change (List.range (s.next + 1)).reverse.filterMap (s.insert a).get = _
  rw [List.range_succ, List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.filterMap_cons,
    get_insert_self]
  congr 1
  apply List.filterMap_congr
  intro i hi
  exact get_insert_old s a (List.mem_range.mp (List.mem_reverse.mp hi))

-- Sketch: Reorder the unique allocated handle list with i at the front. Its
-- old value contributes a, its new value is none, and every other handle's
-- value is unchanged. Filter-map transports both permutations.
theorem view_erase_perm (s : SlotTable V) {i : ℕ} {a : Arc V} (hi : i < s.next)
    (ha : s.get i = some a) : s.view.Perm (a :: (s.erase i).view) := by
  let ids := (List.range s.next).reverse
  have hmem : i ∈ ids := List.mem_reverse.mpr (List.mem_range.mpr hi)
  have hperm : ids.Perm (i :: ids.erase i) := List.perm_cons_erase hmem
  have hnd : ids.Nodup := by simp [ids, List.nodup_range]
  have hf : (ids.erase i).filterMap (s.erase i).get = (ids.erase i).filterMap s.get := by
    apply List.filterMap_congr
    intro j hj
    exact get_erase_other s (fun he => hnd.not_mem_erase (he ▸ hj))
  have hp₁ := hperm.filterMap s.get
  have hp₂ := hperm.filterMap (s.erase i).get
  rw [List.filterMap_cons, ha] at hp₁
  rw [List.filterMap_cons, get_erase_self, hf] at hp₂
  exact hp₁.trans (hp₂.symm.cons a)

/-- Insert a list in reverse order so the logical record sequence is prefixed
by that list in its original order. -/
def insertAll (es : List (Arc V)) (s : SlotTable V) : SlotTable V := es.foldr (fun a t => t.insert a) s

-- Sketch: Each insertion prefixes its record in the logical view.
theorem view_insertAll (es : List (Arc V)) (s : SlotTable V) : (insertAll es s).view = es ++ s.view := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    change ((insertAll es s).insert a).view = a :: (es ++ s.view)
    rw [view_insert, ih]

-- Sketch: Each inserted record allocates exactly one fresh handle.
theorem next_insertAll (es : List (Arc V)) (s : SlotTable V) : (insertAll es s).next = s.next + es.length := by
  induction es with
  | nil => simp [insertAll]
  | cons a es ih =>
    change (insertAll es s).next + 1 = s.next + (a :: es).length
    rw [ih]
    simp [Nat.add_assoc]

end SlotTable
end BlockFlow.Gen.Shortcut
