import BlockFlow.Impl.Shortcut.RationalRecord
import BlockFlow.Impl.Shortcut.Peek

/-!
# Rational shortcut store refinement

Only amounts in allocated records are cast. Array positions, dead
slots, live degree cells and incidence stacks remain identical. The
indexed storage operations commute with this cast, preserving the
actual lazy cleanup path and degree-based vertex selection.
-/

namespace BlockFlow.Impl.Shortcut.Store

open Engine BlockFlow.Spec

variable {V : Type} [DecidableEq V] {k : ℕ}

/-- Logical cast of the record store, used only by the proof. -/
def toReal (s : Store ℚ V k) : Store ℝ V k :=
  ⟨s.slots.map (Option.map Record.toReal), s.adj, s.degrees⟩

-- Sketch: Mapping the empty array and preserving its cells leaves
-- exactly the initialized real store.
theorem empty_toReal : (empty (A := ℚ) (V := V) (k := k)).toReal = empty := by simp [toReal, empty]

-- Sketch: Optional array reads commute with the amount cast,
-- including erased and out-of-range handles.
theorem get_toReal (s : Store ℚ V k) (i : ℕ) : s.toReal.get i = (s.get i).map Record.toReal := by
  unfold toReal get
  rw [Array.getElem?_map]
  cases s.slots[i]? <;> rfl

-- Sketch: Degree cells carry only natural counts.
theorem degree_toReal (idx : V ↪ Fin k) (s : Store ℚ V k) (v : V) : s.toReal.degree idx v = s.degree idx v := rfl

-- Sketch: Array push and scalar-free incidence updates commute
-- with mapping the new record.
theorem insert_toReal (idx : V ↪ Fin k) (s : Store ℚ V k) (a : Record ℚ V) :
    (s.insert idx a).toReal = s.toReal.insert idx a.toReal := by
  simp only [toReal, insert, Array.map_push, Option.map_some, Array.size_map, Record.endpoint_toReal]
  rfl

-- Sketch: Marking a slot dead commutes with mapping; decrements
-- read the exact same endpoints.
theorem erase_toReal (idx : V ↪ Fin k) (s : Store ℚ V k) (i : ℕ) (a : Record ℚ V) :
    (s.erase idx i a).toReal = s.toReal.erase idx i a.toReal := by
  simp only [toReal, erase, Array.map_setIfInBounds, Option.map_none]
  rfl

-- Sketch: Induct over the reverse insertion order.
theorem insertAll_toReal (idx : V ↪ Fin k) (s : Store ℚ V k) (es : List (Record ℚ V)) :
    (insertAll idx es s).toReal = insertAll idx (es.map Record.toReal) s.toReal := by
  induction es with
  | nil => rfl
  | cons a es ih => simp only [insertAll, List.foldr_cons, List.map_cons] at *; rw [insert_toReal, ih]

-- Sketch: The same optional-read presence tests remove exactly
-- the same dead-prefix handles on both representations.
theorem trimDead_toReal (s : Store ℚ V k) (xs : List ℕ) : s.toReal.trimDead xs = s.trimDead xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [trimDead, get_toReal, trimDead]
    cases h : s.get i <;> simp [h, ih]

-- Sketch: Trimming computes the same suffix and updates the same
-- indexed stack; the record array itself is untouched.
theorem trimAdj_toReal (idx : V ↪ Fin k) (s : Store ℚ V k) (dir : Bool) (v : V) :
    s.toReal.trimAdj idx dir v = ((s.trimAdj idx dir v).1.toReal, (s.trimAdj idx dir v).2) := by
  unfold trimAdj
  change _ = _
  rw [show readCell idx (s.toReal.adj dir) v = readCell idx (s.adj dir) v from rfl,
    trimDead_toReal]
  rfl

-- Sketch: The stack heads agree; map only the record read at that handle.
theorem headRecord_toReal (idx : V ↪ Fin k) (s : Store ℚ V k) (dir : Bool) (v : V) :
    s.toReal.headRecord idx dir v = (s.headRecord idx dir v).map (fun a => (a.1, a.2.toReal)) := by
  unfold headRecord
  change (readCell idx (s.adj dir) v).head?.bind (fun i => (s.toReal.get i).map (fun a => (i, a))) = _
  simp only [get_toReal]
  cases h : readCell idx (s.adj dir) v with
  | nil => rfl
  | cons i xs => cases h' : s.get i <;> simp [h']

-- Sketch: The allocated reverse range has identical length and
-- optional live reads. Cast each emitted record in that order.
theorem records_toReal (s : Store ℚ V k) : s.toReal.records = s.records.map Record.toReal := by
  unfold records
  rw [show s.toReal.slots.size = s.slots.size from Array.size_map]
  simp_rw [get_toReal]
  rw [List.map_filterMap]

end BlockFlow.Impl.Shortcut.Store
