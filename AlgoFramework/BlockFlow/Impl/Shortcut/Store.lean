import BlockFlow.Impl.Shortcut.Record
import BlockFlow.Impl.Shortcut.Cells
import BlockFlow.Gen.Shortcut.Store.Adjacency

/-!
# Opaque records in allocated slots and incidence vectors

New records are appended to an array of optional records. Erasure
writes none at the old index. Two vectors of lazy incidence stacks,
and a vector of live degrees, are addressed by an injective vertex
index. All storage transitions are proved to commute with the already
verified mathematical ArcStore representation.
-/

namespace BlockFlow.Impl.Shortcut

open BlockFlow.Gen.Shortcut

variable {A V : Type} [DecidableEq V] {k : ℕ}

/-- Allocated record array, two adjacency vectors and the live-degree vector. -/
structure Store (A V : Type) (k : ℕ) where
  slots : Array (Option (Record A V))
  adj : Bool → Vector (List ℕ) k
  degrees : Vector ℕ k

namespace Store

/-- Empty slots and zero-degree vertex cells. -/
def empty : Store A V k :=
  ⟨#[], fun _ => Vector.replicate k [], Vector.replicate k 0⟩

/-- Read a live allocated record. Out-of-range and erased slots are absent. -/
def get (s : Store A V k) (i : ℕ) : Option (Record A V) := (s.slots[i]?).getD none

/-- Read the indexed degree cell. -/
def degree (idx : V ↪ Fin k) (s : Store A V k) (v : V) : ℕ := readCell idx s.degrees v

/-- Update the two endpoint incidence counts, sequentially even for a loop. -/
def changeDegree (idx : V ↪ Fin k) (a : Record A V) (d : Vector ℕ k)
    (change : ℕ → ℕ) : Vector ℕ k :=
  let next := writeCell idx d a.tail (change (readCell idx d a.tail))
  writeCell idx next a.head (change (readCell idx next a.head))

/-- Insert a fresh handle, update both endpoint stacks, and increase both degrees. -/
def insert (idx : V ↪ Fin k) (s : Store A V k) (a : Record A V) : Store A V k :=
  ⟨s.slots.push (some a),
    fun dir => writeCell idx (s.adj dir) (a.endpoint dir)
      (s.slots.size :: readCell idx (s.adj dir) (a.endpoint dir)),
    changeDegree idx a s.degrees (· + 1)⟩

/-- Mark a handle dead and decrement the two endpoint degrees. Lazy
incidence stacks are left in place. -/
def erase (idx : V ↪ Fin k) (s : Store A V k) (i : ℕ) (a : Record A V) : Store A V k :=
  ⟨s.slots.setIfInBounds i none, s.adj, changeDegree idx a s.degrees (· - 1)⟩

/-- Insert records in reverse order, preserving their logical view order. -/
def insertAll (idx : V ↪ Fin k) (es : List (Record A V)) (s : Store A V k) : Store A V k :=
  es.foldr (fun a s => s.insert idx a) s

/-- Scan allocated handles once, newest first, retaining live records. -/
def records (s : Store A V k) : List (Record A V) :=
  (List.range s.slots.size).reverse.filterMap s.get

/-- Interpret exact weights and addressed structural cells in ArcStore. -/
def interpret (idx : V ↪ Fin k) (s : Store ℝ V k) : ArcStore V :=
  ⟨⟨s.slots.size, fun i => (s.get i).map Record.arc⟩,
    fun dir => readCell idx (s.adj dir), readCell idx s.degrees⟩

-- Sketch: Empty slots read none; replicated adjacency and degree vectors
-- read the empty list and zero respectively.
omit [DecidableEq V] in
theorem interpret_empty (idx : V ↪ Fin k) :
    (empty (A := ℝ) (V := V) (k := k)).interpret idx = ArcStore.empty := by
  simp only [interpret, empty, ArcStore.empty, SlotTable.empty, ArcStore.mk.injEq,
    SlotTable.mk.injEq, readCell_replicate]
  refine ⟨⟨rfl, ?_⟩, trivial, trivial⟩
  funext i
  simp [get]

-- Sketch: A new handle is appended at the old array length. Reads of all
-- other handles are unchanged, and each vector write agrees with the
-- logical function update at that vertex.
theorem interpret_insert (idx : V ↪ Fin k) (s : Store ℝ V k) (a : Record ℝ V) :
    (s.insert idx a).interpret idx = (s.interpret idx).insert a.arc := by
  simp only [interpret, insert, ArcStore.insert, SlotTable.insert, ArcStore.mk.injEq,
    SlotTable.mk.injEq, Array.size_push]
  refine ⟨⟨trivial, ?_⟩, ?_, ?_⟩
  · funext i
    unfold get
    simp only [Array.getElem?_push]
    by_cases he : i = s.slots.size <;> simp [he]
  · funext dir
    rw [readCell_write]
    rfl
  · unfold changeDegree ArcStore.incDegree
    simp only [readCell_write, Record.arc]

-- Sketch: Marking a slot dead clears precisely its optional record, and
-- out-of-range reads were already absent. Sequential endpoint updates
-- agree with the reference degree decrements.
theorem interpret_erase (idx : V ↪ Fin k) (s : Store ℝ V k) (i : ℕ) (a : Record ℝ V) :
    (s.erase idx i a).interpret idx = (s.interpret idx).erase i a.arc := by
  simp only [interpret, erase, ArcStore.erase, SlotTable.erase, ArcStore.mk.injEq,
    SlotTable.mk.injEq, Array.size_setIfInBounds]
  refine ⟨⟨trivial, ?_⟩, trivial, ?_⟩
  · funext j
    unfold get
    rw [Array.getElem?_setIfInBounds]
    by_cases he : j = i
    · subst j
      by_cases hi : i < s.slots.size <;> simp [hi]
    · simp [Ne.symm he, he]
  · unfold changeDegree ArcStore.decDegree
    simp only [readCell_write, Record.arc]

-- Sketch: Batch insertion applies the commuting single-record update
-- in the same reverse order on the two representations.
theorem interpret_insertAll (idx : V ↪ Fin k) (es : List (Record ℝ V)) (s : Store ℝ V k) :
    (insertAll idx es s).interpret idx = ArcStore.insertAll (es.map Record.arc) (s.interpret idx) := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    change ((insertAll idx es s).insert idx a).interpret idx =
      (ArcStore.insertAll (es.map Record.arc) (s.interpret idx)).insert a.arc
    rw [interpret_insert, ih]

-- Sketch: The output scan traverses the same allocated handle range as the
-- logical view, interpreting only live records. Interpret and filter-map
-- commute because every retained optional record is mapped pointwise.
omit [DecidableEq V] in
theorem records_interpret (idx : V ↪ Fin k) (s : Store ℝ V k) :
    s.records.map Record.arc = (s.interpret idx).view := by
  unfold records ArcStore.view SlotTable.view interpret
  let xs := (List.range s.slots.size).reverse
  change (xs.filterMap s.get).map Record.arc = xs.filterMap (fun i => (s.get i).map Record.arc)
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : s.get i <;> simp [h, ih]

end Store
end BlockFlow.Impl.Shortcut
