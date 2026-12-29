import BlockFlow.Impl.Shortcut.RationalRecordBound
import BlockFlow.Impl.Shortcut.Peek

/-!
# Common-grid invariant of represented record stores

Slot reads, insertion, erasure and lazy stack cleanup preserve
the common amount bound. Every subsequently retrieved record
therefore has the original bounded width.
-/

namespace BlockFlow.Impl.Shortcut.Store

open Engine BlockFlow.Spec BlockFlow.Gen

variable {V : Type} [DecidableEq V] {k D M : ℕ}

/-- Every allocated live record has the common amount bound. -/
def Bounded (D M : ℕ) (s : Store ℚ V k) : Prop :=
  ∀ i a, s.get i = some a → a.Bounded D M

-- Sketch: An empty slot array has no live records.
omit [DecidableEq V] in
theorem bounded_empty : Bounded D M (empty : Store ℚ V k) := by
  intro i a hi
  simp [get, empty] at hi

-- Sketch: At the fresh handle read the inserted record;
-- all other reads retain the previous live-slot bound.
theorem Bounded.insert {s : Store ℚ V k} (h : s.Bounded D M)
    (idx : V ↪ Fin k) {a : Record ℚ V} (ha : a.Bounded D M) :
    (s.insert idx a).Bounded D M := by
  intro j b hj
  simp only [Store.insert, get, Array.getElem?_push] at hj
  by_cases he : j = s.slots.size
  · have hb : a = b := by simpa [he] using hj
    rwa [← hb]
  · apply h j b
    simpa [he, get] using hj

-- Sketch: Erasure only clears one live record if in range.
theorem Bounded.erase {s : Store ℚ V k} (h : s.Bounded D M)
    (idx : V ↪ Fin k) (i : ℕ) (a : Record ℚ V) :
    (s.erase idx i a).Bounded D M := by
  intro j b hj
  simp only [Store.erase, get, Array.getElem?_setIfInBounds] at hj
  by_cases he : j = i
  · subst j
    by_cases hi : i < s.slots.size <;> simp [hi] at hj
  · apply h j b
    simpa [he, Ne.symm he, get] using hj

-- Sketch: Insert the checked list in the algorithm's reverse
-- allocation order, maintaining the same grid.
theorem Bounded.insertAll {s : Store ℚ V k} (h : s.Bounded D M)
    (idx : V ↪ Fin k) (es : List (Record ℚ V))
    (he : ∀ a ∈ es, a.Bounded D M) : (Store.insertAll idx es s).Bounded D M := by
  induction es with
  | nil => exact h
  | cons a es ih =>
    exact (ih fun b hb => he b (by simp [hb])).insert idx (he a (by simp))

-- Sketch: Lazy stack cleanup only changes adjacency cells.
theorem Bounded.trimAdj {s : Store ℚ V k} (h : s.Bounded D M)
    (idx : V ↪ Fin k) (dir : Bool) (v : V) :
    (s.trimAdj idx dir v).1.Bounded D M := h

-- Sketch: Successful head lookup is a successful allocated slot read.
theorem Bounded.headRecord {s : Store ℚ V k} (h : s.Bounded D M)
    (idx : V ↪ Fin k) (dir : Bool) (v : V) {i : ℕ} {a : Record ℚ V}
    (he : s.headRecord idx dir v = some (i,a)) : a.Bounded D M := by
  unfold Store.headRecord at he
  obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp he
  cases hget : s.get j with
  | none => simp [hget] at hj
  | some b =>
    simp only [hget, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
    obtain ⟨rfl,rfl⟩ := hj
    exact h _ _ hget

-- Sketch: The final sparse scan returns only records read from
-- live allocated handles.
omit [DecidableEq V] in
theorem Bounded.records {s : Store ℚ V k} (h : s.Bounded D M) :
    ∀ a ∈ s.records, a.Bounded D M := by
  intro a ha
  unfold Store.records at ha
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp ha
  exact h i a hi

end BlockFlow.Impl.Shortcut.Store
