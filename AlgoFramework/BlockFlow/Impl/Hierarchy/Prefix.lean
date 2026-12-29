import BlockFlow.Impl.Level.PublicWork
import BlockFlow.Approx.Level.FamilyLabels

/-!
# Indexed hierarchy prefix

Keep one vector of original-index labels for each committed level. A
new partition is materialized once and appended to the array. The first
vector is the singleton partition, including when there are no vertices.
The mathematical prefix is obtained by indexed reads.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Approx.Level

/-- The singleton label array of level zero. -/
def singleton (n : ℕ) : Vector ℕ n := Vector.ofFn Fin.val

/-- Retained original-index labels, with the first level fixed. -/
structure PrefixData (n : ℕ) where
  frames : Array (Vector ℕ n)
  nonempty : 0 < frames.size
  first : frames[0] = singleton n

namespace PrefixData

variable {n : ℕ}

/-- Singleton start with one committed level. -/
def start (n : ℕ) : PrefixData n := ⟨#[singleton n], by simp, rfl⟩

/-- Number of committed levels. -/
def length (s : PrefixData n) : ℕ := s.frames.size

/-- Read an existing original-index vector. The default extends only
the unused part of the mathematical label sequence. -/
def frame (s : PrefixData n) (i : ℕ) : Vector ℕ n :=
  s.frames[i]?.getD (singleton n)

/-- The mathematical prefix reads the actual committed arrays. -/
def model (s : PrefixData n) : Prefix n :=
  ⟨s.length, fun i => Method.readVector (s.frame i)⟩

/-- Current partition, supplied to the packed level driver. -/
def top (s : PrefixData n) : Fin n → ℕ := Method.readVector (s.frame (s.length - 1))

/-- Materialize the next partition once, then append its vector. -/
def push (s : PrefixData n) (Q : Fin n → ℕ) : PrefixData n where
  frames := s.frames.push (Vector.ofFn Q)
  nonempty := by simp
  first := by simpa [Array.getElem_push, s.nonempty] using s.first

-- Sketch: The initial frame is the singleton partition and every
-- unused frame has the same default, giving the exact start model.
theorem start_model : (start n).model = Prefix.start n := by
  unfold model Prefix.start
  congr
  funext i v
  by_cases hi : i = 0
  · simp [frame, start, hi, singleton, Method.readVector]
  · simp [frame, start, hi, singleton, Method.readVector]

-- Sketch: A materialized frame's read equals its original function.
theorem read_ofFn (Q : Fin n → ℕ) :
    Method.readVector (Vector.ofFn Q) = Q := by
  funext v
  simp [Method.readVector]

-- Sketch: The first materialized frame is the retained singleton.
theorem model_singletons (s : PrefixData n) : Function.Injective (s.model.labels 0) := by
  change Function.Injective (Method.readVector (s.frame 0))
  rw [frame, Array.getElem?_eq_getElem (i := 0) s.nonempty]
  simp only [Option.getD_some, s.first]
  rw [singleton, read_ofFn]
  exact Fin.val_injective

-- Sketch: Both model and actual state select the last committed frame.
theorem model_top (s : PrefixData n) : s.model.top = s.top := rfl

-- Sketch: Appending one frame increases the number of levels by one.
theorem push_length (s : PrefixData n) (Q : Fin n → ℕ) :
    (s.push Q).length = s.length + 1 := by simp [length, push]

-- Sketch: Array push changes only the next frame. Reads of all old
-- and all later unused frames are identical to the functional update.
theorem push_model (s : PrefixData n) (Q : Fin n → ℕ) :
    (s.push Q).model = s.model.push Q := by
  unfold model Prefix.push
  rw [push_length]
  congr 1
  funext i
  by_cases hi : i = s.length
  · subst i
    simp [frame, push, length, Function.update_self, read_ofFn]
  · rw [Function.update_of_ne hi]
    unfold frame push
    rw [Array.getElem?_push]
    by_cases hj : i < s.frames.size
    · simp [hj, show i ≠ s.frames.size by omega]
    · simp [length] at hi
      simp [hj, hi]

end PrefixData

end BlockFlow.Impl.Hierarchy
