import BlockFlow.Impl.Hierarchy.Prefix
import Engine.Coordinates
import Engine.Segments

/-! # Flat storage of all committed label frames

One frame has fixed width N. The table needs no per-frame
offset allocation and appending a level is one linear copy.
-/

namespace BlockFlow.Impl.Hierarchy.FrameWords
open Engine

variable {N : ℕ}

def cells (a : Vector ℕ N) := List.ofFn (Method.readVector a)
def rows (s : PrefixData N) := s.frames.toList.map cells
def data (s : PrefixData N) := (rows s).flatten
def Bounded (c : ℕ) (s : PrefixData N) :=
  ∀ i, i < s.length → ∀ v, Method.readVector (s.frame i) v ≤ c

theorem block_length (ls : List (Vector ℕ N)) :
    (ls.map cells).flatten.length = ls.length*N := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    rw [List.map_cons,List.flatten_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
    simp [cells,Nat.add_comm]

theorem length (s : PrefixData N) : (data s).length = s.length*N := by
  rw [data,rows,block_length,Array.length_toList]
  rfl

theorem start (N : ℕ) : data (PrefixData.start N) = List.range N := by
  simp [data,rows,PrefixData.start,cells,singleton,PrefixData.read_ofFn]
  apply List.ext_getElem <;> simp

theorem push (s : PrefixData N) (Q : Fin N → ℕ) :
    data (s.push Q) = data s ++ List.ofFn Q := by
  simp [data,rows,PrefixData.push,cells,PrefixData.read_ofFn]

-- Sketch: The cumulative offset of i identical-width rows
-- equals i*N. Apply the segment lookup identity at that offset.
theorem read (s : PrefixData N) {i : ℕ} (hi : i < s.length) (v : Fin N) :
    Coordinates.read (data s) (i*N+v.val) = Method.readVector (s.frame i) v := by
  have hi' : i < s.frames.size := hi
  have hr : i < (rows s).length := by simpa [rows] using hi'
  have he : (rows s)[i] = cells (s.frame i) := by
    simp [rows,PrefixData.frame,Array.getElem?_eq_getElem hi']
  have hv : v.val < (rows s)[i].length := by rw [he,cells,List.length_ofFn]; exact v.isLt
  have hs : Segments.start (Segments.encode (rows s)) i = i*N := by
    rw [Segments.start_encode hr.le,rows,← List.map_take,block_length,List.length_take]
    simp [min_eq_left hi'.le]
  have h := Segments.get_encode hr hv
  rw [Segments.get,Segments.size_encode hr,if_pos hv,hs] at h
  simp only [he,cells,List.getElem_ofFn,Fin.eta] at h
  exact h

theorem start_bounded {c : ℕ} (hc : N ≤ c) : Bounded c (PrefixData.start N) := by
  intro i hi v
  have : i < 1 := hi
  obtain rfl : i = 0 := by omega
  simpa [PrefixData.start,PrefixData.frame,singleton,PrefixData.read_ofFn]
    using v.isLt.le.trans hc

theorem Bounded.push {c : ℕ} {s : PrefixData N} (h : Bounded c s)
    {Q : Fin N → ℕ} (hq : ∀ v, Q v ≤ c) : Bounded c (s.push Q) := by
  intro i hi v
  rw [PrefixData.push_length] at hi
  by_cases he : i = s.length
  · subst i
    simpa [PrefixData.frame,PrefixData.push,PrefixData.length,PrefixData.read_ofFn] using hq v
  · have hi' : i < s.frames.size := show i < s.length by omega
    simpa [PrefixData.frame,PrefixData.push,Array.getElem?_push,hi', hi'.ne] using h i (by omega) v

end BlockFlow.Impl.Hierarchy.FrameWords
