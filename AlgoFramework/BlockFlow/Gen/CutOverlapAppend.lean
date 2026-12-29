import BlockFlow.Gen.CutOverlap

/-!
# Occurrence counts for concatenated cut lists

LRW §4, cut-family enumeration. Listing the refinement cells level by
level allows the same cell to appear in different levels. The overlap
bound charges these repeated occurrences individually, so no global
deduplication is needed. This module supplies the list concatenation
and flattening laws for the existing `Overlap` contract.
-/

namespace BlockFlow.Gen.CutCoords

open Finset

-- Sketch: Indexing the first entry and the successor positions of a cons list
-- gives the same two summands as List.countP_cons.
theorem positions_eq_countP {A : Type*} (xs : List A) (p : A → Prop) [DecidablePred p] :
    ((univ : Finset (Fin xs.length)).filter (fun i => p (xs.get i))).card =
      xs.countP (fun a => decide (p a)) := by
  rw [Finset.card_filter]
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_cons_zero, List.countP_cons]
    have hs : (∑ i : Fin xs.length, if p ((a :: xs).get i.succ) then 1 else 0) =
        ∑ i : Fin xs.length, if p (xs.get i) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rfl
    rw [hs, ih]
    by_cases ha : p a <;> simp [ha, Nat.add_comm]

variable {n : ℕ}

-- Sketch: Each vertex's count over an append is the sum of its counts in the two sublists.
theorem Overlap.append {f g : List (Finset (Fin n))} {a b : ℕ}
    (hf : Overlap f a) (hg : Overlap g b) : Overlap (f ++ g) (a + b) := by
  intro v
  rw [positions_eq_countP (f ++ g) (fun C => v ∈ C), List.countP_append]
  have hfc := hf v
  have hgc := hg v
  rw [positions_eq_countP f (fun C => v ∈ C)] at hfc
  rw [positions_eq_countP g (fun C => v ∈ C)] at hgc
  exact Nat.add_le_add hfc hgc

-- Sketch: The empty list contains no occurrences. Append one layer of overlap one,
-- then use induction on the remaining lists.
theorem overlap_flatten {layers : List (List (Finset (Fin n)))}
    (h : ∀ l ∈ layers, Overlap l 1) : Overlap layers.flatten layers.length := by
  induction layers with
  | nil => intro v; simp
  | cons l ls ih =>
    have hl : Overlap l 1 := h l List.mem_cons_self
    have hls : Overlap ls.flatten ls.length := ih (fun g hg => h g (List.mem_cons_of_mem l hg))
    simpa [List.flatten_cons, Nat.add_comm] using hl.append hls

end BlockFlow.Gen.CutCoords
