import Engine.RationalPrefixScan

/-!
# Prefix traversal equations

Expose the head and suffix of the physical record stream. Once a
negative boundary has been seen the flag and output marks stay fixed,
even when the remaining running sum changes sign.
-/

namespace Engine.RationalWords.PrefixScan
open FixedGrid

variable (t : Rank.Sort.Table) (es : List Parts) (j : Nat) (xs : List Nat)

def gap : List Nat → Nat
  | [] => 1
  | k :: _ => if Rank.Sort.value t k ≤ Rank.Sort.value t j then 0 else 1

-- Sketch: Shifting by one position reads the same two consecutive
-- keys in the remaining list and preserves the last-entry test.
theorem items_cons :
    items ((t,j :: xs),es) =
      (j,gap t j xs,es.getD j (0,0)) :: items ((t,xs),es) := by
  simp only [items,size,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
  congr 1
  · cases xs <;> simp [entry,size,gap,List.getD]
  · apply List.map_congr_left
    intro i _
    simp [Function.comp,entry,size,List.getD] <;> split_ifs <;> rfl

-- Sketch: Replacing a cell by its previous value leaves the
-- list unchanged. An out-of-bounds write is also inert.
theorem unchanged (xs : List Nat) (i : Nat) : xs.set i (xs.getD i 0) = xs := by
  by_cases hi : i < xs.length
  · simp [List.getD,hi]
  · simp [List.set_eq_of_length_le (by omega : xs.length ≤ i)]

-- Sketch: A positive flag stays positive, and future marks are
-- written back unchanged.
theorem stopped (us : List Item) (s : State) (h : s.1 ≠ 0) :
    (us.foldl step s).1 ≠ 0 ∧ (us.foldl step s).2.2 = s.2.2 := by
  induction us generalizing s with
  | nil => exact ⟨h,rfl⟩
  | cons u us ih =>
    have hp : (step s u).1 ≠ 0 := by
      simp only [step]
      omega
    obtain ⟨hf,hm⟩ := ih _ hp
    refine ⟨hf,hm.trans ?_⟩
    simp only [step,if_neg h,unchanged]

end Engine.RationalWords.PrefixScan
