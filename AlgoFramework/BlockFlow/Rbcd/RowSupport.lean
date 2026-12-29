import BlockFlow.Rbcd.ReindexE

/-!
# L4: sparse row bounds for the rate and sampling estimates

Paper §§4–5. A bound on the number of nonzero entries per row
controls its absolute sum because each column has mass at most one.
For singleton blocks it also bounds the support of the block sampler.
-/

namespace BlockFlow.Rbcd.SaddleSystem

open Finset

/-- The number of nonzero prices that any primal row can touch. -/
def RowSupport (S : SaddleSystem) (L : ℕ) : Prop :=
  ∀ c, (univ.filter fun j => S.M c j ≠ 0).card ≤ L

variable {S : SaddleSystem} {L : ℕ}

-- Sketch: Each entry is bounded by the sum of its absolute column.
theorem RowSupport.mass (h : S.RowSupport L) (c : Fin S.N) :
    ∑ j, |S.M c j| ≤ L := by
  let J := univ.filter fun j => S.M c j ≠ 0
  calc
    _ = ∑ j ∈ J, |S.M c j| := by
      symm
      refine sum_subset (filter_subset _ _) fun j hj hj' => ?_
      simp [J, hj] at hj'
      simp [hj']
    _ ≤ ∑ _j ∈ J, (1 : ℝ) := sum_le_sum fun j _ =>
      le_trans (single_le_sum (f := fun i => |S.M i j|) (fun _ _ => abs_nonneg _)
        (mem_univ c)) (S.col_sum j)
    _ ≤ L := by simpa [J] using (Nat.cast_le (α := ℝ)).mpr (h c)

-- Sketch: A singleton block has mBlock equal to the absolute entry.
theorem RowSupport.block (h : S.RowSupport L) (i : Fin S.q) {c : Fin S.N}
    (hi : (univ.filter fun u => S.blk u = i) = {c}) :
    (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ L := by
  simpa [mBlock, hi] using h c

-- Sketch: Map each nonzero back through the column permutation.
theorem RowSupport.reindexE (h : S.RowSupport L) {N' p' q' : ℕ}
    (eN : Fin S.N ≃ Fin N') (ep : Fin S.p ≃ Fin p') (eq : Fin S.q ≃ Fin q') :
    (S.reindexE eN ep eq).RowSupport L := by
  intro c
  refine le_trans ?_ (h (eN.symm c))
  refine card_le_card_of_injOn ep.symm ?_ ep.symm.injective.injOn
  exact fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩

end BlockFlow.Rbcd.SaddleSystem
