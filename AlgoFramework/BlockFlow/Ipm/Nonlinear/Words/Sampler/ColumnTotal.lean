import BlockFlow.Ipm.Nonlinear.Words.Sampler.Contract

/-!
# Total represented mass of a compact column

The valid integer tree gives its padded leaf sum at the root.
The compact ordered keys cover every nonzero block magnitude,
so dividing that root by the positive scale recovers exactly
the original column total, including empty and zero-mass columns.
-/
namespace BlockFlow.Ipm.Nonlinear.Words.Sampler

open BlockFlow.Rbcd SaddleSystem
open Engine.FixedGrid.Storage Engine.NaturalMassTree
open BlockFlow.Gen.NaturalSampler Finset

-- Sketch: Tree validity identifies the root with the padded
-- prefix. The descriptor's fit covers every compact entry.
-- Sum their scaled values over the injective key image;
-- omitted entries have zero mass by the support invariant.
theorem SamplerTablesRep.root_scaled {S : SaddleSystem} {σ : ℝ}
    {cols : ColumnMasses S.p S.q} {H : Nat} {t : SamplerTables}
    (ht : SamplerTablesRep S σ cols H t) (j : Fin S.p) :
    (Forest.readAt (columnHeap t j.val) 1 : ℝ) / σ = S.colTotal j := by
  classical
  have hfit : cols.len j ≤ 2 ^ (columnSpan t j.val).2.2.2.1 := by
    rw [← ht.power j]
    exact ht.supportFit j
  rw [← Forest.read_slice (columnHeap t j.val) 1, total_eq_mass (ht.valid j), padded_prefix]
  unfold BlockFlow.Spec.prefixSum
  have hall (l : Fin (cols.len j)) : l.val < 2 ^ (columnSpan t j.val).2.2.2.1 :=
    l.isLt.trans_le hfit
  simp [hall]
  calc
    _ = ∑ l, S.mBlock (cols.key j l) j := sum_congr rfl (fun l _ => ht.scaled j l)
    _ = ∑ i ∈ univ.image (cols.key j), S.mBlock i j :=
      by rw [sum_image (fun _ _ _ _ h => (ht.ordered j).injective h)]
    _ = S.colTotal j := by
      unfold SaddleSystem.colTotal
      apply sum_subset (subset_univ _)
      intro i _ hi
      exact ht.support j i (fun l he => hi (mem_image.mpr ⟨l,mem_univ _,he⟩))

end BlockFlow.Ipm.Nonlinear.Words.Sampler
