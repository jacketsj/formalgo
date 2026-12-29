import BlockFlow.Impl.Finite.SamplerRep
import BlockFlow.Impl.Finite.AssembleRep

/-!
# Reading static column totals from compact sampler weights

A column total used by the arithmetic pass is exactly the sum of
the compact weights used in its sampler tree. Truncation can zero
a stored entry, but cannot create a new nonzero outside the row.
No dense scan or second computation of these totals is needed.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Rbcd.SaddleSystem Engine.FixedGrid Finset

variable {S : SaddleSystem} {d : SysData ℝ S.N S.p S.q}

/-- Exact integer equality, including zero columns and scale zero. -/
-- Sketch: Change coordinates by the singleton-block equivalence.
-- Outside the support, membership in the represented column would
-- follow from any nonzero coefficient, so the rounded term vanishes.
theorem sparseColumn_total (hd : d.Rep S) (n : ℕ) (j : Fin S.p) :
    ∑ l, finiteColumnWeights S d n j l = finiteColumnTotal S n j := by
  let e : Fin S.q ≃ Fin S.N := ⟨d.coord, S.blk, hd.1, hd.2.1⟩
  unfold finiteColumnTotal
  rw [← Equiv.sum_comp e]
  refine Fintype.sum_of_injective (d.colBlk j) (hd.2.2.2.2.2.1 j) _ _ ?_ (fun _ => rfl)
  intro i hi
  have hz : S.mBlock i j = 0 := by
    by_contra h
    exact hi ((hd.2.2.2.2.2.2.1 j i).mp h)
  rw [mBlock, rep_blk_filter_eq_singleton S d hd, sum_singleton, abs_eq_zero] at hz
  change magnitude (truncateReal n (S.M (d.coord i) j)) = 0
  simp [hz, truncateReal, magnitude]

open Engine.FixedGrid.Storage Engine.NaturalMassTree

/-- Obtain a column's total by one root access in shared storage. -/
def columnRoot (t : SamplerTables) (j : Nat) : Nat :=
  let x := columnSpan t j
  Forest.readAt (t.2.2, x.2.2.1, 2 * x.2.2.2.2) 1

-- Sketch: Read the immutable term from the sparse data and use
-- the same offset and height as the sampler's own column query.
theorem columnFields_eq {n H : Nat} {t : SamplerTables}
    (hr : SamplerTablesRep d n H t) (j : Fin S.p) :
    columnFields d n j = (truncateReal n (d.g j), columnRoot t j.val) :=
  Prod.ext rfl (hr.root j).symm

end BlockFlow.Impl.Finite
