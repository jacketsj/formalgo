import BlockFlow.Gen.CompactColumns
import BlockFlow.Impl.Finite.ColumnRep

/-!
# Instantiating the sampler forest at the finite saddle system

A column stores one integer key and weight per original support
entry, in the order used by the sampler. Its tree and both offsets
are computed by the general loaders and packing pass. No tree
validity or precomputed root is assumed from the caller.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Gen.NaturalSampler Engine.FixedGrid.Storage Engine.NaturalMassTree

variable {S : SaddleSystem}

/-- Specification of the primitive key and weight arrays. -/
noncomputable def compactColumns (d : SysData ℝ S.N S.p S.q) (n : ℕ) : Columns S.p :=
  ⟨d.colLen, fun j l => (d.colBlk j l).val, finiteColumnWeights S d n⟩

-- Sketch: The represented support consists of distinct block indices.
-- Hence the logarithm of the total number of blocks bounds each height.
theorem columnHeight_le {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S) (j : Fin S.p) :
    height (d.colLen j) ≤ height S.q := by
  have h := Fintype.card_le_of_injective (d.colBlk j) (hd.2.2.2.2.2.1 j)
  simp only [Fintype.card_fin] at h
  exact Nat.clog_mono_right 2 h

-- Sketch: The two prefix scans determine the key and heap offsets.
-- The integer column sum agrees with the full reference sum, and
-- a loaded slice satisfies the required mass invariant.
theorem assembled_sampler {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S) (n : ℕ) :
    SamplerTablesRep d n (height S.q) (compactColumns d n).tables := by
  let c := compactColumns d n
  refine ⟨c.length, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [Columns.descriptor]
    rfl
  · intro j
    rw [Columns.descriptor]
    rfl
  · intro j
    rw [Columns.descriptor]
    exact columnHeight_le hd j
  · intro j
    rw [Columns.descriptor]
    exact fits (d.colLen j)
  · intro j
    rw [Columns.descriptor]
    exact c.keys_fit j
  · intro j
    rw [Columns.descriptor]
    exact c.heaps_fit j
  · intro j l
    rw [Columns.descriptor]
    exact c.key_at j l
  · intro j
    rw [Columns.descriptor]
    exact (c.root j).trans (sparseColumn_total hd n j)
  · intro j
    rw [Columns.descriptor]
    exact c.valid j

end BlockFlow.Impl.Finite
