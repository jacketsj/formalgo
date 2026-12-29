import BlockFlow.Impl.BuildWords.PayloadAdjacentRep

/-! Complete correctness of the final physical raw payload projection. -/

namespace BlockFlow.Impl.BuildWords.PayloadProjection
open Engine RecordSpecs

variable {m J L K : Nat} (rs : List (Entry m J L K))
variable (g : Fin (L+J)→ℚ)
variable (f : Fin (m+(m+J))→ℚ×ℚ×ℚ)
variable (coord : Fin (m+(m+K))→Fin (m+(m+J)))
variable (den : Fin (L+J)→ℚ) (f0 : Fin (m+(m+J))→ℚ)

/-- Every raw solver payload word is projected from the computed
rational records, retaining exactly the source row and column orders. -/
theorem output_exact (h : ∀ r∈rs,∀ i, r.block=i ↔ r.coord=coord i) :
    output (packFull rs g f coord den f0)=(1,raw rs g f coord) := by
  unfold output raw columns rows
  rw [valid_flags,col_lengths,col_blocks,adjacent_pairs,offsets,row_lengths _ _ _ _ _ _ h,
    row_entries _ _ _ _ _ _ h,coefficients]
  rfl

end BlockFlow.Impl.BuildWords.PayloadProjection
