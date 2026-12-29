import BlockFlow.Impl.Fair.SweepScan
import BlockFlow.Impl.RationalOrderWord
import Engine.RationalSweepWord

/-! Connect the sorted sweep and the rational method, including empty cuts. -/

namespace BlockFlow.Impl.Fair.SweepWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen

variable {n w D : ℕ} (p err : Fin n → ℚ)

def input (w D : ℕ) : Sweep.Input := (RationalOrder.input p w, errors err D)

theorem exact_output (hp : ∀ i, RatWidth w (p i)) (hd : 0 < D)
    (he : ∀ i, Denom D (err i)) :
    ∃ y, evalRat (sweepM p err 0) = some y ∧ decode y (Sweep.output (input p err w D)) := by
  obtain ⟨ys,hs,ho⟩ := RationalOrder.exact_order p hp
  have hl : (ys.map Fin.val).length = n := by
    rw [← ho,Rank.Sort.output,(Radix.order_perm _ _ _ _).length_eq,List.length_range]
    exact RationalOrder.table_length p w
  obtain ⟨y,h,hy⟩ := scan p err hp hd he ys (Vector.replicate n false) (0,0) 0
    (by simp [FixedGrid.raw])
  refine ⟨y,?_,?_⟩
  · simpa only [sweepM,evalRat_bind,hs,Option.bind_some] using h
  · simp only [Sweep.output,input,Sweep.sorted,ho,PrefixScan.output,PrefixScan.start,
      PrefixScan.size,hl]
    simpa [visit,records,marks,column,RationalOrder.table] using hy

end BlockFlow.Impl.Fair.SweepWords
