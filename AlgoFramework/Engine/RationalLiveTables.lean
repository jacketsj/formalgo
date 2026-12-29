import Engine.RationalRegistersSafety
import Engine.RationalSegmentSums
import Engine.RationalScatterFoldWord

/-!
# Live rational columns after guarded arithmetic

The result bound uses the same cap before and after each pass.
Intermediate quotient and product values never enter the retained
cells. No valid encoding assumption is required.
-/

namespace Engine.RationalWords

open MachineKit.Control

variable {M : Nat}

theorem liveMap {R I : Type} [Layout R] [Layout (List R)] [Layout.RowForm R]
    {xs : List I} {f : I → R} (hlen : xs.length < M)
    (hsize : Layout.width (A := R) * xs.length < M)
    (h : ∀ i, SizeOK M (f i)) : SizeOK M (xs.map f) := by
  refine Layout.RowForm.size_iff.mpr ⟨by simpa using hlen,by simpa using hsize,?_⟩
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact h i

theorem ScatterFold.live {P : Type} (size : P → Nat) (term : P → Nat → ScatterFold.Update)
    (x : ScatterFold.Input P) (hc : Guard.cap x.1.1 < M) (h : SizeOK M x.2.2) :
    SizeOK M (ScatterFold.output size term x).2.2 := by
  have aux (is : List Nat) (s : ScatterFold.Acc) (hs : SizeOK M s.2) :
      SizeOK M (is.foldl (ScatterFold.step term x.1) s).2 := by
    induction is generalizing s with
    | nil => exact hs
    | cons i is ih =>
      exact ih _ (SizeOK.rowSet hs (Registers.guard_size hc
        (Guard.run_within (ScatterFold.request term ((x.1,s),i)))))
  exact aux _ _ h

-- Sketch: Each completed segment runs one last guarded request,
-- including empty segments and rows with an earlier failure.
theorem SegmentSums.live (x : SegmentSums.Env) (hc : Guard.cap x.1 < M) (i : Nat) :
    SizeOK M (Coordinates.read (SegmentSums.build x).2 i).2 := by
  unfold SegmentSums.build RowBatch.build
  rw [RowBatch.output_rows _ _ _ _ _ (by simp [RowBatch.allocated])]
  unfold Coordinates.read
  cases hx : ((List.range _).map _)[i]? with
  | none =>
    have hz : 0 < M := by omega
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr
      ⟨SizeOK.nat_iff.mpr hz,SizeOK.nat_iff.mpr hz⟩,SizeOK.nat_iff.mpr hz⟩
  | some row =>
    obtain ⟨j,_,hj⟩ := List.mem_map.mp (List.mem_of_getElem? hx)
    subst row
    unfold RowBatch.rowResult
    dsimp only [RowBatch.allocated,Option.getD]
    exact Registers.guard_size hc (Guard.run_within _)

end Engine.RationalWords
