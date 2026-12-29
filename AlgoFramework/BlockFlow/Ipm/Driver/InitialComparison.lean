import BlockFlow.Ipm.Driver.RefineParameters
import BlockFlow.Ipm.CenterMoves

/-!
# L5: comparison moves for the initial saddle budget

Paper §4 and Lemma 3.3. The exact center movement solves the
unregularized equations by P7/P8b2. At the trimmed invariant the
primal and price norms of that comparison are at most 9m and 290m.
These bounds supply the comparison premises of the generic L4
initial_of_comparison theorem. The center and its prices are proof witnesses.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep
open BlockFlow.Gen.Curvature Finset

variable {I : BlockInstance}

/-- There is a comparison pair solving the unregularized equations,
with the explicit near-linear movement bounds of A3j. -/
-- Sketch: Obtain a center and its KKT prices, then apply center_moves.
-- P5 and A3j bound its two norms by moveBr≤9m and moveBv≤290m.
theorem trimmed_comparison {L ε q : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {s : IpmState I} (hs : TrimmedInv (costGrad I.totalCost) ε s)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q)
    (hcover : ∀ u, ({u} : Finset (Fin (I.n + I.m))) ∈ cuts)
    (hcuts : Gen.CutCoords.CongestionGuarantee (splitGraph I.G) (splitWeights I s.X) cuts q)
    (p : RefineParameters) (hp : p.Valid I.m s.Γ L ε q (refineDimension I cuts.length))
    (hyp : Hyp I s.X cuts (costGrad I.totalCost) p.h p.alpha p.mu) :
    let S := system s.X s.y s.st (costGrad I.totalCost) cuts hyp hs.stage.tau_pos.le
    ∃ (r0 : Fin S.N → ℝ) (v0 : Fin S.p → ℝ),
      S.Dom r0 ∧ (∀ j, S.g j + S.MT r0 j = 0) ∧
      (∀ c, S.F r0 c - S.Mv v0 c = 0) ∧
      (∑ c, |r0 c|) ≤ 9 * I.m ∧ (∑ j, |v0 j|) ≤ 290 * I.m := by
  dsimp only
  obtain ⟨⟨Xs, hXs⟩, hprices⟩ := trimmed_center_facts hs
  obtain ⟨ys, hys⟩ := hprices Xs hXs
  have ht := hs.stage.tau_pos
  have hc := hs.stage.c_nonneg
  have hJ := hs.progress Xs hXs
  obtain ⟨r0, v0, hr0, h0p, h0d, _hmoved, hnormr, hnormv⟩ :=
    center_moves s.X s.y s.st cuts (costGrad I.totalCost) hyp ht.le hG hq hcover hcuts
      hXs.2.1 hXs.1 hys
  refine ⟨r0, v0, hr0, h0p, h0d, ?_, ?_⟩
  · have hrel := MoveSize.rel_move_le hcurv s.st ht hXs.2.1 hs.pos hJ
    have hBr : ∑ c, |r0 c| ≤ moveBr I s.Γ p.h := by
      rw [hnormr]
      unfold moveBr
      exact div_le_div_of_nonneg_right hrel hyp.h_pos.le
    exact hBr.trans (moveBr_le (I := I) hm rfl hs.gamma_pos hs.gamma_le hp.h_lo)
  · have hprice := MoveSize.price_move_le (I := I) (y := s.y) hcurv s.st ht hc
      hXs.2.1 hs.pos hys hs.gamma_pos.le hJ
    have hBv : ∑ j, |v0 j| ≤ moveBv I s.Γ p.h p.alpha q L
        (I.weightedResidual (costGrad I.totalCost) s.st s.X s.y) (I.Gval s.st s.X) := by
      unfold moveBv
      exact hnormv.trans (mul_le_mul_of_nonneg_left hprice
        (div_nonneg (by linarith) (mul_nonneg hyp.α_pos.le hyp.h_pos.le)))
    have hwres0 : 0 ≤ I.weightedResidual (costGrad I.totalCost) s.st s.X s.y := by
      unfold BlockInstance.weightedResidual
      exact sum_nonneg fun i _ => abs_nonneg _
    have hG0 := Center.Gval_nonneg I s.st ht hc (fun i => (hs.pos i).le)
    exact hBv.trans (moveBv_le12 (I := I) hm rfl hs.gamma_pos hs.gamma_le
      hp.h_lo hq hcurv.1 hε0 hε1 hp.alpha_lo hwres0 hs.residual hG0 hs.cost)

end BlockFlow.Ipm.Driver
