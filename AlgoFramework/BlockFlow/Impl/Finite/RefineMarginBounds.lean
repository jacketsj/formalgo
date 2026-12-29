import BlockFlow.Ipm.Driver.RefineParameters
import BlockFlow.Ipm.RefineStep

/-!
# Explicit spare accuracy in an accepted refinement

The regularization part of the progress estimate is much smaller
than Γ/20 at the chosen logarithmic parameter. The full explicit
refinement proof also bounds the weighted residual by the single
square root, before weakening it to the ordinary loop invariant.
Retain these two margins to account for a subsequent grid round.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle
open BlockFlow.Gen.Curvature BlockFlow.Rbcd BlockFlow.Rbcd.SaddleSystem Finset

variable {I : BlockInstance} {L ε q : ℝ} {t : IpmState I}
variable (hcurv : CurvatureBound L I.totalCost) (hm : 1 ≤ (I.m : ℝ))
  (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq : 0 ≤ q)
  (ht : TrimmedInv (costGrad I.totalCost) ε t)
  (cuts : List (Finset (Fin (I.n + I.m)))) (p : RefineParameters)
  (hp : p.Valid I.m t.Γ L ε q (refineDimension I cuts.length))

include hcurv hm hε0 hε1 hq ht hp

/-- Collect the known initial move bounds and the regularization
logarithmic bound at the trimmed point. -/
-- Sketch: Use the general P5 move-size bounds and P8 potential
-- estimate with the exact trimmed invariant.
theorem trimmed_move_bounds :
    let Br := moveBr I t.Γ p.h
    let Bv := moveBv I t.Γ p.h p.alpha q L
      (I.weightedResidual (costGrad I.totalCost) t.st t.X t.y) (I.Gval t.st t.X)
    0 ≤ Br ∧ 0 ≤ Bv ∧ Br+Bv ≤ 300*I.m ∧
      0 ≤ SaddleSystem.psi0 Br Bv ∧ SaddleSystem.psi0 Br Bv ≤ 600*I.m*p.ell := by
  intro Br Bv
  have hΓ := ht.gamma_pos
  have hh := p.h_pos hp (by linarith) hΓ
  have ha := p.alpha_ge_one hp hcurv.1 hε0 hε1 hq
  have hwres : 0 ≤ I.weightedResidual (costGrad I.totalCost) t.st t.X t.y :=
    sum_nonneg (fun _ _ => abs_nonneg _)
  have hcost : 0 ≤ I.Gval t.st t.X := by
    unfold BlockInstance.Gval
    refine add_nonneg (mul_nonneg ht.stage.tau_pos.le
      (hcurv.2.2.1 _ (fun j => ht.pos (.inr (.inr j))))) ?_
    exact sum_nonneg fun i _ => mul_nonneg (ht.stage.c_nonneg i) (ht.pos i).le
  have hBr : 0 ≤ Br := by
    unfold Br moveBr
    positivity
  have hBv : 0 ≤ Bv := by
    unfold Bv moveBv
    have hL := hcurv.1
    positivity
  have hBrle : Br ≤ 9*I.m := moveBr_le (I := I) hm rfl hΓ ht.gamma_le hp.h_lo
  have hBvle : Bv ≤ 290*I.m :=
    moveBv_le12 (I := I) hm rfl hΓ ht.gamma_le hp.h_lo hq hcurv.1
      hε0 hε1 hp.alpha_lo hwres ht.residual hcost ht.cost
  have hsum : Br+Bv ≤ 300*I.m := by linarith
  have hpsi := psi0_le hBr hBv hsum hm (by linarith [hp.ell_lo]) hp.log_m
  have hpsi0 : 0 ≤ SaddleSystem.psi0 Br Bv := by
    unfold SaddleSystem.psi0
    have hl (b : ℝ) (hb : 0 ≤ b) : 0 ≤ Real.logb 2 (1+b)+1 := by
      have h := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (show (1:ℝ)≤1+b by linarith)
      linarith
    exact add_nonneg (mul_nonneg hBr (hl Br hBr)) (mul_nonneg hBv (hl Bv hBv))
  exact ⟨hBr,hBv,hsum,hpsi0,hpsi⟩

/-- Strengthen the explicit progress bound to Γ/16. -/
-- Sketch: The regularizer contributes at most Γ/80 because
-- ℓ≥100; the residual-tolerance contribution is at most Γ/20.
theorem trimmed_progress_margin :
    let Br := moveBr I t.Γ p.h
    let Bv := moveBv I t.Γ p.h p.alpha q L
      (I.weightedResidual (costGrad I.totalCost) t.st t.X t.y) (I.Gval t.st t.X)
    p.alpha*p.h^2*(p.mu*SaddleSystem.psi0 Br Bv+
      p.eta*(refineDimension I cuts.length+Br+Bv)) ≤ t.Γ/16 := by
  intro Br Bv
  obtain ⟨hBr,hBv,hsum,hpsi0,hpsi⟩ := trimmed_move_bounds hcurv hm hε0 hε1 hq ht cuts p hp
  have hm0 : 0 < (I.m:ℝ) := by linarith
  have hΓ := ht.gamma_pos
  have hh := p.h_pos hp hm0 hΓ
  have ha := p.alpha_ge_one hp hcurv.1 hε0 hε1 hq
  have hα0 : 0 < p.alpha := by linarith
  have hℓ0 : 0 < p.ell := by linarith [hp.ell_lo]
  have hh2 : p.h^2 ≤ 4*(t.Γ/(I.m:ℝ)) := by
    have hs := Real.sq_sqrt (div_nonneg hΓ.le hm0.le)
    have h := pow_le_pow_left₀ hh.le hp.h_hi 2
    nlinarith
  have hreg : p.alpha*p.h^2*(p.mu*SaddleSystem.psi0 Br Bv) ≤ t.Γ/80 := by
    have he : p.alpha*p.h^2*(p.mu*SaddleSystem.psi0 Br Bv) =
        (kappa*p.h^2/p.ell^3)*SaddleSystem.psi0 Br Bv := by
      unfold RefineParameters.mu
      field_simp [hα0.ne',hℓ0.ne']
    rw [he]
    have hκ : 0 ≤ kappa := by unfold kappa; norm_num
    have hh2' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh2 hκ)
      (pow_nonneg hℓ0.le 3)
    have hC : 0 ≤ kappa*(4*(t.Γ/(I.m:ℝ)))/p.ell^3 := by positivity
    calc
      _ ≤ (kappa*(4*(t.Γ/(I.m:ℝ)))/p.ell^3)*SaddleSystem.psi0 Br Bv :=
        mul_le_mul_of_nonneg_right hh2' hpsi0
      _ ≤ (kappa*(4*(t.Γ/(I.m:ℝ)))/p.ell^3)*(600*I.m*p.ell) :=
        mul_le_mul_of_nonneg_left hpsi hC
      _ = (2400*kappa)*t.Γ/p.ell^2 := by
        field_simp [hm0.ne',hℓ0.ne']
        ring
      _ ≤ t.Γ/80 := by
        rw [div_le_iff₀ (pow_pos hℓ0 _)]
        have hell2 : 10000 ≤ p.ell^2 := by nlinarith [hp.ell_lo]
        have h := mul_le_mul_of_nonneg_left hell2 (show 0 ≤ t.Γ/80 by positivity)
        unfold kappa
        nlinarith
  have heta := hp.eta_J
  have hterm :
      p.alpha*p.h^2*(p.eta*(refineDimension I cuts.length+Br+Bv)) ≤ t.Γ/20 := by
    have hh : refineDimension I cuts.length+Br+Bv ≤
        refineDimension I cuts.length+300*I.m := by linarith
    have h := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ p.alpha*p.h^2*p.eta by positivity [ha, hp.eta_pos])
    linarith only [h,heta,show p.alpha*p.h^2*(p.eta*(refineDimension I cuts.length+Br+Bv)) =
      p.alpha*p.h^2*p.eta*(refineDimension I cuts.length+Br+Bv) by ring]
  linarith only [hreg,hterm,show p.alpha*p.h^2*(p.mu*SaddleSystem.psi0 Br Bv+
    p.eta*(refineDimension I cuts.length+Br+Bv)) =
      p.alpha*p.h^2*(p.mu*SaddleSystem.psi0 Br Bv)+
      p.alpha*p.h^2*(p.eta*(refineDimension I cuts.length+Br+Bv)) by ring]

/-- The explicit solver potential bound gives both scalar sums
needed for the sharpened residual estimate. -/
-- Sketch: The η term contributes at most two by its separate
-- potential allowance, then apply the standard Φ sum bounds.
theorem trimmed_residual_sums
    (r : Fin (Fintype.card I.Coord) → ℝ)
    (v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ)
    (hphi :
      let Br := moveBr I t.Γ p.h
      let Bv := moveBv I t.Γ p.h p.alpha q L
        (I.weightedResidual (costGrad I.totalCost) t.st t.X t.y) (I.Gval t.st t.X)
      Phi r+Phi v ≤ 2*SaddleSystem.psi0 Br Bv+
        2*p.eta/p.mu*(refineDimension I cuts.length+Br+Bv)) :
    (∑ c, |r c|) ≤ 1300*I.m*p.ell ∧
      (∑ c, |r c| *(Real.logb 2 (1+|r c|)+1)) ≤ 7800*I.m*p.ell+12*I.m := by
  let Br := moveBr I t.Γ p.h
  let Bv := moveBv I t.Γ p.h p.alpha q L
    (I.weightedResidual (costGrad I.totalCost) t.st t.X t.y) (I.Gval t.st t.X)
  obtain ⟨hBr,hBv,hsum,hpsi0,hpsi⟩ := trimmed_move_bounds hcurv hm hε0 hε1 hq ht cuts p hp
  have hmu := (p.mu_bounds hp hcurv.1 hε0 hε1 hq).1
  have hη := hp.eta_Phi
  have hη' : p.eta*(refineDimension I cuts.length+Br+Bv) ≤ p.mu :=
    (mul_le_mul_of_nonneg_left (by linarith :
      refineDimension I cuts.length+Br+Bv ≤ refineDimension I cuts.length+300*I.m)
      hp.eta_pos.le).trans hη
  have hη'' : 2*p.eta/p.mu*(refineDimension I cuts.length+Br+Bv) ≤ 2 := by
    rw [show 2*p.eta/p.mu*(refineDimension I cuts.length+Br+Bv) =
      2*(p.eta*(refineDimension I cuts.length+Br+Bv)/p.mu) by ring]
    exact mul_le_of_le_one_right (by norm_num) ((div_le_one hmu).mpr hη')
  have hv0 : 0 ≤ Phi v := sum_nonneg fun _ _ => Phi1_nonneg _
  have hr : Phi r ≤ 1200*I.m*p.ell+2 := by
    change Phi r+Phi v ≤ 2*SaddleSystem.psi0 Br Bv+
      2*p.eta/p.mu*(refineDimension I cuts.length+Br+Bv) at hphi
    change SaddleSystem.psi0 Br Bv ≤ 600*I.m*p.ell at hpsi
    linarith
  have hcard := card_coord_le I
  have hsum := phi_sums r
  have hm0 : 0 ≤ (I.m:ℝ) := Nat.cast_nonneg _
  have hml : (I.m:ℝ)*p.ell ≥ 100*I.m := by nlinarith [hp.ell_lo]
  constructor <;> linarith [hsum.1,hsum.2,hr,hm,hcard,hml]

/-- The exact post-refinement residual has the single-root bound,
leaving one more root for rounding the stored grid point and prices. -/
-- Sketch: Apply the sharpened residual parameter bound to the
-- two sums furnished by the accepted explicit solver potential.
theorem trimmed_residual_margin
    (r : Fin (Fintype.card I.Coord) → ℝ)
    (v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ)
    (hphi :
      let Br := moveBr I t.Γ p.h
      let Bv := moveBv I t.Γ p.h p.alpha q L
        (I.weightedResidual (costGrad I.totalCost) t.st t.X t.y) (I.Gval t.st t.X)
      Phi r+Phi v ≤ 2*SaddleSystem.psi0 Br Bv+
        2*p.eta/p.mu*(refineDimension I cuts.length+Br+Bv)) :
    ∑ c, (1+p.h*|r c|)*(p.alpha*p.h)*
      (p.eta+p.mu*(Real.logb 2 (1+|r c|)+1)) ≤ Real.sqrt (I.m*(t.Γ/10)) := by
  obtain ⟨hS1,hS2⟩ := trimmed_residual_sums hcurv hm hε0 hε1 hq ht cuts p hp r v hphi
  have ha : 0 < p.alpha := by linarith [p.alpha_ge_one hp hcurv.1 hε0 hε1 hq]
  have hh := p.h_pos hp (by linarith) ht.gamma_pos
  have hk := card_coord_le I
  have hη := hp.eta_res
  have hη' : p.alpha*p.h*p.eta*((Fintype.card I.Coord:ℝ)+p.h*(1300*I.m*p.ell)) ≤
      Real.sqrt (I.m*t.Γ)/8 :=
    (mul_le_mul_of_nonneg_left (by linarith :
      (Fintype.card I.Coord:ℝ)+p.h*(1300*I.m*p.ell) ≤ 3*I.m+p.h*(1300*I.m*p.ell))
      (by positivity [ha,hh,hp.eta_pos])).trans hη
  exact res_tenth (m := I.m) (Γ := t.Γ) (h := p.h) (α := p.alpha) (ℓ := p.ell)
    (η := p.eta) (B1 := 1300*I.m*p.ell) (B2 := 7800*I.m*p.ell+12*I.m)
    (k := Fintype.card I.Coord) hm ht.gamma_pos ht.gamma_le hp.h_lo hp.h_hi ha hp.ell_lo
    hp.eta_pos.le hk le_rfl le_rfl r hS1 hS2 hη'

end BlockFlow.Impl.Finite
