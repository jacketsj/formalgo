import BlockFlow.Ipm.Driver.TrimmedState
import BlockFlow.Ipm.RefineParams2

/-!
# L5: numerical parameter contract for the refinement solve

Paper Lemma 2.2, §4, §5.2. The explicit inequalities in A3c are
collected as a mathematical parameter contract. It keeps the scale,
conditioning, regularization and residual tolerance together.
The upper bound on α also controls the leading solver work factor.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle BlockFlow.Gen.Curvature

variable {I : BlockInstance}

/-- Parameters of a single saddle refinement. -/
structure RefineParameters where
  h : ℝ
  alpha : ℝ
  ell : ℝ
  eta : ℝ

namespace RefineParameters

/-- The regularization coefficient of A3j. -/
noncomputable def mu (p : RefineParameters) : ℝ := kappa / (p.alpha * p.ell ^ 3)

/-- Explicit A3c parameter inequalities at the trimmed error budget Γ.
N is the total number of primal and price coordinates. -/
structure Valid (p : RefineParameters) (m Γ L ε q N : ℝ) : Prop where
  h_lo : Real.sqrt (Γ / m) ≤ p.h
  h_hi : p.h ≤ 2 * Real.sqrt (Γ / m)
  alpha_lo : (4 + 4 * q) * L / Real.sqrt ε ≤ p.alpha
  alpha_hi : p.alpha ≤ 2 * ((4 + 4 * q) * L / Real.sqrt ε)
  ell_lo : 100 ≤ p.ell
  log_m : Real.logb 2 (1 + 300 * m) ≤ p.ell
  log_dim : Real.logb 2 (1 + 1300 * m * p.ell + N) ≤ 2 * p.ell
  eta_pos : 0 < p.eta
  eta_mu : 2 * p.eta ≤ p.mu
  eta_J : p.alpha * p.h ^ 2 * p.eta * (N + 300 * m) ≤ Γ / 20
  eta_Phi : p.eta * (N + 300 * m) ≤ p.mu
  eta_res : p.alpha * p.h * p.eta * (3 * m + p.h * (1300 * m * p.ell)) ≤
    Real.sqrt (m * Γ) / 8
  eta_price : (4 + 4 * q) * L * p.eta ≤ 1 / 1000000

/-- The step size is positive at positive Γ. -/
-- Sketch: Its lower bound is the square root of the positive ratio Γ/m.
theorem h_pos {p : RefineParameters} {m Γ L ε q N : ℝ}
    (hp : p.Valid m Γ L ε q N) (hm : 0 < m) (hΓ : 0 < Γ) : 0 < p.h :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hΓ hm)) hp.h_lo

/-- The conditioning coefficient is at least one. -/
-- Sketch: L≥1, q≥0 give a numerator at least four, and √ε≤1.
theorem alpha_ge_one {p : RefineParameters} {m Γ L ε q N : ℝ}
    (hp : p.Valid m Γ L ε q N) (hL : 1 ≤ L) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hq : 0 ≤ q) : 1 ≤ p.alpha := by
  have hs0 := Real.sqrt_pos.mpr hε0
  have hs1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  apply le_trans _ hp.alpha_lo
  rw [le_div_iff₀ hs0, one_mul]
  have hnum : 4 ≤ (4 + 4 * q) * L := by
    nlinarith [mul_nonneg hq (show 0 ≤ L - 1 by linarith)]
  linarith

/-- The regularization coefficient lies in (0,1]. -/
-- Sketch: α≥1 and ℓ≥100 make its denominator ≥1; κ=10⁻⁴.
theorem mu_bounds {p : RefineParameters} {m Γ L ε q N : ℝ}
    (hp : p.Valid m Γ L ε q N) (hL : 1 ≤ L) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hq : 0 ≤ q) : 0 < p.mu ∧ p.mu ≤ 1 := by
  have ha := alpha_ge_one hp hL hε0 hε1 hq
  have hell : 1 ≤ p.ell := by linarith [hp.ell_lo]
  have hd : 1 ≤ p.alpha * p.ell ^ 3 := by
    simpa using mul_le_mul ha (one_le_pow₀ hell : (1 : ℝ) ≤ p.ell ^ 3)
      (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ p.alpha)
  unfold mu kappa
  exact ⟨div_pos (by norm_num) (by linarith), div_le_self (by norm_num) hd |>.trans (by norm_num)⟩

end RefineParameters

/-- Number of primal and price coordinates of the saddle system. -/
def refineDimension (I : BlockInstance) (nCuts : ℕ) : ℝ :=
  (Fintype.card I.Coord : ℝ) + (Fintype.card (Fin nCuts ⊕ Fin I.J) : ℝ)

/-- The number of lifted primal coordinates is at most 3m. -/
-- Sketch: The map from edges to groups is surjective; therefore J≤m.
theorem card_coord_le (I : BlockInstance) : (Fintype.card I.Coord : ℝ) ≤ 3 * I.m := by
  have hJ : I.J ≤ I.m := by
    simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  unfold BlockInstance.Coord
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  have hcast : (I.J : ℝ) ≤ I.m := by exact_mod_cast hJ
  linarith

/-- The saddle construction hypotheses follow from the trim and numerical
contracts and the curvature-bound regularity facts. -/
-- Sketch: The trim supplies positivity and the load bound; Valid supplies
-- the positive parameters, and the true cost gradient is local and monotone.
theorem refinement_hyp {L ε q : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hm : 0 < (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq : 0 ≤ q)
    {s : IpmState I} (hs : TrimmedInv (costGrad I.totalCost) ε s)
    (cuts : List (Finset (Fin (I.n + I.m)))) (p : RefineParameters)
    (hp : p.Valid I.m s.Γ L ε q (refineDimension I cuts.length)) :
    Hyp I s.X cuts (costGrad I.totalCost) p.h p.alpha p.mu := by
  have hmu := p.mu_bounds hp hcurv.1 hε0 hε1 hq
  exact ⟨hs.pos, hs.trimmed, p.h_pos hp hm hs.gamma_pos,
    lt_of_lt_of_le zero_lt_one (p.alpha_ge_one hp hcurv.1 hε0 hε1 hq),
    hmu.1, hmu.2, gradLocal_costGrad hcurv, gradMono_costGrad hcurv⟩

end BlockFlow.Ipm.Driver
