import BlockFlow.Ipm.Nonlinear.Cache.Live.Source

/-! # Local derivative precision from the retained radius -/
namespace BlockFlow.Ipm.Nonlinear.Cache.Live
open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic BlockSolver.Inexact Ellipsoid.Solver.Dense
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine Finset
open BlockFlow.Gen.Curvature Oracle.ScaledProbe
open BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ)

noncomputable def absCoeff {l : ℕ} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l)
    (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ) : ℝ :=
  l * absFee (src c i index) (c.saddle.blockRate r v i) (R c) (margin c k)
    (baseCost c) (baseCost c) (P c) (I.m+1) (R c+(2*overlap+3)*R c) 1

noncomputable def relCoeff {l : ℕ} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l) : ℝ :=
  l * relFee (src c i index) (R c) (margin c k) 1

/-- The original guard geometry with an arbitrary positive target residual. -/
noncomputable def bitsAt (i : Fin c.saddle.q) (ω : ℝ) :=
  bits c.saddle i (R c) (ω/3) (margin c k) (blockLip c k) + 1

noncomputable def probeAccuracyAt {l : ℕ} (i : Fin c.saddle.q)
    (index : Fiber c.saddle i ≃ Fin l) (ω : ℝ) (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ) : ℝ :=
  min (ω/6)
    (retained c.saddle i (R c) (ω/3) (margin c k) (blockLip c k) *
      ω/(12*R c)) /
    (1+absCoeff c k i index r v + relCoeff c k i index*(ω/3))

-- Sketch: all public coefficients are nonnegative; the chosen tolerance
-- pays both the absolute error and relative error on the acceptance scale.
theorem probeAccuracyAt_bounds {l : ℕ} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l)
    (ω : ℝ) (hω : 0 < ω) (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ) :
    let η := probeAccuracyAt c k i index ω r v
    let a := absCoeff c k i index r v*η
    let b := relCoeff c k i index*η
    0 < η ∧ 0 ≤ a ∧ 0 ≤ b ∧ a+b*(ω/3) ≤ (ω/3)/2 ∧
      4*R c*(a+b*(ω/3)) ≤
        retained c.saddle i (R c) (ω/3) (margin c k) (blockLip c k)*(ω/3) := by
  let A := absCoeff c k i index r v
  let C := relCoeff c k i index
  let T := retained c.saddle i (R c) (ω/3) (margin c k) (blockLip c k)
  let E := min (ω/6) (T*ω/(12*R c))
  let η := probeAccuracyAt c k i index ω r v
  have hR := radius_pos c
  have hα := c.hyp.α_pos
  have hh := c.hyp.h_pos
  have hL := zero_lt_one.trans_le d.curvature.1
  have hρ : 0 < margin c k := by unfold margin blockRadius Local.radius; positivity [blockProgress_nonneg c k]
  have hK : 0≤blockLip c k := by
    unfold blockLip Local.lip Local.modulus Local.growth baseCost
    positivity [blockProgress_nonneg c k,d.eps_pos]
  have hslope := slope_pos c.saddle i hK
  have hT : 0<T := by
    unfold T retained Ellipsoid.Solver.monotoneRadius Ellipsoid.separationDistance
    positivity
  have hG : 0 ≤ baseCost c := by unfold baseCost; positivity [d.eps_pos]
  have hP : 0 ≤ P c := by unfold P; positivity [initialBound_one c]
  have hrate := blockRate_nonneg_gen c.saddle r v i
  have hA : 0≤A := by
    unfold A absCoeff absFee otherBound marginFactor den displacement src Oracle.sourceData
    dsimp only
    positivity
  have hC : 0≤C := by unfold C relCoeff relFee marginFactor displacement src Oracle.sourceData; dsimp only; positivity
  have hden : 0 < 1+A+C*(ω/3) := by positivity
  have hE : 0<E := by unfold E; positivity
  have hη : 0<η := div_pos hE hden
  have hη' : (A*η+C*η*(ω/3)) ≤ E := calc
    _ ≤ (1+A+C*(ω/3))*η := by nlinarith only [hη.le]
    _ = E := by
      change (1+A+C*(ω/3))*(E/(1+A+C*(ω/3)))=E
      field_simp [hden.ne']
  refine ⟨hη,mul_nonneg hA hη.le,mul_nonneg hC hη.le,?_,?_⟩
  · exact (hη'.trans (min_le_left _ _)).trans_eq (by ring)
  · refine (mul_le_mul_of_nonneg_left (hη'.trans (min_le_right _ _)) (by positivity : 0≤4*R c)).trans_eq ?_
    field_simp [hR.ne']
    ring


noncomputable def probeAccuracy {l : ℕ} (i : Fin c.saddle.q)
    (index : Fiber c.saddle i ≃ Fin l) (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ) : ℝ :=
  min (tolerance c k/6)
    (retained c.saddle i (R c) (tolerance c k/3) (margin c k) (blockLip c k) *
      tolerance c k/(12*R c)) /
    (1+absCoeff c k i index r v + relCoeff c k i index*(tolerance c k/3))

-- Sketch: all public coefficients are nonnegative; the chosen tolerance
-- pays both the absolute error and relative error on the acceptance scale.
theorem probeAccuracy_bounds {l : ℕ} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l)
    (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ) :
    let η := probeAccuracy c k i index r v
    let a := absCoeff c k i index r v*η
    let b := relCoeff c k i index*η
    0 < η ∧ 0 ≤ a ∧ 0 ≤ b ∧ a+b*(tolerance c k/3) ≤ (tolerance c k/3)/2 ∧
      4*R c*(a+b*(tolerance c k/3)) ≤
        retained c.saddle i (R c) (tolerance c k/3) (margin c k) (blockLip c k)*(tolerance c k/3) := by
  exact probeAccuracyAt_bounds c k i index (tolerance c k) (tolerance_pos c k) r v

end BlockFlow.Ipm.Nonlinear.Cache.Live
