import BlockFlow.Ipm.Nonlinear.Parameters.Dispatch.RootSound
import BlockFlow.Ipm.Nonlinear.Parameters.Settings

/-! # Sound successful trial settings

Each of the three stopping and sampling searches has a bounded
failure branch. When a settings record is returned, all three
counts are exactly those of the mathematical numerical plan.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters.Dispatch
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Rbcd.Budget
open BlockFlow.Ipm.Nonlinear.Parameters

-- Sketch: A returned trial has the exact batch size and both
-- exact dyadic counts; a failed constituent search returns none.
theorem trialM_sound (d : TrialInput ℝ) (fuel : Nat) (u : TrialOutput ℝ)
    (hu : evalExact (trialM d fuel)=some u) : u=trialSource d := by
  unfold trialM at hu
  simp only [evalExact_bind,Expr.run_eval,gapExpr_model,batchExpr_model,natCeilM_eval] at hu
  by_cases hc : ⌈rate d.U (d.row*d.width)/d.mu⌉₊ ≤ 2^fuel
  · simp only [if_pos hc,evalExact_bind,Expr.run_eval,halfExpr_model,scaleM_eval] at hu
    by_cases hh : scaleBits (d.U/(trialGap d/32)) ≤ fuel
    · simp only [if_pos hh,evalExact_bind,Expr.run_eval,localErrorExpr_model,drawExpr_model,scaleM_eval] at hu
      have hk : ⌈rate d.U (d.row*d.width)/d.mu⌉₊ * scaleBits (d.U/(trialGap d/32))=trialCount d := rfl
      rw [hk] at hu
      by_cases hd : drawBits d.U (trialGap d) d.prices d.blocks d.columns (trialCount d) ≤ fuel
      · change scaleBits (numerator d.U d.prices d.blocks d.columns /
          allowance (trialGap d) (trialCount d)) ≤ fuel at hd
        simp only [if_pos hd,evalExact_pure,Option.some.injEq] at hu
        exact hu.symm
      · change ¬scaleBits (numerator d.U d.prices d.blocks d.columns /
          allowance (trialGap d) (trialCount d)) ≤ fuel at hd
        simp [hd] at hu
    · simp [hh] at hu
  · simp [hc] at hu

-- Sketch: The fixed geometry is exactly evaluated and the
-- successful trial search identifies the remaining record.
theorem settingsM_sound (d : RefineInput ℝ) (p : RefineOutput ℝ)
    (prices blocks overlap k fuel : Nat) (u : SettingsOutput ℝ)
    (hu : evalExact (settingsM d p prices blocks overlap k fuel)=some u) :
    u=settingsSource d p prices blocks overlap k := by
  unfold settingsM at hu
  rw [evalExact_bind,geometryM_eval,evalExact_bind] at hu
  cases h : evalExact (trialM (trialInput p (geometrySource d p overlap k) prices blocks overlap k) fuel) with
  | none => simp [h] at hu
  | some z =>
    have hz := trialM_sound _ _ _ h
    subst z
    simp only [h,evalExact_pure,Option.some.injEq] at hu
    exact hu.symm

-- Sketch: Both stages must have succeeded and hence both
-- returned records have exact mathematical observations.
theorem parametersM_sound (d : RefineInput ℝ) (prices blocks overlap k rootFuel countFuel : Nat)
    (p : RefineOutput ℝ) (u : SettingsOutput ℝ)
    (h : evalExact (parametersM d prices blocks overlap k rootFuel countFuel)=some (p,u)) :
    p=sourceRefine d ∧ u=settingsSource d p prices blocks overlap k := by
  unfold parametersM at h
  rw [evalExact_bind] at h
  cases hr : evalExact (refineParametersM d rootFuel) with
  | none => simp [hr] at h
  | some r =>
    have he := refineParametersM_sound _ _ _ hr
    subst r
    simp only [hr,evalExact_bind] at h
    cases hs : evalExact (settingsM d (sourceRefine d) prices blocks overlap k countFuel) with
    | none => simp [hs] at h
    | some s =>
      have hse := settingsM_sound _ _ _ _ _ _ _ _ hs
      subst s
      simp only [hs,evalExact_pure,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨hp,hu⟩ := h
      subst p
      exact ⟨rfl,hu.symm⟩

end BlockFlow.Ipm.Nonlinear.Parameters.Dispatch
