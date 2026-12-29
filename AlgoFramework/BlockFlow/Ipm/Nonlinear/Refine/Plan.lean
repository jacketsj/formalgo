import BlockFlow.Ipm.Nonlinear.Refine.Budget

/-!
# Choice of precision, alphabet and trial length

Paper §5.2. Choose the Lyapunov threshold from the residual test and
local regularity, then the trial length using the block width.
The actual step count determines sampling bits and response accuracy.
-/

namespace BlockFlow.Ipm.Nonlinear.Refine

open BlockFlow.Rbcd BlockFlow.Rbcd.Budget

/-- Public trial parameters, after selecting the local region bounds. -/
structure Plan where
  gap : ℝ
  error : ℝ
  bits : ℕ
  K : ℕ

/-- The alphabet for each of the two samples. -/
abbrev Plan.D (p : Plan) := 2 ^ p.bits

instance (p : Plan) : NeZero p.D := ⟨by unfold Plan.D; positivity⟩

/-- The numerical schedule depends only on supplied uniform bounds. -/
noncomputable def plan (S : SaddleSystem) (U s k Y radius LF η : ℝ) (Lc : ℕ) : Plan :=
  let ζ := accuracy Y radius η LF s
  let K := steps U (s*k) S.mu ζ
  ⟨ζ, localError ζ K (SaddleSystem.lam Y s), drawBits U ζ S.p S.q Lc K, K⟩

-- Sketch: Accuracy is positive, the response precision is positive,
-- and the remaining inequalities hold by the selected formulas.
theorem plan_budget (S : SaddleSystem) {U s k Y radius LF η : ℝ} (Lc : ℕ)
    (hY : 0 ≤ Y) (hradius : 0 < radius) (hη : 0 < η) (hLF : 0 ≤ LF) (hs : 0 ≤ s) :
    let p := plan S U s k Y radius LF η Lc
    TrialBudget S U s k Y radius LF η p.gap p.error Lc p.D p.K := by
  let ζ := accuracy Y radius η LF s
  let K := steps U (s*k) S.mu ζ
  have hζ : 0 < ζ := accuracy_pos hY hradius hη hLF hs
  have hΛ : 0 ≤ SaddleSystem.lam Y s := by unfold SaddleSystem.lam; positivity
  exact ⟨hη, hζ, le_rfl, (localError_pos hζ hΛ K).le, le_rfl, le_rfl, le_rfl⟩

end BlockFlow.Ipm.Nonlinear.Refine
