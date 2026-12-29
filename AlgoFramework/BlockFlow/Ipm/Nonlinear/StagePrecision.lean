import BlockFlow.Ipm.Nonlinear.StageJumps
import BlockFlow.Ipm.Nonlinear.Precision

/-! # Nonlinear J bounds at the three actual stage changes

The old and new exact centers supply prices through the KKT theorem.
The jump identities determine the budget M and the stage objective
bound determines the precision coefficient. These lemmas establish
the J conjunct of the new IPM invariant for the unchanged point.
-/
namespace BlockFlow.Ipm.Nonlinear

open BlockFlow Finset Gen.Curvature
variable {I : BlockInstance}

-- Sketch: Halving the nonnegative linear term cannot increase the
-- objective at U. The center jump is half the new linear budget.
theorem halve_J {L ε ξ M G Γ : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (s : Loop.IpmState I) (hinv : Loop.IpmInv I (costGrad I.totalCost) ε s)
    (hΓ : s.Γ ≤ ξ ^ 2) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 20)
    {U : I.Coord → ℝ} (hU : Center.IsCenter I s.st U) (hG : I.Gval s.st U ≤ G)
    (hok : Center.StageOK I ⟨s.st.tau, fun i => s.st.c i / 2⟩ (costGrad I.totalCost))
    (hbudget : ∀ V, Center.IsCenter I ⟨s.st.tau, fun i => s.st.c i / 2⟩ V →
      ∑ i, s.st.c i * V i ≤ M)
    (hprec : M / 2 + ξ * precisionCoeff I L (M / 2) G G 1 ≤ Γ) :
    ∀ V, Center.IsCenter I ⟨s.st.tau, fun i => s.st.c i / 2⟩ V →
      I.Jmeas (costGrad I.totalCost) ⟨s.st.tau, fun i => s.st.c i / 2⟩ V s.X ≤ Γ := by
  let st' : I.Stage := ⟨s.st.tau, fun i => s.st.c i / 2⟩
  have hG' : I.Gval st' U ≤ G := by
    refine le_trans ?_ hG
    unfold BlockInstance.Gval
    dsimp only [st']
    refine add_le_add le_rfl ?_
    apply sum_le_sum
    intro i _
    have hh := mul_nonneg (hinv.1.c_nonneg i) (hU.2.1 i).le
    linarith only [hh]
  have hj : ∀ V, Center.IsCenter I st' V → I.Jmeas (costGrad I.totalCost) st' V U ≤ M / 2 := by
    obtain ⟨y, hy⟩ := Center.center_prices hinv.1 hU
    intro V hV
    obtain ⟨yV, hyV⟩ := Center.center_prices hok hV
    exact jump_halve_c _ _ hinv.1.c_nonneg hU.1 hU.2.1 hV.1 hy hyV (hbudget V hV)
  apply stage_J_bound hcurv s hinv hΓ hξ0 hξ hU st' hok hj hG hG'
  change M / 2 + ξ * precisionCoeff I L (M / 2) G G (s.st.tau / s.st.tau) ≤ Γ
  rwa [div_self (ne_of_gt hinv.1.tau_pos)]

-- Sketch: Dropping c decreases the old center objective. The
-- supplied uniform linear budget controls its exact J jump.
theorem drop_J {L ε ξ M G Γ : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (s : Loop.IpmState I) (hinv : Loop.IpmInv I (costGrad I.totalCost) ε s)
    (hΓ : s.Γ ≤ ξ ^ 2) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 20)
    {U : I.Coord → ℝ} (hU : Center.IsCenter I s.st U) (hG : I.Gval s.st U ≤ G)
    (hok : Center.StageOK I ⟨s.st.tau, fun _ => 0⟩ (costGrad I.totalCost))
    (hbudget : ∀ V, Center.IsCenter I ⟨s.st.tau, fun _ => 0⟩ V → ∑ i, s.st.c i * V i ≤ M)
    (hprec : M + ξ * precisionCoeff I L M G G 1 ≤ Γ) :
    ∀ V, Center.IsCenter I ⟨s.st.tau, fun _ => 0⟩ V →
      I.Jmeas (costGrad I.totalCost) ⟨s.st.tau, fun _ => 0⟩ V s.X ≤ Γ := by
  let st' : I.Stage := ⟨s.st.tau, fun _ => 0⟩
  have hG' : I.Gval st' U ≤ G := by
    refine le_trans ?_ hG
    unfold BlockInstance.Gval
    dsimp only [st']
    simp only [zero_mul, sum_const_zero, add_zero]
    have hh : 0 ≤ ∑ i, s.st.c i * U i := sum_nonneg fun i _ =>
      mul_nonneg (hinv.1.c_nonneg i) (hU.2.1 i).le
    linarith
  have hj : ∀ V, Center.IsCenter I st' V → I.Jmeas (costGrad I.totalCost) st' V U ≤ M := by
    obtain ⟨y, hy⟩ := Center.center_prices hinv.1 hU
    intro V hV
    obtain ⟨yV, hyV⟩ := Center.center_prices hok hV
    exact jump_drop_c _ _ hinv.1.c_nonneg hU.1 hU.2.1 hV.1 hy hyV (hbudget V hV)
  apply stage_J_bound hcurv s hinv hΓ hξ0 hξ hU st' hok hj hG hG'
  change M + ξ * precisionCoeff I L M G G (s.st.tau / s.st.tau) ≤ Γ
  rwa [div_self (ne_of_gt hinv.1.tau_pos)]

-- Sketch: With c zero, the new objective at U is twice the old
-- one and the exact center jump costs at most ν.
theorem double_J {L ε ξ G Γ : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (s : Loop.IpmState I) (hinv : Loop.IpmInv I (costGrad I.totalCost) ε s)
    (hΓ : s.Γ ≤ ξ ^ 2) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 20)
    {U : I.Coord → ℝ} (hU : Center.IsCenter I s.st U) (hG : I.Gval s.st U ≤ G)
    (hc : ∀ i, s.st.c i = 0)
    (hok : Center.StageOK I ⟨2 * s.st.tau, fun _ => 0⟩ (costGrad I.totalCost))
    (hprec : I.nu + ξ * precisionCoeff I L I.nu G (2 * G) 2 ≤ Γ) :
    ∀ V, Center.IsCenter I ⟨2 * s.st.tau, fun _ => 0⟩ V →
      I.Jmeas (costGrad I.totalCost) ⟨2 * s.st.tau, fun _ => 0⟩ V s.X ≤ Γ := by
  let st' : I.Stage := ⟨2 * s.st.tau, fun _ => 0⟩
  have hG' : I.Gval st' U ≤ 2 * G := by
    have heq : I.Gval st' U = 2 * I.Gval s.st U := by
      unfold BlockInstance.Gval
      simp only [st', hc, zero_mul, sum_const_zero, add_zero]
      ring
    rw [heq]
    linarith
  have hj : ∀ V, Center.IsCenter I st' V → I.Jmeas (costGrad I.totalCost) st' V U ≤ I.nu := by
    obtain ⟨y, hy⟩ := Center.center_prices hinv.1 hU
    intro V hV
    obtain ⟨yV, hyV⟩ := Center.center_prices hok hV
    exact jump_double_tau _ _ hc hU.1 hU.2.1 hV.1 hV.2.1 hy hyV
  apply stage_J_bound hcurv s hinv hΓ hξ0 hξ hU st' hok hj hG hG'
  change I.nu + ξ * precisionCoeff I L I.nu G (2 * G) (2 * s.st.tau / s.st.tau) ≤ Γ
  have heq : 2 * s.st.tau / s.st.tau = 2 := by field_simp [ne_of_gt hinv.1.tau_pos]
  rwa [heq]

end BlockFlow.Ipm.Nonlinear
