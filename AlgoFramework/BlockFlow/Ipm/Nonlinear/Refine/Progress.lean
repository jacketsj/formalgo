import BlockFlow.Ipm.Nonlinear.Refine.Accepted
import BlockFlow.Ipm.Nonlinear.Local.Point
import BlockFlow.Ipm.CenterMoves

/-!
# Progress of the regularized saddle solution from the current point

Paper §§4–5.2. The initial one-norm and primal residual budgets
control the gradient pairing with the exact regularized solution.
This supplies a quantitative neighborhood of the solution.
-/

namespace BlockFlow.Ipm.Nonlinear.Refine

open BlockFlow BlockFlow.Rbcd BlockFlow.Rbcd.Budget SaddleSystem Finset
open BlockFlow.Ipm.Saddle BlockFlow.Gen.Curvature

-- Sketch: Each matrix entry has magnitude ≤ 1 by the column mass
-- bound. Use the solution one-norm and F(0) budget in the pairing.
theorem solution_pairing_bound {S : SaddleSystem} {rs vs} {U : ℝ}
    (hsol : S.IsSolution rs vs) (hu : Initial S rs vs U) :
    ∑ c, (S.F rs c - S.F 0 c) * rs c ≤ 3 * U ^ 2 := by
  have hr : (∑ c, |rs c|) ≤ U := by
    linarith [hu.norm, sum_nonneg (s := univ) (f := fun j => |vs j|)
      (fun _ _ => abs_nonneg _)]
  have hv : (∑ j, |vs j|) ≤ U := by
    linarith [hu.norm, sum_nonneg (s := univ) (f := fun c => |rs c|)
      (fun _ _ => abs_nonneg _)]
  have hr' (c : Fin S.N) : |rs c| ≤ U :=
    (single_le_sum (f := fun d => |rs d|) (fun _ _ => abs_nonneg _) (mem_univ c)).trans hr
  have hF0 (c : Fin S.N) : |S.F 0 c| ≤ U :=
    (single_le_sum (f := fun d => |S.F 0 d|) (fun _ _ => abs_nonneg _) (mem_univ c)).trans hu.primal
  have hM (c : Fin S.N) (j : Fin S.p) : |S.M c j| ≤ 1 :=
    (single_le_sum (f := fun d => |S.M d j|) (fun _ _ => abs_nonneg _) (mem_univ c)).trans
      (S.col_sum j)
  have hMv (c : Fin S.N) : |S.Mv vs c| ≤ U := calc
    _ ≤ ∑ j, |S.M c j * vs j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |vs j| := sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hM c j)
    _ ≤ U := hv
  have hF (c : Fin S.N) : |S.F rs c| ≤ 2 * U := by
    have heq := hsol.2.2 c
    unfold primalResidual at heq
    rw [show S.F rs c = S.Mv vs c - S.mu * H (rs c) by linarith]
    have hH : |S.mu * H (rs c)| ≤ U := by
      rw [abs_mul, abs_of_pos S.mu_pos]
      exact (mul_le_of_le_one_left (abs_nonneg _) S.mu_le_one).trans
        ((abs_H_le_abs _).trans (hr' c))
    exact (abs_sub _ _).trans (by linarith [hMv c, hH])
  calc
    _ ≤ ∑ c, 3 * U * |rs c| := by
      apply sum_le_sum
      intro c _
      calc
        _ ≤ |(S.F rs c - S.F 0 c) * rs c| := le_abs_self _
        _ = |S.F rs c - S.F 0 c| * |rs c| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hF c, hF0 c]))
          (abs_nonneg _)
    _ = 3 * U * ∑ c, |rs c| := by rw [mul_sum]
    _ ≤ 3 * U ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 3 * U by linarith [hu.one_le])]

-- Sketch: The zero move leaves X fixed. Apply the exact J pairing
-- identity and multiply the pairing bound by αh².
theorem solution_progress {I : BlockInstance} {X : I.Coord → ℝ} (y : I.Row → ℝ) (st : I.Stage)
    (cuts : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X cuts (costGrad I.totalCost) h α mu) (hτ : 0 ≤ st.tau)
    {rs : Fin (Fintype.card I.Coord) → ℝ}
    {vs : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ} {U : ℝ}
    (hsol : (system X y st (costGrad I.totalCost) cuts hyp hτ).IsSolution rs vs)
    (hu : Initial (system X y st (costGrad I.totalCost) cuts hyp hτ) rs vs U) :
    I.Jmeas (costGrad I.totalCost) st X (Local.point I X h rs) ≤ α * h^2 * (3 * U^2) := by
  have hzero : ∀ c : Fin (Fintype.card I.Coord), -1 / h < (0 : Fin (Fintype.card I.Coord) → ℝ) c := by
    intro c
    exact div_neg_of_neg_of_pos (by norm_num) hyp.h_pos
  have hz : moved I X h (fun d => (0 : Fin (Fintype.card I.Coord) → ℝ) (Fintype.equivFin I.Coord d)) = X := by
    funext d
    simp [moved]
  have hp := pairing_eq_J X y st cuts (costGrad I.totalCost) hyp hτ rs 0 hsol.1 hzero hz
  have hp' : (∑ c, ((system X y st (costGrad I.totalCost) cuts hyp hτ).F rs c -
      (system X y st (costGrad I.totalCost) cuts hyp hτ).F 0 c) * rs c) =
      I.Jmeas (costGrad I.totalCost) st X (Local.point I X h rs) / (α * h^2) := by
    have h0 (j : Fin (Fintype.card I.Coord)) : (0 : Fin (Fintype.card I.Coord) → ℝ) j = 0 := rfl
    convert hp using 1
    · apply sum_congr rfl
      intro c _
      rw [h0, sub_zero]
      rfl
    · rfl
  have hb := solution_pairing_bound hsol hu
  rw [hp'] at hb
  have hn := (div_le_iff₀ (mul_pos hyp.α_pos (pow_pos hyp.h_pos 2))).mp hb
  linear_combination hn

/-- `solution_progress` in any numbering. -/
theorem solution_progress_with {I : BlockInstance} {X : I.Coord → ℝ} (y : I.Row → ℝ)
    (st : I.Stage) (cuts : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}
    (hyp : Hyp I X cuts (costGrad I.totalCost) h α mu) (hτ : 0 ≤ st.tau)
    {rs : Fin (Fintype.card I.Coord) → ℝ}
    {vs : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ} {U : ℝ}
    (hsol : (systemWith X y st (costGrad I.totalCost) cuts eC eP eB hyp hτ).IsSolution rs vs)
    (hu : Initial (systemWith X y st (costGrad I.totalCost) cuts eC eP eB hyp hτ) rs vs U) :
    I.Jmeas (costGrad I.totalCost) st X (Local.pointWith I eC X h rs) ≤
      α * h^2 * (3 * U^2) := by
  obtain ⟨hs', hu'⟩ := initial_of_systemWith hsol hu
  rw [Local.pointWith_eq]
  exact solution_progress y st cuts hyp hτ hs' hu'

end BlockFlow.Ipm.Nonlinear.Refine
