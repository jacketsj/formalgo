import BlockFlow.Ipm.Driver.ForestPerturb

/-!
# L6: exact common-denominator forest repair

Paper §8. If the blend and shifted demands have integer numerators
over a common positive denominator, the exact forest correction
has the same denominator. The numerator is the signed subtree
sum of the integral residual demand. This is the arithmetic
contract of a single postorder forest accumulation.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen.ForestRouting Finset

variable {n m : ℕ}

/-- Computing inflow of a grid vector agrees with computing its
integer numerator inflow and then dividing by the common denominator. -/
-- Sketch: The inflow map is linear and commutes with the integer cast.
theorem inflow_grid (G : Digraph n m) (M : Fin m → ℤ) (μ : ℝ) (v : Fin n) :
    G.inflow (fun e => (M e : ℝ) / μ) v = ((G.inflow M v : ℤ) : ℝ) / μ := by
  have hcast : G.inflow (fun e => (M e : ℝ)) v = ((G.inflow M v : ℤ) : ℝ) := by
    unfold Digraph.inflow
    push_cast
    apply sum_congr rfl
    intro e _
    split_ifs <;> simp
  have hfun : (fun e => (M e : ℝ) / μ) = μ⁻¹ • (fun e => (M e : ℝ)) := by
    funext e
    simp [div_eq_mul_inv, mul_comm]
  rw [hfun, G.inflow_smul, hcast]
  ring

/-- Integral numerator of a forest repair, expressed using exact
residual-demand sums on the fundamental cuts. -/
noncomputable def repairNumerator (G : Digraph n m) (F : Finset (Fin m))
    (M : Fin m → ℤ) (D : Fin n → ℤ) (e : Fin m) : ℤ :=
  if e ∈ F then M e - ∑ v ∈ fundamentalCut G F e, (D v - G.inflow M v) else M e

/-- Any exact forest repair of the grid blend has the stated common-
denominator representation, with no new rational denominators. -/
-- Sketch: The correction on a forest edge is minus the sum of residual
-- demands on its fundamental cut. Each residual is an integer numerator
-- divided by the common denominator; outside the forest the correction is zero.
theorem repairNumerator_eq (G : Digraph n m) {F : Finset (Fin m)}
    (hF : IsForest G F) (M : Fin m → ℤ) (D : Fin n → ℤ) (μ : ℝ)
    {x : Fin m → ℝ}
    (hx : Routes G F (fun v => (D v : ℝ) / μ -
      G.inflow (fun e => (M e : ℝ) / μ) v) x) :
    ∀ e, (repairNumerator G F M D e : ℝ) / μ = (M e : ℝ) / μ + x e := by
  have hd (v : Fin n) : (D v : ℝ) / μ - G.inflow (fun e => (M e : ℝ) / μ) v =
      ((D v - G.inflow M v : ℤ) : ℝ) / μ := by
    rw [inflow_grid]
    push_cast
    ring
  intro e
  by_cases he : e ∈ F
  · have heq := BlockFlow.Ipm.Balance.route_eq_subtree G hF he hx
    simp_rw [hd] at heq
    rw [← sum_div] at heq
    rw [repairNumerator, if_pos he, heq]
    push_cast
    ring
  · rw [repairNumerator, if_neg he, hx.1 e he, add_zero]

/-- The repaired integer numerators have the required exact balance
at any nonzero denominator. -/
-- Sketch: Cast the numerator inflow to real, divide by μ, and use the exact
-- repaired inflow and positive common denominator to cancel it.
theorem repairNumerator_balance (G : Digraph n m) {F : Finset (Fin m)}
    (hF : IsForest G F) (M : Fin m → ℤ) (D : Fin n → ℤ) {μ : ℝ} (hμ : 0 < μ)
    {x : Fin m → ℝ}
    (hx : Routes G F (fun v => (D v : ℝ) / μ -
      G.inflow (fun e => (M e : ℝ) / μ) v) x) :
    G.inflow (repairNumerator G F M D) = D := by
  have hfun : (fun e => (repairNumerator G F M D e : ℝ) / μ) =
      (fun e => (M e : ℝ) / μ) + x := funext (repairNumerator_eq G hF M D μ hx)
  have hbal := repaired_inflow G hx
  rw [← hfun] at hbal
  funext v
  have hh := congr_fun hbal v
  rw [inflow_grid] at hh
  have he := (div_left_inj' (ne_of_gt hμ)).mp hh
  exact_mod_cast he

end BlockFlow.Ipm.Driver
