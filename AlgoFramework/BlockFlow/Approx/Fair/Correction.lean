import BlockFlow.Approx.Fair.Contraction
import BlockFlow.Gen.ForestRouting

/-!
# L8: a recursive exact correction

Apply the fixed-capacity contraction until the remaining congestion
can be inflated by m in a maximum spanning forest. Corrections on
the way back are added componentwise. The forest is reused and the
number of contraction calls is independent of the numerical values.
-/

namespace BlockFlow.Approx.Fair

open Engine BlockFlow.Gen.ForestRouting

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (cuts : List (Finset (Fin n))) (q : ℝ) (F : Finset (Fin m))

/-- The input of a correction call consists of the remaining depth,
the congestion allowance, and the residual vertex demand. -/
noncomputable def correction : Recursive (ℕ × ℝ × (Fin n → ℝ)) (Fin m → ℝ) where
  step
    | (0, _, b) => .done (routeOnForest G F b)
    | (k + 1, κ, b) =>
      let f := contractFlow G c cuts q κ b
      .recur (k, κ / 2, remainder G b f) (fun g => f + g)
  rank x := x.1
  decrease := by
    rintro ⟨_|k, κ, b⟩
    · exact True.intro
    · exact Nat.lt_succ_self _

/-- Evaluate the correction with k partial routings. -/
noncomputable def correctFlow (k : ℕ) (κ : ℝ) (b : Fin n → ℝ) : Fin m → ℝ :=
  (correction G c cuts q F).eval (k, κ, b)

-- Sketch: At the leaf, route the remaining demand on the forest.
theorem correctFlow_zero (κ : ℝ) (b : Fin n → ℝ) :
    correctFlow G c cuts q F 0 κ b = routeOnForest G F b :=
  (correction G c cuts q F).eval_done rfl

-- Sketch: The child receives half the allowance, and its output
-- completes the partial routing at this node.
theorem correctFlow_step (k : ℕ) (κ : ℝ) (b : Fin n → ℝ) :
    correctFlow G c cuts q F (k + 1) κ b =
      let f := contractFlow G c cuts q κ b
      f + correctFlow G c cuts q F k (κ / 2) (remainder G b f) := by
  unfold correctFlow
  rw [Recursive.unfold_eval]
  rfl

variable {G c F cuts q}

-- Sketch: A flow witness gives zero net demand on each component.
-- The fundamental cut estimate costs at most m times the allowance.
theorem forest_correction (hc : ∀ e, 0 ≤ c e) (hF : MaxSpanningForest G c F)
    {κ : ℝ} (hk : 0 ≤ κ) {b : Fin n → ℝ} (hb : Routable G c b κ) :
    G.inflow (routeOnForest G F b) = b ∧
      ∀ e, |routeOnForest G F b e| ≤ (m : ℝ) * κ * c e := by
  obtain ⟨f, hf, hfc⟩ := hb
  have hsum := (zeroSumPerComponent_iff_exists_inflow G b).mpr ⟨f, funext hf⟩
  have hx := routeOnForest_routes G hF.1 hF.2.1 hsum
  refine ⟨hx.2, fun e => ?_⟩
  by_cases he : e ∈ F
  · exact abs_route_le_card G hF he hk (hc e) hfc hx (funext hf)
  · rw [hx.1 e he, abs_zero]
    exact mul_nonneg (by positivity) (hc e)

-- Sketch: The partial flow and the child's result have exactly
-- complementary demands. Their edge bounds form a geometric sum
-- plus the last forest charge.
theorem Fixed.correctFlow_spec (h : Fixed G c cuts q) (hc : ∀ e, 0 ≤ c e)
    (hq : 1 ≤ q) (hF : MaxSpanningForest G c F) (k : ℕ) {κ : ℝ} (hk : 0 < κ)
    {b : Fin n → ℝ} (hb : Routable G c b κ) :
    G.inflow (correctFlow G c cuts q F k κ b) = b ∧
      ∀ e, |correctFlow G c cuts q F k κ b e| ≤ (2 + m * (1 / 2 : ℝ) ^ k) * κ * c e := by
  induction k generalizing κ b with
  | zero =>
    rw [correctFlow_zero]
    obtain ⟨hf, ha⟩ := forest_correction hc hF hk.le hb
    refine ⟨hf, fun e => (ha e).trans ?_⟩
    rw [pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hk.le) (hc e)
  | succ k ih =>
    obtain ⟨hf, hr⟩ := h.contract hc hq hk hb
    obtain ⟨hi, hi'⟩ := ih (by positivity) hr
    rw [correctFlow_step]
    constructor
    · funext v
      rw [G.inflow_add, hi, remainder]
      ring
    · intro e
      rw [Pi.add_apply]
      refine (abs_add_le _ _).trans ((add_le_add (hf e) (hi' e)).trans ?_)
      rw [pow_succ]
      exact le_of_eq (by ring)

-- Sketch: After the dyadic number of contractions the entire
-- forest term contributes at most one more unit of congestion.
theorem Fixed.correctFlow_exact (h : Fixed G c cuts q) (hc : ∀ e, 0 ≤ c e)
    (hq : 1 ≤ q) (hF : MaxSpanningForest G c F) {κ : ℝ} (hk : 0 < κ)
    {b : Fin n → ℝ} (hb : Routable G c b κ) :
    let f := correctFlow G c cuts q F (Nat.clog 2 m) κ b
    G.inflow f = b ∧ ∀ e, |f e| ≤ 3 * κ * c e := by
  have hm : (m : ℝ) * (1 / 2 : ℝ) ^ Nat.clog 2 m ≤ 1 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
  obtain ⟨hf, hf'⟩ := h.correctFlow_spec hc hq hF (Nat.clog 2 m) hk hb
  exact ⟨hf, fun e => (hf' e).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) hk.le) (hc e))⟩

end BlockFlow.Approx.Fair
