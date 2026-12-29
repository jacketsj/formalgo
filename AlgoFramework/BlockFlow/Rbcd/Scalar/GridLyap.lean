import BlockFlow.Gen.BregGrid.Regularizer
import BlockFlow.Rbcd.General

/-! Perturbation of the trial potential when the selected primal response
is retained and the price vector is computed on a finite grid. This
requires only local price error; it does not compare two trajectories. -/

namespace BlockFlow.Rbcd.SaddleSystem
open BlockFlow Finset Engine.Independent Engine.Stochastic

variable {S : SaddleSystem}

/-- On a bounded interval the Bregman divergence is Lipschitz in its
second argument. -/
theorem D1_price_perturb {x y z Y : ℝ} (hx : |x| ≤ Y) (hy : |y| ≤ Y) (hz : |z| ≤ Y) :
    |D1 x y - D1 x z| ≤ 4 * Y * |y - z| := by
  have hthree := D1_three_point x z y
  have hdiff : D1 x y - D1 x z = D1 z y + (H z - H y) * (x - z) := by linarith
  have hgap : |y - z| ≤ 2 * Y := (abs_sub _ _).trans (by linarith)
  have hxgap : |x - z| ≤ 2 * Y := (abs_sub _ _).trans (by linarith)
  have hD : |D1 z y| ≤ 2 * Y * |y - z| := by
    rw [abs_of_nonneg (D1_nonneg _ _)]
    calc
      _ ≤ (z - y)^2 / 2 := D1_upper _ _
      _ = |y - z| ^ 2 / 2 := by rw [sq_abs]; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hgap (abs_nonneg (y - z))
        nlinarith [mul_nonneg ((abs_nonneg x).trans hx) (abs_nonneg (y - z))]
  have hlip : |H z - H y| ≤ |y - z| := by
    rw [abs_sub_comm y z]
    exact Gen.BregGrid.H_lipschitz _ _
  have hprod : |(H z - H y) * (x - z)| ≤ 2 * Y * |y - z| := by
    rw [abs_mul,mul_comm (2 * Y)]
    exact mul_le_mul hlip hxgap (abs_nonneg _) (abs_nonneg _)
  rw [hdiff]
  exact ((abs_add_le _ _).trans (add_le_add hD hprod)).trans_eq (by ring)

/-- For a fixed primal vector, the total Lyapunov change is bounded by
the price error in ℓ¹, including unchanged coordinates. -/
theorem lyap_price_perturb {rs r : Fin S.N → ℝ} {vs v w : Fin S.p → ℝ} {Y : ℝ}
    (hvs : ∀ j, |vs j| ≤ Y) (hv : ∀ j, |v j| ≤ Y)
    (hw : ∀ j, |w j| ≤ Y) :
    |S.lyap rs vs r w - S.lyap rs vs r v| ≤ 4 * Y * ∑ j, |w j - v j| := by
  unfold lyap
  rw [add_sub_add_right_eq_sub, D_eq_sum_D1_gen vs w, D_eq_sum_D1_gen vs v, ← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
    D1_price_perturb (hvs j) (hw j) (hv j))

/-- Add a pointwise error to a uniform expected-value bound. The
finite draw alphabet need not have any particular product structure. -/
theorem uniform_drift_add {Ω : Type} [Fintype Ω] [Nonempty Ω] {f g : Ω → ℝ}
    {error bound : ℝ} (hp : ∀ x, g x ≤ f x + error)
    (hdrift : ∑ x, ((Law.uniform Ω).mass x : ℝ) * f x ≤ bound) :
    ∑ x, ((Law.uniform Ω).mass x : ℝ) * g x ≤ bound + error := by
  classical
  calc
    _ ≤ ∑ x, ((Law.uniform Ω).mass x : ℝ) * (f x + error) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hp x) (by
        exact_mod_cast (Law.uniform Ω).nonneg x)
    _ = (∑ x, ((Law.uniform Ω).mass x : ℝ) * f x) + error := by
      simp_rw [mul_add]
      rw [sum_add_distrib, ← sum_mul, sum_uniform_mass_gen, one_mul]
    _ ≤ _ := add_le_add hdrift le_rfl

/-- Transfer any established one-step drift bound to a rounded price
step, for an arbitrary uniform finite draw alphabet. -/
theorem drift_price_perturb {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ}
    (step : Ω → (Fin S.N → ℝ) × (Fin S.p → ℝ))
    (rounded : Ω → Fin S.p → ℝ) {Y error bound : ℝ}
    (hY : 0 ≤ Y) (hvs : ∀ j, |vs j| ≤ Y)
    (hv : ∀ x j, |(step x).2 j| ≤ Y) (hw : ∀ x j, |rounded x j| ≤ Y)
    (hclose : ∀ x, ∑ j, |rounded x j - (step x).2 j| ≤ error)
    (hdrift : ∑ x, ((Law.uniform Ω).mass x : ℝ) * S.lyap rs vs (step x).1 (step x).2 ≤ bound) :
    ∑ x, ((Law.uniform Ω).mass x : ℝ) * S.lyap rs vs (step x).1 (rounded x) ≤
      bound + 4 * Y * error := by
  classical
  have hp (x : Ω) : S.lyap rs vs (step x).1 (rounded x) ≤
      S.lyap rs vs (step x).1 (step x).2 + 4 * Y * error := by
    have h := lyap_price_perturb (S := S) (rs := rs) (r := (step x).1)
      hvs (hv x) (hw x)
    have hb := (abs_le.mp (h.trans (mul_le_mul_of_nonneg_left (hclose x)
      (by positivity : 0 ≤ 4 * Y)))).2
    linarith
  exact uniform_drift_add hp hdrift

end BlockFlow.Rbcd.SaddleSystem
