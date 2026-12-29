import BlockFlow.Ipm.Transfer
import BlockFlow.Gen.Curvature

/-! One-sided numerical perturbations of a positive point for a constant
cost gradient. Downward coordinate errors do not increase the linear
cost, and the weighted-residual error depends only on the relative
coordinate errors and multiplicities, not the price magnitude. -/

namespace BlockFlow.Ipm.GridTrim

open BlockFlow.Gen.Curvature Finset

variable {I : BlockInstance}

/-- A constant gradient of a nonnegative convex function on the whole
positive orthant is componentwise nonnegative. -/
theorem linearGrad_nonneg {J : Nat} {L : ℝ} {cost : (Fin J → ℝ) → ℝ}
    (hcurv : CurvatureBound L cost) (w : Fin J → ℝ) (hlin : ∀ z, costGrad cost z = w) :
    ∀ j, 0 ≤ w j := by
  intro j
  by_contra! hj
  let v : Fin J → ℝ := fun _ => 1
  have hv : v ∈ posOrthant := fun _ => by norm_num [v]
  have hcost0 := hcurv.2.2.1 v hv
  let d := (cost v + 1) / (-w j)
  have hd : 0 < d := div_pos (by linarith) (by linarith)
  let u := Function.update v j (1 + d)
  have hu : u ∈ posOrthant := by
    intro k
    by_cases hkj : k = j
    · subst k
      simp only [u, Function.update_self]
      positivity
    · simp [u, v, Function.update_of_ne hkj]
  have hsum : ∑ k, w k * (v k - u k) = cost v + 1 := calc
    _ = w j * (v j - u j) := by
      apply sum_eq_single j
      · intro k _ hk
        simp [u, Function.update_of_ne hk]
      · simp
    _ = cost v + 1 := by
      simp only [v, u, Function.update_self]
      unfold d
      field_simp [ne_of_lt hj]
      ring
  have hb := bregman_nonneg hcurv v u hv hu
  unfold bregman at hb
  rw [hlin u, hsum] at hb
  linarith [hcurv.2.2.1 u hu]

/-- The linear stage objective is monotone in positive lifted coordinates.
Downward rounding therefore preserves an existing upper-cost budget. -/
theorem G_down_linear {L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (st : I.Stage) (hτ : 0 ≤ st.tau) (hc : ∀ i, 0 ≤ st.c i)
    {Y Z : I.Coord → ℝ} (hY : I.Pos Y) (hZ : I.Pos Z) (hdown : ∀ i, Z i ≤ Y i) :
    I.Gval st Z ≤ I.Gval st Y := by
  have hw := linearGrad_nonneg hcurv w hlin
  have hYload : I.loadOf Y ∈ posOrthant := fun j => hY (.inr (.inr j))
  have hZload : I.loadOf Z ∈ posOrthant := fun j => hZ (.inr (.inr j))
  have hb := bregman_nonneg hcurv (I.loadOf Y) (I.loadOf Z) hYload hZload
  unfold bregman at hb
  rw [hlin] at hb
  have hsum : 0 ≤ ∑ j, w j * (I.loadOf Y j - I.loadOf Z j) :=
    sum_nonneg (fun j _ => mul_nonneg (hw j) (sub_nonneg.mpr (hdown (.inr (.inr j)))))
  have hcost : I.totalCost (I.loadOf Z) ≤ I.totalCost (I.loadOf Y) := by linarith
  unfold BlockInstance.Gval
  exact add_le_add (mul_le_mul_of_nonneg_left hcost hτ)
    (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hdown i) (hc i)))

/-- The weighted residual entry at a perturbed positive point, expressed
as a ratio times the original weighted residual and multiplicity. -/
theorem weighted_entry_linear (w : Fin I.J → ℝ) (st : I.Stage)
    (y : I.Row → ℝ) {Y Z : I.Coord → ℝ} (hY : I.Pos Y) (hZ : I.Pos Z) (i : I.Coord) :
    Z i * I.residual (fun _ => w) st Z y i =
      (Z i / Y i) * (Y i * I.residual (fun _ => w) st Y y i) + (Z i / Y i - 1) * I.mult i := by
  have hy := (hY i).ne'
  have hz := (hZ i).ne'
  rcases i with e | (e | j) <;>
    simp only [BlockInstance.residual, BlockInstance.gradPsi, BlockInstance.mult] <;>
    field_simp [hy,hz] <;> ring

/-- Downward rounding is a contraction in the original weighted
residual term. The only additional error is the relative coordinate
error times its multiplicity. -/
theorem weightedResidual_down (w : Fin I.J → ℝ) (st : I.Stage)
    (y : I.Row → ℝ) {Y Z : I.Coord → ℝ} (hY : I.Pos Y) (hZ : I.Pos Z)
    {η : ℝ} (hdown : ∀ i, Z i ≤ Y i)
    (hclose : ∀ i, |Z i / Y i - 1| ≤ η) :
    I.weightedResidual (fun _ => w) st Z y ≤
      I.weightedResidual (fun _ => w) st Y y + η * I.nu := by
  unfold BlockInstance.weightedResidual
  calc
    _ ≤ ∑ i, (|Y i * I.residual (fun _ => w) st Y y i| + η * I.mult i) := by
      apply sum_le_sum
      intro i _
      rw [weighted_entry_linear w st y hY hZ i]
      have hratio : Z i / Y i ≤ 1 := (div_le_one (hY i)).mpr (hdown i)
      have hratio0 := div_nonneg (hZ i).le (hY i).le
      have hk := (I.mult_pos i).le
      calc
        _ ≤ |(Z i / Y i) * (Y i * I.residual (fun _ => w) st Y y i)| +
            |(Z i / Y i - 1) * I.mult i| := abs_add_le _ _
        _ = (Z i / Y i) * |Y i * I.residual (fun _ => w) st Y y i| +
            |Z i / Y i - 1| * I.mult i := by
          simp only [abs_mul, abs_of_nonneg hratio0, abs_of_nonneg hk]
        _ ≤ _ := add_le_add (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hclose i) hk)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, I.sum_mult]

end BlockFlow.Ipm.GridTrim
