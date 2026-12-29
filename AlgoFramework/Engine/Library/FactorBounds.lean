import Engine.Relative
import Engine.Grid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multiplicative estimates for nonnegative quantities in an ordered field, including zero. -/

namespace Engine

open scoped BigOperators

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Two nonnegative quantities agree within a factor `k ≥ 1` in both directions. -/
structure FactorBounds (k x y : R) : Prop where
  one_le : 1 ≤ k
  nonneg : 0 ≤ x
  left : x ≤ k * y
  right : y ≤ k * x

namespace FactorBounds

variable {k l x y z u v : R}

theorem factor_pos (h : FactorBounds k x y) : 0 < k :=
  zero_lt_one.trans_le h.one_le

theorem factor_nonneg (h : FactorBounds k x y) : 0 ≤ k :=
  h.factor_pos.le

theorem nonneg_right (h : FactorBounds k x y) : 0 ≤ y :=
  nonneg_of_mul_nonneg_right (h.nonneg.trans h.left) h.factor_pos

theorem symm (h : FactorBounds k x y) : FactorBounds k y x :=
  ⟨h.one_le, h.nonneg_right, h.right, h.left⟩

theorem refl (hk : 1 ≤ k) (hx : 0 ≤ x) : FactorBounds k x x :=
  ⟨hk, hx, le_mul_of_one_le_left hx hk, le_mul_of_one_le_left hx hk⟩

/-- Increasing the allowed factor preserves an estimate. -/
theorem weaken (h : FactorBounds k x y) (hkl : k ≤ l) : FactorBounds l x y :=
  ⟨h.one_le.trans hkl, h.nonneg,
    h.left.trans (mul_le_mul_of_nonneg_right hkl h.nonneg_right),
    h.right.trans (mul_le_mul_of_nonneg_right hkl h.nonneg)⟩

/-- Successive approximations multiply their factors. -/
theorem trans (h : FactorBounds k x y) (h' : FactorBounds l y z) : FactorBounds (k * l) x z := by
  refine ⟨one_le_mul_of_one_le_of_one_le h.one_le h'.one_le, h.nonneg, ?_, ?_⟩
  · calc
      x ≤ k * y := h.left
      _ ≤ k * (l * z) := mul_le_mul_of_nonneg_left h'.left h.factor_nonneg
      _ = (k * l) * z := by rw [mul_assoc]
  · calc
      z ≤ l * y := h'.right
      _ ≤ l * (k * x) := mul_le_mul_of_nonneg_left h.right h'.factor_nonneg
      _ = (k * l) * x := by ac_rfl

theorem eq_zero_iff (h : FactorBounds k x y) : x = 0 ↔ y = 0 := by
  constructor
  · intro hx
    exact le_antisymm (by simpa [hx] using h.right) h.nonneg_right
  · intro hy
    exact le_antisymm (by simpa [hy] using h.left) h.nonneg

/-- Adding two quantities with a common approximation factor preserves that factor. -/
theorem add (h : FactorBounds k x y) (h' : FactorBounds k u v) :
    FactorBounds k (x + u) (y + v) := by
  refine ⟨h.one_le, add_nonneg h.nonneg h'.nonneg, ?_, ?_⟩
  · rw [mul_add]
    exact add_le_add h.left h'.left
  · rw [mul_add]
    exact add_le_add h.right h'.right

/-- A common factor for every summand also bounds the sums. -/
theorem sum {ι : Type*} (s : Finset ι) {f g : ι → R} (hk : 1 ≤ k)
    (h : ∀ i ∈ s, FactorBounds k (f i) (g i)) :
    FactorBounds k (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  refine ⟨hk, Finset.sum_nonneg (fun i hi ↦ (h i hi).nonneg), ?_, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi ↦ (h i hi).left)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi ↦ (h i hi).right)

/-- The approximation factors for a product multiply. -/
theorem mul (h : FactorBounds k x y) (h' : FactorBounds l u v) :
    FactorBounds (k * l) (x * u) (y * v) := by
  refine ⟨one_le_mul_of_one_le_of_one_le h.one_le h'.one_le, mul_nonneg h.nonneg h'.nonneg, ?_, ?_⟩
  · calc
      x * u ≤ (k * y) * (l * v) :=
        mul_le_mul h.left h'.left h'.nonneg (mul_nonneg h.factor_nonneg h.nonneg_right)
      _ = (k * l) * (y * v) := by ac_rfl
  · calc
      y * v ≤ (k * x) * (l * u) :=
        mul_le_mul h.right h'.right h'.nonneg_right (mul_nonneg h.factor_nonneg h.nonneg)
      _ = (k * l) * (x * u) := by ac_rfl

/-- Reciprocation preserves the factor, with the field convention `0⁻¹ = 0`. -/
theorem inv (h : FactorBounds k x y) : FactorBounds k x⁻¹ y⁻¹ := by
  by_cases hx : x = 0
  · have hy := h.eq_zero_iff.mp hx
    simpa [hx, hy] using (FactorBounds.refl h.one_le (le_refl (0 : R)))
  · have hxpos : 0 < x := lt_of_le_of_ne h.nonneg (Ne.symm hx)
    have hypos : 0 < y := lt_of_le_of_ne h.nonneg_right (by
      intro hy
      exact hx (h.eq_zero_iff.mpr hy.symm))
    have hl : 1 / x ≤ k / y := (div_le_div_iff₀ hxpos hypos).mpr (by
      simpa using h.right)
    have hr : 1 / y ≤ k / x := (div_le_div_iff₀ hypos hxpos).mpr (by
      simpa using h.left)
    exact ⟨h.one_le, inv_nonneg.mpr h.nonneg,
      by simpa only [one_div, div_eq_mul_inv, one_mul] using hl,
      by simpa only [one_div, div_eq_mul_inv, one_mul] using hr⟩

/-- Quotients multiply their approximation factors, including zero denominators. -/
theorem div (h : FactorBounds k x y) (h' : FactorBounds l u v) :
    FactorBounds (k * l) (x / u) (y / v) := by
  simpa only [div_eq_mul_inv] using h.mul h'.inv

/-- Exact agreement has factor one. -/
theorem exact (hx : 0 ≤ x) : FactorBounds 1 x x := refl le_rfl hx

/-- A product comparison between estimates certifies the order of the underlying
quantities, even when either estimate is zero. -/
theorem le_of_mul_le (h : FactorBounds k x y) (h' : FactorBounds l u v)
    (hcomp : (k * l) * y ≤ v) : x ≤ u := by
  apply le_of_mul_le_mul_left _ h'.factor_pos
  calc
    l * x ≤ l * (k * y) := mul_le_mul_of_nonneg_left h.left h'.factor_nonneg
    _ = (k * l) * y := by ac_rfl
    _ ≤ v := hcomp
    _ ≤ l * u := h'.right

/-- If the lower bound on a nonnegative quantity is positive, rounding upward
adds at most the reciprocal of that lower bound to its factor. -/
theorem roundUp (a d : Nat) (hd : 0 < d) {b : R} (hb : 0 < b)
    (hlower : b ≤ (a : R) / (d : R)) :
    FactorBounds (1 + 1 / b) (a / (d : R)) (Grid.roundUp a d : R) := by
  have hdR : 0 < (d : R) := Nat.cast_pos.mpr hd
  have hx : 0 ≤ (a : R) / (d : R) := div_nonneg (Nat.cast_nonneg _) hdR.le
  have hk : (1 : R) ≤ 1 + 1 / b := le_add_of_nonneg_right (by positivity)
  have hcover : (a : R) / (d : R) ≤ (Grid.roundUp a d : R) :=
    (div_le_iff₀ hdR).mpr (by exact_mod_cast Grid.le_roundUp_mul a d hd)
  have hstep : (Grid.roundUp a d : R) ≤ (a : R) / (d : R) + 1 := by
    simpa only [mul_one] using Grid.cast_roundUp_mul_le hx (zero_le_one : (0 : R) ≤ 1) (by
      rw [mul_one, mul_comm]
      exact (div_mul_cancel₀ (a : R) hdR.ne').ge)
  refine ⟨hk, hx, hcover.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hk), ?_⟩
  have herr : (1 : R) ≤ (1 / b) * ((a : R) / (d : R)) := by
    rw [one_div, ← div_eq_inv_mul]
    exact (le_div_iff₀ hb).mpr (by simpa using hlower)
  calc
    _ ≤ (a : R) / (d : R) + 1 := hstep
    _ ≤ (a : R) / (d : R) + (1 / b) * ((a : R) / (d : R)) := add_le_add_right herr _
    _ = _ := by ring

/-- Rounding downward has factor `1 + 1/b` when the scaled input is
at least `b + 1`. -/
theorem roundDown (a d : Nat) (hd : 0 < d) {b : R} (hb : 0 < b)
    (hlower : b + 1 ≤ (a : R) / (d : R)) :
    FactorBounds (1 + 1 / b) (a / (d : R)) ((a / d : Nat) : R) := by
  have hdR : 0 < (d : R) := Nat.cast_pos.mpr hd
  have hx : 0 ≤ (a : R) / (d : R) := div_nonneg (Nat.cast_nonneg _) hdR.le
  have hk : (1 : R) ≤ 1 + 1 / b := le_add_of_nonneg_right (by positivity)
  have hcover : ((a / d : Nat) : R) ≤ (a : R) / (d : R) :=
    (le_div_iff₀ hdR).mpr (by exact_mod_cast Nat.div_mul_le_self a d)
  have hstep : (a : R) / (d : R) ≤ ((a / d : Nat) : R) + 1 := by
    apply (div_le_iff₀ hdR).mpr
    rw [add_mul, one_mul]
    exact_mod_cast (show a ≤ a / d * d + d by
      have h := Nat.mod_add_div a d
      have hm := Nat.mod_lt a hd
      rw [Nat.mul_comm d] at h
      omega)
  have hq : b ≤ ((a / d : Nat) : R) := by linarith
  have herr : (1 : R) ≤ (1 / b) * ((a / d : Nat) : R) := by
    rw [one_div, ← div_eq_inv_mul]
    exact (le_div_iff₀ hb).mpr (by simpa using hq)
  refine ⟨hk, hx, ?_, hcover.trans (le_mul_of_one_le_left hx hk)⟩
  calc
    _ ≤ ((a / d : Nat) : R) + 1 := hstep
    _ ≤ ((a / d : Nat) : R) + (1 / b) * ((a / d : Nat) : R) := add_le_add_right herr _
    _ = _ := by ring

end FactorBounds
end Engine
