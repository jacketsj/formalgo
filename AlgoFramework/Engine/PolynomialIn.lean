import Engine.ServiceSize
import Mathlib.Tactic.Ring

/-!
# Natural-valued polynomial resource envelopes

The degree and leading bound are uniform over the input family.
Adding one to the scale allows the empty input and exponent zero.
-/

namespace Engine

namespace PolynomialIn

variable {X : Type} {size f g : X → ℕ}

-- Sketch: A constant uses exponent zero.
theorem const (size : X → ℕ) (b : ℕ) : PolynomialIn size (fun _ => b) :=
  ⟨b, 0, by simp⟩

-- Sketch: Take unit slope in the increased size.
theorem identity (size : X → ℕ) : PolynomialIn size size :=
  ⟨1, 1, by simp⟩

-- Sketch: Enlarge both summands to the larger exponent.
theorem add (hf : PolynomialIn size f) (hg : PolynomialIn size g) :
    PolynomialIn size (fun x => f x + g x) := by
  obtain ⟨A, a, ha⟩ := hf.bound
  obtain ⟨B, b, hb⟩ := hg.bound
  refine ⟨A + B, max a b, fun x => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((ha x).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))))
    ((hb x).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))))

-- Sketch: Factor the two powers of the common scale.
theorem mul (hf : PolynomialIn size f) (hg : PolynomialIn size g) :
    PolynomialIn size (fun x => f x * g x) := by
  obtain ⟨A, a, ha⟩ := hf.bound
  obtain ⟨B, b, hb⟩ := hg.bound
  refine ⟨A * B, a + b, fun x => (Nat.mul_le_mul (ha x) (hb x)).trans ?_⟩
  rw [pow_add]
  exact le_of_eq (by ring)

-- Sketch: Raising the bound multiplies its degree by the exponent.
theorem pow (hf : PolynomialIn size f) (e : ℕ) :
    PolynomialIn size (fun x => f x ^ e) := by
  obtain ⟨C, d, h⟩ := hf.bound
  refine ⟨C ^ e, d * e, fun x => ?_⟩
  rw [pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (h x) e

-- Sketch: Any smaller quantity can use the same coefficients.
theorem mono (hf : PolynomialIn size f) (h : ∀ x, g x ≤ f x) :
    PolynomialIn size g := by
  obtain ⟨C, d, hc⟩ := hf.bound
  exact ⟨C, d, fun x => (h x).trans (hc x)⟩

end PolynomialIn

end Engine
