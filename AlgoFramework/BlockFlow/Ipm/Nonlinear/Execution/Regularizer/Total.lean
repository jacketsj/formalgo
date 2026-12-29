import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.PublicLimit
import BlockFlow.Ipm.Nonlinear.Execution.Total

/-! # Total field-operation allowance

Substituting the bounded exact regularizer evaluator multiplies
the unit-priced driver allowance by a fee quadratic in the public
logarithm. The leading problem-size and accuracy factors remain
those of the existing driver bound. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Regularizer

open Gen Driver Sparse.Bounds

theorem fee_quadratic (f : Nat) : fee f ≤ 10*(f+2)^2 := by
  unfold fee positiveFee
  nlinarith

variable {I : BlockInstance}

/-- The field implementation's public fee is quadratic in the
scale logarithm with a coefficient depending only on a. -/
theorem publicFee_le (d : Problem I) (a : Nat) :
    fee (publicFuel d a) ≤ 10*(cutDegree a+34)^2*(scaleBits d.R+1)^2 := by
  have h : publicFuel d a+2 ≤ (cutDegree a+34)*(scaleBits d.R+1) := by
    unfold publicFuel
    nlinarith
  calc
    _ ≤ 10*(publicFuel d a+2)^2 := fee_quadratic _
    _ ≤ 10*((cutDegree a+34)*(scaleBits d.R+1))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    _ = _ := by ring

-- Sketch: Multiply the existing complete driver allowance by the
-- public regularizer coefficient, absorbing exactly two logarithmic
-- powers and leaving all other size factors intact.
theorem totalFee_le (a : Nat) :
    ∃ C : ℝ, 0 < C ∧ ∃ p : Nat, ∀ {I : BlockInstance} (d : Problem I) (T : Nat),
      ((Execution.totalFee d a T * fee (publicFuel d a) : Nat) : ℝ) ≤
        C * (mass I T:ℝ) * (d.L / Real.sqrt d.ε) *
          ((Tape.blockExponent I:ℝ)+1) * ((scaleBits d.R:ℝ)+1)^p := by
  obtain ⟨C,hC,p,hp⟩ := Execution.totalFee_le a
  let D : Nat := 10*(cutDegree a+34)^2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨C*(D:ℝ),by positivity,p+2,?_⟩
  intro I d T
  let E : ℝ := (scaleBits d.R:ℝ)+1
  have hf : (fee (publicFuel d a):ℝ) ≤ (D:ℝ)*E^2 := by
    unfold D E
    exact_mod_cast publicFee_le d a
  have ht := hp d T
  change (Execution.totalFee d a T:ℝ) ≤
    C*(mass I T:ℝ)*(d.L/Real.sqrt d.ε)*((Tape.blockExponent I:ℝ)+1)*E^p at ht
  rw [Nat.cast_mul]
  calc
    _ ≤ (C*(mass I T:ℝ)*(d.L/Real.sqrt d.ε)*((Tape.blockExponent I:ℝ)+1)*E^p)*
        ((D:ℝ)*E^2) :=
      mul_le_mul ht hf (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ht)
    _ = _ := by change _ = (C*(D:ℝ))*_ * _ * _ * E^(p+2); rw [pow_add]; ring

end BlockFlow.Ipm.Nonlinear.Execution.Regularizer
