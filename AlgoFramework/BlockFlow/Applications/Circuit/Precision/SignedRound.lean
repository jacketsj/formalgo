import BlockFlow.Applications.Circuit.Precision.Floating

/-! Signed significant-bit rounding composes multiplicative
absolute error bounds even for zero or cancelling derivatives.
This also accounts for conversion of a signed grid adjoint to
significant bits before the final scaling.
-/
namespace BlockFlow.Applications.Circuit.Precision

def SignedRel (e x y : ℝ) : Prop := |y-x| ≤ e*|x|

namespace SignedRel

theorem abs_bound {e x y : ℝ} (h : SignedRel e x y) : |y| ≤ (1+e)*|x| := by
  calc
    |y| = |x+(y-x)| := by ring_nf
    _ ≤ |x|+|y-x| := abs_add_le _ _
    _ ≤ _ := by unfold SignedRel at h; nlinarith only [h]

theorem trans {e f x y z : ℝ} (h : SignedRel e x y) (h' : SignedRel f y z)
    (hf : 0 ≤ f) : SignedRel (e+f+e*f) x z := by
  have hb := h.abs_bound
  unfold SignedRel at h h' ⊢
  calc
    |z-x| ≤ |z-y|+|y-x| := abs_sub_le _ _ _
    _ ≤ f*|y|+e*|x| := add_le_add h' h
    _ ≤ f*((1+e)*|x|)+e*|x| := add_le_add (mul_le_mul_of_nonneg_left hb hf) le_rfl
    _ = _ := by ring

theorem mul_left {e x y : ℝ} (h : SignedRel e x y) (a : ℝ) :
    SignedRel e (a*x) (a*y) := by
  unfold SignedRel at h ⊢
  rw [← mul_sub,abs_mul,abs_mul]
  have h' := mul_le_mul_of_nonneg_left h (abs_nonneg a)
  nlinarith only [h']

theorem div_right {e x y : ℝ} (h : SignedRel e x y) (a : ℝ) :
    SignedRel e (x/a) (y/a) := by
  unfold SignedRel at h ⊢
  rw [← sub_div,abs_div,abs_div]
  have h' := div_le_div_of_nonneg_right h (abs_nonneg a)
  simpa only [mul_div_assoc] using h'

end SignedRel

noncomputable def signedRound (b : Nat) (x : ℝ) : ℝ :=
  if 0 ≤ x then floatingRound b x else -floatingRound b (-x)

theorem signed_rounds (b : Nat) (x : ℝ) :
    SignedRel (1/(scale b : ℝ)) x (signedRound b x) := by
  by_cases hx : 0 ≤ x
  · have h := floating_error b x hx
    unfold SignedRel signedRound
    rw [if_pos hx,abs_of_nonpos (sub_nonpos.mpr h.2.1),neg_sub,abs_of_nonneg hx]
    simpa [div_eq_mul_inv,mul_comm] using h.2.2
  · have h := floating_error b (-x) (by linarith)
    unfold SignedRel signedRound
    rw [if_neg hx,abs_of_nonneg (by linarith [h.2.1]),abs_of_neg (lt_of_not_ge hx)]
    calc
      _ = -x-floatingRound b (-x) := by ring
      _ ≤ (-x)/(scale b : ℝ) := h.2.2
      _ = _ := by ring

noncomputable def rescale (b : Nat) (Y T X : ℝ) : ℝ :=
  signedRound b (signedRound b (Y*signedRound b T)/X)

/-- Converting the adjoint to significant bits and then rounding
the product and quotient incurs at most seven mantissa units of
relative error in the final signed value. -/
theorem rescale_rounds (b : Nat) (Y T X : ℝ) :
    SignedRel (7/(scale b : ℝ)) (Y*T/X) (rescale b Y T X) := by
  let u := (1 : ℝ)/(scale b : ℝ)
  have hu : 0 ≤ u := by dsimp [u,scale]; positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    have hS : (1 : ℝ) ≤ scale b := by exact_mod_cast (show 1 ≤ scale b from Nat.one_le_two_pow)
    exact (div_le_one (by unfold scale; positivity)).mpr hS
  have h1 := (signed_rounds b T).mul_left Y
  have h2 := h1.trans (signed_rounds b (Y*signedRound b T)) hu
  have h3 := h2.div_right X
  have h4 := h3.trans (signed_rounds b (signedRound b (Y*signedRound b T)/X)) hu
  have hpoly : u+u+u*u+u+(u+u+u*u)*u ≤ 7*u := by
    have hsq : u*u ≤ u := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu1)]
    have hc := mul_le_mul_of_nonneg_right hsq hu
    nlinarith only [hsq,hc]
  have hp : u+u+u*u+u+(u+u+u*u)*u ≤ 7/(scale b : ℝ) := by
    rw [show (7 : ℝ)/(scale b : ℝ) = 7*u by dsimp [u]; ring]
    exact hpoly
  unfold rescale SignedRel
  unfold SignedRel at h4
  exact h4.trans (mul_le_mul_of_nonneg_right hp (abs_nonneg _))

end BlockFlow.Applications.Circuit.Precision
