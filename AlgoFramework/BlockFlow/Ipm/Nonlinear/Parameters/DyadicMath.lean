import BlockFlow.Gen.Dyadic

/-! # Dyadic scale and square-root enclosure

All numerical choices below reduce to a ceiling dyadic exponent.
An upper square-root bound within a factor two suffices for the
refinement parameter contract. Inverting the input handles very small
positive arguments without changing the logarithmic search.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open BlockFlow.Gen

-- Sketch: The ceiling logarithm and the natural ceiling each
-- have their defining comparison equivalence.
theorem scaleBits_le_iff (x : ℝ) (j : Nat) :
    scaleBits x ≤ j ↔ x ≤ (2 : ℝ)^j := by
  unfold scaleBits
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.ceil_le]
  norm_cast

/-- Upper dyadic root enclosure for arguments at least one. -/
noncomputable def sqrtLarge (x : ℝ) : ℝ := 2 ^ ((scaleBits x+1)/2)

/-- Upper dyadic root enclosure of a positive real. -/
noncomputable def sqrtUpper (x : ℝ) : ℝ :=
  if 1 ≤ x then sqrtLarge x else 2 / sqrtLarge x⁻¹

-- Sketch: Squaring the selected power gives an exponent at least
-- the minimal ceiling exponent. Its previous power squared has
-- strictly smaller exponent, except when the selected root is one.
theorem sqrtLarge_bounds {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt x ≤ sqrtLarge x ∧ sqrtLarge x ≤ 2*Real.sqrt x := by
  let l := scaleBits x
  let j := (l+1)/2
  have hl : l ≤ 2*j := by dsimp [j]; omega
  have hp : x ≤ (2:ℝ) ^ (2*j) := (scaleBits_le_iff x _).mp hl
  rw [Nat.mul_comm, pow_mul] at hp
  have hu := Real.sqrt_le_sqrt hp
  rw [Real.sqrt_sq (by positivity)] at hu
  change Real.sqrt x ≤ (2:ℝ)^j ∧ (2:ℝ)^j ≤ 2*Real.sqrt x
  refine ⟨hu,?_⟩
  by_cases hz : j=0
  · rw [hz,pow_zero]
    have hr := Real.sqrt_le_sqrt hx
    rw [Real.sqrt_one] at hr
    linarith
  · have hj : 2*(j-1)<l := by dsimp [j] at hz ⊢; omega
    have hs : (2:ℝ)^(2*(j-1)) < x :=
      lt_of_not_ge (fun h=>(not_le_of_gt hj) ((scaleBits_le_iff x _).mpr h))
    rw [Nat.mul_comm,pow_mul] at hs
    have hprev : (2:ℝ)^(j-1) ≤ Real.sqrt x := by
      have ht := Real.sqrt_le_sqrt hs.le
      simpa only [Real.sqrt_sq (by positivity : 0 ≤ (2:ℝ)^(j-1))] using ht
    have heq : (2:ℝ)^j=(2:ℝ)^(j-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ j)]
    rw [heq]
    linarith

-- Sketch: Invert the enclosure for the reciprocal. The extra
-- factor two switches its lower endpoint into an upper endpoint.
theorem sqrtUpper_bounds {x : ℝ} (hx : 0 < x) :
    Real.sqrt x ≤ sqrtUpper x ∧ sqrtUpper x ≤ 2*Real.sqrt x := by
  unfold sqrtUpper
  split
  · exact sqrtLarge_bounds ‹_›
  · rename_i h
    have hi : 1 ≤ x⁻¹ := (one_le_inv₀ hx).mpr (le_of_lt (lt_of_not_ge h))
    obtain ⟨hl,hu⟩ := sqrtLarge_bounds hi
    rw [Real.sqrt_inv] at hl hu
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hv : 0 < sqrtLarge x⁻¹ := by unfold sqrtLarge; positivity
    rw [le_div_iff₀ hv,div_le_iff₀ hv]
    constructor
    · have h := mul_le_mul_of_nonneg_left hu hs.le
      simpa [mul_assoc, mul_left_comm, hs.ne'] using h
    · have h := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*Real.sqrt x by positivity)
      simpa [mul_assoc, hs.ne'] using h

end BlockFlow.Ipm.Nonlinear.Parameters
