import BlockFlow.Applications.Circuit.Precision.PublicBound

/-! # A significant-bit representation

A positive scalar is represented by a nonnegative integer mantissa
and a signed base-two exponent. The mantissa has b+1 bits, with the
leading bit at position b. The exponent is kept separately, so its
value may be much larger than the bit length of the mantissa. This
is the mathematical rounding map; a finite arithmetic kernel can
realize it without computing real logarithms.
-/
namespace BlockFlow.Applications.Circuit.Precision

structure Float where
  exp : Int
  mantissa : Nat

def scale (b : Nat) : Nat := 2^b

noncomputable def exponent (x : ℝ) : Int := ⌊Real.log x/Real.log 2⌋

theorem exponent_range (x : ℝ) (hx : 0 < x) :
    (2 : ℝ)^exponent x ≤ x ∧ x < (2 : ℝ)^(exponent x+1) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(Real.zpow_le_iff_le_log (x := (2 : ℝ)) (y := x) (n := exponent x) (by norm_num) hx).mpr ?_,
    (Real.lt_zpow_iff_log_lt (y := (2 : ℝ)) (n := exponent x+1) hx (by norm_num)).mpr ?_⟩
  · exact (le_div_iff₀ hlog).mp (Int.floor_le _)
  · push_cast
    exact (div_lt_iff₀ hlog).mp (Int.lt_floor_add_one _)

theorem exponent_abs (x B : ℝ) (hx : |Real.log x| ≤ B) :
    |(exponent x : ℝ)| ≤ B/Real.log 2+1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he1 : (exponent x : ℝ) ≤ Real.log x/Real.log 2 := Int.floor_le _
  have he2 : Real.log x/Real.log 2 < (exponent x : ℝ)+1 := Int.lt_floor_add_one _
  have hl := div_le_div_of_nonneg_right (abs_le.mp hx).1 hlog.le
  have hu := div_le_div_of_nonneg_right (abs_le.mp hx).2 hlog.le
  rw [neg_div] at hl
  rw [abs_le]
  constructor <;> linarith

noncomputable def encode (b : Nat) (x : ℝ) : Float :=
  if x ≤ 0 then ⟨0,0⟩ else
    let e := exponent x
    ⟨e,⌊(scale b : ℝ)*(x/(2:ℝ)^e)⌋₊⟩

noncomputable def decode (b : Nat) (f : Float) : ℝ :=
  (f.mantissa : ℝ)/(scale b : ℝ)*(2:ℝ)^f.exp

noncomputable def floatingRound (b : Nat) (x : ℝ) : ℝ := decode b (encode b x)

theorem encode_bounds (b : Nat) (x : ℝ) (hx : 0 < x) :
    scale b ≤ (encode b x).mantissa ∧ (encode b x).mantissa < 2*scale b := by
  have h := exponent_range x hx
  have hpow : 0 < (2 : ℝ)^exponent x := by positivity
  have hS : 0 < (scale b : ℝ) := by unfold scale; positivity
  have hlo : 1 ≤ x/(2:ℝ)^exponent x := (le_div_iff₀ hpow).mpr (by simpa using h.1)
  have hhi : x/(2:ℝ)^exponent x < 2 := (div_lt_iff₀ hpow).mpr (by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),zpow_one,mul_comm] at h
    exact h.2)
  simp only [encode,not_le.mpr hx,if_false]
  constructor
  · apply Nat.le_floor
    nlinarith [mul_le_mul_of_nonneg_left hlo hS.le]
  · apply (Nat.floor_lt (by positivity)).mpr
    push_cast
    nlinarith [mul_lt_mul_of_pos_left hhi hS]

-- Sketch: Truncating the normalized mantissa decreases the
-- decoded value by less than one unit at its stored exponent.
-- This unit is at most the original value divided by 2^b.
theorem floating_error (b : Nat) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ floatingRound b x ∧ floatingRound b x ≤ x ∧
      x-floatingRound b x ≤ x/(scale b : ℝ) := by
  by_cases hz : x = 0
  · subst x
    simp [floatingRound,decode,encode]
  have hpos := lt_of_le_of_ne hx (Ne.symm hz)
  have hpow : 0 < (2 : ℝ)^exponent x := by positivity
  have hS : 0 < (scale b : ℝ) := by unfold scale; positivity
  let z := (scale b : ℝ)*(x/(2:ℝ)^exponent x)
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hfloor := Nat.floor_le hz0
  have hceil := Nat.lt_floor_add_one z
  let y := (⌊z⌋₊ : ℝ)/(scale b : ℝ)*(2:ℝ)^exponent x
  have hy : floatingRound b x = y := by simp [floatingRound,decode,encode,not_le.mpr hpos,y,z]
  have hzexpr : z/(scale b : ℝ)*(2:ℝ)^exponent x = x := by
    dsimp [z]
    field_simp [hS.ne',hpow.ne']
  rw [hy]
  refine ⟨by dsimp [y]; positivity,?_,?_⟩
  · rw [← hzexpr]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfloor hS.le) hpow.le
  · have hlocal : x-y < (2:ℝ)^exponent x/(scale b : ℝ) := by
      have hlt := div_lt_div_of_pos_right (show z-(⌊z⌋₊ : ℝ)<1 by linarith) hS
      have hh := mul_lt_mul_of_pos_right hlt hpow
      calc
        x-y = z/(scale b : ℝ)*(2:ℝ)^exponent x-y := congrArg (fun a => a-y) hzexpr.symm
        _ = ((z-(⌊z⌋₊ : ℝ))/(scale b : ℝ))*(2:ℝ)^exponent x := by dsimp [y]; ring
        _ < (1/(scale b : ℝ))*(2:ℝ)^exponent x := hh
        _ = _ := by ring
    exact hlocal.le.trans (div_le_div_of_nonneg_right (exponent_range x hpos).1 hS.le)

theorem exp_neg_two_le_one_sub {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1/2) :
    Real.exp (-2*u) ≤ 1-u := by
  have he : 1+2*u ≤ Real.exp (2*u) := by
    linarith [Real.add_one_le_exp (2*u)]
  have hprod : 1 ≤ (1-u)*(1+2*u) := by
    nlinarith [mul_nonneg hu (show 0 ≤ 1-2*u by linarith)]
  rw [show -2*u = -(2*u) by ring,Real.exp_neg,inv_eq_one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  exact hprod.trans (mul_le_mul_of_nonneg_left he (by linarith))

theorem scale_half (b : Nat) (hb : 1 ≤ b) : (1 : ℝ)/(scale b : ℝ) ≤ 1/2 := by
  have h : (2 : ℝ) ≤ scale b := by
    have hp : (2 : Nat)^1 ≤ 2^b := Nat.pow_le_pow_right (by decide) hb
    exact_mod_cast (show 2 ≤ 2^b by simpa using hp)
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h

theorem floating_rounds (b : Nat) (hb : 1 ≤ b) :
    Rounds (2/(scale b : ℝ)) (floatingRound b) := by
  intro x hx
  let u := (1 : ℝ)/(scale b : ℝ)
  have hu : 0 ≤ u := by dsimp [u,scale]; positivity
  have hle := exp_neg_two_le_one_sub hu (scale_half b hb)
  obtain ⟨hn,hy,herr⟩ := floating_error b x hx
  have hlo : (1-u)*x ≤ floatingRound b x := by
    dsimp [u]
    nlinarith only [herr,show x/(scale b : ℝ) = (1/(scale b : ℝ))*x by ring]
  refine ⟨hx,?_,?_⟩
  · rw [show -(2/(scale b : ℝ)) = -2*u by dsimp [u]; ring]
    exact (mul_le_mul_of_nonneg_right hle hx).trans hlo
  · apply hy.trans
    have hh : 1 ≤ Real.exp (2/(scale b : ℝ)) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by unfold scale; positivity)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hx

end BlockFlow.Applications.Circuit.Precision
