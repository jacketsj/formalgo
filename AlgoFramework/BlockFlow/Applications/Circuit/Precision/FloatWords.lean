import BlockFlow.Applications.Circuit.Precision.Grid
import Engine.FixedGridInteger
import Engine.Library.CappedPower

/-! # Natural word layout for significant-bit scalars

The exponent is a signed integer represented by two natural words.
The mantissa is a natural word. This separated representation
never expands a large positive or negative exponent into a giant
numerator or denominator. The normalization helper performs one
natural quotient, within the checked software division interface.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine.FixedGrid

abbrev Words := Parts × Nat
abbrev Input := Nat × Words × Words
abbrev QuotientRequest := (Nat × Nat) × Parts

def model (w : Words) : Float := ⟨integer w.1,w.2⟩

noncomputable def real (b : Nat) (w : Words) : ℝ := decode b (model w)

def pack (f : Float) : Words := (integerParts f.exp,f.mantissa)

theorem model_pack (f : Float) : model (pack f) = f := by
  cases f; simp [model,pack,integer_integerParts]

def Positive (b : Nat) (w : Words) : Prop :=
  scale b ≤ w.2 ∧ w.2 < 2*scale b

def Valid (b : Nat) (w : Words) : Prop := w.2 = 0 ∨ Positive b w

theorem real_zero (b : Nat) {w : Words} (h : w.2 = 0) : real b w = 0 := by
  simp [real,decode,model,h]

theorem real_pos (b : Nat) {w : Words} (h : Positive b w) : 0 < real b w := by
  have hm : 0 < w.2 := (show 0 < scale b by unfold scale; positivity).trans_le h.1
  unfold real decode model
  unfold scale
  positivity

def finish (x : QuotientRequest) : Words := (x.2,x.1.1/x.1.2)

def zeroRequest : QuotientRequest := ((0,1),(0,0))

theorem finish_zero (b : Nat) : real b (finish zeroRequest) = 0 := by
  exact real_zero b rfl

theorem exponent_unique (x : ℝ) (e : Int)
    (hlo : (2 : ℝ)^e ≤ x) (hhi : x < (2 : ℝ)^(e+1)) : exponent x = e := by
  have hx : 0 < x := (zpow_pos (by norm_num) _).trans_le hlo
  obtain ⟨hl,hu⟩ := exponent_range x hx
  by_contra h
  rcases lt_or_gt_of_ne h with he | he
  · have he1 : exponent x+1 ≤ e := by omega
    exact (not_lt_of_ge ((zpow_le_zpow_right₀ (by norm_num) he1).trans hlo)) hu
  · have he1 : e+1 ≤ exponent x := by omega
    exact (not_lt_of_ge ((zpow_le_zpow_right₀ (by norm_num) he1).trans hl)) hhi

-- Sketch: If a candidate exponent normalizes the exact scalar,
-- the natural quotient of its scaled rational mantissa is exactly
-- the significant-bit encoding. The exponent is determined by
-- the adjacent-power interval.
theorem finish_correct (b : Nat) (N D : Nat) (e : Parts) (x : ℝ)
    (hD : 0 < D) (hx : x = ((N : ℝ)/D)/(scale b : ℝ)*(2:ℝ)^integer e)
    (hlo : (scale b : ℝ) ≤ (N : ℝ)/D)
    (hhi : (N : ℝ)/D < 2*(scale b : ℝ)) :
    real b (finish ((N,D),e)) = floatingRound b x ∧ Positive b (finish ((N,D),e)) := by
  have hS : 0 < (scale b : ℝ) := by unfold scale; positivity
  have hpow : 0 < (2 : ℝ)^integer e := by positivity
  have hxl : (2 : ℝ)^integer e ≤ x := by
    rw [hx]
    have h : (1 : ℝ) ≤ (N : ℝ)/D/(scale b : ℝ) := (le_div_iff₀ hS).mpr (by simpa using hlo)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h hpow.le
  have hxu : x < (2 : ℝ)^(integer e+1) := by
    rw [hx,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]
    have h := (div_lt_iff₀ hS).mpr hhi
    simpa only [mul_comm (2:ℝ)] using mul_lt_mul_of_pos_right h hpow
  have he := exponent_unique x (integer e) hxl hxu
  have hpos := hpow.trans_le hxl
  have hmant : (scale b : ℝ)*(x/(2:ℝ)^integer e) = (N : ℝ)/D := by
    rw [hx]
    field_simp [hS.ne',hpow.ne']
  have hfloor : ⌊(N : ℝ)/D⌋₊ = N/D := by
    have h := Engine.NatFraction.scaleFloor_model 1 (N,D)
    simpa [Engine.NatFraction.scaleFloor,Engine.NatFraction.model] using h.symm
  have hopen : encode b x = ⟨integer e,N/D⟩ := by
    simp only [encode,not_le.mpr hpos,if_false,he,hmant,hfloor]
  refine ⟨by simp [real,floatingRound,hopen,finish,model],?_⟩
  simpa only [Positive,finish,hopen] using encode_bounds b x hpos

theorem round_real (b : Nat) (w : Words) (hv : Valid b w) :
    floatingRound b (real b w) = real b w := by
  rcases hv with hz | hp
  · rw [real_zero b hz]
    simp [floatingRound,encode,decode]
  · have h := finish_correct b w.2 1 w.1 (real b w) (by decide)
      (by simp [real,model,decode]) (by simpa using (show (scale b : ℝ) ≤ w.2 by exact_mod_cast hp.1))
      (by simpa using (show (w.2 : ℝ) < 2*(scale b : ℝ) by exact_mod_cast hp.2))
    simpa [finish] using h.1.symm

end BlockFlow.Applications.Circuit.Precision.FloatWords
