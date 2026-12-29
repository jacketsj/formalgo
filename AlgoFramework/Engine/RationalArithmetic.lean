import Engine.RationalReduction

/-! Intermediate rational arithmetic uses cross multiplication of the
natural numerator and denominator fields, followed by canonical
reduction. The same formulas implement exact arithmetic on the rational
domain, including division by zero with Lean's total field convention. -/

namespace Engine.RationalWords
open Engine.FixedGrid

abbrev BinInput := Words × Words

def addRaw (x : BinInput) : Words :=
  (FixedGrid.add (scale x.2.2 x.1.1) (scale x.1.2 x.2.1), x.1.2 * x.2.2)
def subRaw (x : BinInput) : Words := SignedRatio.sub x.1 x.2
def mulRaw (x : BinInput) : Words := SignedRatio.mul x.1 x.2

def divRaw (x : BinInput) : Words :=
  let b := FixedGrid.normalize x.2.1
  let p := scale x.2.2 x.1.1
  (if b.2 = 0 then p else negate p, x.1.2 * magnitude b)

def absRaw (x : Words) : Words := ((magnitude (FixedGrid.normalize x.1), 0), x.2)

def add (x : BinInput) : Words := reduce (addRaw x)
def sub (x : BinInput) : Words := reduce (subRaw x)
def mul (x : BinInput) : Words := reduce (mulRaw x)
def div (x : BinInput) : Words := reduce (divRaw x)
def abs (x : Words) : Words := reduce (absRaw x)
def le (x : BinInput) : Bool := FixedGrid.le (scale x.2.2 x.1.1) (scale x.1.2 x.2.1)

theorem model_decode (x : Words) : (decode x : ℝ) = SignedRatio.model x := by
  rw [decode_eq, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, SignedRatio.model, raw_eq_signed]

private theorem decode_of_model {x : Words} {r : ℚ}
    (h : SignedRatio.model x = (r : ℝ)) : decode x = r :=
  Rat.cast_injective (α := ℝ) ((model_decode x).trans h)

theorem model_addRaw (x : BinInput) (ha : SignedRatio.valid x.1) (hb : SignedRatio.valid x.2) :
    SignedRatio.model (addRaw x) = SignedRatio.model x.1 + SignedRatio.model x.2 := by
  unfold SignedRatio.valid at ha hb
  unfold addRaw SignedRatio.model
  rw [raw_add, raw_scale, raw_scale, Nat.cast_mul]
  have h₁ : (x.1.2 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have h₂ : (x.2.2 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  field_simp

theorem model_divRaw (x : BinInput) (ha : SignedRatio.valid x.1) (hb : SignedRatio.valid x.2) :
    SignedRatio.model (divRaw x) = SignedRatio.model x.1 / SignedRatio.model x.2 := by
  unfold SignedRatio.valid at ha hb
  unfold divRaw SignedRatio.model
  let b := FixedGrid.normalize x.2.1
  have hr : raw b = raw x.2.1 := raw_normalize _
  have hc : canonical b := normalize_canonical _
  change raw (if b.2 = 0 then scale x.2.2 x.1.1 else negate (scale x.2.2 x.1.1)) /
    ((x.1.2 * magnitude b : Nat) : ℝ) = (raw x.1.1 / x.1.2) / (raw x.2.1 / x.2.2)
  rw [Nat.cast_mul, ← hr]
  have hD : (x.1.2 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have hE : (x.2.2 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  by_cases hz : b.2 = 0
  · rw [if_pos hz, raw_scale]
    have hm : (magnitude b : ℝ) = raw b := by simp [magnitude, raw, hz]
    rw [hm]
    by_cases hraw : raw b = 0
    · simp [hraw]
    · field_simp
  · rw [if_neg hz, raw_negate, raw_scale]
    have hp : b.1 = 0 := hc.resolve_right hz
    have hm : (magnitude b : ℝ) = -raw b := by simp [magnitude, raw, hp]
    rw [hm]
    have hraw : raw b ≠ 0 := by simp [raw, hp, hz]
    field_simp

theorem model_absRaw (x : Words) : SignedRatio.model (absRaw x) = |SignedRatio.model x| := by
  unfold absRaw SignedRatio.model
  change raw (magnitude (FixedGrid.normalize x.1), 0) / x.2 = |raw x.1 / x.2|
  rw [show raw (magnitude (FixedGrid.normalize x.1), 0) = magnitude (FixedGrid.normalize x.1) by
    simp [raw], magnitude_eq_abs _ (normalize_canonical _), raw_normalize, abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (x.2 : ℝ))]

theorem add_encode (a b : ℚ) : add (encode a, encode b) = encode (a + b) := by
  rw [add, reduce_eq, decode_of_model (r := a+b)]
  rw [model_addRaw (encode a, encode b) (encode_den_pos a) (encode_den_pos b)]
  simp [model_encode]

theorem sub_encode (a b : ℚ) : sub (encode a, encode b) = encode (a - b) := by
  rw [sub, reduce_eq, decode_of_model (r := a-b)]
  rw [subRaw, SignedRatio.model_sub (encode_den_pos a) (encode_den_pos b)]
  simp [model_encode]

theorem mul_encode (a b : ℚ) : mul (encode a, encode b) = encode (a * b) := by
  rw [mul, reduce_eq, decode_of_model (r := a*b)]
  rw [mulRaw, SignedRatio.model_mul]
  simp [model_encode]

theorem div_encode (a b : ℚ) : div (encode a, encode b) = encode (a / b) := by
  rw [div, reduce_eq, decode_of_model (r := a/b)]
  rw [model_divRaw (encode a, encode b) (encode_den_pos a) (encode_den_pos b)]
  simp [model_encode]

theorem abs_encode (a : ℚ) : abs (encode a) = encode |a| := by
  rw [abs, reduce_eq, decode_of_model (r := |a|)]
  rw [model_absRaw, model_encode, Rat.cast_abs]

theorem le_encode (a b : ℚ) : le (encode a, encode b) = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  unfold le FixedGrid.le
  simp only [decide_eq_true_eq]
  have hD : 0 < ((encode a).2 : ℝ) := by exact_mod_cast encode_den_pos a
  have hE : 0 < ((encode b).2 : ℝ) := by exact_mod_cast encode_den_pos b
  have h₁ := model_encode a
  have h₂ := model_encode b
  unfold SignedRatio.model at h₁ h₂
  rw [← Rat.cast_le (K := ℝ), ← h₁, ← h₂, div_le_div_iff₀ hD hE]
  have hg : raw (scale (encode b).2 (encode a).1) ≤ raw (scale (encode a).2 (encode b).1) ↔
      (raw (encode a).1 * (encode b).2) ≤ (raw (encode b).1 * (encode a).2) := by
    rw [raw_scale, raw_scale, mul_comm ((encode b).2 : ℝ), mul_comm ((encode a).2 : ℝ)]
  rw [← hg]
  simp only [raw]
  have hr := (show ∀ a b c d : Nat, (a+d ≤ b+c) ↔ ((a:ℝ)-b ≤ (c:ℝ)-d) from by
    intro a b c d
    rw [sub_le_sub_iff, ← Nat.cast_add, ← Nat.cast_add]
    rw [Nat.add_comm c b]
    exact_mod_cast Iff.rfl)
  exact hr _ _ _ _

end Engine.RationalWords
