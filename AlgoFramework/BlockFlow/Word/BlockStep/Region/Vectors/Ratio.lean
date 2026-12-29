import BlockFlow.Word.BlockStep.Region.State
import BlockFlow.Word.BlockStep.Region.Vectors.Maps

/-! Unreduced ratio arithmetic for the vector kernels, with its values in `ℚ`
and its bit widths. -/

namespace BlockFlow.Word.BlockStep.Region.Vectors

open Engine Engine.FixedGrid Engine.SignedRatio
open Engine.RationalWords (encode decode)

abbrev Rat2 := SignedRatio.Ratio

/-- The signed value of a pair of parts. -/
def q (p : Parts) : ℚ := (p.1 : ℚ) - p.2

def absP (p : Parts) : ℕ := (p.1 - p.2) + (p.2 - p.1)

theorem decode_q (p : Parts) (d : ℕ) : decode (p, d) = q p / d := by
  rw [RationalWords.decode_eq]
  simp [MachineKit.Signed.domain_decode, q]

theorem decode_q' (a : Rat2) : decode a = q a.1 / a.2 := decode_q a.1 a.2

@[simp] theorem q_zero : q (0, 0) = 0 := by simp [q]
@[simp] theorem q_nat (n : ℕ) : q (n, 0) = n := by simp [q]
@[simp] theorem q_neg (n : ℕ) : q (0, n) = -n := by simp [q]
theorem q_swap (p : Parts) : q (p.2, p.1) = -q p := by simp [q]

theorem q_normalize (p : Parts) : q (FixedGrid.normalize p) = q p := by
  unfold q FixedGrid.normalize
  rcases le_total p.1 p.2 with h | h
  · simp [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
  · simp [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]

theorem q_add (p r : Parts) : q (FixedGrid.add p r) = q p + q r := by
  rw [FixedGrid.add, q_normalize]; simp only [q, Nat.cast_add]; ring

theorem q_sub (p r : Parts) : q (FixedGrid.sub p r) = q p - q r := by
  rw [FixedGrid.sub, q_normalize]; simp only [q, Nat.cast_add]; ring

theorem q_rawMul (p r : Parts) : q (rawMul p r) = q p * q r := by
  rw [rawMul, q_normalize]; simp only [q, Nat.cast_add, Nat.cast_mul]; ring

theorem q_scale (s : ℕ) (p : Parts) : q (FixedGrid.scale s p) = s * q p := by
  simp only [q, FixedGrid.scale, Nat.cast_mul]; ring

theorem q_nonneg_iff (p : Parts) : 0 ≤ q p ↔ p.2 ≤ p.1 := by
  rw [q, sub_nonneg, Nat.cast_le]

theorem q_le_iff (p r : Parts) : FixedGrid.le p r = true ↔ q p ≤ q r := by
  unfold FixedGrid.le q
  rw [decide_eq_true_eq, sub_le_sub_iff]
  have : p.1 + r.2 ≤ p.2 + r.1 ↔ (p.1 : ℚ) + r.2 ≤ (p.2 : ℚ) + r.1 := by exact_mod_cast Iff.rfl
  rw [this, add_comm (p.2 : ℚ)]

theorem absP_cast (p : Parts) : (absP p : ℚ) = |q p| := by
  unfold absP q
  rcases le_total p.1 p.2 with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (by simpa using h)]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by simpa using h)]

theorem absP_sq (p : Parts) : (absP p : ℚ) ^ 2 = q p ^ 2 := by rw [absP_cast, sq_abs]

theorem absP_eq_zero (p : Parts) : absP p = 0 ↔ q p = 0 := by
  rw [← Nat.cast_eq_zero (R := ℚ), absP_cast, abs_eq_zero]

theorem absP_le (p : Parts) : absP p ≤ magnitude p := by unfold absP magnitude; omega

/-! ## Ratios with positive denominators -/

-- The word compiler moves fields, not whole inputs: branches stay componentwise.
def normR (a : Rat2) : Rat2 :=
  ((if a.2 = 0 then 0 else a.1.1, if a.2 = 0 then 0 else a.1.2), if a.2 = 0 then 1 else a.2)

theorem normR_eq (a : Rat2) : normR a = if a.2 = 0 then ((0, 0), 1) else a := by
  unfold normR
  split <;> rfl

theorem decode_normR (a : Rat2) : decode (normR a) = decode a := by
  rw [normR_eq]
  split
  · rename_i h
    rw [decode_q', decode_q' a, h]; simp [q]
  · rfl

theorem normR_pos (a : Rat2) : 0 < (normR a).2 := by
  rw [normR_eq]
  split
  · exact Nat.one_pos
  · exact Nat.pos_of_ne_zero ‹_›

def rAdd (a b : Rat2) : Rat2 :=
  (FixedGrid.add (FixedGrid.scale b.2 a.1) (FixedGrid.scale a.2 b.1), a.2 * b.2)

def rMul (a b : Rat2) : Rat2 := (rawMul a.1 b.1, a.2 * b.2)

def rNeg (a : Rat2) : Rat2 := ((a.1.2, a.1.1), a.2)

/-- The reciprocal, `0` for a zero numerator or denominator. -/
def rInv (a : Rat2) : Rat2 :=
  ((if a.2 = 0 ∨ absP a.1 = 0 then 0 else if a.1.2 ≤ a.1.1 then a.2 else 0,
    if a.2 = 0 ∨ absP a.1 = 0 then 0 else if a.1.2 ≤ a.1.1 then 0 else a.2),
   if a.2 = 0 ∨ absP a.1 = 0 then 1 else absP a.1)

theorem rInv_eq (a : Rat2) : rInv a =
    if a.2 = 0 ∨ absP a.1 = 0 then ((0, 0), 1)
    else if a.1.2 ≤ a.1.1 then ((a.2, 0), absP a.1) else ((0, a.2), absP a.1) := by
  unfold rInv
  by_cases h : a.2 = 0 ∨ absP a.1 = 0
  · simp only [if_pos h]
  · simp only [if_neg h]
    split <;> rfl

theorem rAdd_pos {a b : Rat2} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (rAdd a b).2 := Nat.mul_pos ha hb
theorem rMul_pos {a b : Rat2} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (rMul a b).2 := Nat.mul_pos ha hb
theorem rNeg_pos {a : Rat2} (ha : 0 < a.2) : 0 < (rNeg a).2 := ha

theorem rInv_pos (a : Rat2) : 0 < (rInv a).2 := by
  rw [rInv_eq]
  split
  · exact Nat.one_pos
  · rename_i h
    have := Nat.pos_of_ne_zero (fun h' => h (Or.inr h'))
    split <;> exact this

theorem decode_rAdd {a b : Rat2} (ha : 0 < a.2) (hb : 0 < b.2) :
    decode (rAdd a b) = decode a + decode b := by
  have h1 : (a.2 : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have h2 : (b.2 : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [decode_q', decode_q' a, decode_q' b]
  simp only [rAdd, q_add, q_scale, Nat.cast_mul]
  field_simp

theorem decode_rMul (a b : Rat2) : decode (rMul a b) = decode a * decode b := by
  rw [decode_q', decode_q' a, decode_q' b]
  simp only [rMul, q_rawMul, Nat.cast_mul, div_mul_div_comm]

theorem decode_rNeg (a : Rat2) : decode (rNeg a) = -decode a := by
  rw [decode_q', decode_q' a]; simp only [rNeg, q_swap, neg_div]

theorem decode_rInv (a : Rat2) : decode (rInv a) = (decode a)⁻¹ := by
  rw [decode_q' a, inv_div, decode_q']
  rw [rInv_eq]
  split
  · rename_i h
    rcases h with h | h
    · simp [h]
    · simp [(absP_eq_zero _).1 h]
  · split
    · rename_i h
      have h0 : 0 ≤ q a.1 := (q_nonneg_iff _).2 h
      simp only [q_nat, absP_cast, abs_of_nonneg h0]
    · rename_i h
      have h0 : q a.1 ≤ 0 := le_of_lt (not_le.1 (fun h' => h ((q_nonneg_iff _).1 h')))
      simp only [q_neg, absP_cast, abs_of_nonpos h0, neg_div_neg_eq]

/-! ## Widths -/

theorem fits_normR {a : Rat2} {w : ℕ} (h : Fits a w) : Fits (normR a) w := by
  rw [normR_eq]
  split
  · exact ⟨by simp [magnitude], Nat.one_le_two_pow⟩
  · exact h

theorem fits_rAdd {a b : Rat2} {w v : ℕ} (ha : Fits a w) (hb : Fits b v) :
    Fits (rAdd a b) (w + v + 1) := by
  have h₁ : b.2 * magnitude a.1 ≤ 2 ^ (w + v) := by
    rw [Nat.add_comm w v, Nat.pow_add]; exact Nat.mul_le_mul hb.den ha.num
  have h₂ : a.2 * magnitude b.1 ≤ 2 ^ (w + v) := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul ha.den hb.num
  have h₃ : a.2 * b.2 ≤ 2 ^ (w + v) := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul ha.den hb.den
  refine ⟨?_, h₃.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
  change magnitude (FixedGrid.normalize (_, _)) ≤ _
  apply (normalize_magnitude _).trans
  have e : magnitude ((FixedGrid.scale b.2 a.1).1 + (FixedGrid.scale a.2 b.1).1,
      (FixedGrid.scale b.2 a.1).2 + (FixedGrid.scale a.2 b.1).2) =
      b.2 * magnitude a.1 + a.2 * magnitude b.1 := by
    simp [magnitude, FixedGrid.scale, Nat.mul_add]; omega
  rw [e, Nat.pow_succ]
  omega

theorem fits_rMul {a b : Rat2} {w v : ℕ} (ha : Fits a w) (hb : Fits b v) :
    Fits (rMul a b) (w + v) := by
  refine ⟨(rawMul_magnitude _ _).trans ?_, ?_⟩
  · rw [Nat.pow_add]; exact Nat.mul_le_mul ha.num hb.num
  · change a.2 * b.2 ≤ _
    rw [Nat.pow_add]; exact Nat.mul_le_mul ha.den hb.den

theorem fits_rNeg {a : Rat2} {w : ℕ} (ha : Fits a w) : Fits (rNeg a) w :=
  ⟨by simpa [rNeg, magnitude, Nat.add_comm] using ha.num, ha.den⟩

theorem fits_rInv {a : Rat2} {w : ℕ} (ha : Fits a w) : Fits (rInv a) w := by
  have h1 : absP a.1 ≤ 2 ^ w := (absP_le _).trans ha.num
  rw [rInv_eq]
  split
  · exact ⟨by simp [magnitude], Nat.one_le_two_pow⟩
  · split
    · exact ⟨by simpa [magnitude] using ha.den, h1⟩
    · exact ⟨by simpa [magnitude] using ha.den, h1⟩

theorem fits_nat {n d w : ℕ} (hn : n ≤ 2 ^ w) (hd : d ≤ 2 ^ w) : Fits ((n, 0), d) w :=
  ⟨by simpa [magnitude] using hn, hd⟩

/-! ## Reading lists -/

theorem getD_range {A : Type} (n : ℕ) (f : ℕ → A) (i : ℕ) (d : A) :
    ((List.range n).map f).getD i d = if i < n then f i else d := by
  rw [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_eq_getElem (by simpa)]; simp
  · rename_i h; rw [List.getElem?_eq_none (by simpa using not_lt.1 h)]; rfl

theorem getD_bound {A : Type} (P : A → Prop) (xs : List A) (i : ℕ) (d : A)
    (h : ∀ a ∈ xs, P a) (h0 : P d) : P (xs.getD i d) := by
  rw [List.getD_eq_getElem?_getD]
  cases he : xs[i]? with
  | none => exact h0
  | some a => exact h a (List.mem_of_getElem? he)

theorem get_range (d n : ℕ) (f : ℕ → Parts) (i : ℕ) (hi : i < n) :
    IVec.get (d, (List.range n).map f) i = decode (f i, d) := by
  unfold IVec.get
  simp only [getD_range, if_pos hi]

end BlockFlow.Word.BlockStep.Region.Vectors
