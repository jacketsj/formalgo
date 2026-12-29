import BlockFlow.Applications.Circuit.Precision.FloatDivision
import BlockFlow.Applications.Circuit.Precision.FloatAddCorrect

/-! # Exponent widths

Mantissa normalization keeps the same signed exponent representation.
Its magnitude increases by at most the sum of the input exponent
magnitudes and one. For positive represented values the exponent
is also exactly the binary order of the decoded value, allowing
the circuit's logarithmic envelope to supply a public word width.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine.FixedGrid

theorem exponent_add_bound (a c : Parts) :
    magnitude (add a c) ≤ magnitude a+magnitude c := by
  unfold add
  apply (normalize_magnitude _).trans_eq
  unfold magnitude
  omega

theorem exponent_sub_bound (a c : Parts) :
    magnitude (sub a c) ≤ magnitude a+magnitude c := by
  unfold sub
  apply (normalize_magnitude _).trans_eq
  unfold magnitude
  omega

theorem mul_exp_bound (x : Input) :
    magnitude (mulWords x).1 ≤ magnitude x.2.1.1+magnitude x.2.2.1+1 := by
  unfold mulWords finish mulRequest
  dsimp only
  split
  · simp [zeroRequest,magnitude]
  · split
    · have h1 := exponent_add_bound x.2.1.1 x.2.2.1
      have h2 := exponent_add_bound (add x.2.1.1 x.2.2.1) (1,0)
      rw [show magnitude (1,0) = 1 by rfl] at h2
      change magnitude (add (add x.2.1.1 x.2.2.1) (1,0)) ≤ _
      omega
    · exact (exponent_add_bound _ _).trans (by omega)

theorem div_exp_bound (x : Input) :
    magnitude (divWords x).1 ≤ magnitude x.2.1.1+magnitude x.2.2.1+1 := by
  unfold divWords finish divRequest
  dsimp only
  split
  · simp [zeroRequest,magnitude]
  · split
    · exact (exponent_sub_bound _ _).trans (by omega)
    · have h1 := exponent_sub_bound x.2.1.1 x.2.2.1
      have h2 := exponent_sub_bound (sub x.2.1.1 x.2.2.1) (1,0)
      change magnitude (sub (sub x.2.1.1 x.2.2.1) (1,0)) ≤ _
      have hm : magnitude (1,0) = 1 := rfl
      omega

theorem aligned_exp_bound (S : Nat) (a c : Words) (q : Nat) :
    magnitude (finish (aligned S a c q)).1 ≤ magnitude a.1+magnitude c.1+1 := by
  unfold finish aligned
  dsimp only
  split
  · change magnitude c.1 ≤ _
    omega
  · split
    · change magnitude a.1 ≤ _
      omega
    · split
      · change magnitude (add a.1 (1,0)) ≤ _
        have h := exponent_add_bound a.1 (1,0)
        rw [show magnitude (1,0) = 1 by rfl] at h
        omega
      · change magnitude a.1 ≤ _
        omega

theorem add_exp_bound (x : Input) :
    magnitude (addWords x).1 ≤ magnitude x.2.1.1+magnitude x.2.2.1+1 := by
  unfold addWords addRequest
  dsimp only
  have h := ordered_spec x.2.1 x.2.2
  rcases h.1 with h | h
  · rw [h.1,h.2]
    exact aligned_exp_bound _ _ _ _
  · rw [h.1,h.2]
    have hp := aligned_exp_bound x.1 x.2.2 x.2.1
      (Engine.Library.cappedPower (alignPowerInput x).1 (alignPowerInput x).2)
    omega

/-- On represented positive inputs the physical exponent has the
same value as the real binary exponent, independent of the
mantissa truncation used to obtain that input. -/
theorem exponent_real (b : Nat) (w : Words) (hw : Positive b w) :
    exponent (real b w) = integer w.1 := by
  have hS : 0 < (scale b : ℝ) := by unfold scale; positivity
  have hlo : (1 : ℝ) ≤ (w.2 : ℝ)/(scale b : ℝ) :=
    (le_div_iff₀ hS).mpr (by simpa using (show (scale b : ℝ) ≤ w.2 by exact_mod_cast hw.1))
  have hhi : (w.2 : ℝ)/(scale b : ℝ) < 2 :=
    (div_lt_iff₀ hS).mpr (by exact_mod_cast hw.2)
  have hpow : 0 < (2 : ℝ)^integer w.1 := by positivity
  apply exponent_unique
  · change (2 : ℝ)^integer w.1 ≤ (w.2 : ℝ)/(scale b : ℝ)*(2:ℝ)^integer w.1
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hlo hpow.le
  · change (w.2 : ℝ)/(scale b : ℝ)*(2:ℝ)^integer w.1 < (2:ℝ)^(integer w.1+1)
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm ((2:ℝ)^integer w.1) 2]
    exact mul_lt_mul_of_pos_right hhi hpow

theorem exponent_width (b : Nat) (w : Words) (hw : Positive b w)
    (hc : canonical w.1) (B : ℝ) (hB : |Real.log (real b w)| ≤ B) :
    (magnitude w.1 : ℝ) ≤ B/Real.log 2+1 := by
  have h := exponent_abs (real b w) B hB
  rw [exponent_real b w hw] at h
  rw [magnitude_eq_abs _ hc]
  simpa [raw,integer] using h

end BlockFlow.Applications.Circuit.Precision.FloatWords
