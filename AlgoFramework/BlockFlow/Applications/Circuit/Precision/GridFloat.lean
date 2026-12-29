import BlockFlow.Applications.Circuit.Precision.FloatWords
import Engine.Library.BitLength

/-! # Convert a nonnegative grid numerator to significant bits

The grid scale S=2^b is supplied explicitly. The verified binary
logarithm of the numerator gives its leading bit k. Only a power
of the difference between b and k is needed, bounded by S or the
numerator itself, before a single mantissa quotient.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine.FixedGrid Engine.Library

abbrev GridInput := Nat × Nat × Nat -- b, S, numerator

def gridPowerInput (k : Nat) (x : GridInput) : Nat × Nat :=
  (max k x.1-min k x.1,max x.2.1 x.2.2)

def gridRequest (k q : Nat) (x : GridInput) : QuotientRequest :=
  if x.2.2=0 then zeroRequest else
  if x.1 ≤ k then ((x.2.2,q),(k-x.1,0)) else ((x.2.2*q,1),(0,x.1-k))

def gridToFloat (x : GridInput) : Words :=
  let k := x.2.2.log2
  let p := gridPowerInput k x
  finish (gridRequest k (cappedPower p.1 p.2) x)

theorem gridPower_exact (b m : Nat) (hm : 0 < m) :
    let k := m.log2
    cappedPower (gridPowerInput k (b,scale b,m)).1
      (gridPowerInput k (b,scale b,m)).2 = 2^(max k b-min k b) := by
  apply cappedPower_of_le
  change 2^(max m.log2 b-min m.log2 b) ≤ max (scale b) m
  by_cases h : b ≤ m.log2
  · rw [max_eq_left h,min_eq_right h]
    exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans
      ((Nat.log2_self_le (Nat.ne_of_gt hm)).trans (le_max_right _ _))
  · have h' : m.log2 ≤ b := by omega
    rw [max_eq_right h',min_eq_left h']
    exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans (le_max_left _ _)

-- Sketch: The normalized integer mantissa uses either a right
-- shift or a left shift. The leading-bit inequalities for m
-- certify the candidate exponent without a real logarithm.
theorem grid_to_float_correct (b m : Nat) :
    real b (gridToFloat (b,scale b,m)) = floatingRound b ((m : ℝ)/(scale b : ℝ)) ∧
      Valid b (gridToFloat (b,scale b,m)) := by
  by_cases hm : m=0
  · subst m
    simp [gridToFloat,gridRequest,finish,zeroRequest,real,decode,model,floatingRound,encode,Valid]
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  have hcap := gridPower_exact b m hm0
  let k := m.log2
  let S := scale b
  have hS : (0 : ℝ) < S := by dsimp [S,scale]; positivity
  have hlo : 2^k ≤ m := Nat.log2_self_le hm
  have hhi : m < 2^(k+1) := Nat.lt_log2_self
  by_cases h : b ≤ k
  · let q := 2^(k-b)
    have hq : 0 < q := by dsimp [q]; positivity
    have he : S*q = 2^k := by
      dsimp [S,scale,q]
      rw [← Nat.pow_add,show b+(k-b)=k by omega]
    have hlow : (S : ℝ) ≤ (m : ℝ)/q := by
      rw [le_div_iff₀ (by positivity : 0 < (q : ℝ))]
      exact_mod_cast (he ▸ hlo)
    have hhigh : (m : ℝ)/q < 2*S := by
      rw [div_lt_iff₀ (by positivity : 0 < (q : ℝ))]
      exact_mod_cast (show m < 2*S*q by rw [Nat.mul_assoc,he,Nat.mul_comm]; simpa only [Nat.pow_succ] using hhi)
    have hx : (m : ℝ)/S = ((m : ℝ)/q)/S*(2:ℝ)^integer (k-b,0) := by
      have hqR : (q : ℝ) = (2:ℝ)^integer (k-b,0) := by
        simp [q,integer,zpow_natCast]
      rw [← hqR]
      field_simp [(Nat.cast_pos.mpr hq).ne']
    have hf := finish_correct b m q (k-b,0) _ hq hx hlow hhigh
    simp only [gridToFloat,gridRequest,hm,if_false]
    rw [hcap]
    change _ ∧ _
    simp only [k,h,if_true,max_eq_left h,min_eq_right h,q]
    exact ⟨hf.1,.inr hf.2⟩
  · have h' : k ≤ b := by omega
    let q := 2^(b-k)
    have hq : 0 < q := by dsimp [q]; positivity
    have he : 2^k*q = S := by
      dsimp [S,scale,q]
      rw [← Nat.pow_add,show k+(b-k)=b by omega]
    have hlow : (S : ℝ) ≤ ((m*q : Nat) : ℝ)/1 := by
      rw [div_one]
      exact_mod_cast (he ▸ Nat.mul_le_mul_right q hlo)
    have hhigh : ((m*q : Nat) : ℝ)/1 < 2*S := by
      rw [div_one]
      have hh := Nat.mul_lt_mul_of_pos_right hhi hq
      rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc,he] at hh
      exact_mod_cast hh
    have hx : (m : ℝ)/S = ((m*q : Nat) : ℝ)/1/S*(2:ℝ)^integer (0,b-k) := by
      have hqR : (2:ℝ)^integer (0,b-k) = (q : ℝ)⁻¹ := by
        simp [q,integer,zpow_neg,zpow_natCast]
      rw [hqR]
      push_cast
      field_simp [(Nat.cast_pos.mpr hq).ne',hS.ne']
    have hf := finish_correct b (m*q) 1 (0,b-k) ((m : ℝ)/(scale b : ℝ)) (by decide)
      (by simpa only [Nat.cast_one] using hx) (by simpa only [Nat.cast_one] using hlow)
      (by simpa only [Nat.cast_one] using hhigh)
    simp only [gridToFloat,gridRequest,hm,if_false]
    rw [hcap]
    change _ ∧ _
    simp only [k,h,if_false,max_eq_right h',min_eq_left h',q]
    exact ⟨hf.1,.inr hf.2⟩

end BlockFlow.Applications.Circuit.Precision.FloatWords
