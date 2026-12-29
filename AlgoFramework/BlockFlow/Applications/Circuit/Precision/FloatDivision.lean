import BlockFlow.Applications.Circuit.Precision.FloatProduct

/-! The quotient of two normalized mantissas is between one half
and two. Select its exponent by comparing the mantissas, then scale
the numerator accordingly and perform one natural quotient. The
zero-divisor branch agrees with totalized real division, while safe
circuits have strictly positive physical denominators.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords
open Engine.FixedGrid

theorem div_correct (b : Nat) (a c : Words) (ha : Valid b a) (hc : Valid b c) :
    real b (divWords (scale b,a,c)) = floatingRound b (real b a/real b c) ∧
      Valid b (divWords (scale b,a,c)) := by
  by_cases hz : a.2=0 ∨ c.2=0
  · have he : real b a/real b c = 0 := by rcases hz with h | h <;> simp [real_zero b h]
    have hreq : divWords (scale b,a,c) = finish zeroRequest := by simp [divWords,divRequest,hz]
    rw [hreq,he,finish_zero]
    exact ⟨by simp [floatingRound,encode,decode],.inl rfl⟩
  have ha' := ha.resolve_left (fun h => hz (.inl h))
  have hc' := hc.resolve_left (fun h => hz (.inr h))
  let S := scale b
  let e := sub a.1 c.1
  have hS : (0 : ℝ) < S := by dsimp [S,scale]; positivity
  have hm : (0 : ℝ) < a.2 := hS.trans_le (by exact_mod_cast ha'.1)
  have hd : (0 : ℝ) < c.2 := hS.trans_le (by exact_mod_cast hc'.1)
  have hdN : 0 < c.2 := by exact_mod_cast hd
  have hlo : (S : ℝ) ≤ a.2 := by exact_mod_cast ha'.1
  have hclo : (S : ℝ) ≤ c.2 := by exact_mod_cast hc'.1
  have hhi : (a.2 : ℝ) < 2*S := by exact_mod_cast ha'.2
  have hchi : (c.2 : ℝ) < 2*S := by exact_mod_cast hc'.2
  have hx : real b a/real b c = (a.2 : ℝ)/c.2*(2:ℝ)^integer e := by
    simp only [real,decode,model,e,integer_sub,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
    change ((a.2 : ℝ)/S*(2:ℝ)^integer a.1)/((c.2 : ℝ)/S*(2:ℝ)^integer c.1) = _
    have hpow : (2 : ℝ)^integer c.1 ≠ 0 := (zpow_pos (by norm_num) _).ne'
    field_simp [hS.ne',hd.ne',hpow]
  by_cases hle : c.2 ≤ a.2
  · have hpre : divRequest (S,a,c) = ((S*a.2,c.2),e) := by simp [divRequest,hz,hle,e]
    have hlow : (S : ℝ) ≤ (S*a.2 : Nat)/(c.2 : ℝ) := by
      push_cast
      rw [le_div_iff₀ hd]
      gcongr
    have hhigh : ((S*a.2 : Nat) : ℝ)/(c.2 : ℝ) < 2*S := by
      push_cast
      rw [div_lt_iff₀ hd]
      have h := mul_lt_mul_of_pos_left (hhi.trans_le (mul_le_mul_of_nonneg_left hclo (by norm_num))) hS
      nlinarith only [h]
    have heq : real b a/real b c = ((S*a.2 : Nat)/(c.2 : ℝ))/(scale b : ℝ)*(2:ℝ)^integer e := by
      rw [hx]
      push_cast
      change _ = ((S : ℝ)*a.2/c.2)/S*_
      field_simp [hS.ne',hd.ne']
    have hf := finish_correct b (S*a.2) c.2 e _ hdN heq hlow hhigh
    simp only [divWords,show scale b = S by rfl,hpre]
    exact ⟨hf.1,.inr hf.2⟩
  · have hpre : divRequest (S,a,c) = ((2*S*a.2,c.2),sub e (1,0)) := by simp [divRequest,hz,hle,e]
    have hlow : (S : ℝ) ≤ (2*S*a.2 : Nat)/(c.2 : ℝ) := by
      push_cast
      rw [le_div_iff₀ hd]
      have h := mul_le_mul_of_nonneg_left (hchi.le.trans (mul_le_mul_of_nonneg_left hlo (by norm_num))) hS.le
      nlinarith only [h]
    have hhigh : ((2*S*a.2 : Nat) : ℝ)/(c.2 : ℝ) < 2*S := by
      push_cast
      rw [div_lt_iff₀ hd]
      have h : (a.2 : ℝ) < c.2 := by exact_mod_cast (lt_of_not_ge hle)
      exact mul_lt_mul_of_pos_left h (by positivity)
    have heq : real b a/real b c =
        ((2*S*a.2 : Nat)/(c.2 : ℝ))/(scale b : ℝ)*(2:ℝ)^integer (sub e (1,0)) := by
      rw [hx,integer_sub e (1,0),show integer (1,0) = 1 by rfl,
        zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]
      push_cast
      change _ = (2*(S : ℝ)*a.2/c.2)/S*((2:ℝ)^integer e/2)
      field_simp [hS.ne',hd.ne'] <;> ring
    have hf := finish_correct b (2*S*a.2) c.2 (sub e (1,0)) _ hdN heq hlow hhigh
    simp only [divWords,show scale b = S by rfl,hpre]
    exact ⟨hf.1,.inr hf.2⟩

end BlockFlow.Applications.Circuit.Precision.FloatWords
