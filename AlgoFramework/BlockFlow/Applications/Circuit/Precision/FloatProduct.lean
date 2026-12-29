import BlockFlow.Applications.Circuit.Precision.FloatWords

/-! Finite mantissa multiplication and division. Products of two
normalized mantissas and scaled quotient numerators occupy at
most 2b+2 bits. One comparison selects a normalization exponent,
and a single ordinary natural quotient rounds toward zero.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords
open Engine.FixedGrid

def mulRequest (x : Input) : QuotientRequest :=
  let S := x.1
  let a := x.2.1
  let b := x.2.2
  let p := a.2*b.2
  let e := add a.1 b.1
  if a.2=0 ∨ b.2=0 then zeroRequest else
  if 2*S*S ≤ p then ((p,2*S),add e (1,0)) else ((p,S),e)

def divRequest (x : Input) : QuotientRequest :=
  let S := x.1
  let a := x.2.1
  let b := x.2.2
  let e := sub a.1 b.1
  if a.2=0 ∨ b.2=0 then zeroRequest else
  if b.2 ≤ a.2 then ((S*a.2,b.2),e) else ((2*S*a.2,b.2),sub e (1,0))

def mulWords (x : Input) : Words := finish (mulRequest x)
def divWords (x : Input) : Words := finish (divRequest x)

theorem mul_request_bits (b : Nat) (a c : Words) (ha : Valid b a) (hc : Valid b c) :
    (mulRequest (scale b,a,c)).1.1 ≤ 2^(2*b+2) := by
  have ha' : a.2 ≤ 2*scale b := by rcases ha with h | h; omega; exact h.2.le
  have hc' : c.2 ≤ 2*scale b := by rcases hc with h | h; omega; exact h.2.le
  have hp := Nat.mul_le_mul ha' hc'
  have he : (2*scale b)*(2*scale b) = 2^(2*b+2) := by
    unfold scale
    rw [Nat.pow_add,Nat.mul_comm 2 b,Nat.pow_mul]
    ring
  unfold mulRequest
  dsimp only
  split
  · simp [zeroRequest]
  · split <;> simpa [he] using hp

theorem div_request_bits (b : Nat) (a c : Words) (ha : Valid b a) :
    (divRequest (scale b,a,c)).1.1 ≤ 2^(2*b+2) := by
  have ha' : a.2 ≤ 2*scale b := by rcases ha with h | h; omega; exact h.2.le
  have hp := Nat.mul_le_mul_left (2*scale b) ha'
  have he : (2*scale b)*(2*scale b) = 2^(2*b+2) := by
    unfold scale
    rw [Nat.pow_add,Nat.mul_comm 2 b,Nat.pow_mul]
    ring
  unfold divRequest
  dsimp only
  split
  · simp [zeroRequest]
  · split
    · exact (Nat.mul_le_mul_right a.2 (by omega : scale b ≤ 2*scale b)).trans (hp.trans_eq he)
    · exact hp.trans_eq he

-- Sketch: The unrounded mantissa product is in [S²,4S²).
-- If it reaches 2S², shift one bit and increase the exponent.
-- The resulting normalized rational mantissa is in [S,2S).
theorem mul_correct (b : Nat) (a c : Words) (ha : Valid b a) (hc : Valid b c) :
    real b (mulWords (scale b,a,c)) = floatingRound b (real b a*real b c) ∧
      Valid b (mulWords (scale b,a,c)) := by
  by_cases hz : a.2=0 ∨ c.2=0
  · have he : real b a*real b c = 0 := by rcases hz with h | h <;> simp [real_zero b h]
    have hreq : mulWords (scale b,a,c) = finish zeroRequest := by simp [mulWords,mulRequest,hz]
    rw [hreq,he,finish_zero]
    exact ⟨by simp [floatingRound,encode,decode],.inl rfl⟩
  have ha' := ha.resolve_left (fun h => hz (.inl h))
  have hc' := hc.resolve_left (fun h => hz (.inr h))
  let S := scale b
  let p := a.2*c.2
  have hS : (0 : ℝ) < S := by dsimp [S,scale]; positivity
  have hSN : 0 < S := by exact_mod_cast hS
  have hl : (S : ℝ)^2 ≤ p := by
    dsimp [p]
    push_cast
    rw [pow_two]
    exact mul_le_mul (by exact_mod_cast ha'.1) (by exact_mod_cast hc'.1) hS.le (Nat.cast_nonneg _)
  have hu : (p : ℝ) < 4*(S : ℝ)^2 := by
    dsimp [p]
    push_cast
    have h1 : (a.2 : ℝ) < 2*S := by exact_mod_cast ha'.2
    have h2 : (c.2 : ℝ) < 2*S := by exact_mod_cast hc'.2
    have hm := mul_lt_mul h1 h2.le (hS.trans_le (show (S : ℝ) ≤ c.2 by exact_mod_cast hc'.1)) (by positivity : 0 ≤ (2:ℝ)*S)
    nlinarith only [hm]
  by_cases hp : 2*S*S ≤ p
  · have hpre : mulRequest (S,a,c) = ((p,2*S),add (add a.1 c.1) (1,0)) := by
      simp [mulRequest,hz,hp,p]
    have hlo : (S : ℝ) ≤ (p : ℝ)/(2*S) := by
      rw [le_div_iff₀ (by positivity)]
      have hh : (2 : ℝ)*S*S ≤ p := by exact_mod_cast hp
      nlinarith
    have hhi : (p : ℝ)/(2*S) < 2*S := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith only [hu]
    have hx : real b a*real b c =
        ((p : ℝ)/(2*S))/S*(2:ℝ)^integer (add (add a.1 c.1) (1,0)) := by
      change ((a.2 : ℝ)/S*(2:ℝ)^integer a.1)*((c.2 : ℝ)/S*(2:ℝ)^integer c.1) = _
      rw [integer_add,integer_add,show integer (1,0) = 1 by rfl,
        zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]
      dsimp [p]
      push_cast
      field_simp [hS.ne']
    have hf := finish_correct b p (2*S) (add (add a.1 c.1) (1,0))
      (real b a*real b c) (by omega) (by push_cast; exact hx) (by push_cast; exact hlo)
      (by push_cast; exact hhi)
    change _ ∧ Valid b (finish (mulRequest (S,a,c)))
    rw [mulWords,show scale b = S by rfl,hpre]
    exact ⟨hf.1,.inr hf.2⟩
  · have hpre : mulRequest (S,a,c) = ((p,S),add a.1 c.1) := by
      simp [mulRequest,hz,hp,p]
    have hlo : (S : ℝ) ≤ (p : ℝ)/S := by rw [le_div_iff₀ hS]; nlinarith only [hl]
    have hhi : (p : ℝ)/S < 2*S := by
      rw [div_lt_iff₀ hS]
      have hh : (p : ℝ) < 2*S*S := by exact_mod_cast (lt_of_not_ge hp)
      nlinarith
    have hx : real b a*real b c = ((p : ℝ)/S)/S*(2:ℝ)^integer (add a.1 c.1) := by
      simp only [real,decode,model,integer_add,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      change (a.2 : ℝ)/S*2^integer a.1*((c.2 : ℝ)/S*2^integer c.1) = _
      dsimp [p]
      push_cast
      ring
    have hf := finish_correct b p S (add a.1 c.1) _ hSN hx hlo hhi
    simp only [mulWords,show scale b = S by rfl,hpre]
    exact ⟨hf.1,.inr hf.2⟩

end BlockFlow.Applications.Circuit.Precision.FloatWords
