import BlockFlow.Applications.Circuit.Precision.FloatAdd

/-! Correctness of bounded exponent alignment. A mathematical
uncapped alignment explains the represented sum. The finite
provider is equivalent because beyond the cap both quotients
return exactly the larger-exponent mantissa.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine.FixedGrid Engine.Library

theorem aligned_cap (b : Nat) (a c : Words) (ha : Valid b a) (hc : Valid b c)
    (q : Nat) : finish (aligned (scale b) a c (min (2*scale b) q)) =
      finish (aligned (scale b) a c q) := by
  by_cases hq : q ≤ 2*scale b
  · rw [min_eq_right hq]
  rw [min_eq_left (by omega)]
  by_cases ha0 : a.2 = 0
  · simp [aligned,ha0]
  by_cases hc0 : c.2 = 0
  · simp [aligned,ha0,hc0]
  have ha' := ha.resolve_left ha0
  have hc' := hc.resolve_left hc0
  have hS : 0 < scale b := by unfold scale; positivity
  rw [aligned_large _ a c _ hS ha0 ha'.2 hc'.2 le_rfl,
    aligned_large _ a c _ hS ha0 ha'.2 hc'.2 (by omega)]

-- Sketch: For the exact power of the exponent gap, multiplying the
-- smaller exponent's value by this power restores the larger one.
-- The combined scaled mantissa lies in [S,4S). A threshold test
-- selects its normalized exponent and exactly one quotient.
theorem aligned_correct (b : Nat) (a c : Words) (ha : Valid b a) (hc : Valid b c)
    (horder : integer c.1 ≤ integer a.1) :
    let out := finish (aligned (scale b) a c (2^gap a c))
    real b out = floatingRound b (real b a+real b c) ∧ Valid b out := by
  by_cases ha0 : a.2=0
  · simp only [aligned,ha0,if_true,finish,Nat.div_one]
    rw [real_zero b ha0,zero_add,round_real b c hc]
    exact ⟨rfl,hc⟩
  by_cases hc0 : c.2=0
  · simp only [aligned,ha0,if_false,hc0,if_true,finish,Nat.div_one]
    rw [real_zero b hc0,add_zero,round_real b a ha]
    exact ⟨rfl,ha⟩
  have ha' := ha.resolve_left ha0
  have hc' := hc.resolve_left hc0
  let S := scale b
  let q := 2^gap a c
  let p := a.2*q+c.2
  have hS : (0 : ℝ) < S := by dsimp [S,scale]; positivity
  have hq : (0 : ℝ) < q := by dsimp [q]; positivity
  have hqN : 0 < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hg := gap_exact a c horder
  have hfactor : (q : ℝ)*(2:ℝ)^integer c.1 = (2:ℝ)^integer a.1 := by
    dsimp [q]
    push_cast
    rw [← zpow_natCast,← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),hg]
    congr 1
    omega
  have hx : real b a+real b c = ((p : ℝ)/q)/S*(2:ℝ)^integer a.1 := by
    change (a.2 : ℝ)/S*(2:ℝ)^integer a.1+(c.2 : ℝ)/S*(2:ℝ)^integer c.1 = _
    dsimp [p]
    push_cast
    rw [← hfactor]
    field_simp [hS.ne',hq.ne'] <;> ring
  have hal : (S : ℝ) ≤ a.2 := by exact_mod_cast ha'.1
  have hau : (a.2 : ℝ) < 2*S := by exact_mod_cast ha'.2
  have hcu : (c.2 : ℝ) < 2*S := by exact_mod_cast hc'.2
  have hl : (S : ℝ)*q ≤ p := by
    dsimp [p]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hal hq.le,Nat.cast_nonneg (α := ℝ) c.2]
  have hu : (p : ℝ) < 4*S*q := by
    dsimp [p]
    push_cast
    have h1 := mul_lt_mul_of_pos_right hau hq
    have h2 := mul_le_mul_of_nonneg_left hq1 (show 0 ≤ 2*(S : ℝ) by positivity)
    nlinarith only [h1,h2,hcu]
  by_cases hcarry : 2*S*q ≤ p
  · have hpre : aligned S a c q = ((p,2*q),add a.1 (1,0)) := by
      simp [aligned,ha0,hc0,hcarry,p]
    have hlow : (S : ℝ) ≤ (p : ℝ)/(2*q) := by
      rw [le_div_iff₀ (by positivity)]
      have h : (2:ℝ)*S*q ≤ p := by exact_mod_cast hcarry
      nlinarith
    have hhigh : (p : ℝ)/(2*q) < 2*S := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith only [hu]
    have he : real b a+real b c = ((p : ℝ)/(2*q))/S*(2:ℝ)^integer (add a.1 (1,0)) := by
      rw [hx,integer_add,show integer (1,0)=1 by rfl,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]
      ring
    have hf := finish_correct b p (2*q) (add a.1 (1,0)) _ (by omega)
      (by push_cast; exact he) (by push_cast; exact hlow) (by push_cast; exact hhigh)
    change real b (finish (aligned S a c q)) = _ ∧ Valid b (finish (aligned S a c q))
    rw [hpre]
    exact ⟨hf.1,.inr hf.2⟩
  · have hpre : aligned S a c q = ((p,q),a.1) := by
      simp [aligned,ha0,hc0,hcarry,p]
    have hlow : (S : ℝ) ≤ (p : ℝ)/q := (le_div_iff₀ hq).mpr hl
    have hhigh : (p : ℝ)/q < 2*S := by
      rw [div_lt_iff₀ hq]
      exact_mod_cast (lt_of_not_ge hcarry)
    have hf := finish_correct b p q a.1 _ hqN hx hlow hhigh
    change real b (finish (aligned S a c q)) = _ ∧ Valid b (finish (aligned S a c q))
    rw [hpre]
    exact ⟨hf.1,.inr hf.2⟩

theorem add_correct (b : Nat) (a c : Words) (ha : Valid b a) (hc : Valid b c) :
    real b (addWords (scale b,a,c)) = floatingRound b (real b a+real b c) ∧
      Valid b (addWords (scale b,a,c)) := by
  have h := ordered_spec a c
  simp only [addWords,addRequest,alignPowerInput,cappedPower]
  rcases h.1 with h1 | h1
  · have ho : integer c.1 ≤ integer a.1 := by simpa only [h1.1,h1.2] using h.2
    simp only [h1.1,h1.2]
    rw [aligned_cap b a c ha hc]
    exact aligned_correct b a c ha hc ho
  · have ho : integer a.1 ≤ integer c.1 := by simpa only [h1.1,h1.2] using h.2
    simp only [h1.1,h1.2]
    rw [aligned_cap b c a hc ha,add_comm (real b a) (real b c)]
    exact aligned_correct b c a hc ha ho

end BlockFlow.Applications.Circuit.Precision.FloatWords
