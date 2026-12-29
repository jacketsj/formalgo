import BlockFlow.Applications.Circuit.Precision.FloatAddLower
import BlockFlow.Applications.Circuit.Precision.FloatSize

/-! # Fixed-grid shares from represented floating operands

For a sum with ordered exponents, align its two mantissas and
divide the scaled first share by their combined mantissa.
Clipping the alignment power at 2S preserves both grid shares:
when the true factor is larger, the smaller share rounds to
zero and the positive larger share rounds to S-1 (or S if the
smaller input is zero).
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine.FixedGrid Engine.Library

def highShare (S : Nat) (a c : Words) (q : Nat) : Nat :=
  S*(a.2*q)/(a.2*q+c.2)

def lowShare (S : Nat) (a c : Words) (q : Nat) : Nat :=
  S*c.2/(a.2*q+c.2)

theorem shares_large (S : Nat) (a c : Words) (q : Nat)
    (hS : 0 < S) (ha : S ≤ a.2) (hc : 0 < c.2) (hc' : c.2 < 2*S)
    (hq : 2*S ≤ q) :
    highShare S a c q = S-1 ∧ lowShare S a c q = 0 := by
  have hsmall : S*c.2 < a.2*q :=
    (Nat.mul_lt_mul_of_pos_left hc' hS).trans_le (Nat.mul_le_mul ha hq)
  have hsum : (S-1)*(a.2*q+c.2)+(a.2*q+c.2) = S*(a.2*q)+S*c.2 := by
    calc
      _ = ((S-1)+1)*(a.2*q+c.2) := by rw [Nat.add_mul,one_mul]
      _ = _ := by rw [Nat.sub_add_cancel (show 1 ≤ S by omega),Nat.mul_add]
  have hs : S-1+1 = S := by omega
  refine ⟨Nat.div_eq_of_lt_le ?_ ?_,Nat.div_eq_of_lt (by omega)⟩
  · omega
  · rw [hs,Nat.mul_add]
    have hh : 0 < S*c.2 := Nat.mul_pos hS hc
    omega

theorem shares_cap (b : Nat) (a c : Words) (q : Nat) (hq : 0 < q)
    (ha : Valid b a) (hc : Valid b c) :
    highShare (scale b) a c (min (2*scale b) q) = highShare (scale b) a c q ∧
    lowShare (scale b) a c (min (2*scale b) q) = lowShare (scale b) a c q := by
  by_cases h : q ≤ 2*scale b
  · simp [min_eq_right h]
  have hS : 0 < scale b := by unfold scale; positivity
  rw [min_eq_left (by omega)]
  by_cases ha0 : a.2=0
  · simp [highShare,lowShare,ha0]
  by_cases hc0 : c.2=0
  · have hp : 0 < a.2*(2*scale b) := Nat.mul_pos (Nat.pos_of_ne_zero ha0) (by omega)
    have hp' : 0 < a.2*q := Nat.mul_pos (Nat.pos_of_ne_zero ha0) hq
    simp [highShare,lowShare,hc0,Nat.mul_div_cancel _ hp,Nat.mul_div_cancel _ hp']
  have ha' := ha.resolve_left ha0
  have hc' := hc.resolve_left hc0
  have h1 := shares_large (scale b) a c (2*scale b) hS ha'.1 (Nat.pos_of_ne_zero hc0) hc'.2 le_rfl
  have h2 := shares_large (scale b) a c q hS ha'.1 (Nat.pos_of_ne_zero hc0) hc'.2 (by omega)
  exact ⟨h1.1.trans h2.1.symm,h1.2.trans h2.2.symm⟩

theorem shares_ratio (b : Nat) (a c : Words) (h : integer c.1 ≤ integer a.1) :
    let q := 2^gap a c
    real b a/(real b a+real b c) = (a.2*q : Nat)/((a.2*q+c.2 : Nat) : ℝ) ∧
    real b c/(real b a+real b c) = (c.2 : ℝ)/((a.2*q+c.2 : Nat) : ℝ) := by
  let q := 2^gap a c
  let u := (2 : ℝ)^integer c.1/(scale b : ℝ)
  have hu : 0 < u := by dsimp [u,scale]; positivity
  have hfactor : (q : ℝ)*(2:ℝ)^integer c.1 = (2:ℝ)^integer a.1 := by
    dsimp [q]
    push_cast
    rw [← zpow_natCast,← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),gap_exact a c h]
    congr 1
    omega
  have ha : real b a = (a.2*q : Nat)*u := by
    unfold real decode model
    rw [← hfactor]
    push_cast
    dsimp [u]
    ring
  have hc : real b c = (c.2 : ℝ)*u := by
    unfold real decode model
    dsimp [u]
    ring
  change real b a/(real b a+real b c) = ((a.2*q : Nat) : ℝ)/((a.2*q+c.2 : Nat) : ℝ) ∧
    real b c/(real b a+real b c) = (c.2 : ℝ)/((a.2*q+c.2 : Nat) : ℝ)
  rw [ha,hc,← add_mul]
  push_cast
  exact ⟨mul_div_mul_right _ _ hu.ne',mul_div_mul_right _ _ hu.ne'⟩

theorem grid_nat_ratio (b N D : Nat) :
    gridRound b ((N : ℝ)/D) =
      ((scale b*N/D : Nat) : ℝ)/(scale b : ℝ) := by
  have h := ratio_grid b (N,0) D
  rw [show raw (N,0)=(N:ℝ) by simp [raw]] at h
  rw [← h]
  simp [ofRatio,Engine.FixedGrid.trunc,Engine.FixedGrid.scale,Engine.FixedGrid.normalize,
    Engine.FixedGrid.value,raw]

theorem shares_exact (b : Nat) (a c : Words) (ha : Valid b a) (hc : Valid b c)
    (h : integer c.1 ≤ integer a.1) :
    let q := cappedPower (gap a c) (2*scale b)
    (highShare (scale b) a c q : ℝ)/(scale b : ℝ) =
      gridRound b (real b a/(real b a+real b c)) ∧
    (lowShare (scale b) a c q : ℝ)/(scale b : ℝ) =
      gridRound b (real b c/(real b a+real b c)) := by
  have hm := shares_ratio b a c h
  have he := shares_cap b a c (2^gap a c) (by positivity) ha hc
  simp only [cappedPower]
  rw [he.1,he.2,hm.1,hm.2,grid_nat_ratio,grid_nat_ratio]
  simp [highShare,lowShare,Nat.mul_assoc]

end BlockFlow.Applications.Circuit.Precision.FloatWords
