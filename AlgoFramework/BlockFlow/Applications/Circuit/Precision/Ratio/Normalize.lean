import BlockFlow.Applications.Circuit.Precision.GridFloatCode
import BlockFlow.Applications.Circuit.Precision.FiniteService
import BlockFlow.Applications.Circuit.Precision.Physical.Width.Contract
import Engine.FixedGridCanonical
import Engine.FixedGridBounds
import Engine.SignedRatio

/-! # Exact rational input to significant-bit normalization -/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords.Ratio
open Engine.FixedGrid Engine.Library Precision.Physical.Width

abbrev RatInput := Nat × Nat × Nat -- S, numerator, denominator

def powerInput (k l : Nat) (x : RatInput) : Nat × Nat :=
  (max k l-min k l,max x.2.1 x.2.2)

def aligned (k l p : Nat) (x : RatInput) : Input :=
  if k≤l then (x.1,((k,0),x.2.1*p),((l,0),x.2.2))
  else (x.1,((k,0),x.2.1),((l,0),x.2.2*p))

def convert (x : RatInput) : Words :=
  let k := x.2.1.log2
  let l := x.2.2.log2
  let p := powerInput k l x
  divWords (aligned k l (cappedPower p.1 p.2) x)

theorem alignment_power {n d : Nat} (hn : 0<n) (hd : 0<d) (S : Nat) :
    let p := powerInput n.log2 d.log2 (S,n,d)
    cappedPower p.1 p.2 = 2^(max n.log2 d.log2-min n.log2 d.log2) := by
  apply cappedPower_of_le
  change 2^(max n.log2 d.log2-min n.log2 d.log2) ≤ max n d
  by_cases h : n.log2 ≤ d.log2
  · rw [max_eq_right h,min_eq_left h]
    exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans
      ((Nat.log2_self_le hd.ne').trans (le_max_right _ _))
  · have h' : d.log2≤n.log2 := by omega
    rw [max_eq_left h',min_eq_right h']
    exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans
      ((Nat.log2_self_le hn.ne').trans (le_max_left _ _))

-- Sketch: Align to the larger leading-bit position. This exact
-- operation introduces no rounding before the final quotient.
def shifted (m u : Nat) : Words := ((m.log2,0),m*2^(u-m.log2))

theorem shifted_positive {m u : Nat} (hm : 0 < m) (hu : m.log2≤u) :
    Positive u (shifted m u) := by
  have hl := Nat.log2_self_le hm.ne'
  have hh := Nat.lt_log2_self (n:=m)
  have he : m.log2+(u-m.log2)=u := by omega
  refine ⟨?_,?_⟩
  · change 2^u ≤ m*2^(u-m.log2)
    calc
      2^u = 2^m.log2*2^(u-m.log2) := by rw [← Nat.pow_add,he]
      _ ≤ _ := Nat.mul_le_mul_right _ hl
  · change m*2^(u-m.log2)<2*2^u
    calc
      _ < 2^(m.log2+1)*2^(u-m.log2) := Nat.mul_lt_mul_of_pos_right hh (by positivity)
      _ = _ := by rw [← Nat.pow_add,show m.log2+1+(u-m.log2)=u+1 by omega,Nat.pow_succ,Nat.mul_comm]

theorem shifted_value {m u : Nat} (hu : m.log2≤u) :
    real u (shifted m u) = m := by
  unfold real decode model shifted scale
  simp only [integer,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.natCast_zero,sub_zero,zpow_natCast]
  rw [mul_comm ((m:ℝ)*2^(u-m.log2)/2^u),← mul_div_assoc]
  have he : (2:ℝ)^m.log2 * 2^(u-m.log2) = 2^u := by rw [← pow_add,show m.log2+(u-m.log2)=u by omega]
  have hp : (2:ℝ)^u≠0 := by positivity
  field_simp [hp]
  nlinarith only [congrArg (fun x : ℝ => (m:ℝ)*x) he]

theorem aligned_exact {n d : Nat} (hn : 0<n) (hd : 0<d) (S : Nat) :
    let k := n.log2
    let l := d.log2
    let p := powerInput k l (S,n,d)
    aligned k l (cappedPower p.1 p.2) (S,n,d) =
      (S,shifted n (max k l),shifted d (max k l)) := by
  dsimp only
  rw [alignment_power hn hd]
  unfold aligned shifted
  by_cases h : n.log2≤d.log2
  · simp [h]
  · have h' : d.log2≤n.log2 := by omega
    simp [h,max_eq_left h',min_eq_right h']

-- Sketch: A normalized rational mantissa determines the exact
-- mathematical encoding; the single quotient is its natural floor.
theorem finish_pack (b N D : Nat) (e : Parts) (x : ℝ)
    (hD : 0<D) (hc : canonical e)
    (hx : x = ((N:ℝ)/D)/(scale b:ℝ)*(2:ℝ)^integer e)
    (hlo : (scale b:ℝ) ≤ (N:ℝ)/D) (hhi : (N:ℝ)/D < 2*(scale b:ℝ)) :
    finish ((N,D),e) = pack (encode b x) := by
  have hS : (0:ℝ)<scale b := by unfold scale; positivity
  have hp : 0<(2:ℝ)^integer e := by positivity
  have hl : 1 ≤ (N:ℝ)/D/(scale b:ℝ) := (le_div_iff₀ hS).mpr (by simpa using hlo)
  have hh : (N:ℝ)/D/(scale b:ℝ) < 2 := (div_lt_iff₀ hS).mpr hhi
  have hxl : (2:ℝ)^integer e ≤ x := by
    rw [hx]
    simpa using mul_le_mul_of_nonneg_right hl hp.le
  have hxu : x < (2:ℝ)^(integer e+1) := by
    rw [hx,zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_one]
    simpa [mul_comm (2:ℝ)] using mul_lt_mul_of_pos_right hh hp
  have he := exponent_unique x (integer e) hxl hxu
  have hmant : (scale b:ℝ)*(x/(2:ℝ)^integer e)=(N:ℝ)/D := by rw [hx]; field_simp [hS.ne',hp.ne']
  have hf : ⌊(N:ℝ)/D⌋₊=N/D := by
    have h := Engine.NatFraction.scaleFloor_model 1 (N,D)
    simpa [Engine.NatFraction.scaleFloor,Engine.NatFraction.model] using h.symm
  simp [encode,not_le.mpr (hp.trans_le hxl),he,hmant,hf,finish,pack,canonical_integerParts e hc]

-- Sketch: The two operands have a common exact (possibly larger)
-- mantissa scale. The quotient may be rounded at any requested b.
theorem mixed_div_pack (b u : Nat) (a c : Words) (ha : Positive u a) (hc : Positive u c) :
    divWords (scale b,a,c) = pack (encode b (real u a/real u c)) := by
  have hu : (0:ℝ)<scale u := by unfold scale; positivity
  have hb : (0:ℝ)<scale b := by unfold scale; positivity
  have hA : (0:ℝ)<a.2 := hu.trans_le (by exact_mod_cast ha.1)
  have hC : (0:ℝ)<c.2 := hu.trans_le (by exact_mod_cast hc.1)
  have hAn : 0<a.2 := by exact_mod_cast hA
  have hCn : 0<c.2 := by exact_mod_cast hC
  have hz : ¬ (a.2=0 ∨ c.2=0) := by omega
  let e := sub a.1 c.1
  have hec : canonical e := normalize_canonical _
  have hratio : real u a/real u c = (a.2:ℝ)/c.2*(2:ℝ)^integer e := by
    simp only [real,decode,model,e,integer_sub,zpow_sub₀ (by norm_num : (2:ℝ)≠0)]
    have hp := (zpow_pos (by norm_num : (0:ℝ)<2) (integer c.1)).ne'
    field_simp [hu.ne',hC.ne',hp]
  by_cases hle : c.2≤a.2
  · have hpre : divRequest (scale b,a,c) = ((scale b*a.2,c.2),e) := by simp [divRequest,hz,hle,e]
    have hl : (scale b:ℝ)≤((scale b*a.2:Nat):ℝ)/c.2 := by
      push_cast
      rw [le_div_iff₀ hC]
      gcongr
    have hh : ((scale b*a.2:Nat):ℝ)/c.2 < 2*(scale b:ℝ) := by
      push_cast
      rw [div_lt_iff₀ hC]
      have h : (a.2:ℝ) < 2*c.2 := by exact_mod_cast ha.2.trans_le (Nat.mul_le_mul_left _ hc.1)
      nlinarith only [mul_lt_mul_of_pos_left h hb]
    have hx : real u a/real u c = ((scale b*a.2:Nat):ℝ)/c.2/(scale b:ℝ)*(2:ℝ)^integer e := by
      rw [hratio]
      push_cast
      field_simp [hb.ne',hC.ne']
    rw [divWords,hpre]
    exact finish_pack _ _ _ _ _ hCn hec hx hl hh
  · have hpre : divRequest (scale b,a,c) = ((2*scale b*a.2,c.2),sub e (1,0)) := by simp [divRequest,hz,hle,e]
    have hl : (scale b:ℝ)≤((2*scale b*a.2:Nat):ℝ)/c.2 := by
      push_cast
      rw [le_div_iff₀ hC]
      have h : (c.2:ℝ) ≤ 2*a.2 := by exact_mod_cast hc.2.le.trans (Nat.mul_le_mul_left _ ha.1)
      nlinarith only [mul_le_mul_of_nonneg_left h hb.le]
    have hh : ((2*scale b*a.2:Nat):ℝ)/c.2 < 2*(scale b:ℝ) := by
      push_cast
      rw [div_lt_iff₀ hC]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast lt_of_not_ge hle) (by positivity)
    have hx : real u a/real u c =
        ((2*scale b*a.2:Nat):ℝ)/c.2/(scale b:ℝ)*(2:ℝ)^integer (sub e (1,0)) := by
      rw [hratio,integer_sub e (1,0),show integer (1,0)=1 by rfl,zpow_sub₀ (by norm_num : (2:ℝ)≠0),zpow_one]
      push_cast
      field_simp [hb.ne',hC.ne']
    rw [divWords,hpre]
    exact finish_pack _ _ _ _ _ hCn (normalize_canonical _) hx hl hh

-- Sketch: Zero inputs use the exact zero representation. Positive
-- inputs align exactly and incur just the one final rounding.
theorem convert_pack (b n d : Nat) :
    convert (scale b,n,d) = pack (encode b ((n:ℝ)/d)) := by
  by_cases hn : n=0
  · subst n
    simp [convert,aligned,divWords,divRequest,finish,zeroRequest,encode,pack,integerParts]
  by_cases hd : d=0
  · subst d
    by_cases h : n.log2 ≤ 0 <;>
      simp [convert,aligned,h,divWords,divRequest,finish,zeroRequest,encode,pack,integerParts]
  have hn' : 0<n := Nat.pos_of_ne_zero hn
  have hd' : 0<d := Nat.pos_of_ne_zero hd
  unfold convert
  dsimp only
  rw [aligned_exact hn' hd',mixed_div_pack b (max n.log2 d.log2) _ _
    (shifted_positive hn' (le_max_left _ _)) (shifted_positive hd' (le_max_right _ _)),
    shifted_value (le_max_left _ _),shifted_value (le_max_right _ _)]

end BlockFlow.Applications.Circuit.Precision.FloatWords.Ratio
