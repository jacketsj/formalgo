import BlockFlow.Ipm.Nonlinear.Parameters.Dispatch.Source
import BlockFlow.Applications.Power.Arithmetic.Binary

/-! # Public scaled scalar allowance for numerical dispatch

All search fuels are logarithmic in the input scale. The count
fuel also includes the public exponent of the declared block
count. Only the precision checks scale with the number of
blocks, since each uses its own retained-radius comparison
search. The following explicit product absorbs all setup fees.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters.Dispatch
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Nonlinear.Parameters BlockFlow.Applications.Power.Arithmetic

-- Sketch: The positive natural exponent has at most one more
-- binary digit than itself.
theorem bits_le_succ (n : Nat) : bits n ≤ n+1 := by
  unfold bits
  exact (Nat.clog_le_of_le_pow (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=n)))).trans (by omega)

/-- One public bound for the scalar charge, allowing empty blocks.
The degree and the tape's block exponent are explicit. -/
def scaledFee (m K degree blockExponent ell : Nat) :=
  100000*(degree+blockExponent+1)*(m+K+1)*ell

-- Sketch: Bound each of the three exponent caps by a fixed
-- coefficient times (degree+blockExponent+1)ell. There are
-- at most 2(m+K+1) local precision tests. Absorb the constant
-- fees using ell≥1.
theorem fee_le (s : Shape) (j w ell : Nat) (he : 1 ≤ ell)
    (hr : s.rootFuel ≤ (j+170)*ell)
    (hc : s.countFuel ≤ (39*j+max (j+20) w+1023)*ell)
    (hp : s.precisionFuel ≤ (40*j+1059)*10*ell) :
    fee s ≤ scaledFee s.m s.K j w ell := by
  let A := (j+w+1)*ell
  let B := s.m+s.K+1
  have hA : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (by dsimp [A]; positivity)
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hr' : s.rootFuel ≤ 170*A := by
    calc
      _ ≤ (j+170)*ell := hr
      _ ≤ (170*(j+w+1))*ell := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by dsimp [A]; ring
  have hc' : s.countFuel ≤ 1043*A := by
    calc
      _ ≤ (39*j+max (j+20) w+1023)*ell := hc
      _ ≤ (1043*(j+w+1))*ell := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by dsimp [A]; ring
  have hp' : s.precisionFuel ≤ 10590*A := by
    calc
      _ ≤ (40*j+1059)*10*ell := hp
      _ ≤ (10590*(j+w+1))*ell := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by dsimp [A]; ring
  have hs : s.blocks ≤ 2*B := by unfold Shape.blocks; dsimp [B]; omega
  have hb := bits_le_succ s.rootFuel
  have hprefix : 2+refineParameterFee s.rootFuel+200+trialFee s.countFuel+36 ≤ 8550*A := by
    unfold refineParameterFee trialFee
    omega
  have hper : 2*s.precisionFuel+70 ≤ 21250*A := by omega
  have hloop : s.blocks*(2*s.precisionFuel+70) ≤ 42500*(A*B) := calc
    _ ≤ (2*B)*(21250*A) := Nat.mul_le_mul hs hper
    _ = _ := by ring
  have hAB : A ≤ A*B := by simpa using Nat.mul_le_mul_left A hB
  have hsum : fee s ≤ 51050*(A*B) := by
    unfold fee
    omega
  calc
    _ ≤ 51050*(A*B) := hsum
    _ ≤ 100000*(A*B) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by dsimp [A,B]; unfold scaledFee; ring

theorem publicShape_fee {I : BlockInstance} (d : Problem I) (a count : Nat) :
    fee (publicShape d a count) ≤
      scaledFee I.m I.K (cutDegree a) (Tape.blockExponent I) (scaleBits d.R) := by
  apply fee_le _ _ _ _ (scaleBits_pos d.data.two_le)
  · rfl
  · rfl
  · rfl

/-- A source dispatch obeys the bound on every actual scalar-service
reply, independent of the success of the sampling or guard tests. -/
theorem source_runM_within {I : BlockInstance} (d : Problem I) (a : Nat)
    {s : BlockFlow.Ipm.Loop.IpmState I} (h : Raw.Ready d s) (cs : Raw.Cuts I)
    (sparse live : Bool) (hCost : Nat) :
    (runM (sourceInput d a h cs sparse live)).Within (opFee hCost)
      (scaledFee I.m I.K (cutDegree a) (Tape.blockExponent I) (scaleBits d.R)) :=
  (runM_within _ hCost).mono (publicShape_fee d a cs.length)

end BlockFlow.Ipm.Nonlinear.Parameters.Dispatch
