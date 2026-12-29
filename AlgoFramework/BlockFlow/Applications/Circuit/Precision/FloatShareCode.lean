import BlockFlow.Applications.Circuit.Precision.FloatShares
import BlockFlow.Applications.Circuit.Precision.FloatWordCode

/-! The first summand's share, rounded toward zero on the common
mantissa grid. The other share is the exact integer complement
S-share. The compiled operation uses a capped alignment power
and one charged quotient, with polynomial growth on raw inputs.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine Engine.Library MachineKit.Control Engine.FixedGrid

def sharePowerInput (x : Input) : Nat × Nat := sortedPower (sortInput x)

def shareAfter (y : Nat × Input) : Nat × Nat :=
  let x := y.2
  let sorted := sortInput x
  let p := sorted.2.1.2*y.1
  let q := sorted.2.2.2
  let num := if before x then p else q
  (x.1*num,p+q)

def shareRequest (x : Input) : Nat × Nat :=
  shareAfter (cappedPower (sharePowerInput x).1 (sharePowerInput x).2,x)

def shareWords (x : Input) : Nat := (shareRequest x).1/(shareRequest x).2

theorem share_correct (b : Nat) (a c : Words) (ha : Valid b a) (hc : Valid b c) :
    (shareWords (scale b,a,c) : ℝ)/(scale b : ℝ) =
      gridRound b (real b a/(real b a+real b c)) := by
  by_cases h : before (scale b,a,c)
  · have ho : integer c.1 ≤ integer a.1 := by unfold before at h; unfold integer; dsimp only at h; omega
    have hf := (shares_exact b a c ha hc ho).1
    simpa [shareWords,shareRequest,shareAfter,sharePowerInput,sortedPower,sortInput,h,
      highShare,Nat.mul_assoc] using hf
  · have ho : integer a.1 ≤ integer c.1 := by unfold before at h; unfold integer; dsimp only at h; omega
    have hf := (shares_exact b c a hc ha ho).2
    simpa [shareWords,shareRequest,shareAfter,sharePowerInput,sortedPower,sortInput,h,
      lowShare,add_comm (real b c) (real b a)] using hf

def shareCap (x : Input) : Nat := x.1*dividendCap x

theorem share_request_cap (x : Input) : (shareRequest x).1 ≤ shareCap x := by
  let y := sortInput x
  let q := cappedPower (sharePowerInput x).1 (sharePowerInput x).2
  have hq : q ≤ 2*x.1 := by
    apply (cappedPower_le _ _).trans
    by_cases h : before x <;> simp [sharePowerInput,sortedPower,sortInput,h]
  have hm := Nat.mul_le_mul_left y.2.1.2 hq
  have hsum : y.2.1.2+y.2.2.2 = x.2.1.2+x.2.2.2 := by
    by_cases h : before x <;> simp [y,sortInput,h,add_comm]
  have h1 : y.2.1.2*q ≤ dividendCap x := by
    unfold dividendCap
    rw [← hsum]
    nlinarith only [hm]
  have h2 : y.2.2.2 ≤ dividendCap x := by
    unfold dividendCap
    rw [← hsum]
    nlinarith
  unfold shareRequest shareAfter
  change x.1*(if before x then y.2.1.2*q else y.2.2.2) ≤ x.1*dividendCap x
  apply Nat.mul_le_mul_left
  split
  · exact h1
  · exact h2

def sharePlan : Algorithm shareWords :=
  (((cappedPowerLogPlan.first Input).prepare (fun x => (sharePowerInput x,x))).thenDo
    (quotient.prepare shareAfter)).congr (fun _ => rfl)

def shareWork (x : Input) : Nat :=
  2*((2*x.1).log2+1)+5+4*(shareCap x).log2+6

theorem share_cost (x : Input) : sharePlan.cost x ≤ shareWork x := by
  have hq := quotient_cost_le (shareRequest x).1 (shareRequest x).2
  have hl := Nat.log_mono_right (b := 2) (share_request_cap x)
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two] at hl
  change 1+cappedPowerLogPlan.cost (sharePowerInput x)+(1+quotient.cost
    ((shareRequest x).1,(shareRequest x).2)) ≤ _
  rw [cappedPowerLogPlan_cost]
  have he : (sharePowerInput x).2 = 2*x.1 := by
    by_cases h : before x <;> simp [sharePowerInput,sortedPower,sortInput,h]
  rw [he]
  unfold shareWork
  omega

theorem share_work_bits (b : Nat) (a c : Words) (ha : Valid b a) (hc : Valid b c) :
    shareWork (scale b,a,c) ≤ 14*b+31 := by
  have ha' : a.2 ≤ 2*scale b := by rcases ha with h | h; omega; exact h.2.le
  have hc' : c.2 ≤ 2*scale b := by rcases hc with h | h; omega; exact h.2.le
  have hs : 1 ≤ scale b := Nat.one_le_two_pow
  have hp : dividendCap (scale b,a,c) ≤ 2^(2*b+4) := by
    have hh := Nat.mul_le_mul_right (2*scale b+1) (add_le_add ha' hc')
    have hm : (scale b)^2 = 2^(2*b) := by rw [scale,Nat.mul_comm 2 b,Nat.pow_mul]
    rw [Nat.pow_add,← hm]
    unfold dividendCap
    dsimp only
    nlinarith only [hh,hs]
  have hp' : shareCap (scale b,a,c) ≤ 2^(3*b+4) := by
    change scale b*dividendCap (scale b,a,c) ≤ _
    rw [show 3*b+4=b+(2*b+4) by omega,Nat.pow_add]
    exact Nat.mul_le_mul_left _ hp
  have hl := Nat.log_mono_right (b := 2) hp'
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at hl
  have hS : 2*scale b = 2^(b+1) := by unfold scale; rw [Nat.pow_succ,Nat.mul_comm]
  unfold shareWork
  simp only [hS,Nat.log2_two_pow]
  omega

instance : Growth shareWork := by unfold shareWork shareCap dividendCap; infer_instance

theorem shareSolves : sharePlan.kernel.Solves (fun x y => y = shareWords x) shareWork :=
  sharePlan.correct.bound share_cost

build_word shareCompiled from shareSolves

end BlockFlow.Applications.Circuit.Precision.FloatWords
