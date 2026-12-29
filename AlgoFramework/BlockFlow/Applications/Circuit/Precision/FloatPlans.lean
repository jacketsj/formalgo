import BlockFlow.Applications.Circuit.Precision.FloatProduct
import BlockFlow.Applications.Circuit.Precision.FloatAdd
import Engine.Library.Division

/-! # Portable floating arithmetic plans

All mantissa quotients use the existing charged binary division.
Only addition requires an exponent-alignment factor. Its capped
power loop is charged by the mantissa scale's bit length, even
for very large stored exponent differences.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine Engine.Library

def finishPlan : Algorithm finish :=
  (quotient.first Engine.FixedGrid.Parts).map (fun z => (z.2,z.1))

def finishWork (x : QuotientRequest) : Nat := 4*x.1.1.log2+7

theorem finish_cost (x : QuotientRequest) : finishPlan.cost x ≤ finishWork x := by
  have h := quotient_cost_le x.1.1 x.1.2
  change quotient.cost (x.1.1,x.1.2)+1 ≤ _
  unfold finishWork
  omega

def mulPlan : Algorithm mulWords := finishPlan.prepare mulRequest
def divPlan : Algorithm divWords := finishPlan.prepare divRequest

def mulWork (x : Input) : Nat := finishWork (mulRequest x)+1
def divWork (x : Input) : Nat := finishWork (divRequest x)+1

theorem mul_cost (x : Input) : mulPlan.cost x ≤ mulWork x := by
  have h := finish_cost (mulRequest x)
  change 1+finishPlan.cost (mulRequest x) ≤ _
  unfold mulWork
  omega

theorem div_cost (x : Input) : divPlan.cost x ≤ divWork x := by
  have h := finish_cost (divRequest x)
  change 1+finishPlan.cost (divRequest x) ≤ _
  unfold divWork
  omega

/-- Put the ordering decision outside the tuple projections, so
the compiler sees only direct field selections in either branch. -/
def factorInput (x : Input) : Nat × Nat :=
  if Engine.FixedGrid.le x.2.2.1 x.2.1.1 then
    (gap x.2.1 x.2.2,2*x.1)
  else (gap x.2.2 x.2.1,2*x.1)

theorem factorInput_eq (x : Input) : factorInput x = alignPowerInput x := by
  unfold factorInput alignPowerInput ordered
  split <;> rfl

def afterPower (y : Nat × Input) : QuotientRequest :=
  if Engine.FixedGrid.le y.2.2.2.1 y.2.2.1.1 then
    aligned y.2.1 y.2.2.1 y.2.2.2 y.1
  else aligned y.2.1 y.2.2.2 y.2.2.1 y.1

theorem afterPower_eq (x : Input) : afterPower
    (cappedPower (alignPowerInput x).1 (alignPowerInput x).2,x) = addRequest x := by
  unfold afterPower addRequest ordered
  split <;> rfl

def addPlan : Algorithm addWords :=
  (((cappedPowerLogPlan.first Input).prepare (fun x => (factorInput x,x))).thenDo
    (finishPlan.prepare afterPower)).congr (fun x => by
      change finish (afterPower (cappedPower (factorInput x).1 (factorInput x).2,x)) = _
      rw [factorInput_eq,afterPower_eq]
      rfl)

def addWork (x : Input) : Nat :=
  2*((2*x.1).log2+1)+5+finishWork (addRequest x)

theorem add_cost (x : Input) : addPlan.cost x ≤ addWork x := by
  have h := finish_cost (addRequest x)
  change (1+cappedPowerLogPlan.cost (factorInput x))+
    (1+finishPlan.cost (afterPower (cappedPower (factorInput x).1 (factorInput x).2,x))) ≤ _
  rw [factorInput_eq,afterPower_eq,cappedPowerLogPlan_cost]
  change 1+(2*((2*x.1).log2+1)+3)+(1+finishPlan.cost (addRequest x)) ≤ _
  unfold addWork
  omega

theorem mul_work_bits (b : Nat) (a c : Words) (ha : Valid b a) (hc : Valid b c) :
    mulWork (scale b,a,c) ≤ 8*b+16 := by
  have h := Nat.log_mono_right (b := 2) (mul_request_bits b a c ha hc)
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at h
  unfold mulWork finishWork
  omega

theorem div_work_bits (b : Nat) (a c : Words) (ha : Valid b a) :
    divWork (scale b,a,c) ≤ 8*b+16 := by
  have h := Nat.log_mono_right (b := 2) (div_request_bits b a c ha)
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at h
  unfold divWork finishWork
  omega

theorem add_work_bits (b : Nat) (a c : Words) (ha : Valid b a) (hc : Valid b c) :
    addWork (scale b,a,c) ≤ 10*b+28 := by
  have h := Nat.log_mono_right (b := 2) (add_request_bits b a c ha hc)
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at h
  have hs : 2*scale b = 2^(b+1) := by unfold scale; rw [Nat.pow_succ,Nat.mul_comm]
  unfold addWork finishWork
  simp only [hs,Nat.log2_two_pow]
  -- One bounded alignment and one mantissa quotient.
  omega

end BlockFlow.Applications.Circuit.Precision.FloatWords
