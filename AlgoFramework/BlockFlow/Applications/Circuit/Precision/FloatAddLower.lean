import BlockFlow.Applications.Circuit.Precision.FloatPlans

/-! Separate the exponent-order decision from its arithmetic
branches. Each branch has fixed operand positions throughout the
power loop and quotient preparation. This form exposes the simple
state projections required by the ordinary word compiler.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine Engine.Library

def sortedPower (x : Input) : Nat × Nat := (gap x.2.1 x.2.2,2*x.1)

def sortedAfter (y : Nat × Input) : QuotientRequest :=
  aligned y.2.1 y.2.2.1 y.2.2.2 y.1

def sortedRequest (x : Input) : QuotientRequest :=
  sortedAfter (cappedPower (sortedPower x).1 (sortedPower x).2,x)

def sortedPlan : Algorithm (fun x : Input => finish (sortedRequest x)) :=
  ((cappedPowerLogPlan.first Input).prepare (fun x => (sortedPower x,x))).thenDo
    (finishPlan.prepare sortedAfter)

def swapInput (x : Input) : Input := (x.1,x.2.2,x.2.1)

def before (x : Input) : Prop :=
  x.2.2.1.1+x.2.1.1.2 ≤ x.2.2.1.2+x.2.1.1.1

instance (x : Input) : Decidable (before x) :=
  inferInstanceAs (Decidable (_ ≤ _))

theorem before_eq (x : Input) :
    before x ↔ Engine.FixedGrid.le x.2.2.1 x.2.1.1 = true := by
  simp [before,Engine.FixedGrid.le]

def sortInput (x : Input) : Input :=
  let a := x.2.1
  let c := x.2.2
  let e1 := if before x then a.1.1 else c.1.1
  let e2 := if before x then a.1.2 else c.1.2
  let m := if before x then a.2 else c.2
  let f1 := if before x then c.1.1 else a.1.1
  let f2 := if before x then c.1.2 else a.1.2
  let n := if before x then c.2 else a.2
  (x.1,((e1,e2),m),((f1,f2),n))

theorem sortInput_eq (x : Input) :
    sortInput x = (x.1,(ordered x.2.1 x.2.2).1,(ordered x.2.1 x.2.2).2) := by
  by_cases h : before x
  · have hb := (before_eq x).mp h
    simp [sortInput,ordered,h,hb]
  · have hb : ¬ Engine.FixedGrid.le x.2.2.1 x.2.1.1 = true :=
      fun hh => h ((before_eq x).mpr hh)
    simp [sortInput,ordered,h,hb]

def flatAddPlan : Algorithm addWords :=
  (sortedPlan.prepare sortInput).congr (fun x => by
    rw [sortInput_eq]
    rfl)

theorem aligned_growth (S : Nat) (a c : Words) (q : Nat) (hq : q ≤ 2*S) :
    (aligned S a c q).1.1 ≤ (a.2+c.2)*(2*S+1) := by
  have h1 := Nat.mul_le_mul_left a.2 hq
  have h2 : a.2*q+c.2 ≤ (a.2+c.2)*(2*S+1) := by nlinarith only [h1]
  have ha : a.2 ≤ (a.2+c.2)*(2*S+1) := by nlinarith
  have hc : c.2 ≤ (a.2+c.2)*(2*S+1) := by nlinarith
  unfold aligned
  dsimp only
  split
  · exact hc
  · split
    · exact ha
    · split <;> exact h2

def dividendCap (x : Input) : Nat := (x.2.1.2+x.2.2.2)*(2*x.1+1)

theorem sorted_request_cap (x : Input) : (sortedRequest x).1.1 ≤ dividendCap x :=
  aligned_growth _ _ _ _ (cappedPower_le _ _)

def flatAddWork (x : Input) : Nat :=
  2*((2*x.1).log2+1)+7+4*(dividendCap x).log2+7

theorem sorted_cost (x : Input) :
    sortedPlan.cost x ≤ 2*((2*x.1).log2+1)+5+4*(dividendCap x).log2+7 := by
  have h := finish_cost (sortedRequest x)
  have hl := Nat.log_mono_right (b := 2) (sorted_request_cap x)
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two] at hl
  change 1+cappedPowerLogPlan.cost (sortedPower x)+(1+finishPlan.cost (sortedRequest x)) ≤ _
  rw [cappedPowerLogPlan_cost]
  change 1+(2*((2*x.1).log2+1)+3)+(1+finishPlan.cost (sortedRequest x)) ≤ _
  unfold finishWork at h
  omega

theorem flat_add_cost (x : Input) : flatAddPlan.cost x ≤ flatAddWork x := by
  have h := sorted_cost (sortInput x)
  have he : dividendCap (sortInput x) = dividendCap x := by
    by_cases h : before x <;> simp [sortInput,dividendCap,h,add_comm]
  rw [he] at h
  change 1+sortedPlan.cost (sortInput x) ≤ _
  change sortedPlan.cost (sortInput x) ≤ 2*((2*x.1).log2+1)+5+4*(dividendCap x).log2+7 at h
  unfold flatAddWork
  omega

theorem flat_add_bits (b : Nat) (a c : Words) (ha : Valid b a) (hc : Valid b c) :
    flatAddWork (scale b,a,c) ≤ 10*b+34 := by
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
  have hl := Nat.log_mono_right (b := 2) hp
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at hl
  have hS : 2*scale b = 2^(b+1) := by unfold scale; rw [Nat.pow_succ,Nat.mul_comm]
  unfold flatAddWork
  simp only [hS,Nat.log2_two_pow]
  omega

end BlockFlow.Applications.Circuit.Precision.FloatWords
