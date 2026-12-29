import BlockFlow.Ipm.Nonlinear.Words.Runtime.BlockCorrection
import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualWords
import MachineKit.VerifiedRegionWork
import MachineKit.VerifiedWord

/-! # Executable aggregate price correction
Both squared-grid numerators are converted toward zero by the
existing charged stackless quotient. The ordinary-grid price
correction then uses the existing native word plan. Only scalar
fields are retained, so no array traversal is needed. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.AggregateWords
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Price
open Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Portable

/-- Grid, inverse cap, current price, signed squared-grid delta,
and nonnegative squared-grid block rate. -/
abbrev Input := Nat × Nat × Parts × Parts × Nat

def output (x : Input) : Parts := aggregateCorrection x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def downD : Algorithm (fun x : Input => (downGrid x.1 x.2.2.2.1,x)) :=
  (ResidualWords.downPlan.first Input).prepare (fun x : Input => ((x.1,x.2.2.2.1),x))

def downR : Algorithm (fun x : Parts × Input => (downGrid x.2.1 (x.2.2.2.2.2,0),x)) :=
  (ResidualWords.downPlan.first (Parts × Input)).prepare
    (fun x : Parts × Input => ((x.2.1,(x.2.2.2.2.2,0)),x))

def preparePlan : Algorithm (fun x : Input => aggregateCorrectionInput x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  (downD.thenDo downR).map (fun y => (y.2.2.1,y.2.2.2.1,y.2.2.2.2.1,(y.2.2.1,0),(0,0),y.2.1,y.1))

def plan : Algorithm output := preparePlan.thenDo correctionPlan

def retainedPlan : Algorithm (fun x : Input => (x,output x)) :=
  ((plan.first Input).prepare (fun x : Input => (x,x))).map Prod.swap

def work (x : Input) : Nat :=
  4*(absNumerator x.2.2.2.1).log2+4*x.2.2.2.2.log2+
    4*Dyadic.level x.1 (absNumerator x.2.2.1)+2*(x.2.1.log2+1)+40

private theorem down_cost (n : Nat) (d : Parts) :
    ResidualWords.downPlan.cost (n,d)≤4*(absNumerator d).log2+9 := by
  have h := ofRatioLoopPlan_cost (1,d,n)
  rw [show ofRatioWork (1,d,n)=4*(absNumerator d).log2+8 by
    simp [ofRatioWork,ratioDividend,absNumerator]] at h
  change 1+ofRatioLoopPlan.cost (1,d,n)≤_
  omega

private theorem correction_cost (x : CorrectionInput) : correctionPlan.cost x =
    4*Dyadic.level x.1 (absNumerator x.2.2.1)+2*(x.2.1.log2+1)+17 := by
  change 1+Dyadic.forwardPlan.cost (x.1,x.2.2.1)+1+
    Dyadic.inversePlan.cost (x.1,x.2.1,correctionExponent x)=_
  rw [Dyadic.forwardPlan_cost,Dyadic.inversePlan_cost]
  unfold absNumerator
  dsimp only
  omega

theorem retained_cost (x : Input) : retainedPlan.cost x≤work x := by
  have hd := down_cost x.1 x.2.2.2.1
  have hr := down_cost x.1 (x.2.2.2.2,0)
  have he : absNumerator (x.2.2.2.2,0)=x.2.2.2.2 := by simp [absNumerator,FixedGrid.normalize,magnitude]
  rw [he] at hr
  change 1+((1+ResidualWords.downPlan.cost (x.1,x.2.2.2.1)+
    (1+ResidualWords.downPlan.cost (x.1,(x.2.2.2.2,0)))+1)+
    correctionPlan.cost (aggregateCorrectionInput x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))+1≤_
  rw [correction_cost]
  change 1+((1+ResidualWords.downPlan.cost (x.1,x.2.2.2.1)+
    (1+ResidualWords.downPlan.cost (x.1,(x.2.2.2.2,0)))+1)+
    (4*Dyadic.level x.1 (absNumerator x.2.2.1)+2*(x.2.1.log2+1)+17))+1≤_
  unfold work
  omega

theorem plan_cost (x : Input) : plan.cost x≤work x := by
  have h := retained_cost x
  change 1+plan.cost x+1≤work x at h
  omega

-- Every logarithmic allowance is evaluated at the actual normalized
-- dividend or quotient level, including zero and malformed scalars.
theorem work_bits (x : Input) (B D R C : Nat)
    (hb : Dyadic.level x.1 (absNumerator x.2.2.1)≤B)
    (hd : absNumerator x.2.2.2.1≤2^D) (hr : x.2.2.2.2≤2^R) (hc : x.2.1≤2^C) :
    work x≤4*(B+D+R)+2*(C+1)+40 := by
  have log_bound {v W : Nat} (h : v≤2^W) : v.log2≤W := by
    have hlog := Nat.log_mono_right (b:=2) h
    rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at hlog
    exact hlog
  have hd' := log_bound hd
  have hr' := log_bound hr
  have hc' := log_bound hc
  unfold work
  omega

-- A uniform bit budget for all original magnitudes also bounds
-- the quotient level of the forward regularizer.
theorem work_uniform (x : Input) (W : Nat)
    (hn : x.1≤2^W) (hv : absNumerator x.2.2.1≤2^W)
    (hd : absNumerator x.2.2.2.1≤2^W) (hr : x.2.2.2.2≤2^W) (hc : x.2.1≤2^W) :
    work x≤14*W+46 := by
  have hsum : absNumerator x.2.2.1+x.1≤2^(W+1) :=
    (Nat.add_le_add hv hn).trans_eq (by rw [pow_succ]; omega)
  have hdiv : (absNumerator x.2.2.1+x.1)/x.1≤2^(W+1) :=
    (Nat.div_le_self _ _).trans hsum
  have hlog := Nat.log_mono_right (b:=2) hdiv
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at hlog
  have h := work_bits x (W+1) W W W hlog hd hr hc
  omega

open Engine.WordMetric in
private theorem input_bounds (x : Input) :
    let M := inputMetric x
    absNumerator x.2.2.2.1≤2*M ∧ x.2.2.2.2≤M ∧ Dyadic.level x.1 (absNumerator x.2.2.1)≤3*M ∧ x.2.1≤M := by
  dsimp only
  let M := inputMetric x
  have h := fits_metric x
  obtain ⟨hn,h⟩ := (prod_iff _ _ _).mp h
  obtain ⟨hc,h⟩ := (prod_iff _ _ _).mp h
  obtain ⟨hv,h⟩ := (prod_iff _ _ _).mp h
  obtain ⟨hd,hR⟩ := (prod_iff _ _ _).mp h
  have hn' : x.1≤M := (nat_iff _ _).mp hn
  have hc' : x.2.1≤M := (nat_iff _ _).mp hc
  have hR' : x.2.2.2.2≤M := (nat_iff _ _).mp hR
  have bound (p : Parts) (hp : Fits M p) : absNumerator p≤2*M := by
    obtain ⟨h₁,h₂⟩ := (prod_iff _ _ _).mp hp
    have h₁' := (nat_iff _ _).mp h₁
    have h₂' := (nat_iff _ _).mp h₂
    exact (normalize_magnitude p).trans (by unfold magnitude; omega)
  have hv' := bound _ hv
  have hd' := bound _ hd
  refine ⟨hd',hR',?_,hc'⟩
  unfold Dyadic.level Library.ratioLength
  change ((absNumerator x.2.2.1+x.1)/x.1).log2≤3*M
  exact (Nat.log2_le_self _).trans ((Nat.div_le_self _ _).trans ((Nat.add_le_add hv' hn').trans_eq (by ring)))

instance : Growth work := by
  apply Growth.of_le (g:=fun x : Input => 50*(inputMetric x+1))
  intro x
  obtain ⟨hd,hr,hb,hc⟩ := input_bounds x
  have hd' := (Nat.log2_le_self _).trans hd
  have hr' := (Nat.log2_le_self _).trans hr
  have hc' := (Nat.log2_le_self _).trans hc
  unfold work
  omega

set_option maxHeartbeats 3000000 in
-- Compose the three scalar plans and retain their original fields.
noncomputable def region : VerifiedRegion (fun x : Input => (x,output x)) :=
  verified_bounded(retainedPlan,work,retained_cost)

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Input) (y : Input × Parts) => y=(x,output x)⟩ (fun x => C*total work x) := region.word
#machine_check word

end BlockFlow.Ipm.Nonlinear.Words.Runtime.AggregateWords
