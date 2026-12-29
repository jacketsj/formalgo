import BlockFlow.Applications.Circuit.Precision.FloatRescaleCode
import BlockFlow.Applications.Circuit.Precision.FloatShareCode
import Engine.FixedGridRatioLoopPlan

/-! # Retainable scalar regions

The physical table executor calls the existing floating and grid
kernels. Division uses the stackless variant so each invocation
requires only a fixed number of scratch words. Addition and shares
reuse the same capped alignment and exactly the previously priced
mathematical quotient.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords
open Engine Engine.Library Engine.FixedGrid MachineKit.Control

def mobileSortedPlan : Algorithm (fun x : Input => finish (sortedRequest x)) :=
  ((cappedPowerLogPlan.first Input).prepare (fun x => (sortedPower x,x))).thenDo
    (mobileFinishPlan.prepare sortedAfter)

def mobileAddPlan : Algorithm addWords :=
  (mobileSortedPlan.prepare sortInput).congr (fun x => by rw [sortInput_eq]; rfl)

theorem mobile_sorted_cost (x : Input) :
    mobileSortedPlan.cost x ≤ 2*((2*x.1).log2+1)+5+4*(dividendCap x).log2+7 := by
  have h := mobile_finish_cost (sortedRequest x)
  have hl := Nat.log_mono_right (b := 2) (sorted_request_cap x)
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two] at hl
  change 1+cappedPowerLogPlan.cost (sortedPower x)+(1+mobileFinishPlan.cost (sortedRequest x)) ≤ _
  rw [cappedPowerLogPlan_cost]
  change 1+(2*((2*x.1).log2+1)+3)+(1+mobileFinishPlan.cost (sortedRequest x)) ≤ _
  unfold finishWork at h
  omega

theorem mobile_add_cost (x : Input) : mobileAddPlan.cost x ≤ flatAddWork x := by
  have h := mobile_sorted_cost (sortInput x)
  have he : dividendCap (sortInput x) = dividendCap x := by
    by_cases h : before x <;> simp [sortInput,dividendCap,h,add_comm]
  rw [he] at h
  change 1+mobileSortedPlan.cost (sortInput x) ≤ _
  change mobileSortedPlan.cost (sortInput x) ≤ 2*((2*x.1).log2+1)+5+4*(dividendCap x).log2+7 at h
  unfold flatAddWork
  omega

noncomputable def additionRegion : VerifiedRegion addWords :=
  verified_bounded(mobileAddPlan,flatAddWork,mobile_add_cost)

def mobileSharePlan : Algorithm shareWords :=
  (((cappedPowerLogPlan.first Input).prepare (fun x => (sharePowerInput x,x))).thenDo
    (DivisionLoop.quotient.prepare shareAfter)).congr (fun _ => rfl)

theorem mobile_share_cost (x : Input) : mobileSharePlan.cost x ≤ shareWork x := by
  have hq := DivisionLoop.quotient_cost_le (shareRequest x).1 (shareRequest x).2
  have hl := Nat.log_mono_right (b := 2) (share_request_cap x)
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two] at hl
  change 1+cappedPowerLogPlan.cost (sharePowerInput x)+(1+DivisionLoop.quotient.cost
    ((shareRequest x).1,(shareRequest x).2)) ≤ _
  rw [cappedPowerLogPlan_cost]
  have he : (sharePowerInput x).2 = 2*x.1 := by
    by_cases h : before x <;> simp [sharePowerInput,sortedPower,sortInput,h]
  rw [he]
  unfold shareWork
  omega

noncomputable def shareRegion : VerifiedRegion shareWords :=
  verified_bounded(mobileSharePlan,shareWork,mobile_share_cost)

instance : Growth ofRatioWork := by unfold ofRatioWork; infer_instance

noncomputable def transferRegion : VerifiedRegion (fun x : RatioInput =>
    ofRatio x.1 x.2.1 x.2.2) :=
  verified_bounded(ofRatioLoopPlan,ofRatioWork,ofRatioLoopPlan_cost)

end BlockFlow.Applications.Circuit.Precision.FloatWords
