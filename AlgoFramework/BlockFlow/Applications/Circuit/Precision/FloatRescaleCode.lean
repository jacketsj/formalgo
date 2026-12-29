import BlockFlow.Applications.Circuit.Precision.FloatRescale
import MachineKit.VerifiedRegion
import Engine.Library.DivisionLoopWord

/-! Word composition for the signed final rescaling. The adjoint
conversion, mantissa product and quotient each use their charged
verified plan. A single final natural flag records the sign.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine Engine.Library MachineKit.Control Engine.FixedGrid

def convertStep := (gridFloatPlan.first RescaleInput).prepare (fun x => (convertArg x,x))

def scaleMulStep := (mulPlan.first RescaleInput).prepare
  (fun y : Words × RescaleInput => (mulArg y.1 y.2,y.2))

def scaleDivStep := (divPlan.first RescaleInput).prepare
  (fun y : Words × RescaleInput => (divArg y.1 y.2,y.2))

def rescalePlan : Algorithm rescaleWords :=
  (((convertStep.thenDo scaleMulStep).thenDo scaleDivStep).map
    (fun y => (if y.2.2.2.2.1.1<y.2.2.2.2.1.2 then 1 else 0,y.1))).congr
    (fun _ => rfl)

def converted (x : RescaleInput) : Words := gridToFloat (convertArg x)
def multiplied (x : RescaleInput) : Words := mulWords (mulArg (converted x) x)

def rescaleWork (x : RescaleInput) : Nat :=
  gridFloatWork (convertArg x)+mulWork (mulArg (converted x) x)+
    divWork (divArg (multiplied x) x)+4

theorem rescale_cost (x : RescaleInput) : rescalePlan.cost x ≤ rescaleWork x := by
  have h1 := grid_float_cost (convertArg x)
  have h2 := mul_cost (mulArg (converted x) x)
  have h3 := div_cost (divArg (multiplied x) x)
  change (1+gridFloatPlan.cost (convertArg x)+(1+mulPlan.cost (mulArg (converted x) x))+
    (1+divPlan.cost (divArg (multiplied x) x)))+1 ≤ _
  unfold rescaleWork
  omega

theorem rescale_work_bits (b W : Nat) (y x : Words) (t : Parts)
    (hy : Valid b y) (hx : Valid b x) (ht : magnitude t ≤ 2^W) :
    rescaleWork (b,scale b,y,t,x) ≤ 28*b+12*W+58 := by
  let w := (b,scale b,y,t,x)
  have hm : adjMagnitude w ≤ 2^W := (normalize_magnitude t).trans ht
  have h1 := grid_float_bits b W (adjMagnitude w) hm
  have hvalid : Valid b (converted w) := (grid_to_float_correct b (adjMagnitude w)).2
  have h2 := mul_work_bits b y (converted w) hy hvalid
  have hp : Valid b (multiplied w) := (mul_correct b y (converted w) hy hvalid).2
  have h3 := div_work_bits b (multiplied w) x hp
  change gridFloatWork (convertArg w)+mulWork (mulArg (converted w) w)+
    divWork (divArg (multiplied w) w)+4 ≤ _
  change gridFloatWork (convertArg w) ≤ _ at h1
  change mulWork (mulArg (converted w) w) ≤ _ at h2
  change divWork (divArg (multiplied w) w) ≤ _ at h3
  omega

/-! Reuse the compiled mobile regions directly. A later action
sees the actual output of each earlier region, never a reopened
arithmetic source expression. -/

/-- Stackless division retains the same mathematical quotient and
the same logarithmic allowance as the ordinary quotient plan. -/
def mobileFinishPlan : Algorithm finish :=
  (DivisionLoop.quotient.first Parts).map (fun z => (z.2,z.1))

theorem mobile_finish_cost (x : QuotientRequest) :
    mobileFinishPlan.cost x ≤ finishWork x := by
  have h := DivisionLoop.cost_le x.1
  change DivisionLoop.quotient.cost x.1+1 ≤ _
  simp only [DivisionLoop.work] at h
  unfold finishWork
  omega

def mobileProductPlan : Algorithm mulWords := mobileFinishPlan.prepare mulRequest
def mobileDivisionPlan : Algorithm divWords := mobileFinishPlan.prepare divRequest

def mobileGridPlan : Algorithm gridToFloat :=
  ((gridLogPlan.thenDo gridPowerPlan).thenDo
    (mobileFinishPlan.prepare (fun x : Nat × GridFrame => gridRequest x.2.1 x.1 x.2.2))).congr
      (fun _ => rfl)

theorem mobile_product_cost (x : Input) : mobileProductPlan.cost x ≤ mulWork x := by
  have h := mobile_finish_cost (mulRequest x)
  change 1+mobileFinishPlan.cost (mulRequest x) ≤ _
  unfold mulWork
  omega

theorem mobile_division_cost (x : Input) : mobileDivisionPlan.cost x ≤ divWork x := by
  have h := mobile_finish_cost (divRequest x)
  change 1+mobileFinishPlan.cost (divRequest x) ≤ _
  unfold divWork
  omega

theorem mobile_grid_cost (x : GridInput) : mobileGridPlan.cost x ≤ gridFloatWork x := by
  let k := x.2.2.log2
  let p := gridPowerInput k x
  let q := cappedPower p.1 p.2
  have hf := mobile_finish_cost (gridRequest k q x)
  have hlog := Nat.log_mono_right (b := 2) (gridRequest_cap x k q (cappedPower_le _ _))
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two] at hlog
  change (1+Library.log2.cost x.2.2+(1+cappedPowerLogPlan.cost p))+
    (1+mobileFinishPlan.cost (gridRequest k q x)) ≤ _
  rw [cappedPowerLogPlan_cost]
  change 1+(2*x.2.2.log2+3)+(1+(2*((max x.2.1 x.2.2).log2+1)+3))+
    (1+mobileFinishPlan.cost (gridRequest k q x)) ≤ _
  unfold gridFloatWork finishWork at *
  omega

noncomputable def gridRegion : VerifiedRegion gridToFloat :=
  verified_bounded(mobileGridPlan,gridFloatWork,mobile_grid_cost)

noncomputable def productRegion : VerifiedRegion mulWords :=
  verified_bounded(mobileProductPlan,mulWork,mobile_product_cost)

noncomputable def divisionRegion : VerifiedRegion divWords :=
  verified_bounded(mobileDivisionPlan,divWork,mobile_division_cost)

noncomputable def convertRegion : VerifiedRegion (fun x : RescaleInput =>
    (converted x,x)) :=
  (verified_action(fun x : RescaleInput => (convertArg x,x))).thenDo
    (gridRegion.first RescaleInput)

noncomputable def scaleMulRegion : VerifiedRegion (fun y : Words × RescaleInput =>
    (mulWords (mulArg y.1 y.2),y.2)) :=
  (verified_action(fun y : Words × RescaleInput => (mulArg y.1 y.2,y.2))).thenDo
    (productRegion.first RescaleInput)

noncomputable def scaleDivRegion : VerifiedRegion (fun y : Words × RescaleInput =>
    (divWords (divArg y.1 y.2),y.2)) :=
  (verified_action(fun y : Words × RescaleInput => (divArg y.1 y.2,y.2))).thenDo
    (divisionRegion.first RescaleInput)

noncomputable def signRegion : VerifiedRegion (fun y : Words × RescaleInput =>
    (if y.2.2.2.2.1.1<y.2.2.2.2.1.2 then 1 else 0,y.1)) :=
  verified_action(fun y : Words × RescaleInput =>
    (if y.2.2.2.2.1.1<y.2.2.2.2.1.2 then 1 else 0,y.1))

noncomputable def rescaleRegion : VerifiedRegion rescaleWords :=
  (((convertRegion.thenDo scaleMulRegion).thenDo scaleDivRegion).thenDo signRegion).congr
    (fun _ => rfl)

theorem region_work (x : RescaleInput) : rescaleRegion.plan.cost x = rescaleWork x := by
  change 1+gridFloatWork (convertArg x)+(1+mulWork (mulArg (converted x) x))+
    (1+divWork (divArg (multiplied x) x))+1 = _
  unfold rescaleWork
  omega

instance : Growth rescaleWork := by
  letI := rescaleRegion.growth
  exact Growth.of_le (g := rescaleRegion.plan.cost) (fun x => (region_work x).ge)

theorem rescaleSolves : rescaleRegion.plan.kernel.Solves
    (fun x y => y = rescaleWords x) rescaleWork :=
  rescaleRegion.plan.correct.bound (fun x => (region_work x).le)

build_word rescaleCompiled from (Mobile.certificate rescaleRegion.code rescaleSolves)

end BlockFlow.Applications.Circuit.Precision.FloatWords
