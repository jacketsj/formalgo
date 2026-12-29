import BlockFlow.Impl.Finite.StageWords.Controller.RefineLocalMachine
import BlockFlow.Impl.Finite.StageWords.Controller.RefinePlan
import MachineKit.VerifiedMoving

/-! Independently checked primitive numerical regions. All
logarithms and powers used by a raw dynamic configuration
have actual metered implementations. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library MachineKit.Control
open BlockFlow.Impl.Settings BlockFlow.Impl.Finite BlockFlow.Gen.BinaryReplay
open Engine.FixedGrid.Storage

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

noncomputable def powerCode := compile_invariant_region(InvariantProgram.infer Library.cappedPowerPlan.kernel)
noncomputable def powerRegion : VerifiedRegion (fun x : ℕ × ℕ => Library.cappedPower x.1 x.2) :=
  VerifiedRegion.ofBound Library.cappedPowerPlan powerCode (fun x=>2*x.1+3) (fun _=>le_rfl)
noncomputable def clogCode := compile_invariant_region(InvariantProgram.infer Words.clogPlan.kernel)
def clogFee (n : ℕ) := 2*n+6
instance : Growth clogFee := by
  unfold clogFee
  exact Growth.add (f:=fun n : ℕ=>2*n) (g:=fun _=>6)
noncomputable def clogRegion : VerifiedRegion Words.clog :=
  VerifiedRegion.ofBound Words.clogPlan clogCode clogFee (fun n=>
    (Words.clogPlan_cost _).trans (by unfold clogFee; have h := Words.clog_le n; omega))

def widthSource (x : ℕ × ℕ × ℕ) := publicWidth x.1 x.2.1 x.2.2
noncomputable def widthPrep := verified_moving_action(fun x : ℕ × ℕ × ℕ => (x.1+1,x))
noncomputable def widthFinish := verified_moving_action(fun z : ℕ × (ℕ × ℕ × ℕ) =>
  settingsWidthCoeff*(112*z.2.2.1+z.1)+(localCoeff z.2.1+z.2.2.2+32)*z.2.2.1)
/-- The actual dynamic configuration uses the checked ceiling
logarithm, followed by the fixed-degree width formula. -/
noncomputable def widthRegion : VerifiedRegion widthSource :=
  ((widthPrep.thenDo (clogRegion.first (ℕ × ℕ × ℕ))).thenDo widthFinish).congr
    (fun x=>by unfold widthSource publicWidth; rw [Words.clog_eq])

noncomputable def splitRegion : VerifiedRegion Split.output :=
  VerifiedRegion.ofBound Split.plan Split.code Split.work (fun x=>(Split.plan_cost x).le)
instance : Growth HeaderGuard.work := by
  letI : Growth (fun x : HeaderGuard.Input=>RawMetricPlan.work x.1) := Growth.fst (RawMetricPlan.work (A:=BlockFlow.Impl.Finite.Serialization.PayloadHeader.Input))
  unfold HeaderGuard.work
  infer_instance
noncomputable def headerGuardRegion : VerifiedRegion (fun x : HeaderGuard.Input => (x.1,HeaderGuard.ok x)) :=
  VerifiedRegion.ofBound HeaderGuard.plan HeaderGuard.code HeaderGuard.work (fun x=>(HeaderGuard.plan_cost x).le)

-- Sketch: Both point scans have one constant-priced local call
-- per actual stored numerator, independently of their values.
def pointGuardFee (x : PointGuard.Input) := 4*(x.1.1.length+x.1.2.length)+7
instance : Growth pointGuardFee := by unfold pointGuardFee; infer_instance
theorem pointGuard_cost (x : PointGuard.Input) : PointGuard.plan.cost x ≤ pointGuardFee x := by
  let p := Algorithm.act (fun z : PointGuard.Input × ℕ × ℕ => PointGuard.primalEntry z.1 z.2.1 z.2.2)
  let q := Algorithm.act (fun z : PointGuard.Input × ℕ × ℕ => PointGuard.priceEntry z.1 z.2.1 z.2.2)
  let y := (List.range x.1.1.length).foldl (PointGuard.primalEntry x) 1
  have hp := Algorithm.rangeCalls_cost_le (fun x : PointGuard.Input=>x.1.1.length)
    PointGuard.primalEntry p (fun _ _=>1) (fun _=>le_rfl) (x,1)
  have hq := Algorithm.rangeCalls_cost_le (fun x : PointGuard.Input=>x.1.2.length)
    PointGuard.priceEntry q (fun _ _=>1) (fun _=>le_rfl) (x,y)
  simp only [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id] at hp hq
  change 1+(Algorithm.rangeCalls _ _ p).cost (x,1)+(Algorithm.rangeCalls _ _ q).cost (x,y) ≤ _
  unfold pointGuardFee
  omega
noncomputable def pointGuardRegion : VerifiedRegion (fun x : PointGuard.Input => (x,PointGuard.test x)) :=
  VerifiedRegion.ofBound PointGuard.plan PointGuard.code pointGuardFee pointGuard_cost

def splitGuardFee (x : SplitGuard.Input) := 4*x.1.length+5
instance : Growth splitGuardFee := by unfold splitGuardFee; infer_instance
-- Sketch: The only index loop scans the actual split numerators.
theorem splitGuard_cost (x : SplitGuard.Input) : SplitGuard.plan.cost x ≤ splitGuardFee x := by
  let p := Algorithm.act (fun z : SplitGuard.Input × ℕ × ℕ => SplitGuard.tick z.1 z.2.1 z.2.2)
  have h := Algorithm.rangeCalls_cost_le (fun x : SplitGuard.Input=>x.1.length)
    SplitGuard.tick p (fun _ _=>1) (fun _=>le_rfl) (x,1)
  simp only [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id] at h
  change 1+(Algorithm.rangeCalls _ _ p).cost (x,1)+1 ≤ _
  unfold splitGuardFee
  omega
noncomputable def splitGuardRegion : VerifiedRegion (fun x : SplitGuard.Input => (x,SplitGuard.test x)) :=
  VerifiedRegion.ofBound SplitGuard.plan SplitGuard.code splitGuardFee splitGuard_cost

def retryGuardFee (x : RetryGuard.Input) := 4*x.1.1.1.2.1.1.length+5
instance : Growth retryGuardFee := by unfold retryGuardFee; infer_instance
noncomputable def retryGuardRegion : VerifiedRegion (fun x : RetryGuard.Input => (x.1,RetryGuard.ok x)) :=
  VerifiedRegion.ofBound RetryGuard.physicalPlan RetryGuard.code retryGuardFee RetryGuard.plan_cost

noncomputable def tapeCode := compile_invariant_region(InvariantProgram.infer TapeWords.plan.kernel)
noncomputable def tapeRegion : VerifiedRegion (fun x : TapeWords.Input => (x,TapeWords.output x)) :=
  VerifiedRegion.ofBound TapeWords.plan tapeCode (fun x=>3*x.2.2+4) (fun x=>(TapeWords.plan_cost x).le)

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
