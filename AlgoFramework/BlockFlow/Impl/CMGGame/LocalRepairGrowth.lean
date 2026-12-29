import BlockFlow.Impl.CMGGame.LocalRepairWords
import BlockFlow.Impl.CMGGame.LocalFairGrowth
import MachineKit.MobileGrowth

/-! The fixed local repair has a polynomial live metric bound by
composition of the checked boundary scan and fair call. -/
namespace BlockFlow.Impl.CMGGame.LocalRepairWords
open Engine Engine.RationalWords MachineKit.Control
open BlockFlow.Impl.Repair BlockFlow.Impl.CMGPrep LocalRoundWords
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
noncomputable def outerPrepTree : InvariantProgram (Kernel.act outerPrepare) := .infer _
noncomputable def outerPrepCode := compile_invariant_region(outerPrepTree)
noncomputable def outerCode := compile_invariant_region(outerTree)
noncomputable def fairPrepTree : InvariantProgram (Kernel.act fairPrepare) := .infer _
noncomputable def fairPrepCode := compile_invariant_region(fairPrepTree)
def outerPrice (x : Input) := 1+NaturalOuterWords.work (outerPrepare x).1
theorem outers : outerPlan.kernel.Solves (fun x y => y=outerStage x) outerPrice := outerPlan.correct
instance : Growth (fun x : Input => NaturalOuterWords.work (outerPrepare x).1) := by
  letI : Growth (fun z : NaturalOuterWords.Source × OuterSaved => NaturalOuterWords.work z.1) := Growth.fst _
  have hs : (Kernel.act outerPrepare).Solves (fun x y => y=outerPrepare x) (fun _ => 1) := (Algorithm.act outerPrepare).correct
  exact outerPrepCode.nextGrowth hs (fun z => NaturalOuterWords.work z.1)
instance : Growth outerPrice := by unfold outerPrice; infer_instance
instance : Growth work := by
  have hs : (Kernel.act fairPrepare).Solves (fun x y => y=fairPrepare x) (fun _ => 1) := (Algorithm.act fairPrepare).correct
  letI : Growth (fun z : Outer => LocalFairWords.work (fairPrepare z)) := fairPrepCode.nextGrowth hs LocalFairWords.work
  letI : Growth (fun x : Input => LocalFairWords.work (fairPrepare (outerStage x))) := outerCode.nextGrowth outers (fun z : Outer => LocalFairWords.work (fairPrepare z))
  letI : Growth (fun x : Input => NaturalWeightsWords.n (graph x.1)) := by unfold NaturalWeightsWords.n graph; infer_instance
  unfold work; infer_instance
end BlockFlow.Impl.CMGGame.LocalRepairWords
