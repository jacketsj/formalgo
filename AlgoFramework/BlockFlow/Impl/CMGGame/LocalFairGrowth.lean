import BlockFlow.Impl.CMGGame.NaturalCapsGrowth
import BlockFlow.Impl.CMGGame.LocalFairWords
import MachineKit.MobileGrowth

/-! Polynomial live-size budget for one local fair call. The compiled
stages supply the intermediate metric bounds, while the public work
remains their actual sparse charges. -/
namespace BlockFlow.Impl.CMGGame.LocalFairWords
open Engine Engine.RationalWords MachineKit.Control
open BlockFlow.Impl.Fair.PairWords

set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000

instance : Growth (fun x : Input => NaturalCapsWords.work x.1) := Growth.fst _
instance : Growth (fun z : Built => NaturalCapsWords.capWork z.1.2) := Growth.comp NaturalCapsWords.capWork (fun z : Built => z.1.2) (fun z => Growth.MetricPath.le (u := fun z : Built => z.1.2) z)

def builtPrice (x : Input) := NaturalCapsWords.work x.1

theorem builds : buildPlan.kernel.Solves (fun x y => y=buildStage x) builtPrice := buildPlan.correct

def reducePrice (z : Built) := 1+NaturalCapsWords.capWork z.1.2

theorem reduces : reducePlan.kernel.Solves (fun z y => y=reduceStage z) reducePrice := reducePlan.correct
instance : Growth builtPrice := by unfold builtPrice; infer_instance
instance : Growth reducePrice := by unfold reducePrice; infer_instance

noncomputable def buildCode := NaturalCapsWords.keepCode.first (Retained.Shared × Retained.Controls)
noncomputable def reduceCode := compile_invariant_region(reduceTree)
noncomputable def frameTree : InvariantProgram (Kernel.act fairPrepare) := .infer _
noncomputable def frameCode := compile_invariant_region(frameTree)

def invocationPrice (z : Reduced) := Retained.work (fairPrepare z).1

instance : Growth invocationPrice := by
  letI : Growth (fun y : Retained.Input × FairSaved => Retained.work y.1) := Growth.fst _
  have hs : (Kernel.act fairPrepare).Solves (fun z y => y=fairPrepare z) (fun _ => 1) := (Algorithm.act fairPrepare).correct
  exact frameCode.nextGrowth hs (fun y => Retained.work y.1)

instance : Growth work := by
  letI : Growth (fun x : Input => NaturalCapsWords.capWork (NaturalCapsWords.output x.1)) := buildCode.nextGrowth builds (fun z : Built => NaturalCapsWords.capWork z.1.2)
  letI : Growth (fun z : Built => invocationPrice (reduceStage z)) := reduceCode.nextGrowth reduces invocationPrice
  letI : Growth (fun x : Input => Retained.work (fairRequest x)) := buildCode.nextGrowth builds (fun z : Built => invocationPrice (reduceStage z))
  unfold work
  infer_instance

end BlockFlow.Impl.CMGGame.LocalFairWords
