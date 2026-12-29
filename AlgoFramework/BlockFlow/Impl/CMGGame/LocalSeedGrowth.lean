import BlockFlow.Impl.CMGGame.NaturalCapsGrowth
import BlockFlow.Impl.CMGGame.LocalSeedWords
import MachineKit.MobileGrowth

/-! Word-size growth of the fixed initialized node regions follows
from the checked degree scan and one canonical reduction pass. -/
namespace BlockFlow.Impl.CMGGame.LocalSeedWords
open Engine Engine.RationalWords MachineKit.Control
open BlockFlow.Impl.CMGPrep LocalSetupWords
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
noncomputable def weightCode := compile_invariant_region(weightTree)
noncomputable def reducePrepTree : InvariantProgram (Kernel.act reducePrepare) := .infer _
noncomputable def reducePrepCode := compile_invariant_region(reducePrepTree)
def weightPrice (x : Input) := 1+NaturalWeightsWords.work x.2.1
theorem weights : weightPlan.kernel.Solves (fun x y => y=weighted x) weightPrice := weightPlan.correct
instance : Growth weightPrice := by
  letI : Growth (fun x : Input => NaturalWeightsWords.work x.2.1) := Growth.comp NaturalWeightsWords.work (fun x : Input => x.2.1) (fun x => Growth.MetricPath.le (u := fun z : Input => z.2.1) x)
  unfold weightPrice; infer_instance
instance : Growth work := by
  letI : Growth (fun z : NaturalCapsWords.Output × Saved => NaturalCapsWords.capWork z.1) := Growth.fst _
  have hs : (Kernel.act reducePrepare).Solves (fun x y => y=reducePrepare x) (fun _ => 1) := (Algorithm.act reducePrepare).correct
  letI : Growth (fun z : Weighted => NaturalCapsWords.capWork (reducePrepare z).1) := reducePrepCode.nextGrowth hs (fun z => NaturalCapsWords.capWork z.1)
  letI : Growth (fun x : Input => NaturalCapsWords.capWork (reducePrepare (weighted x)).1) := weightCode.nextGrowth weights (fun z : Weighted => NaturalCapsWords.capWork (reducePrepare z).1)
  have he (x : Input) : HistoryReplay.seedWork (seedPrepare (reduced (weighted x))).1=T x.1+(NaturalWeightsWords.m x.2.1+2*NaturalWeightsWords.n x.2.1)*T x.1+3 := rfl
  letI : Growth (fun x : Input => NaturalWeightsWords.work x.2.1) := Growth.comp NaturalWeightsWords.work (fun x : Input => x.2.1) (fun x => Growth.MetricPath.le (u := fun z : Input => z.2.1) x)
  letI : Growth (fun x : Input => T x.1+(NaturalWeightsWords.m x.2.1+2*NaturalWeightsWords.n x.2.1)*T x.1+3) := by unfold T NaturalWeightsWords.m NaturalWeightsWords.n; infer_instance
  letI : Growth (fun x : Input => HistoryReplay.seedWork (seedPrepare (reduced (weighted x))).1) := Growth.of_le (g := fun x : Input => T x.1+(NaturalWeightsWords.m x.2.1+2*NaturalWeightsWords.n x.2.1)*T x.1+3) (fun x => (he x).le)
  letI : Growth (fun x : Input => NaturalWeightsWords.n x.2.1) := by unfold NaturalWeightsWords.n; infer_instance
  unfold work; infer_instance
end BlockFlow.Impl.CMGGame.LocalSeedWords
