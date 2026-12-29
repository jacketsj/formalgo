import BlockFlow.Impl.Finite.StageWords.Controller.Public
import MachineKit.MobileGrowth
import MachineKit.Retain

/-! Compiled public scalar preparation from the actual original
edge list. Its single retained sum/maximum scan determines
both logarithm charges, followed by the two capped powers. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Public
open Engine Engine.Library MachineKit.Control

def statsFee (x : Input) := x.1.2.2.2.length+3
theorem statsPlan_cost (x : Input) : statsPlan.cost x≤ statsFee x := by
  change 1+(x.1.2.2.2.length+1)+1≤_
  unfold statsFee
  omega
instance : Growth statsFee := by unfold statsFee; infer_instance

theorem statsSolves : statsPlan.kernel.Solves (fun x y=>y=(x,sumPeak x)) statsFee := statsPlan.correct.bound statsPlan_cost
noncomputable def statsTree : InvariantProgram statsPlan.kernel := .infer _
noncomputable def statsCode := compile_invariant_region(statsTree)

instance : Growth (fun z : StatsFrame => (scale z.1 z.2.2-1).log2+1) := by
  unfold scale
  infer_instance
instance : Growth ell := statsCode.nextGrowth statsSolves (fun z : StatsFrame => (scale z.1 z.2.2-1).log2+1)
instance : Growth (fun x : Input => (sumPeak x).1.log2) :=
  statsCode.nextGrowth statsSolves (fun z : StatsFrame => z.2.1.log2)
instance : Growth work := by unfold work; infer_instance

theorem solves : plan.kernel.Solves (fun x y=>y=output x) work := plan.correct.bound plan_cost
noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.thenDo (.cached statsCode statsTree) (.infer _))
    (.infer _)) (.infer _)) (.infer _)) (.infer _)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Finite.Outer.StageWords.Public
