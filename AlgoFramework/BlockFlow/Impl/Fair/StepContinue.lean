import BlockFlow.Impl.Fair.StepPrepare

/-! # Route and publish the next active state

The graph, current capacities and configuration stay in the same
order at every step. The continuation takes the new cut, flow, value
and count from the checked advance program.
-/

namespace BlockFlow.Impl.Fair.StepWords
open Engine MachineKit.Control WeightLoop

abbrev Routed := Solve.Output × Extra
abbrev Saved := Nat × Static
abbrev Commit := AdvanceWords.Input × Saved

def commit (z : Routed) : Commit := ((z.2.1.1,z.1,z.2.1.2),z.2.1.1.1,z.2.2)

def publish (z : AdvanceWords.Active × Saved) : Output :=
  let a := z.1
  let b := z.2.2
  (1,(z.2.1,b.1,(a.1,b.2.2.2.1),b.2.2.2.2,a.2.1),(b.2.1,b.2.2.1),a.2.2)

def routed (x : Ready) := commit (DynamicRoute.result x.1,x.2)
def next (x : Ready) := publish (AdvanceWords.output (routed x).1,(routed x).2)

def route : Algorithm DynamicRoute.result :=
  ⟨DynamicRoute.program.kernel,DynamicRoute.work,DynamicRoute.solves⟩

def routePlan : Algorithm next :=
  (((route.first Extra).map commit).thenDo (AdvanceWords.plan.first Saved)).map publish

def routePrice (x : Ready) :=
  DynamicRoute.work x.1 + 1 + AdvanceWords.work (routed x).1 + 1

theorem routes : routePlan.kernel.Solves (fun x y => y = next x) routePrice :=
  routePlan.correct

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

noncomputable def routeTree : InvariantProgram routePlan.kernel :=
  .thenDo (.thenDo (.thenDo (.retain DynamicRoute.code DynamicRoute.tree Extra)
    (.infer (Kernel.act commit))) (.retain AdvanceWords.code AdvanceWords.tree Saved))
    (.infer (Kernel.act publish))

noncomputable def routeCode := compile_invariant_region(routeTree)

-- Sketch: Neither the flow price nor the cut price uses the
-- contents or length of the returned buffer. Both read the old state.
instance routeGrowth : Growth routePrice := by
  letI := Growth.fst (B := Extra) DynamicRoute.work
  haveI : Growth (fun x : Ready => AdvanceWords.work (routed x).1) := by
    unfold AdvanceWords.work AdvanceWords.loadFlow AdvanceWords.loadCut
      UncrossWords.work UncrossWords.size ResidualScan.work ResidualScan.start
      ResidualScan.size Engine.RationalWords.IndexFold.work
      Engine.RationalWords.ZipFold.work Engine.RationalWords.ScatterFold.work
      Engine.RationalWords.ZipFold.size Engine.RationalWords.Guard.work
      Engine.RationalWords.Guard.cap routed commit
    dsimp only
    infer_instance
  unfold routePrice
  infer_instance

end BlockFlow.Impl.Fair.StepWords
