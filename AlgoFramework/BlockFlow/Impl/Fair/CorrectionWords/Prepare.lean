import BlockFlow.Impl.Fair.CorrectionWords.Storage

/-! # Physical preparation and dispatch of the symmetric routing request -/

namespace BlockFlow.Impl.Fair.CorrectionWords
open Engine Engine.RationalWords MachineKit.Control WeightLoop

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

noncomputable def cloneTree : InvariantProgram clone.kernel := .infer _
noncomputable def cloneCode := compile_invariant_region(cloneTree)

noncomputable def scaleTree : InvariantProgram scalePlan.kernel :=
  .thenDo (.infer (Kernel.act stage)) (.retain Broadcast.code Broadcast.tree Carry)

noncomputable def prepTree : InvariantProgram prepare.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.thenDo scaleTree (.infer (Kernel.act splitData)))
    (.retain cloneCode cloneTree Single)) (.infer (Kernel.act restore)))
      (.infer (fill.first Input).kernel)) (.infer (Kernel.act assemble))

noncomputable def prepCode := compile_invariant_region(prepTree)

def routed (x : Ready) : Routed := (DynamicRoute.result x.1,x.2)
def dispatch : Algorithm routed :=
  (⟨DynamicRoute.program.kernel,DynamicRoute.work,DynamicRoute.solves⟩ :
    Algorithm DynamicRoute.result).first Input

def routePrice (x : Ready) := DynamicRoute.work x.1
theorem routes : dispatch.kernel.Solves (fun x y => y = routed x) routePrice := dispatch.correct

instance : Growth routePrice := Growth.fst (B := Input) DynamicRoute.work

noncomputable def routeTree : InvariantProgram dispatch.kernel :=
  .retain DynamicRoute.code DynamicRoute.tree Input
noncomputable def routeCode := DynamicRoute.code.first Input

end BlockFlow.Impl.Fair.CorrectionWords
