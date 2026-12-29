import BlockFlow.Gen.GridCertificate.Words.Plan

/-! Retain the actual integer certificate input alongside its
computed stopping flags. The accepted positive branch consumes
the carried graph, flow and cost arrays for integral recovery. -/

namespace BlockFlow.Gen.GridCertificate.Words
open Engine MachineKit.Control

/-- One complete integer scan followed by exact comparison
flags, preserving the original graph and numerical arrays. -/
def retainedPlan : Algorithm (fun a : Input => (a,output a)) :=
  ((Algorithm.rangeCalls (fun a : Input => a.1.2.1) update visitPlan).prepare
    (fun a : Input => (a,((0,0),(0,0))))).map (fun z => (z.1,finish (denom z.1) z.2))

-- Sketch: Return one fixed retained frame in place of the
-- two original finish projections.
theorem retainedPlan_cost (a : Input) : retainedPlan.cost a≤work a := by
  have h := plan_cost a
  have he : retainedPlan.cost a+1=plan.cost a := by
    simp only [retainedPlan,plan,sumsPlan,Algorithm.map,Algorithm.prepare,Algorithm.thenDo,Algorithm.act]
  omega

theorem retainedSolves : retainedPlan.kernel.Solves (fun x y => y=(x,output x)) work :=
  retainedPlan.correct.bound retainedPlan_cost

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
build_word retainedCompiled from retainedSolves

end BlockFlow.Gen.GridCertificate.Words
