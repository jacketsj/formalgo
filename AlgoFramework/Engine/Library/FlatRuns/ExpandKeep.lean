import Engine.Library.FlatRuns.Expand

/-! Retain the original sparse row source alongside an expanded
payload. The input is moved through the same allocated traversal,
so a later parent or row pass can reuse it without duplication. -/

namespace Engine.Library.FlatRuns.Expand

open Engine

def keepPlan : Algorithm (fun x : Input => (x,output x)) :=
  ((allocatePlan.thenDo (Algorithm.rangeCallsBounded len rowStep rowPlan
    (fun x i => 2*size x i+6) (fun z => (rowPlan_cost z).le))).map
    (fun z => (z.1,z.2.2)))

theorem keepPlan_cost (x : Input) : keepPlan.cost x ≤ work x :=
  plan_cost x

end Engine.Library.FlatRuns.Expand
