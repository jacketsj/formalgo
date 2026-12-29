import BlockFlow.Ipm.Nonlinear.Words.Update.Vector

namespace BlockFlow.Ipm.Nonlinear.Words.Update
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.NaturalMassTree

-- Sketch: use Algorithm.foldFrom put, replacePlan, then columnWritesPlan.
def plan : Algorithm apply :=
  let primal := ((Algorithm.foldFrom put).first (Shape × Nat × Updates.BlockOutput × List Nat)).prepare
    (fun x : Input => ((x.2.2.1,x.2.2.2.2.1),(x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.2)))
  let leaf := ((replacePlan.first (ApplyEnv × Storage.Dynamic)).prepare
    (fun x : Storage.Dynamic × Shape × Nat × Updates.BlockOutput × List Nat =>
      ((x.2.1.2.2.1,x.2.1.2.2.2,x.2.2.2.2,x.2.1.1+x.2.2.1,x.2.2.2.1.2),
        ((x.2.1,x.2.2.2.1.1),x.1)))).map (fun z => (z.2.1,(z.2.2,z.1)))
  (primal.thenDo leaf).thenDo columnWritesPlan

-- Sketch: one scan of the member list, one block leaf and two heap
-- paths for each output column.
theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  let a := x.1
  let out := x.2.2.2.1
  let arg : ReplaceInput := (a.2.2.1,a.2.2.2,x.2.2.2.2.2,a.1+x.2.1,out.2)
  have h₁ := replacePlan_cost_le arg
  have h₂ := columnWritesPlan_cost_le ((a,out.1),start x)
  change 1+(x.2.2.1.length+1+1)+(1+replacePlan.cost arg+1)+
    columnWritesPlan.cost ((a,out.1),start x) ≤ _
  change replacePlan.cost arg ≤ 2*(a.2.2.1+1)+6 at h₁
  change columnWritesPlan.cost ((a,out.1),start x) ≤ out.1.length*(priceWriteWork a+4)+4 at h₂
  change _ ≤ x.2.2.1.length+2*(a.2.2.1+1)+20+out.1.length*(priceWriteWork a+4)
  omega

end BlockFlow.Ipm.Nonlinear.Words.Update
