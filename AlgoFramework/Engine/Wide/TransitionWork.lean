import Engine.Wide.TransitionCode

/-! # The cost of a physical instruction

Both reads index a single slice. The decoded pointer pays for
one additional pass through the first slice. The instruction
fetch and continuation changes use a fixed number of cells.
-/
namespace Engine.Wide.VM
open MachineKit.Control

theorem read_length (x : Bank.ReadInput) : (Bank.read x).1.length = x.1 := by
  simp [Bank.read,Coordinates.tabulate]

theorem arguments_cost (x : State) :
    argumentsCode.plan.cost x = 8*width x.1+20 := by
  simp only [argumentsCode,VerifiedRegion.thenDo_cost,VerifiedRegion.first_cost,
    issueCode,pointerCode,secondCode,operandsCode,VerifiedRegion.action_cost,
    Bank.read_region_work,Bank.decode_region_work]
  simp only [issue,pointer,second,Bank.decodeCapped,read_length]
  omega

theorem commit_cost (z : Reply × Saved) :
    commitCode.plan.cost z = 2*width z.2.2.2.2+7 := by
  simp only [commitCode,VerifiedRegion.thenDo_cost,VerifiedRegion.first_cost,
    storeCode,finishCode,VerifiedRegion.action_cost,Bank.write_region_work,store]
  omega

theorem step_cost (a : Arithmetic) (x : State) :
    (stepCode a).plan.cost x = 10*width x.1+27+a.code.plan.cost (arguments x).1 := by
  rw [stepCode,VerifiedRegion.thenDo_cost,VerifiedRegion.thenDo_cost,
    arguments_cost,VerifiedRegion.first_cost,commit_cost]
  change 8*width x.1+20+a.code.plan.cost (arguments x).1+(2*width x.1+7) = _
  omega

end Engine.Wide.VM
