import Engine.Wide.Transition
import MachineKit.VerifiedRegionWork
import MachineKit.VerifiedMoving

/-! # Verify the branch-free physical schedule of a single tick -/
namespace Engine.Wide.VM
open MachineKit.Control

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4000000

noncomputable def issueCode := verified_moving_action(issue)
noncomputable def pointerCode := verified_moving_action(pointer)
noncomputable def secondCode := verified_moving_action(second)
noncomputable def operandsCode := verified_moving_action(operands)
noncomputable def storeCode := verified_moving_action(store)
noncomputable def finishCode :=
  verified_moving_action(fun z : List Nat × Header => (z.2,z.1))

noncomputable def argumentsCode : VerifiedRegion arguments :=
  (((((issueCode.thenDo (Bank.readRegion.first HeaderRow)).thenDo pointerCode).thenDo
    (Bank.decodeRegion.first Pending)).thenDo secondCode).thenDo
    (Bank.readRegion.first Located)).thenDo operandsCode

noncomputable def commitCode : VerifiedRegion commit :=
  (storeCode.thenDo (Bank.writeRegion.first Header)).thenDo finishCode

noncomputable def stepCode (a : Arithmetic) : VerifiedRegion (step a) :=
  (argumentsCode.thenDo (a.code.first Saved)).thenDo commitCode

end Engine.Wide.VM
