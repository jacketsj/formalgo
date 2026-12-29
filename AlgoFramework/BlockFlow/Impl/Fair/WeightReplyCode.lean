import BlockFlow.Impl.Fair.WeightRequest
import BlockFlow.Impl.Fair.ResponseCode
import MachineKit.MobileFirst

/-! Lower the signed response with the update inputs still resident. -/

namespace BlockFlow.Impl.Fair.WeightLoop
open MachineKit.Control

noncomputable def replyTree : InvariantProgram replyPlan.kernel :=
  ResponseWords.tree.first Restore

noncomputable def replyCode := ResponseWords.code.first Restore

end BlockFlow.Impl.Fair.WeightLoop
