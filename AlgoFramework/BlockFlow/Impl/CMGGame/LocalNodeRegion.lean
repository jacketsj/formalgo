import BlockFlow.Impl.CMGGame.LocalNodeCode
import MachineKit.VerifiedRegion

/-! Expose the complete physical node as one retained verified
region for the hierarchy's sparse parent traversal. -/
namespace BlockFlow.Impl.CMGGame.LocalNodeWords
open MachineKit.Control

noncomputable def region : VerifiedRegion output :=
  VerifiedRegion.ofPlan ⟨plan.kernel,work,solves⟩ code

end BlockFlow.Impl.CMGGame.LocalNodeWords
