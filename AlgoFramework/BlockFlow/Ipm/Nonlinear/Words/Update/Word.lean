import BlockFlow.Ipm.Nonlinear.Words.Update.Plan
import MachineKit.VerifiedWord

namespace BlockFlow.Ipm.Nonlinear.Words.Update
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.NaturalMassTree
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

instance : Growth work := by
  letI : Growth (fun x : Input => x.2.2.1.length) := Growth.projectedLength _
  letI : Growth (fun x : Input => x.2.2.2.1.1.length) := Growth.projectedLength _
  letI : Growth (fun x : Input => x.1.2.2.1) := Growth.projectedNat _
  unfold work priceWriteWork
  infer_instance

set_option maxHeartbeats 3000000 in
noncomputable def region : VerifiedRegion apply := verified_bounded(plan,work,plan_cost)

theorem word : ∃ C : ℕ, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Input) (y : Mutable) => y = apply x⟩ (fun x => C*total work x) :=
  region.word

#machine_check word
end BlockFlow.Ipm.Nonlinear.Words.Update
