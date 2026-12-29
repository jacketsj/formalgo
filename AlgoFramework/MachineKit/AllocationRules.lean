import Engine.Tabulate
import Engine.FlatMap
import Engine.RightFold
import MachineKit.PlanRules
import Engine.RelationalResult

/-! Use the standard plans for ordinary list operations in function
builds. The choice of one-pass initialization is local to the plan. -/
attribute [function_plan] Engine.Kernel.Solves.resultPlan Engine.Kernel.RunsIn.resultPlan
attribute [function_plan] Engine.Algorithm.reverse Engine.Algorithm.indices
  Engine.Algorithm.rightFoldRows Engine.Algorithm.flatReplicate Engine.Algorithm.flatRange

namespace MachineKit.Control.Quote.Plans
open Engine

class Initializer (V : Type) where
  plan {A : Type} (n : A → Nat) (start : A → V) :
    Algorithm (fun x => List.replicate (n x) (start x))

instance (priority := low) {V : Type} [Inhabited V] : Initializer V :=
  ⟨Algorithm.replicate⟩

instance : Initializer Nat := ⟨Algorithm.replicateNat⟩

attribute [function_plan] Initializer.plan

end MachineKit.Control.Quote.Plans
