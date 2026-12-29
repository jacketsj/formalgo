import Engine.PrefixParameter
import MachineKit.PlanRules

/-! A charged traversal is available wherever its mathematical value
is used. Only the initial state and rows are evaluated in the caller. -/
namespace MachineKit.Control.Quote.Plans
open Engine

@[function_plan] def prefixTraversal {X A S : Type} [Inhabited A]
    (step : S → A → A × S × Bool) (start : X → S) (rows : X → List A) :
    Algorithm (fun x => (editPrefix step (start x) (rows x)).value) :=
  (editPrefix.algorithm step).prepare (fun x => (rows x, start x))

attribute [callback_plan] Engine.editPrefix.parameterized

end MachineKit.Control.Quote.Plans
