import BlockFlow.MaxFlow.Front.Envelope
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-!
# Compile graph packing and schedule computation together

The raw word program takes the public edge table and three header
words. Its single execution performs the radix passes, writes
the normalized graph and computes all eight driver fields.
-/

namespace BlockFlow.MaxFlow.Front

open Engine Engine.Library Check

open MachineKit.Control Formalgo.Lib.IR

/-- The word compiler expands the leading product and list codes
in the input metric. That expansion has the original metric bound. -/
local instance graphGrowth : Growth (fun x : Graph =>
    max x.1 (max x.2.1 (max x.2.2.1 (max x.2.2.2.length
      (List.foldr max (Formalgo.Code.encode (Value := Nat) x).length
        ([].append (List.flatMap (Formalgo.Code.encode (Value := Nat)) x.2.2.2))))))) :=
  Growth.metric

-- Sketch: Use the exact execution plan and both measured loop costs.
theorem solves : plan.kernel.Solves (fun g r => run g = r) upper := by
  refine (plan.solves fun _ => rfl).bound fun g => ?_
  exact (plan_cost g).le.trans (work_le g)

set_option maxHeartbeats 6500000 in
-- The generated proof contains both digit scans and two logarithm loops.
set_option maxRecDepth 8192 in
build_word compiled from solves

end BlockFlow.MaxFlow.Front
