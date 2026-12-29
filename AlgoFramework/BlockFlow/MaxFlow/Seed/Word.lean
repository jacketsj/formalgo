import BlockFlow.MaxFlow.Seed.Plan
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-!
# Raw word-RAM program for the threshold seed

Compile the two incidence arrays, terminal star calculation and
the table of all reduced edges and their doubled flow numerators.
-/

namespace BlockFlow.MaxFlow.Seed

open Engine Engine.Library

set_option maxHeartbeats 4500000 in
-- Compilation reifies four traversals and three table allocations.
set_option maxRecDepth 8192 in
build_word compiled from solves

end BlockFlow.MaxFlow.Seed
