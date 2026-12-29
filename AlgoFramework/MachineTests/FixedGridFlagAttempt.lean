import Engine.FixedGridFlagAttemptWord

/-! Initialize from primitive column keys and weights, then perform
two nonzero selected block responses through the shared state.
The outward residual scan accepts or rejects the same state under
the respective numerical threshold. -/

namespace FixedGridFlagAttemptTest
open Engine.FixedGrid Engine.FixedGrid.Storage

#machine_check Attempt.flagCompiled

private def raw : (LoadColumns.Input × List Parts) × Prepare.Rows :=
  (((0,[1],[0],[1000]),[(0,0)]),
    ([1],[(0,(1000,0))]),[(0,(0,1000),(1000,0))])

private def x : Begin.Input :=
  (raw,(1000,(1000,0),8,1000,(1000,0),4,2,2,16),
    (1,1,2,4),(1100000000,1100000000,0),100,1)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
-- The unadvanced state does not satisfy the zero residual threshold.
example : Attempt.flagResult ((x,[]),100,1000000,0) =
    (([(0,0)],[((0,0),((0,0),1000000))],0),0) := by rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
-- One selected block yields a nonzero root and updates the retained cache.
example : Attempt.flagResult ((x,[500000000,0]),100,1000000,0) =
    (([(1,0)],[((0,0),((1000,0),1001000))],1),0) := by rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
-- Two selected blocks share the updated state and pass the outward check.
example : Attempt.flagResult ((x,[500000000,0,500000000,0]),100,1000000,1000000) =
    (([(2,0)],[((0,0),((2000,0),1002000))],2),1) := by rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
-- A column draw uses the built compact forest, then the price option.
example : Attempt.flagResult ((x,[850000000,0,0,0]),100,1000000,1000000) =
    (([(1,0)],[((0,0),((1000,0),1001000))],1),1) := by rfl

end FixedGridFlagAttemptTest
