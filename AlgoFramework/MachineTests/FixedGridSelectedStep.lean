import Engine.FixedGridSelectedWord

/-! The machine theorem covers the complete local selected transition.
The concrete block has one supported column, a nonzero cached
prediction, and a nonzero new primal. Its changed state includes the
new exact column cache, stopping norm and all updated top-tree sums. -/

namespace FixedGridSelectedStepTest
open Engine.FixedGrid Engine.FixedGrid.Storage

#machine_check selectedCompiled

private def data : Static := ([(0,0,1,(0,0),(1000,0))],[(0,(1000,0))],[((0,0),1000)])
private def params : Params := (1000,(1000,0),8,1000,(1000,0),4,2,2,16)
private def a : Shape := (1,1,2,4)
private def st : Mutable :=
  (([(0,0)],[((1000,0),((1000000,0),2000000))],1000),
    [0,1400000000,1000000000,400000000,800000000,200000000,400000000,0])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
-- The nonzero root computes the correction before the indexed writes.
example : selectedStep (data,params,a,st,1) =
    (([(1,0)],[((1000,0),((1001000,0),2001000))],1001),
      [0,1400400000,1000400000,400000000,800200000,200200000,400000000,0]) := by
  rfl

example : selectedStep (data,params,a,st,2)=st := by rfl

end FixedGridSelectedStepTest
