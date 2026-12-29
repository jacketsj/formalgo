import Engine.Library.OrderedCrossingsExact

/-! Ordered outgoing-then-incoming crossing lists, including
a self loop, parallel edges, repeated members and empty cuts. -/
namespace MachineTests.OrderedCrossings
open Engine Engine.Library

#machine_check OrderedIncidence.compiled
#machine_check OrderedCrossings.compiled
#print axioms OrderedIncidence.output_finite
#print axioms OrderedCrossings.output_source
#print axioms OrderedCrossings.work_source

private def G : OrderedIncidence.Input :=
  (3,5,[(1,0),(0,2),(0,0),(2,0),(0,2)])

example : OrderedIncidence.output G = ([6,7,10],[6,8,18,1,8,14,0,12,4,16]) := by decide

private def family : SparseCrossings.CSR := Segments.encode [[0],[2,0],[],[0,0]]

set_option maxRecDepth 8192 in
-- Evaluate the membership join for all four represented source rows.
example : OrderedCrossings.output (G,family) =
    (family,([4,5,5,13],[1,4,0,3,0,1,4,0,3,1,4,0,3])) := by decide

example : OrderedCrossings.output ((0,0,[]),([],[])) = (([],[]),([],[])) := by decide

end MachineTests.OrderedCrossings
