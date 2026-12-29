import Engine.NaturalMassBatchLoadWord

/-! Interleave empty, one-leaf and padded three-leaf heaps. -/

namespace NaturalMassBatchTests

open Engine.NaturalMassTree.BatchLoad

#machine_check Engine.NaturalMassTree.BatchLoad.compiled
#print axioms Engine.NaturalMassTree.BatchLoad.compiled

private def data : Input :=
  (([0, 3, 1], [2, 0, 5, 4]), [(0, 1), (2, 4), (0, 1)], 2, 12)

set_option maxRecDepth 8192

example : build data = [0, 0, 0, 7, 2, 5, 2, 0, 5, 0, 0, 4] := by rfl

example : build (([], []), [], 0, 0) = [] := by rfl

example : build (([5], [7]), [(0, 1)], 0, 1) = [0] := by rfl

end NaturalMassBatchTests
