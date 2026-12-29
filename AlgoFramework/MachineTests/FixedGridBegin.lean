import Engine.FixedGridBeginWord

/-! The sole column has a negative coefficient of magnitude three.
The top leaves represent one price, one block and one column. -/

namespace FixedGridBeginTest

open Engine.FixedGrid Engine.FixedGrid.Storage

#machine_check Engine.FixedGrid.Storage.Begin.compiled
#print axioms Engine.FixedGrid.Storage.Begin.compiled

private def raw : (LoadColumns.Input × List Parts) × Prepare.Rows :=
  (((0, [1], [0], [3]), [(0, 0)]),
    ([1], [(0, (0, 3))]), [(0, (0, 0), (2, 0))])

private def x : Begin.Input :=
  (raw, (2, (2, 0), 5, 10, (1, 0), 8, 4, 4, 4),
    (1, 1, 2, 4), (5000, 32, 0), 100, 1)

set_option maxRecDepth 8192

example : (Begin.build x).2.1 =
    ([(0, 0)], [((0, 0), ((0, 0), 6))], 0) := by rfl

example : (Begin.build x).2.2 = [0, 4000, 2800, 1200, 2000, 800, 1200, 0] := by rfl

end FixedGridBeginTest
