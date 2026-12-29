import Engine.FixedGridLoadColumnsWord

/-! Load columns with no supplied offsets, dimensions or heap cells. -/

namespace LoadColumnsTest

open Engine.FixedGrid.Storage.LoadColumns

#machine_check Engine.FixedGrid.Storage.LoadColumns.compiled
#print axioms Engine.FixedGrid.Storage.LoadColumns.compiled

set_option maxRecDepth 8192

example : build (3, [0, 3, 1], [7, 4, 9, 5], [2, 0, 5, 4]) =
    (([0, 3, 1], [7, 4, 9, 5]), ([2, 8, 2], [0, 0, 0, 7, 2, 5, 2, 0, 5, 0, 0, 4]),
      [(0, 1), (2, 4), (0, 1)]) := by rfl

example : build (0, [], [], []) = (([], []), ([], []), []) := by rfl

end LoadColumnsTest
