import Engine.FixedGridPrepareWord

/-! Shared setup with a zero column between two nonempty supports.
The last column uses a negative offset and a nonzero heap base. -/

namespace FixedGridPrepareTest

open Engine.FixedGrid.Storage

#machine_check Engine.FixedGrid.Storage.Prepare.compiled
#print axioms Engine.FixedGrid.Storage.Prepare.compiled

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192

def x : Prepare.Input :=
  (((([2, 0, 1], [0, 1, 1]), ([4, 2, 2], [0, 6, 2, 4, 0, 0, 0, 9]),
      [(1, 2), (0, 1), (0, 1)]), [(5, 0), (0, 0), (0, 8)]),
    ([1, 2], [(0, (2, 0)), (0, (0, 4)), (2, (9, 0))]),
    [(1, (7, 0), (1, 0)), (0, (0, 3), (1, 0))])

example : (Prepare.build x).1.2.2 = [((5, 0), 6), ((0, 0), 0), ((0, 8), 9)] := by decide
example : (Prepare.build x).1.1 =
    [(1, 0, 1, (7, 0), (1, 0)), (0, 1, 2, (0, 3), (1, 0))] := by decide
example : (Prepare.build x).2.2.1 = [0, 1, 1] := by decide

end FixedGridPrepareTest
