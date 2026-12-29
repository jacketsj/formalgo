import Engine.FixedGridAssembleWord
import Engine.FixedGridAssembleSpec

/-! Check the word header pass on empty and nonempty rows. -/

namespace FixedGridAssembleTest

open Engine.FixedGrid.Storage Engine.FixedGrid.Storage.Assemble

#machine_check Engine.FixedGrid.Storage.Assemble.compiled
#print axioms Engine.FixedGrid.Storage.Assemble.compiled

set_option synthInstance.maxSize 512

def es : List Entry := [(1, (0, 7)), (0, (2, 0)), (1, (4, 0))]
def cs : List Column := [((0, 3), 2), ((7, 0), 11)]
def ms : List Meta := [(2, (8, 0), (1, 0)), (1, (0, 2), (3, 0)), (0, (0, 0), (9, 0))]

-- Arbitrary coordinate order, interior empty row, signed coefficients.
example : build (([2, 0, 1], es), ms, cs) =
    ([(2, 0, 2, (8, 0), (1, 0)), (1, 2, 0, (0, 2), (3, 0)),
      (0, 2, 1, (0, 0), (9, 0))], es, cs) := by decide

example : build (([], []), [], cs) = ([], [], cs) := by decide

-- Even if the declared lengths are too large, gather clamps to the payload.
example : rowCount (build (([7, 3, 0], es), ms, cs)) 0 = 3 := by decide
example : rowCount (build (([7, 3, 0], es), ms, cs)) 1 = 0 := by decide

end FixedGridAssembleTest
