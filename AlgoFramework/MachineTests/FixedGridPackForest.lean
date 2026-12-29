import Engine.FixedGridPackForestWord
import Engine.FixedGridPackForestSpec

/-!
# Indexed forest assembly on mixed support sizes

A zero-support column still has a two-cell heap. A trailing
nonempty column must skip its heap while sharing its key offset.
-/

namespace FixedGridPackForestTest

open Engine.FixedGrid.Storage Engine.FixedGrid.Storage.PackForest

#machine_check Engine.FixedGrid.Storage.PackForest.compiled
#print axioms Engine.FixedGrid.Storage.PackForest.compiled

set_option synthInstance.maxSize 512

def keys := [[5, 7], [], [3]]
def heaps := [[0, 6, 2, 4], [0, 0], [0, 9]]
def dims := [(1, 2), (0, 1), (0, 1)]

example : build (raw keys heaps dims) =
    ([(0, 2, 0, 1, 2), (2, 0, 4, 0, 1), (2, 1, 6, 0, 1)],
      [5, 7, 3], [0, 6, 2, 4, 0, 0, 0, 9]) := by decide

example : build (raw [] [] []) = ([], [], []) := by decide

end FixedGridPackForestTest
