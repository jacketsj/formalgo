import Engine.FixedGridRetryWord

/-!
# Regression for the complete sliced retry

Two independent 120-bit slices select different options in the same
primitive system. The first passing state is retained.
-/

namespace FixedGridRetryTest

open Engine.FixedGrid Engine.FixedGrid.Storage

#machine_check Retry.retryCompiled

private def raw : (LoadColumns.Input × List Parts) × Prepare.Rows :=
  (((0,[1],[0],[1000]),[(0,0)]),
    ([1],[(0,(1000,0))]),[(0,(0,1000),(1000,0))])

private def x : Begin.Input :=
  (raw,(1000,(1000,0),8,1000,(1000,0),4,2,2,16),
    (1,1,2,4),(1100000000,1100000000,0),100,1)

private def header (threshold : Nat) : Retry.Header :=
  (x, 4, 30, 1100000000, 100, 1000000, threshold)

private def first : List Nat :=
  [0,1,1,1,0,1,1,1,0,0,1,1,0,1,0,1,1,0,0,1,
    0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,1,1,1,0,1,1,1,0,0,1,1,0,1,0,1,1,0,0,1,
    0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private def second : List Nat :=
  [1,1,0,0,1,0,1,0,1,0,1,0,0,1,1,1,1,1,1,0,
    0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

-- The all-zero slice fails by itself.
example : Retry.flagResult (header 998000, 1, 120, List.replicate 120 0) =
    (([(0, 0)], [((0, 0), (0, 0), 1000000)], 0), 0) := by rfl

-- The controller restarts with the original header for the next slice.
example : Retry.flagResult (header 998000, 2, 120, List.replicate 120 0 ++ first) =
    (([(2, 0)], [((0, 0), (2000, 0), 1002000)], 2), 1) := by rfl

-- If both slices pass, the earlier buffer wins.
example : Retry.flagResult (header 1000000, 2, 120, second ++ first) =
    (([(1, 0)], [((0, 0), (1000, 0), 1001000)], 1), 1) := by rfl

-- If neither passes, the output flag is zero.
example : (Retry.flagResult (header 0, 2, 120, first ++ second)).2 = 0 := by rfl

end FixedGridRetryTest
