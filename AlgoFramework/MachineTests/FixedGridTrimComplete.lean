import Engine.FixedGridTrimCompleteWord

/-! Actual word execution of the multiplier application, followed by a
machine for packing, selecting all trim multipliers and applying them to
all edge-flow words. -/
namespace FixedGridTrimCompleteTest
open Engine.FixedGridTrim

#machine_check Apply.compiled
#machine_check Complete.compiled

example : Apply.index 16 0 (64,16) = 16 := rfl
example : Apply.index 16 3 (64,16) = 9 := rfl
example : Apply.index 16 8 (0,17) = 17 := rfl
example : Apply.index 16 8 (32,0) = 0 := rfl

-- Edges 0, 1, 2 belong to groups 1, 2, 0. Only edge 0 is trimmed.
def sample : Complete.Input :=
  ((16,8,[16,16,16,16],[(64,16),(5,2),(32,16)],([1,1,1,0],[2,0,1])),[1,2,0])

example : Complete.trim sample = ([0,3,0,0],[9,2,16]) := by decide
example : Complete.trim ((16,8,[],[],([],[])),[]) = ([],[]) := rfl

end FixedGridTrimCompleteTest
