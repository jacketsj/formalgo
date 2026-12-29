import Engine.FixedGridTrimLowerComplete

/-! The conservative update expands every coefficient enclosure by one
word and lowers flow, slack and load before the final grid decoding. -/
namespace FixedGridTrimLowerTest
open Engine Engine.FixedGridTrim

#machine_check Apply.lowerCompiled
#machine_check LowerComplete.compiled

example : Apply.lowerIndex 16 0 (64,16) = 15 := rfl
example : Apply.lowerIndex 16 3 (64,16) = 8 := rfl
example : Apply.lowerIndex 16 3 (0,0) = 0 := rfl
example : FixedGrid.lower 0 = 0 := rfl

-- The same runtime grouping as the complete trim test, with its slack
-- list retained. The output is in original group and coordinate order.
def sample : LowerComplete.Input :=
  (((16,8,[16,16,16,16],[(64,16),(5,2),(32,16)],([1,1,1,0],[2,0,1])),[1,2,0]),[7,8,9])

example : LowerComplete.trim sample = ([0,3,0,0],[8,1,15],[6,7,8],[15,15,15,15]) := by decide
example : LowerComplete.trim (((16,8,[],[],([],[])),[]),[]) = ([],[],[],[]) := rfl

end FixedGridTrimLowerTest
