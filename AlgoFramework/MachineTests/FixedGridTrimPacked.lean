import Engine.FixedGridTrimBatchPacked

/-! The word machine computes cumulative member offsets as a charged
prefix scan before running all groups. Both stages share the original
coefficient/flow table and flattened member payload. -/
namespace FixedGridTrimPackedTest
open Engine.FixedGridTrim.Batch

#machine_check packedCompiled

-- The lengths (rather than their prefix sums) are supplied to the source.
def sample : Input := (16,8,[16,16,16,16],[(64,16),(5,2),(32,16)],([1,1,1,0],[2,0,1]))

example : (packInput sample).2.2.2.2.1 = [1,2,3,3] := rfl
example : choose (packInput sample) = [0,3,0,0] := by decide
example : choose (packInput (16,8,[],[],([],[]))) = [] := rfl
-- An oversized length is safely clamped; its payload is visited only once.
example : visits (packInput (16,8,[16,16],[(64,16)],([5,5],[0]))) = 1 := rfl

end FixedGridTrimPackedTest
