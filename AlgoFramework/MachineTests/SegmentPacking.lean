import Engine.SegmentPacking
import MachineKit.WordDispatch
import MachineKit.FunctionPlans

/-! The original row collection has an explicit length-coded domain.
Its cumulative offsets are produced by the checked prefix scan. -/
namespace SegmentPackingTest
open Engine

build_word packedOffsets from Segments.pack_solves Nat
#machine_check packedOffsets

example : Segments.pack (Segments.countEncode [[3,7],[],[2]]) = ([2,2,3],[3,7,2]) := rfl
example : Segments.pack (Segments.countEncode ([] : List (List Nat))) = ([],[]) := rfl

end SegmentPackingTest
