import BlockFlow.MaxFlow.Public.SizeLocal

/-! # Local work with a longer public tape

The retained tape is an affine term in the local numerical bill.
The geometry and all arithmetic bounds remain the same.
-/
namespace BlockFlow.MaxFlow.Public.Extra

open Engine BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine

-- Sketch: Keep the previous local bound and add the cost of seven
-- complete traversals of the new tape.
theorem local_work (a g aTape : ℕ) {W N : Input → ℕ}
    (hw : Size.Small W) (hn : Size.Linear N) :
    Size.Linear (fun P => localBill P.normalized a (Input.Resource.ell P) g (W P) (N P)) := by
  refine ((Size.local_work a g hw aTape).add (hn.scale 7)).mono fun P => ?_
  unfold localBill
  omega

end BlockFlow.MaxFlow.Public.Extra
