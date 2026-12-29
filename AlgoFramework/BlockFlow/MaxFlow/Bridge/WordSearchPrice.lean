import BlockFlow.MaxFlow.Bridge.WordFunding
import BlockFlow.Impl.Finite.StageWords.Controller.PreparedSearchCost

/-! # Charge a prepared search on the public tape

Each stage consumes its local allowance and scans its state.
Both iteration counts depend only polynomially on the input
width. The tape enters the bill through a linear scan.
-/
namespace BlockFlow.MaxFlow.WordFlow
open Input.Resource BlockFlow.Impl.Finite.Outer.StageWords.Controller
open NumericalController

variable (a : ℕ) (B : Input → ℕ)

noncomputable def searchBill (P : Input) :=
  searchFee P.normalized (List.replicate (tapeLength P a) 0) (B P)

theorem searchBill_eq (P : Input) (xs : List ℕ) (h : xs.length = tapeLength P a) :
    searchFee P.normalized xs (B P) = searchBill a B P := by
  simp only [searchBill,searchFee,thresholdFee,SearchLoop.pathFee,
    StageLoop.pathFee,stateSpan,SearchLoop.searchSpan,List.length_replicate,h]

-- Sketch: Record the scan and loop coefficients separately to
-- keep the leading edge factor out of all multiplications.
theorem searchBill_linear (hb : Linear B) : Linear (searchBill a B) := by
  have tape := tape_linear a
  have state := (((fixed 26).add (Linear.left (constant 4) size)).add
    (Linear.left (constant 19) reduced)).add tape
  have cache := ((fixed 19).add (Linear.left (constant 4) edges)).add tape
  have graph := (size.add reduced).add (fixed 1)
  have action := (Linear.left ((constant 5000).mul
    (Input.Resource.bits.add (constant 1))) graph).add hb
  have stage := (action.add (Linear.left (constant 12)
    ((state.add edges).add (fixed 2)))).add (fixed 5)
  have threshold := ((Linear.left fuel stage).add
    (Linear.left (constant 500) graph)).add (fixed 10)
  have path := (threshold.add (Linear.left (constant 20) cache)).add (fixed 8)
  refine ((Linear.left (search.add (constant 1)) path).add (fixed 6)).mono fun P => ?_
  simp only [searchBill,searchFee,thresholdFee,SearchLoop.pathFee,Input.queryLimit_eq,
    StageLoop.pathFee,stateSpan,SearchLoop.searchSpan,List.length_replicate]
  exact le_rfl

end BlockFlow.MaxFlow.WordFlow
