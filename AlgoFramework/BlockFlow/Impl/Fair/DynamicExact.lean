import BlockFlow.Impl.Fair.DynamicPlan
import BlockFlow.Impl.Fair.ProgressTime
import BlockFlow.Impl.Fair.RoutingSource

/-! # Raw inputs for a routing call before extending the family -/

namespace BlockFlow.Impl.Fair.DynamicRoute
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec WeightLoop
open RoutingWords (extend)

variable {n m L : ℕ} (G : Digraph n m) (a : RowData n m L) (S : Vector Bool n)
    (b : Fin n → ℚ) (u : BoxData ℚ m) (c : Fin m → ℚ) (η : ℚ) (D w W k : ℕ)

def payload : Payload :=
  (encode η,k,List.ofFn (BoxWords.edge G u),
    (2^W,2^(gridWidth D (m * (2 * 2^w))),D),List.ofFn (encode ∘ b),List.ofFn (encode ∘ c))

def input : Input := (ProgressWords.raw G a S,payload G b u c η D w W k)

theorem request_eq :
    request (input G a S b u c η D w W k) = (extend G a S b u c η D w W).input k := by
  simp only [request,input,ProgressWords.output_eq]
  rfl

end BlockFlow.Impl.Fair.DynamicRoute
