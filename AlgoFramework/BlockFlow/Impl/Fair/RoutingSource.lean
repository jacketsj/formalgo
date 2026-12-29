import BlockFlow.Impl.Fair.RoutingTime

/-! # Source semantics of the initialized routing driver

The source accepts an additional cut vector for the progress row.
At the physical boundary the extra row and its transpose have
already been materialized, with both numerical columns still raw.
-/

namespace BlockFlow.Impl.Fair.RoutingWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec WeightLoop

variable {n m L d l v r k : ℕ}

def extend (G : Digraph n m) (a : RowData n m L) (S : Vector Bool n)
    (b : Fin n → ℚ) (u : BoxData ℚ m) (c : Fin m → ℚ) (η : ℚ) (D w W : ℕ) :
    Data n m L := ⟨G,a.extend G S,u,b,c,η,D,w,W⟩

theorem source_result (G : Digraph n m) (a : RowData n m L) (S : Vector Bool n)
    (b : Fin n → ℚ) (u : BoxData ℚ m) (c : Fin m → ℚ) (η : ℚ) (D w W : ℕ)
    (h : Bounds (extend G a S b u c η D w W) d l v r k) :
    ∃ y, evalRat (routingM G a k b u c S η) = some (some y) ∧
      Solve.decode y (result ((extend G a S b u c η D w W).input k)) := by
  obtain ⟨y,he,hy⟩ := Solve.exact_result h.valid k h.rounds h.enough
  refine ⟨y,?_,?_⟩
  · rw [route_eq G a S b u c η D w W k]
    exact congrArg (Option.map some) he
  · rw [result,h.initialized]
    exact hy

end BlockFlow.Impl.Fair.RoutingWords
