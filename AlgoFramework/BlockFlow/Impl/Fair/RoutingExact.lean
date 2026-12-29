import BlockFlow.Impl.Fair.RoutingValid

/-! The initializer computes exactly the rate and row scales used by routingM. -/

namespace BlockFlow.Impl.Fair.RoutingWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec WeightLoop
open BlockFlow.Impl.Finite.RationalService

variable {n m L d l v r k : ℕ} {j : Data n m L}

namespace Bounds
variable (h : Bounds j d l v r k)
include h

-- Sketch: The public budget for the inverses covers the weaker
-- grid requirement for both passes of the half-sum algorithm.
theorem prepare_eq : prepare (j.input k) =
    (InverseWords.input j.demand j.values j.vs j.es j.W,j.frame k,encode (j.eta/36)) := by
  have hw := h.param
  unfold Trace.paramBits Trace.inverseBits at hw
  have hr : Guard.run (RoutingWords.rate (j.input k)) = Service.scalar (encode (j.eta/36)) := by
    have h36 : RatWidth 6 36 := by unfold RatWidth; decide
    exact guard_div (h.eta.mono (show v ≤ j.W by omega)) (h36.mono (by omega))
      (h.rate.mono (by omega))
  have hs := WidthWords.exact_output h.box h.grid (W := j.W) (by omega)
  unfold prepare
  simp only [paired,setup,hr]
  simp only [Data.input,Data.widths_eq,hs,joined_columns]
  unfold InverseWords.input
  rw [show encode (1/3) = ((1,0),3) by rw [← div_encode]; rfl]
  rfl

theorem initialized :
    initialState (j.input k) = (k,layout j.job) := by
  have hw : Trace.inverseBits (d+1) l (j.w+1) ≤ j.W :=
    (Nat.le_add_right _ _).trans h.param
  have hi := InverseWords.output_eq j.demand j.values j.vs j.es
    h.demand' h.capacity h.doubled h.shape.vertices h.boundary hw
  simp only [initialState,h.prepare_eq,scales,assemble,hi,SparseMaxQuotient.retained]
  rfl

end Bounds

-- Sketch: Reduce the five scalar literals and identify the two
-- gathered tables. Leave the entire repeated solve untouched.
theorem route_eq (G : Digraph n m) (a : RowData n m L) (S : Vector Bool n)
    (b : Fin n → ℚ) (u : BoxData ℚ m) (c : Fin m → ℚ) (η : ℚ) (D w W k : ℕ) :
    let j : Data n m L := ⟨G,a.extend G S,u,b,c,η,D,w,W⟩
    evalRat (routingM G a k b u c S η) =
      (evalRat (Solve.sourceSolve j.job k)).map some := by
  intro j
  have hi := j.source_inverse
  change evalRat (inversesM (a.extend G S) 0 1 3 b (localCaps u c L)) = some j.inverse at hi
  unfold localCaps at hi
  simp only [routingM,evalRat_bind,evalRat_ask,replyRat,Option.bind_some,WidthWords.eval,hi]
  change (evalRat (Solve.sourceSolve j.job k)).bind
    (fun y => some (some y)) = _
  cases evalRat (Solve.sourceSolve j.job k) <;> rfl

end BlockFlow.Impl.Fair.RoutingWords
