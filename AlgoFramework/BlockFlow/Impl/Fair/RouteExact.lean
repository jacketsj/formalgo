import BlockFlow.Impl.Fair.BalanceExact
import BlockFlow.Impl.Fair.BoxWords
import BlockFlow.Impl.Fair.SweepExact
import BlockFlow.Impl.Fair.TraceActions
import Engine.RationalRoute

/-!
# Physical routing from a given vertex potential

The optimizer determines the exact flow on every edge. The residual
pass sees that same array, and the sweep consumes a copy of its errors.
-/

namespace BlockFlow.Impl.Fair.RouteWords

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open CMGPrep.EndpointCells

variable {n m d w l D W : ℕ} (G : Digraph n m) (u : BoxData ℚ m) (b p : Fin n → ℚ)

def params (D w W : ℕ) : Route.Static :=
  (2^W, 2^(gridWidth D (m * (2 * 2^w))), D, graphEdges G, List.ofFn (encode ∘ b), [])

def input (D w W : ℕ) : Route.Input :=
  (BoxWords.input G u p,params G b D w W)

theorem arranged (D w W : ℕ) :
    Route.arrange (Route.select (input G u b p D w W)) =
      (BalanceWords.input G b (BoxWords.optimum G u p) D w W,RationalOrder.input p W,D) := by
  simp only [Route.select,input,BoxWords.output_eq]
  simp only [Route.arrange,List.length_ofFn,BoxWords.input]
  rfl

-- Sketch: The preserved header contains the original flow. Only the
-- error column is new, and its length is the vertex count.
theorem routed {err : Fin n → ℚ}
    (h : (Balance.output (BalanceWords.input G b (BoxWords.optimum G u p) D w W)).2 =
      (1,List.ofFn (encode ∘ err))) :
    Route.output (input G u b p D w W) =
      (Sweep.output (SweepWords.input p err W D),
        List.ofFn (encode ∘ BoxWords.optimum G u p),List.ofFn (encode ∘ err)) := by
  simp only [Route.output,Route.residual,arranged,Route.finish,Route.sweepInput,Route.action,h]
  rfl

-- Sketch: Apply the grid postconditions at the two intermediate
-- calls. They supply the input width proofs for the next stage.
theorem exact_output (hu : Trace.Box D w u) (hb : Trace.Cells D w b)
    (hp : ∀ i, RatWidth W (p i)) (hd : GridSize d D) (hm : m ≤ 2 ^ l)
    (hw : d + Trace.errBits l w + 1 ≤ W) :
    let z := Route.output (input G u b p D w W)
    ∃ f err y, evalRat (optimizerM G u 0 p) = some f ∧
      evalRat (remainderM G b f) = some err ∧ evalRat (sweepM p err 0) = some y ∧
      SweepWords.decode y z.1 ∧ z.2 = (List.ofFn (encode ∘ f),List.ofFn (encode ∘ err)) := by
  have hf := BoxWords.optimum_eval G u p
  have hr := (Trace.optimizer G hu hd
    (by unfold Trace.errBits at hw; omega) hp).post _ hf
  obtain ⟨err,he,ho⟩ := BalanceWords.exact_output G b _ hb hr hd hm hw
  have hy := (Trace.remainder G hb hr hd hm (W := W) (by omega)).post _ he
  obtain ⟨y,hs,hs'⟩ := SweepWords.exact_output p err hp hd.1 (fun i => (hy i).grid)
  dsimp only
  rw [routed G u b p ho]
  exact ⟨_,err,y,hf,he,hs,hs',rfl⟩

end BlockFlow.Impl.Fair.RouteWords
