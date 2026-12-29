import BlockFlow.Impl.Fair.GridInflow
import BlockFlow.Impl.Fair.ForestRoute

/-!
# Postorder correction preserves the input denominator

The final correction uses addition, negation and vector writes.
No new denominator is introduced by the forest traversal.
-/

namespace BlockFlow.Impl.Fair.Grid

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E : ℕ}

open Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

def StateOn (D : ℕ) (s : ScalarRouteState ℚ n m) :=
  VectorOn D s.residual ∧ VectorOn D s.correction

variable (x : Euler.Input n m) (p : Postorder n m)

theorem routeStep (v : Fin n) {s : ScalarRouteState ℚ n m} (h : StateOn D s) :
    RatPost (scalarRouteStepM x p 0 v s) (fun z => StateOn D z.value) := by
  unfold scalarRouteStepM
  split
  · exact RatPost.pure h
  · rename_i a _
    let u := x.graph.head a
    refine (add (h.1 u) (h.1 v)).bind fun r hr => ?_
    have hres := (h.1.set u hr).set v (Denom.zero D)
    split
    · refine (sub (Denom.zero D) (h.1 v)).bind fun z hz => ?_
      exact RatPost.pure ⟨hres, h.2.set a.1 hz⟩
    · exact RatPost.pure ⟨hres, h.2.set a.1 (h.1 v)⟩

theorem routeFold (vs : List (Fin n)) {s : ScalarRouteState ℚ n m} (h : StateOn D s) :
    RatPost (scalarRouteFoldM x p 0 vs s) (fun z => StateOn D z.value) := by
  induction vs generalizing s with
  | nil => exact RatPost.pure h
  | cons v vs ih =>
    rw [scalarRouteFoldM]
    refine (routeStep x p v h).bind fun a ha => ?_
    exact (ih ha).bind fun _ hb => RatPost.pure hb

theorem route {b : Fin n → ℚ} (h : On D b) :
    RatPost (scalarRouteM x p b) (fun z => VectorOn D z.value) := by
  unfold scalarRouteM
  refine RatPost.atValue (0 : ℚ) rfl ?_
  simp only [vectorPlan_value, Charged.pay_value]
  have hb : VectorOn D (Vector.ofFn b) := by
    intro i
    simpa [Method.readVector] using h i
  have hs : StateOn D (ScalarRouteState.mk (Vector.ofFn b) (Vector.replicate m 0)) :=
    ⟨hb, VectorOn.replicate m⟩
  exact (routeFold x p p.vertices hs).bind fun _ ha => RatPost.pure ha.2

end BlockFlow.Impl.Fair.Grid
