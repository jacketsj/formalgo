import BlockFlow.Impl.Fair.RationalScalar
import BlockFlow.Impl.Fair.ForestRoute

/-!
# Rational forest correction

The postorder and oriented parent arcs are shared. Scalar addition
updates a parent residual and the orientation controls the sign of
the routed correction. The structural bound is supplied separately
by the existing charged traversal.
-/

namespace BlockFlow.Impl.Fair.Rational

open Engine BlockFlow.Spec BlockFlow.Gen.CutCoords

variable {n m L : ℕ}

open Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

def StateLink (s : ScalarRouteState ℚ n m) (t : ScalarRouteState ℝ n m) : Prop :=
  VectorRep ScalarRep s.residual t.residual ∧ VectorRep ScalarRep s.correction t.correction

variable (x : Euler.Input n m) (p : Postorder n m) (z : ℚ)

theorem routeStep (v : Fin n) {s : ScalarRouteState ℚ n m} {t : ScalarRouteState ℝ n m}
    (h : StateLink s t) :
    RatLink (fun a b => StateLink a.value b.value)
      (scalarRouteStepM x p z v s) (scalarRouteStepM x p (real z) v t) := by
  unfold scalarRouteStepM
  split
  · exact RatLink.pure h
  · rename_i a _
    let u := x.graph.head a
    refine (ratLink_add (h.1 u) (h.1 v)).bind fun r r' hr => ?_
    have hq := h.1 v
    have hz : ScalarRep z (real z) := rfl
    split
    · refine (ratLink_sub hz hq).bind fun w w' hw => ?_
      exact RatLink.pure ⟨((h.1.set u hr).set v hz), h.2.set a.1 hw⟩
    · exact RatLink.pure ⟨((h.1.set u hr).set v hz), h.2.set a.1 hq⟩

theorem routeFold (vs : List (Fin n)) {s : ScalarRouteState ℚ n m} {t : ScalarRouteState ℝ n m}
    (h : StateLink s t) :
    RatLink (fun a b => StateLink a.value b.value)
      (scalarRouteFoldM x p z vs s) (scalarRouteFoldM x p (real z) vs t) := by
  induction vs generalizing s t with
  | nil => exact RatLink.pure h
  | cons v vs ih =>
    rw [scalarRouteFoldM, scalarRouteFoldM]
    refine (routeStep x p z v h).bind fun a b ha => ?_
    exact (ih ha).bind fun _ _ hf => RatLink.pure hf

theorem route (b : Fin n → ℚ) :
    RatLink (fun a b => VectorRep ScalarRep a.value b.value)
      (scalarRouteM x p b) (scalarRouteM x p (tableMap real b)) := by
  unfold scalarRouteM
  refine (ratLink_const 0).bind fun z w hw => ?_
  change real z = w at hw
  subst w
  have hb : IndexedRep ScalarRep b (tableMap real b) := fun _ => rfl
  have hz : ScalarRep z (real z) := rfl
  simp only [vectorPlan_value, Charged.pay_value]
  have init : StateLink
      ⟨Vector.ofFn b, Vector.replicate m z⟩
      ⟨Vector.ofFn (tableMap real b), Vector.replicate m (real z)⟩ :=
    ⟨hb.ofFn, VectorRep.replicate hz⟩
  exact (routeFold x p z p.vertices init).bind fun _ _ h => RatLink.pure h.2

end BlockFlow.Impl.Fair.Rational
