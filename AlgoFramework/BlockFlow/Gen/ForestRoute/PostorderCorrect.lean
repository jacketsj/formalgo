import BlockFlow.Gen.ForestRoute.PostorderInvariant

/-!
# Correctness of the represented postorder route

The traversal maintains the remaining-routing invariant over
each suffix of the postorder. The initial correction is zero
and the entire reference routing remains. On termination no
parent edges remain, so the actual stored correction is the
reference routing. Thus the executable integer plan agrees
with any exact supported routing whenever it exists.
-/

namespace BlockFlow.Gen.ForestRoute

open Engine Engine.Library BlockFlow.Gen.BinaryRounding

variable {n m : ℕ}

/-- The traversal invariant is preserved through one vertex visit. -/
-- Sketch: Split the parent lookup into a root and nonroot case.
theorem RouteInvariant.step {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) {v : Fin n} {vs : List (Fin n)}
    {z : Fin m → ℤ} {s : RouteState n m}
    (hs : RouteInvariant x p (v :: vs) z s) (hnd : (v :: vs).Nodup)
    (ho : (v :: vs).Pairwise (fun v u =>
      ∀ a, p.parent u = some a → x.graph.head a ≠ v)) :
    RouteInvariant x p vs z (routeStep x p v s) := by
  cases ha : p.parent v with
  | none => exact hs.step_root ha
  | some a => exact hs.step_parent h ha hnd ho

/-- Folding over any remaining postorder preserves the invariant
and leaves its pending edge list empty. -/
-- Sketch: Induct over the supplied suffix, preserving the nodup
-- and child-before-parent conditions.
theorem routeFold_invariant {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) (vs : List (Fin n))
    {z : Fin m → ℤ} {s : RouteState n m}
    (hs : RouteInvariant x p vs z s) (hnd : vs.Nodup)
    (ho : vs.Pairwise (fun v u =>
      ∀ a, p.parent u = some a → x.graph.head a ≠ v)) :
    RouteInvariant x p [] z (routeFold x p vs s).value := by
  induction vs generalizing s with
  | nil => exact hs
  | cons v vs ih =>
    exact ih (hs.step h hnd ho) (List.nodup_cons.mp hnd).2 (List.pairwise_cons.mp ho).2

/-- The initial pending flow is the entire supported reference. -/
-- Sketch: The represented parent edges are exactly the selected set F.
theorem pendingFlow_full {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) (z : Fin m → ℤ)
    (hz : ∀ e, e ∉ F → z e = 0) :
    pendingFlow p p.vertices z = z := by
  funext e
  by_cases he : e ∈ F
  · simp [pendingFlow, (h.selected e).mpr he]
  · simp [pendingFlow, show ¬ p.uses p.vertices e from fun hp => he ((h.selected e).mp hp),
      hz e he]

/-- Actual integer postorder routing agrees with the specified
supported correction whenever that correction exists. -/
-- Sketch: Start with all supported edges pending and a zero
-- correction vector. The fold invariant implies that at the
-- empty suffix every correction entry equals the reference.
theorem routePlan_correct {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) (d : Vector ℤ n) (z : Fin m → ℤ)
    (hbal : (storedGraph x).inflow z = vectorFn d) (hsupp : ∀ e, e ∉ F → z e = 0) :
    vectorFn (routePlan x p d).value = z := by
  have hp := pendingFlow_full h z hsupp
  have hinv : RouteInvariant x p p.vertices z
      ⟨d, Vector.replicate m (0 : ℤ)⟩ := by
    constructor
    · rw [hp, hbal]
    · intro e
      simp [hp, vectorFn]
  have hout := routeFold_invariant h p.vertices hinv h.nodup h.order
  funext e
  have hh := hout.correction e
  change vectorFn (routeFold x p p.vertices
    ⟨d, Vector.replicate m (0 : ℤ)⟩).value.correction e = _ at hh
  simpa [routePlan, pendingFlow, Postorder.uses] using hh

end BlockFlow.Gen.ForestRoute
