import BlockFlow.Gen.ForestRoute.PostorderPlan

/-!
# Postorder routing invariant

Fix any supported exact routing of the original residual.
The remaining postorder vertices identify its unprocessed
edges. The accumulator equals the inflow of that remaining
routing, while the correction vector equals the already
processed part. At a vertex's visit its children have all
been processed, so its only possible remaining incident
edge is its parent edge. The stored residual on that vertex
therefore determines the correction on that edge.
-/

namespace BlockFlow.Gen.ForestRoute

open Engine Engine.Library BlockFlow.Gen.BinaryRounding Finset

variable {n m : ℕ}

/-- A reference edge vector restricted to remaining parent edges. -/
noncomputable def pendingFlow (p : Postorder n m) (vs : List (Fin n))
    (z : Fin m → ℤ) : Fin m → ℤ := fun e =>
  open Classical in if p.uses vs e then z e else 0

/-- A correction supported on a single edge. -/
def arcFlow (a : Euler.Arc m) (q : ℤ) : Fin m → ℤ :=
  fun e => if e = a.1 then q else 0

/-- The indexed vector update's pointwise interpretation. -/
-- Sketch: Split on equality of the queried and replaced index.
theorem vectorFn_set {A : Type} (w : Vector A n) (i j : Fin n) (a : A) :
    vectorFn (w.set i.val a) j = if j = i then a else vectorFn w j := by
  simp [vectorFn, Vector.getElem_set, Fin.val_inj, eq_comm]

/-- Roots add no pending edge. -/
-- Sketch: Rewrite by uses_cons_none pointwise.
theorem pendingFlow_cons_none (p : Postorder n m) {v : Fin n} {vs : List (Fin n)}
    (ha : p.parent v = none) (z : Fin m → ℤ) :
    pendingFlow p (v :: vs) z = pendingFlow p vs z := by
  funext e
  unfold pendingFlow
  by_cases he : p.uses vs e
  · rw [if_pos he, if_pos ((p.uses_cons_none ha e).mpr he)]
  · rw [if_neg he, if_neg (fun hh => he ((p.uses_cons_none ha e).mp hh))]

/-- A nonroot adds exactly its parent edge, which is distinct
from the remaining represented edges. -/
-- Sketch: Split on equality to the parent edge and use uses_cons_some.
theorem pendingFlow_cons_some (p : Postorder n m) {v : Fin n} {vs : List (Fin n)}
    {a : Euler.Arc m} (ha : p.parent v = some a) (hnot : ¬ p.uses vs a.1)
    (z : Fin m → ℤ) :
    pendingFlow p (v :: vs) z = pendingFlow p vs z + arcFlow a (z a.1) := by
  funext e
  by_cases he : e = a.1
  · subst e
    simp [pendingFlow, p.uses_cons_some ha, hnot, arcFlow]
  · have hh : p.uses (v :: vs) e ↔ p.uses vs e :=
      (p.uses_cons_some ha e).trans (by simp [he])
    by_cases huse : p.uses vs e
    · simp [pendingFlow, huse, hh.mpr huse, arcFlow, he]
    · simp [pendingFlow, huse, show ¬ p.uses (v :: vs) e from fun hd => huse (hh.mp hd),
        arcFlow, he]

/-- A single-edge vector's inflow is its signed endpoint incidence. -/
-- Sketch: Reduce the inflow sum to the one possibly nonzero edge.
theorem arcFlow_inflow (x : Euler.Input n m) (a : Euler.Arc m) (q : ℤ) (v : Fin n) :
    (storedGraph x).inflow (arcFlow a q) v =
      (if x.graph.dst a.1 = v then q else 0) -
        (if x.graph.src a.1 = v then q else 0) := by
  unfold Digraph.inflow
  rw [sum_eq_single a.1]
  · simp [storedGraph, arcFlow]
  · intro e _ he
    simp [arcFlow, he]
  · simp

/-- With a child-to-parent arc, its stored signed correction
contributes the corresponding residual at the child and its
negative at the parent. -/
-- Sketch: Split the arc direction and exchange the endpoints.
theorem arcFlow_oriented_inflow (x : Euler.Input n m) (a : Euler.Arc m)
    (z : ℤ) (v : Fin n) :
    let q := if a.2 then -z else z
    (storedGraph x).inflow (arcFlow a z) v =
      (if x.graph.tail a = v then q else 0) -
        (if x.graph.head a = v then q else 0) := by
  rw [arcFlow_inflow]
  rcases a with ⟨e, b⟩
  cases b <;> simp [Incidence.tail, Incidence.head]
  split <;> split <;> ring

/-- A visited vertex receives no inflow from the edges of
the postorder tail. -/
-- Sketch: Every remaining edge has both endpoints away from
-- this vertex, by the represented child-before-parent property.
theorem pendingFlow_inflow_zero {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) {v : Fin n} {vs : List (Fin n)}
    (hnd : (v :: vs).Nodup)
    (ho : (v :: vs).Pairwise (fun v u =>
      ∀ a, p.parent u = some a → x.graph.head a ≠ v)) (z : Fin m → ℤ) :
    (storedGraph x).inflow (pendingFlow p vs z) v = 0 := by
  unfold Digraph.inflow
  apply sum_eq_zero
  intro e _
  by_cases he : p.uses vs e
  · obtain ⟨hs, ht⟩ := h.tail_edges_away hnd ho he
    simp [storedGraph, hs, ht]
  · simp [pendingFlow, he]

/-- Relation between the executable accumulation state and a
reference routing restricted to the current list suffix. -/
structure RouteInvariant (x : Euler.Input n m) (p : Postorder n m)
    (vs : List (Fin n)) (z : Fin m → ℤ) (s : RouteState n m) : Prop where
  residual : vectorFn s.residual = (storedGraph x).inflow (pendingFlow p vs z)
  correction : ∀ e, vectorFn s.correction e = z e - pendingFlow p vs z e

/-- A root visit leaves the invariant unchanged. -/
-- Sketch: A vertex without a parent does not contribute a pending edge.
theorem RouteInvariant.step_root {x : Euler.Input n m} {p : Postorder n m}
    {v : Fin n} {vs : List (Fin n)} {z : Fin m → ℤ} {s : RouteState n m}
    (hs : RouteInvariant x p (v :: vs) z s) (ha : p.parent v = none) :
    RouteInvariant x p vs z (routeStep x p v s) := by
  rw [routeStep, ha]
  have hp := pendingFlow_cons_none p (vs := vs) ha z
  exact ⟨hs.residual.trans (congrArg ((storedGraph x).inflow) hp),
    fun e => by rw [hs.correction, hp]⟩

/-- A nonroot residual is exactly the signed reference flow
on its parent edge, once all children are processed. -/
-- Sketch: The remaining inflow is the parent edge plus the tail
-- edges, the latter having zero inflow at this vertex.
theorem RouteInvariant.residual_parent {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) {v : Fin n} {vs : List (Fin n)}
    {z : Fin m → ℤ} {s : RouteState n m} {a : Euler.Arc m}
    (hs : RouteInvariant x p (v :: vs) z s) (ha : p.parent v = some a)
    (hnd : (v :: vs).Nodup)
    (ho : (v :: vs).Pairwise (fun v u =>
      ∀ a, p.parent u = some a → x.graph.head a ≠ v)) :
    vectorFn s.residual v = if a.2 then -z a.1 else z a.1 := by
  have hnot := h.uses_tail_not ha hnd
  have hh := congrFun hs.residual v
  rw [pendingFlow_cons_some p ha hnot, (storedGraph x).inflow_add,
    pendingFlow_inflow_zero h hnd ho, arcFlow_oriented_inflow, h.child v a ha] at hh
  simpa [h.nonloop v a ha] using hh

/-- Processing a parent edge removes exactly its incidence from
the remaining residual and stores exactly its reference value. -/
-- Sketch: The child residual determines the edge value. The
-- parent and child updates subtract exactly that edge's inflow,
-- and no other correction entry is touched.
theorem RouteInvariant.step_parent {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) {v : Fin n} {vs : List (Fin n)}
    {z : Fin m → ℤ} {s : RouteState n m} {a : Euler.Arc m}
    (hs : RouteInvariant x p (v :: vs) z s) (ha : p.parent v = some a)
    (hnd : (v :: vs).Nodup)
    (ho : (v :: vs).Pairwise (fun v u =>
      ∀ a, p.parent u = some a → x.graph.head a ≠ v)) :
    RouteInvariant x p vs z (routeStep x p v s) := by
  have hnot := h.uses_tail_not ha hnd
  have htail := h.child v a ha
  have hhead := h.nonloop v a ha
  have hp := pendingFlow_cons_some p ha hnot z
  have hq := hs.residual_parent h ha hnd ho
  have hcorr : (if a.2 then -vectorFn s.residual v else vectorFn s.residual v) = z a.1 := by
    rw [hq]
    cases a.2 <;> simp
  constructor
  · funext w
    have hr := congrFun hs.residual w
    rw [hp, (storedGraph x).inflow_add, arcFlow_oriented_inflow, htail, ← hq] at hr
    simp only [routeStep, ha, vectorFn_set]
    by_cases hw : w = v
    · subst w
      simp [pendingFlow_inflow_zero h hnd ho]
    · by_cases hu : w = x.graph.head a
      · subst w
        rw [if_neg hhead, if_pos rfl]
        rw [if_neg hhead.symm, if_pos rfl, zero_sub] at hr
        omega
      · rw [if_neg hw, if_neg hu]
        rw [if_neg (Ne.symm hw), if_neg (Ne.symm hu), sub_zero, add_zero] at hr
        exact hr
  · intro e
    simp only [routeStep, ha, vectorFn_set, hcorr]
    by_cases he : e = a.1
    · subst e
      simp [pendingFlow, hnot]
    · rw [if_neg he, hs.correction, hp]
      simp [arcFlow, he]

end BlockFlow.Gen.ForestRoute
