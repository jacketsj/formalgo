import BlockFlow.Impl.Fair.ForestRoute

/-!
# D12: correctness of exact scalar postorder routing

At every vertex visit the residual is the inflow of the
reference correction on still-pending parent edges. This
is the same postorder invariant as the integer routing
argument. The opaque scalar operations realize its real
additions and signed corrections after exact linking.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute Finset

variable {n m : ℕ}

/-- Exact interpretation of one represented scalar visit. -/
-- Sketch: Evaluate the two scalar operations and the signed branch.
theorem scalarRouteStepM_value (x : Euler.Input n m) (p : Postorder n m)
    (v : Fin n) (s : ScalarRouteState ℝ n m) :
    (evalExact (scalarRouteStepM x p 0 v s)).value =
      match p.parent v with
      | none => s
      | some a =>
        let u := x.graph.head a
        let q := vectorFn s.residual v
        ⟨(s.residual.set u.val (vectorFn s.residual u + q)).set v.val 0,
          s.correction.set a.1.val (if a.2 then -q else q)⟩ := by
  cases ha : p.parent v with
  | none => simp only [scalarRouteStepM, ha, evalExact_pure, Charged.pay_value]
  | some a =>
    cases hd : a.2 <;>
      simp only [scalarRouteStepM, ha, hd, Bool.false_eq_true, if_false, if_true,
        evalExact_bind, evalExact_ask, evalOp, evalExact_pure, Charged.pay_value, zero_sub]

/-- A reference edge vector restricted to remaining parent edges. -/
noncomputable def scalarPending (p : Postorder n m) (vs : List (Fin n))
    (z : Fin m → ℝ) : Fin m → ℝ := fun e =>
  open Classical in if p.uses vs e then z e else 0

/-- A correction supported on a single edge. -/
def scalarArc (a : Euler.Arc m) (q : ℝ) : Fin m → ℝ :=
  fun e => if e = a.1 then q else 0

/-- Roots add no pending edge. -/
-- Sketch: Rewrite by uses_cons_none pointwise.
theorem scalarPending_cons_none (p : Postorder n m) {v : Fin n} {vs : List (Fin n)}
    (ha : p.parent v = none) (z : Fin m → ℝ) :
    scalarPending p (v :: vs) z = scalarPending p vs z := by
  funext e
  unfold scalarPending
  by_cases he : p.uses vs e
  · rw [if_pos he, if_pos ((p.uses_cons_none ha e).mpr he)]
  · rw [if_neg he, if_neg (fun hh => he ((p.uses_cons_none ha e).mp hh))]

/-- A nonroot adds exactly its parent edge, which is distinct
from the remaining represented edges. -/
-- Sketch: Split on equality to the parent edge and use uses_cons_some.
theorem scalarPending_cons_some (p : Postorder n m) {v : Fin n} {vs : List (Fin n)}
    {a : Euler.Arc m} (ha : p.parent v = some a) (hnot : ¬ p.uses vs a.1)
    (z : Fin m → ℝ) :
    scalarPending p (v :: vs) z = scalarPending p vs z + scalarArc a (z a.1) := by
  funext e
  by_cases he : e = a.1
  · subst e
    simp [scalarPending, p.uses_cons_some ha, hnot, scalarArc]
  · have hh : p.uses (v :: vs) e ↔ p.uses vs e :=
      (p.uses_cons_some ha e).trans (by simp [he])
    by_cases huse : p.uses vs e
    · simp [scalarPending, huse, hh.mpr huse, scalarArc, he]
    · simp [scalarPending, huse, show ¬ p.uses (v :: vs) e from fun hd => huse (hh.mp hd),
        scalarArc, he]

/-- A single-edge vector's inflow is its signed endpoint incidence. -/
-- Sketch: Reduce the inflow sum to the one possibly nonzero edge.
theorem scalarArc_inflow (x : Euler.Input n m) (a : Euler.Arc m) (q : ℝ) (v : Fin n) :
    (storedGraph x).inflow (scalarArc a q) v =
      (if x.graph.dst a.1 = v then q else 0) -
        (if x.graph.src a.1 = v then q else 0) := by
  unfold Digraph.inflow
  rw [sum_eq_single a.1]
  · simp [storedGraph, scalarArc]
  · intro e _ he
    simp [scalarArc, he]
  · simp

/-- With a child-to-parent arc, its stored signed correction
contributes the corresponding residual at the child and its
negative at the parent. -/
-- Sketch: Split the arc direction and exchange the endpoints.
theorem scalarArc_oriented_inflow (x : Euler.Input n m) (a : Euler.Arc m)
    (z : ℝ) (v : Fin n) :
    let q := if a.2 then -z else z
    (storedGraph x).inflow (scalarArc a z) v =
      (if x.graph.tail a = v then q else 0) -
        (if x.graph.head a = v then q else 0) := by
  rw [scalarArc_inflow]
  rcases a with ⟨e, b⟩
  cases b <;> simp [Incidence.tail, Incidence.head]
  split <;> split <;> ring

/-- A visited vertex receives no inflow from the edges of
the postorder tail. -/
-- Sketch: Every remaining edge has both endpoints away from
-- this vertex, by the represented child-before-parent property.
theorem scalarPending_inflow_zero {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) {v : Fin n} {vs : List (Fin n)}
    (hnd : (v :: vs).Nodup)
    (ho : (v :: vs).Pairwise (fun v u =>
      ∀ a, p.parent u = some a → x.graph.head a ≠ v)) (z : Fin m → ℝ) :
    (storedGraph x).inflow (scalarPending p vs z) v = 0 := by
  unfold Digraph.inflow
  apply sum_eq_zero
  intro e _
  by_cases he : p.uses vs e
  · obtain ⟨hs, ht⟩ := h.tail_edges_away hnd ho he
    simp [storedGraph, hs, ht]
  · simp [scalarPending, he]

/-- Relation between the executable accumulation state and a
reference routing restricted to the current list suffix. -/
structure ScalarRouteInvariant (x : Euler.Input n m) (p : Postorder n m)
    (vs : List (Fin n)) (z : Fin m → ℝ) (s : ScalarRouteState ℝ n m) : Prop where
  residual : vectorFn s.residual = (storedGraph x).inflow (scalarPending p vs z)
  correction : ∀ e, vectorFn s.correction e = z e - scalarPending p vs z e

/-- A root visit leaves the invariant unchanged. -/
-- Sketch: A vertex without a parent does not contribute a pending edge.
theorem ScalarRouteInvariant.step_root {x : Euler.Input n m} {p : Postorder n m}
    {v : Fin n} {vs : List (Fin n)} {z : Fin m → ℝ} {s : ScalarRouteState ℝ n m}
    (hs : ScalarRouteInvariant x p (v :: vs) z s) (ha : p.parent v = none) :
    ScalarRouteInvariant x p vs z ((evalExact (scalarRouteStepM x p 0 v s)).value) := by
  rw [scalarRouteStepM_value, ha]
  have hp := scalarPending_cons_none p (vs := vs) ha z
  exact ⟨hs.residual.trans (congrArg ((storedGraph x).inflow) hp),
    fun e => by rw [hs.correction, hp]⟩

/-- A nonroot residual is exactly the signed reference flow
on its parent edge, once all children are processed. -/
-- Sketch: The remaining inflow is the parent edge plus the tail
-- edges, the latter having zero inflow at this vertex.
theorem ScalarRouteInvariant.residual_parent {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) {v : Fin n} {vs : List (Fin n)}
    {z : Fin m → ℝ} {s : ScalarRouteState ℝ n m} {a : Euler.Arc m}
    (hs : ScalarRouteInvariant x p (v :: vs) z s) (ha : p.parent v = some a)
    (hnd : (v :: vs).Nodup)
    (ho : (v :: vs).Pairwise (fun v u =>
      ∀ a, p.parent u = some a → x.graph.head a ≠ v)) :
    vectorFn s.residual v = if a.2 then -z a.1 else z a.1 := by
  have hnot := h.uses_tail_not ha hnd
  have hh := congrFun hs.residual v
  rw [scalarPending_cons_some p ha hnot, (storedGraph x).inflow_add,
    scalarPending_inflow_zero h hnd ho, scalarArc_oriented_inflow, h.child v a ha] at hh
  simpa [h.nonloop v a ha] using hh

/-- Processing a parent edge removes exactly its incidence from
the remaining residual and stores exactly its reference value. -/
-- Sketch: The child residual determines the edge value. The
-- parent and child updates subtract exactly that edge's inflow,
-- and no other correction entry is touched.
theorem ScalarRouteInvariant.step_parent {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) {v : Fin n} {vs : List (Fin n)}
    {z : Fin m → ℝ} {s : ScalarRouteState ℝ n m} {a : Euler.Arc m}
    (hs : ScalarRouteInvariant x p (v :: vs) z s) (ha : p.parent v = some a)
    (hnd : (v :: vs).Nodup)
    (ho : (v :: vs).Pairwise (fun v u =>
      ∀ a, p.parent u = some a → x.graph.head a ≠ v)) :
    ScalarRouteInvariant x p vs z ((evalExact (scalarRouteStepM x p 0 v s)).value) := by
  have hnot := h.uses_tail_not ha hnd
  have htail := h.child v a ha
  have hhead := h.nonloop v a ha
  have hp := scalarPending_cons_some p ha hnot z
  have hq := hs.residual_parent h ha hnd ho
  have hcorr : (if a.2 then -vectorFn s.residual v else vectorFn s.residual v) = z a.1 := by
    rw [hq]
    cases a.2 <;> simp
  constructor
  · funext w
    have hr := congrFun hs.residual w
    rw [hp, (storedGraph x).inflow_add, scalarArc_oriented_inflow, htail, ← hq] at hr
    simp only [scalarRouteStepM_value, ha, vectorFn_set]
    by_cases hw : w = v
    · subst w
      simp [scalarPending_inflow_zero h hnd ho]
    · by_cases hu : w = x.graph.head a
      · subst w
        rw [if_neg hhead, if_pos rfl]
        rw [if_neg hhead.symm, if_pos rfl, zero_sub] at hr
        linarith
      · rw [if_neg hw, if_neg hu]
        rw [if_neg (Ne.symm hw), if_neg (Ne.symm hu), sub_zero, add_zero] at hr
        exact hr
  · intro e
    simp only [scalarRouteStepM_value, ha, vectorFn_set, hcorr]
    by_cases he : e = a.1
    · subst e
      simp [scalarPending, hnot]
    · rw [if_neg he, hs.correction, hp]
      simp [scalarArc, he]

/-- One exact visit preserves the pending-flow invariant. -/
-- Sketch: Split the parent lookup.
theorem ScalarRouteInvariant.step {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) {v : Fin n} {vs : List (Fin n)}
    {z : Fin m → ℝ} {s : ScalarRouteState ℝ n m}
    (hs : ScalarRouteInvariant x p (v :: vs) z s) (hnd : (v :: vs).Nodup)
    (ho : (v :: vs).Pairwise (fun v u =>
      ∀ a, p.parent u = some a → x.graph.head a ≠ v)) :
    ScalarRouteInvariant x p vs z (evalExact (scalarRouteStepM x p 0 v s)).value := by
  cases ha : p.parent v with
  | none => exact hs.step_root ha
  | some a => exact hs.step_parent h ha hnd ho

/-- Every remaining postorder visit preserves the invariant;
the full evaluated tail leaves no pending edges. -/
-- Sketch: Induct over the remaining list with the represented
-- child-before-parent and uniqueness properties.
theorem scalarRouteFoldM_invariant {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) (vs : List (Fin n))
    {z : Fin m → ℝ} {s : ScalarRouteState ℝ n m}
    (hs : ScalarRouteInvariant x p vs z s) (hnd : vs.Nodup)
    (ho : vs.Pairwise (fun v u => ∀ a, p.parent u = some a → x.graph.head a ≠ v)) :
    ScalarRouteInvariant x p [] z (evalExact (scalarRouteFoldM x p 0 vs s)).value := by
  induction vs generalizing s with
  | nil => exact hs
  | cons v vs ih =>
    simp only [scalarRouteFoldM, evalExact_bind, evalExact_pure, Charged.thenDo_value]
    exact ih (hs.step h hnd ho) (List.nodup_cons.mp hnd).2 (List.pairwise_cons.mp ho).2

/-- At the start all supported reference edges are pending. -/
-- Sketch: The represented full parent list contains exactly F.
theorem scalarPending_full {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) (z : Fin m → ℝ)
    (hz : ∀ e, e ∉ F → z e = 0) :
    scalarPending p p.vertices z = z := by
  funext e
  by_cases he : e ∈ F
  · simp [scalarPending, (h.selected e).mpr he]
  · simp [scalarPending, show ¬ p.uses p.vertices e from fun hp => he ((h.selected e).mp hp),
      hz e he]

/-- The represented scalar route agrees exactly with any supported
real correction that satisfies the input balances. -/
-- Sketch: Initialize the pending flow and zero correction tables.
-- At completion the invariant writes precisely the reference correction.
theorem scalarRouteM_correct {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) (b : Fin n → ℝ) (z : Fin m → ℝ)
    (hbal : (storedGraph x).inflow z = b) (hsupp : ∀ e, e ∉ F → z e = 0) :
    vectorFn (evalExact (scalarRouteM x p b)).value = z := by
  have hp := scalarPending_full h z hsupp
  have hinv : ScalarRouteInvariant x p p.vertices z
      ⟨Vector.ofFn b, Vector.replicate m (0 : ℝ)⟩ := by
    constructor
    · rw [hp, hbal]
      funext v
      simp [vectorFn]
    · intro e
      simp [hp, vectorFn]
  have hout := scalarRouteFoldM_invariant h p.vertices hinv h.nodup h.order
  funext e
  have hh := hout.correction e
  simp only [scalarRouteM, evalExact_bind, evalExact_ask, evalOp, Rat.cast_zero,
    evalExact_pure, vectorPlan_value, Charged.thenDo_value, Charged.pay_value, Charged.map_value]
  change vectorFn (evalExact (scalarRouteFoldM x p 0 p.vertices
    ⟨Vector.ofFn b, Vector.replicate m (0 : ℝ)⟩)).value.correction e = z e
  simpa [scalarPending, Postorder.uses] using hh

end BlockFlow.Impl.Fair
