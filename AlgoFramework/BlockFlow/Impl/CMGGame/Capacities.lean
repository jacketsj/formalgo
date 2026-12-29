import BlockFlow.Impl.CMGPrep.Weights
import BlockFlow.Approx.PackedGraph.AuxIndex

/-!
# Opaque auxiliary capacity preparation

The fair solver receives a concrete auxiliary edge vector. All scale
products and terminal weights use explicit scalar requests. The
original-edge block is read directly through the parent-membership
bits, and the three terminal blocks are materialized once by indexed
vertex traversals.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Approx Finset

variable {V : Type} {n m : ℕ} (G : Digraph n m)

/-- Three terminal blocks of the local auxiliary edge vector. -/
structure Arms (V : Type) (n : ℕ) where
  x : Fin n → V
  source : Fin n → V
  sink : Fin n → V

/-- Original edges are masked to the parent; terminal arrays are
addressed through the same four-block indexing as auxCap. -/
def assemble (c : Fin m → V) (parent : Fin n → Bool) (zero : V) (a : Arms V n) :
    Fin (m + (n + (n + n))) → V :=
  Fin.addCases
    (fun e => if parent (G.tail e) && parent (G.head e) then c e else zero)
    (Fin.addCases a.x (Fin.addCases a.source a.sink))

/-- One source arm of a cut-matching round. -/
def sourceArm (φ epsφ zero : V) (weight : V) (parent active right : Bool) :
    Method (OpRet V) V :=
  if parent then do
    let loss ← Method.ask (R := OpRet V) (.mul epsφ weight)
    if active && !right then
      let source ← Method.ask (R := OpRet V) (.mul φ weight)
      Method.ask (R := OpRet V) (.add source loss)
    else pure loss
  else pure zero

/-- Gather the round capacities. Parent, active and right bits are
structural, with O(1) table reads. -/
def roundCaps [Inhabited V] (c : Fin m → V) (parent active right : Fin n → Bool)
    (φ ε : V) (weight : Fin n → V) : Method (OpRet V) (Fin (m + (n + (n + n))) → V) := do
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let two ← Method.ask (R := OpRet V) (.const 2)
  let twelve ← Method.ask (R := OpRet V) (.const 12)
  let epsφ ← Method.ask (R := OpRet V) (.mul ε φ)
  let γ ← Method.ask (R := OpRet V) (.div epsφ two)
  let sinkScale ← Method.ask (R := OpRet V) (.mul twelve φ)
  let x ← Method.gather (fun v => if parent v then
    Method.ask (R := OpRet V) (.mul γ (weight v)) else pure zero)
  let sw ← Method.gather (fun v => sourceArm φ epsφ zero (weight v) (parent v) (active v) (right v))
  let tw ← Method.gather (fun v => if parent v && right v then
    Method.ask (R := OpRet V) (.mul sinkScale (weight v)) else pure zero)
  pure (assemble G c parent zero ⟨x, sw, tw⟩)

-- Sketch: The source arm uses at most one loss product, one left
-- product and one addition.
theorem sourceArm_within (φ epsφ zero weight : V) (parent active right : Bool) (hCost : ℕ) :
    (sourceArm φ epsφ zero weight parent active right).Within (opFee hCost) 3 := by
  unfold sourceArm
  split
  · refine (Method.within_ask _ _).bind (m := 2) ?_
    intro loss
    split
    · exact fun _ _ => Nat.le_refl _
    · exact Method.within_pure _ _
  · exact Method.within_pure _ _

-- Sketch: Six shared constants/products, at most one x product, three
-- source operations, and one sink product per local vertex.
theorem roundCaps_within [Inhabited V] (c : Fin m → V) (parent active right : Fin n → Bool)
    (φ ε : V) (weight : Fin n → V) (hCost : ℕ) :
    (roundCaps G c parent active right φ ε weight).Within (opFee hCost) (6 + 5 * n) := by
  unfold roundCaps
  refine Method.Within.mono (n := 1 + (1 + (1 + (1 + (1 + (1 + (n * 1 + (n * 3 + n * 1)))))))) ?_ (by omega)
  refine (Method.within_ask _ _).bind (fun zero => ?_)
  refine (Method.within_ask _ _).bind (fun two => ?_)
  refine (Method.within_ask _ _).bind (fun twelve => ?_)
  refine (Method.within_ask _ _).bind (fun epsφ => ?_)
  refine (Method.within_ask _ _).bind (fun γ => ?_)
  refine (Method.within_ask _ _).bind (fun sinkScale => ?_)
  have hx : ∀ v, (if parent v then Method.ask (R := OpRet V) (.mul γ (weight v)) else pure zero).Within
      (opFee hCost) 1 := by
    intro v
    split
    · exact Method.within_ask _ _
    · exact Method.within_pure _ _
  refine (gather_within hx).bind (fun x => ?_)
  refine (gather_within (fun v =>
    sourceArm_within φ epsφ zero (weight v) (parent v) (active v) (right v) hCost)).bind (fun sw => ?_)
  have ht : ∀ v, (if parent v && right v then
      Method.ask (R := OpRet V) (.mul sinkScale (weight v)) else pure zero).Within (opFee hCost) 1 := by
    intro v
    split
    · exact Method.within_ask _ _
    · exact Method.within_pure _ _
  exact (gather_within ht).bind (m := 0) (fun tw => Method.within_pure _ _)

-- Sketch: Each exact operation in the conditional source formula
-- evaluates to the corresponding arithmetic term.
theorem sourceArm_eval (φ epsφ w : ℝ) (parent active right : Bool) :
    evalExact (sourceArm φ epsφ 0 w parent active right) =
      if parent then (if active && !right then φ * w else 0) + epsφ * w else 0 := by
  cases parent <;> cases active <;> cases right <;> simp [sourceArm, evalExact_ask, evalOp] <;> rfl

variable {G} {c : Fin m → ℝ}

-- Sketch: Substitute the exact terminal arrays and split the auxiliary
-- edge index into its original, hub, source and sink blocks.
theorem roundCaps_eval (C : CMGContext G c) (R Ar : Finset (Fin n))
    (parent active right : Fin n → Bool)
    (hp : ∀ v, parent v = decide (v ∈ C.A))
    (ha : ∀ v, active v = decide (v ∈ C.active R)) (hr : ∀ v, right v = decide (v ∈ Ar)) :
    evalExact (roundCaps G c parent active right C.φ C.ε C.weight) =
      auxCap G c C.Ptop C.A (C.ε * C.φ / 2)
        (fun v => (if v ∈ C.active R \ Ar then C.φ * C.weight v else 0) + C.ε * C.φ * C.weight v)
        (fun v => if v ∈ Ar then 12 * C.φ * C.weight v else 0) := by
  simp only [roundCaps, evalExact_bind, evalExact_ask, evalOp, Rat.cast_zero,
    eval_gather, sourceArm_eval, evalExact_pure]
  funext i
  rcases BlockFlow.Gen.IncidentPack.auxEdge_cases i with ⟨e, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [x4e_auxCap_oEdge]
    simp [assemble, x4e_oEdge, hp]
  · rw [x4e_auxCap_xEdge]
    by_cases hv : v ∈ C.A <;>
      simp [assemble, x4e_xEdge, hp, hv, CMGContext.weight, dW]
    rw [if_pos hv]
    rfl
  · rw [x4e_auxCap_sEdge]
    simp [assemble, x4e_sEdge, hp, ha, hr]
  · rw [x4e_auxCap_tEdge]
    simp only [assemble, x4e_tEdge, Fin.addCases_right]
    by_cases hv : v ∈ C.A <;> by_cases hv' : v ∈ Ar <;>
      simp [hp, hr, hv, hv'] <;> rfl

end BlockFlow.Impl.CMGGame
