import BlockFlow.Impl.Repair.Outer
import BlockFlow.Impl.CMGGame.Game

/-!
# Opaque terminal capacities for the repair call

Use the one-pass boundary degrees and the already prepared parent
weights. The loss allowance and hub arms use shared scalar
coefficients. The sink is present only on the surviving side. The
computed array is the actual repair instance consumed by the fair
provider.
-/

namespace BlockFlow.Impl.Repair

open Engine BlockFlow.Spec BlockFlow.Approx CMGGame Finset

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

/-- Repair source combines its boundary degree with the loss allowance. -/
def sourceArm (epsφ zero weight outer : V) (parent : Bool) : Method (OpRet V) V :=
  if parent then do
    let loss ← Method.ask (R := OpRet V) (.mul epsφ weight)
    Method.ask (R := OpRet V) (.add outer loss)
  else pure zero

/-- Construct the full auxiliary capacity array on the local graph. -/
def repairCaps (c : Fin m → V) (parent removed : Fin n → Bool)
    (φ ε : V) (weight : Fin n → V) :
    Method (OpRet V) (Fin (m + (n + (n + n))) → V) := do
  let outer ← outerM G c parent removed
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let two ← Method.ask (R := OpRet V) (.const 2)
  let twelve ← Method.ask (R := OpRet V) (.const 12)
  let epsφ ← Method.ask (R := OpRet V) (.mul ε φ)
  let γ ← Method.ask (R := OpRet V) (.div epsφ two)
  let sinkScale ← Method.ask (R := OpRet V) (.mul twelve φ)
  let x ← Method.gather (fun v => if parent v then
    Method.ask (R := OpRet V) (.mul γ (weight v)) else pure zero)
  let sw ← Method.gather (fun v => sourceArm epsφ zero (weight v) (outer v) (parent v))
  let tw ← Method.gather (fun v => if parent v && !removed v then
    Method.ask (R := OpRet V) (.mul sinkScale (weight v)) else pure zero)
  pure (assemble G c parent zero ⟨x, sw, tw⟩)

-- Sketch: The conditional source uses one product and one addition.
omit [Inhabited V] in
theorem sourceArm_within (epsφ zero weight outer : V) (parent : Bool) (hCost : ℕ) :
    (sourceArm epsφ zero weight outer parent).Within (opFee hCost) 2 := by
  unfold sourceArm
  split
  · exact fun _ _ => Nat.le_refl _
  · exact Method.within_pure _ _

-- Sketch: Add the outer-boundary scan, six shared scalar requests
-- and at most four requests per local vertex.
theorem repairCaps_within (c : Fin m → V) (parent removed : Fin n → Bool)
    (φ ε : V) (weight : Fin n → V) (hCost : ℕ) :
    (repairCaps G c parent removed φ ε weight).Within (opFee hCost) (2 * m + 4 * n + 8) := by
  unfold repairCaps
  refine ((outerM_within G c parent removed hCost).bind
    (m := 1 + (1 + (1 + (1 + (1 + (1 + ((n * 1 + (n * 2 + n * 1))))))))) ?_).mono (by omega)
  intro outer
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
  refine (gather_within (A := V) (fun v =>
    sourceArm_within epsφ zero (weight v) (outer v) (parent v) hCost)).bind (fun sw => ?_)
  have ht : ∀ v, (if parent v && !removed v then
      Method.ask (R := OpRet V) (.mul sinkScale (weight v)) else pure zero).Within (opFee hCost) 1 := by
    intro v
    split
    · exact Method.within_ask _ _
    · exact Method.within_pure _ _
  exact (gather_within ht).bind (m := 0) (fun tw => Method.within_pure _ _)

-- Sketch: Exact scalar operations produce the specified source sum.
theorem sourceArm_eval (epsφ weight outer : ℝ) (parent : Bool) :
    evalExact (sourceArm epsφ 0 weight outer parent) =
      if parent then outer + epsφ * weight else 0 := by
  cases parent <;> rfl

variable {G} {c : Fin m → ℝ}

/-- Mathematical repair capacity input. -/
noncomputable def referenceCaps (C : CMGContext G c) (R : Finset (Fin n)) :=
  auxCap G c C.Ptop C.A (C.ε * C.φ / 2)
    (Approx.Repair.source G c C.Ptop C.A R C.ε C.φ)
    (Approx.Repair.sink G c C.Ptop C.A R C.φ)

-- Sketch: Substitute the exact outer scan and shared coefficients and
-- compare each of the four auxiliary edge blocks.
theorem repairCaps_eval (C : CMGContext G c) (R : Finset (Fin n))
    (parent removed : Fin n → Bool) (hp : ∀ v, parent v = decide (v ∈ C.A))
    (hr : ∀ v, removed v = decide (v ∈ R)) :
    evalExact (repairCaps G c parent removed C.φ C.ε C.weight) = referenceCaps C R := by
  simp only [repairCaps, evalExact_bind, outerM_eval c C.A R parent removed hp hr,
    evalExact_ask, evalOp, Rat.cast_zero, eval_gather, sourceArm_eval, evalExact_pure, referenceCaps]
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
    simp [assemble, x4e_sEdge, hp, Approx.Repair.source, CMGContext.weight]
  · rw [x4e_auxCap_tEdge]
    simp only [assemble, x4e_tEdge, Fin.addCases_right]
    by_cases hv : v ∈ C.A <;> by_cases hR : v ∈ R <;>
      simp [hp, hr, hv, hR, Approx.Repair.sink, CMGContext.weight] <;> rfl

end BlockFlow.Impl.Repair
