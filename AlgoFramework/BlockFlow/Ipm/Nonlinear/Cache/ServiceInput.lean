import BlockFlow.Ipm.Nonlinear.Cache.BlockInput
import BlockFlow.Rbcd.BlockSolver.Arithmetic.Service

/-!
# Local solver context from cached sparse state

The local axis layout is fixed for the block. Gather right-hand
sides on those axes only, reusing the predictions of incident
prices. The scratch is cleared on the same incident-price list
before the block solver is invoked.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic

/-- Compute one local RHS cell, with harmless zero on padding axes. -/
def rhsAxisM {S : SaddleSystem} {i : Fin S.q} {V : Type}
    (d : Data V S.N S.p S.q) (st : State V S.N S.p S.q)
    (axis : Layout S i) (pred : Fin S.p → V) (R zero : V) (j : Fin (dim S i)) :
    Method (OpRet V) V :=
  match axis.symm j with
  | .inl _ => pure zero
  | .inr c => rhsEntryM d st pred R zero c.val

-- Sketch: A nonpadding local axis lies in the represented member list.
theorem rhsAxisM_spec {S : SaddleSystem} {i : Fin S.q}
    {d : Data ℝ S.N S.p S.q} {st : State ℝ S.N S.p S.q} {r v}
    (hd : d.Rep S) (h : st.Rep S r v) (axis : Layout S i)
    (pred : Fin S.p → ℝ) (R : ℝ)
    (hp : ∀ j ∈ (d.neighbors i).map Prod.fst, pred j = S.predict r v j)
    (c : Fiber S i) :
    evalExact (rhsAxisM d st axis pred R 0 (axis (.inr c))) =
      BlockFlow.H (r c.val) +
        (S.Mv (S.predict r v) c.val-S.mu*BlockFlow.H (r c.val))/R := by
  simp only [rhsAxisM, Equiv.symm_apply_apply]
  exact rhsEntryM_spec hd h i pred R hp c.val ((hd.members_keys i c.val).mpr c.property)

-- Sketch: One local RHS cell is a sparse row computation or a pure zero.
theorem rhsAxisM_within {S : SaddleSystem} {i : Fin S.q} {V : Type}
    (d : Data V S.N S.p S.q) (st : State V S.N S.p S.q)
    (axis : Layout S i) (pred : Fin S.p → V) (R zero : V)
    (L hCost : ℕ) (hrow : ∀ c, (d.rows c).length ≤ L) (j : Fin (dim S i)) :
    (rhsAxisM d st axis pred R zero j).Within (opFee hCost) (2*L+4+hCost) := by
  unfold rhsAxisM
  split
  · exact Method.within_pure _ _
  · rename_i c he
    exact (rhsEntryM_within d st pred R zero c.val hCost).mono (by have := hrow c.val; omega)

/-- Context for the already available local ellipsoid solver.
The vector contains only the selected block's axes. -/
def contextM {S : SaddleSystem} {i : Fin S.q} {V : Type} [Inhabited V]
    (d : Data V S.N S.p S.q) (st : State V S.N S.p S.q)
    (axis : Layout S i) :
    Method (OpRet V) (State V S.N S.p S.q × V × (Fin (dim S i) → V)) := do
  let R ← blockRateM d st i
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let pred ← predictionsM d st (d.neighbors i) st.scratch
  let rhs ← Method.gather (rhsAxisM d st axis pred R zero)
  pure ({st with scratch := clearScratch (d.neighbors i) zero pred}, R, rhs)

-- Sketch: The prediction pass fills every needed incident price.
-- Clearing its keys restores the zero scratch exactly. The local
-- gather then agrees with the right-hand side of the block equation.
theorem contextM_spec {S : SaddleSystem} {i : Fin S.q}
    {d : Data ℝ S.N S.p S.q} {st : State ℝ S.N S.p S.q} {r v}
    (hd : d.Rep S) (h : st.Rep S r v) (axis : Layout S i) :
    let out := evalExact (contextM d st axis)
    out.1 = st ∧ out.2.1 = S.blockRate r v i ∧
      ∀ c : Fiber S i, out.2.2 (axis (.inr c)) = BlockSolver.rhs S i r v c.val := by
  let pred := evalExact (predictionsM d st (d.neighbors i) st.scratch)
  have hp : ∀ j ∈ (d.neighbors i).map Prod.fst, pred j = S.predict r v j := by
    intro j hj
    exact (predictionsM_spec hd h (d.neighbors i) st.scratch j).trans (if_pos hj)
  have hclear : clearScratch (d.neighbors i) (0 : ℝ) pred = st.scratch := by
    funext j
    rw [clearScratch_value]
    unfold pred
    rw [predictionsM_spec hd h, h.scratch_zero]
    split <;> rfl
  simp only [contextM, evalExact_bind, evalExact_ask, evalOp, Rat.cast_zero,
    blockRateM_spec hd h, evalExact_pure, eval_gather]
  change {st with scratch := clearScratch (d.neighbors i) 0 pred} = st ∧
    True ∧ ∀ c : Fiber S i, _
  rw [hclear]
  refine ⟨by cases st; rfl, trivial, ?_⟩
  intro c
  exact rhsAxisM_spec hd h axis pred (S.blockRate r v i) hp c

/-- Scalar bill of the context, allowing row-length bound L. The
only scratch writes not billed as scalar requests are the prediction
insertions and their clearing, one each per neighbor. -/
def contextFee (n neighbors L hCost : ℕ) : ℕ :=
  6+2*neighbors+neighbors*(5+2*hCost)+n*(2*L+4+hCost)

-- Sketch: Pay for the rate, the incident prediction pass and the
-- explicit local gather. No scan over all global coordinates occurs.
theorem contextM_within {S : SaddleSystem} {i : Fin S.q} {V : Type} [Inhabited V]
    (d : Data V S.N S.p S.q) (st : State V S.N S.p S.q) (axis : Layout S i)
    (L hCost : ℕ) (hrow : ∀ c, (d.rows c).length ≤ L) :
    (contextM d st axis).Within (opFee hCost)
      (contextFee (dim S i) (d.neighbors i).length L hCost) := by
  unfold contextM contextFee
  let P := (d.neighbors i).length*(5+2*hCost)
  let C := dim S i*(2*L+4+hCost)
  refine ((blockRateM_within d st i hCost).bind (m := 1+P+C) ?_).mono
    (by unfold P C; omega)
  intro R
  refine ask_then_within (n := P+C) (by simp [opFee] <;> omega) ?_
  intro zero
  refine (predictionsM_within d st (d.neighbors i) st.scratch hCost).bind (m := C) ?_
  intro pred
  exact (gather_within (rhsAxisM_within d st axis pred R zero L hCost hrow)).bind
    (m := 0) (fun _ => Method.within_pure _ _)

end BlockFlow.Ipm.Nonlinear.Cache
