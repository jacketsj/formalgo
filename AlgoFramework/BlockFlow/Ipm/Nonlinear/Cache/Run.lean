import BlockFlow.Ipm.Nonlinear.Cache.Check
import BlockFlow.Ipm.Nonlinear.Cache.Fallback
import BlockFlow.Ipm.Nonlinear.Cap.Count

/-!
# Actual capped nonlinear trial loop

A trial stops at the cached norm cutoff. The draw is then read
before entering the chosen numeric operation, and a block call
is permitted only while its remaining counter is positive.
-/
namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic Engine.Stochastic Finset

/-- Static numerical inputs and the shared call schedule. -/
structure Program (S : SaddleSystem) (V : Type) where
  data : Data V S.N S.p S.q
  cols : Fin S.p → ColumnTree V S.q
  axis : ∀ i, Layout S i
  FCall : ∀ i, BlockCall S i V
  rate : V
  cutoff : V
  radius : V
  tolerance : V
  eta : V
  bits : Fin S.q → ℕ

/-- One unit of block fuel is consumed exactly for a block option. -/
def blockCharge (S : SaddleSystem) (l : Option (Fin (S.p+S.q))) : ℕ :=
  if Cap.IsBlock S l then 1 else 0

/-- Actual capped loop. A local solver exhaustion preserves the
old state, exactly as in the reference response. The block guard
occurs before executing the selected response. -/
def Program.runM {S : SaddleSystem} {V : Type} [Inhabited V] {D : ℕ}
    (p : Program S V) : List (Fin D × Fin D) → State V S.N S.p S.q → ℕ →
    Method (OpRet V) (Option (State V S.N S.p S.q))
  | [], st, _ => pure (some st)
  | x::xs, st, b => do
    let stop : Bool ← Method.ask (R := OpRet V) (.le p.cutoff st.norm)
    if stop then pure (some st) else do
      let l ← selectM p.data p.cols st p.rate x
      let cost := blockCharge S l
      if cost ≤ b then do
        let out ← scheduledOptionM p.data st p.axis p.FCall p.radius p.tolerance p.bits l
        p.runM xs (out.getD st) (b-cost)
      else pure none

/-- Supplied local responses agree with the mathematical response
family at every represented state, including exhausted searches. -/
structure Program.Rep {S : SaddleSystem} (p : Program S ℝ) (resp : Refine.Response S) : Prop where
  data : p.data.Rep S
  cols : ∀ j, (p.cols j).Rep S j
  FCall : ∀ i, FSpec S i (p.FCall i)
  rate_pos : 0 < p.rate
  response : ∀ {st : State ℝ S.N S.p S.q} {r v}, st.Rep S r v → ∀ i,
    ResponseRep st r i (resp r v i)
      (evalExact (responseM p.data st (p.axis i) (p.FCall i) p.radius p.tolerance
        (p.bits i) (p.bits i+p.bits i)))

/-- Mathematical stopped process associated with the program. -/
noncomputable def Program.process {S : SaddleSystem} (p : Program S ℝ)
    (resp : Refine.Response S) (D : ℕ) :=
  S.genProcess (S.sel2 p.rate D) resp p.cutoff

noncomputable def Program.charge {S : SaddleSystem} (p : Program S ℝ) (D : ℕ)
    (z : (Fin S.N → ℝ) × (Fin S.p → ℝ)) (x : Fin D × Fin D) : ℕ :=
  blockCharge S (S.sel2 p.rate D z.1 z.2 x)

/-- The optional actual state faithfully represents an optional
mathematical iterate. -/
def RunRep (S : SaddleSystem) : Option (State ℝ S.N S.p S.q) →
    Option ((Fin S.N → ℝ) × (Fin S.p → ℝ)) → Prop
  | none, none => True
  | some st, some z => st.Rep S z.1 z.2
  | _, _ => False

-- Sketch: Follow the actual loop on the given tape. At each live
-- tick the cached norm supplies the stop decision, the draw selects
-- the mathematical option, and the cap guard is identical. The
-- response certificate and sparse patch preserve the cache invariant.
theorem Program.runM_spec {S : SaddleSystem} {p : Program S ℝ} {resp : Refine.Response S}
    (hp : p.Rep resp) {D : ℕ} [NeZero D] (xs : List (Fin D × Fin D))
    {st : State ℝ S.N S.p S.q} {r v} (h : st.Rep S r v) (b : ℕ) :
    RunRep S (evalExact (p.runM xs st b))
      (Cap.run (p.process resp D) (p.charge D) xs (r,v) b) := by
  induction xs generalizing st r v b with
  | nil => exact h
  | cons x xs ih =>
    simp only [Program.runM, evalExact_bind, evalExact_ask, evalOp, h.norm_eq,
      Cap.run, Program.process, genProcess, Program.charge]
    by_cases hs : p.cutoff ≤ (∑ c, |r c|)+∑ j, |v j|
    · simp [hs, RunRep, h]
    · simp only [decide_eq_false hs, Bool.false_eq_true, if_false]
      rw [evalExact_bind, selectM_spec hp.data hp.cols h hp.rate_pos]
      let l := S.sel2 p.rate D r v x
      let fee := blockCharge S l
      change RunRep S (evalExact (if fee ≤ b then _ else pure none))
        (if fee ≤ b then _ else none)
      by_cases hf : fee ≤ b
      · rw [if_pos hf, if_pos hf, evalExact_bind]
        have ht := scheduledOptionM_fallback_spec hp.data h p.axis p.FCall p.radius p.tolerance p.bits
          (resp r v) (hp.response h) l
        exact ih ht (b-fee)
      · simp [hf, RunRep]

end BlockFlow.Ipm.Nonlinear.Cache
