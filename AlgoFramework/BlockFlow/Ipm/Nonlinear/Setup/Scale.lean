import BlockFlow.Ipm.Nonlinear.Parameters.Field
import BlockFlow.Impl.Fair.RowsMeasure
import BlockFlow.Core.Problem

/-! # Form the input scale using arithmetic and comparison queries

The size term counts the original vertices, before identification of
weak components. The starting cost is provided by the local table.
-/
namespace BlockFlow.Ipm.Nonlinear.Setup

open Engine Spec Parameters Impl.Fair

variable {V : Type} {m : ℕ}

def edge (lo hi a f : V) : Expr V :=
  max (max (Expr.val hi - Expr.val lo) (max (Expr.val a) (1 / Expr.val a)))
    (max (1 / (Expr.val f - Expr.val lo)) (1 / (Expr.val hi - Expr.val f)))

def combine (n m : ℕ) (L ε δ value edges : V) : Expr V :=
  max 2 (max (max (max (Expr.lit (n:ℚ) + Expr.lit (m:ℚ)) (Expr.val L))
    (max (1 / Expr.val ε) (1 / Expr.val δ))) (max (Expr.val value) (Expr.val edges)))

def scaleM [Inhabited V] (n : ℕ) (lo hi a f : Fin m → V) (L ε δ value : V) :
    Method (OpRet V) V := do
  let zero : V ← Method.ask (R := OpRet V) (.const 0)
  let es ← Method.gather fun e => (edge (lo e) (hi e) (a e) (f e)).run
  let total ← sumListM zero es (List.finRange m)
  (combine n m L ε δ value total).run

theorem edge_eval (I : BlockInstance) (f : Fin I.m → ℝ) (e : Fin I.m) :
    evalExact (edge (I.lower e) (I.upper e) (I.coeff e) (f e)).run = I.edgeScale f e := by
  rw [Expr.run_eval]
  simp [edge, Expr.model, BlockInstance.edgeScale, one_div]

-- Sketch: Gather every edge contribution once and sum in index
-- order. All inversions and maxima are explicit expression nodes.
theorem scale_eval (I : BlockInstance) (f : Fin I.m → ℝ) (L ε δ : ℝ) :
    evalExact (scaleM I.n I.lower I.upper I.coeff f L ε δ (I.objective f)) =
      max 2 (I.R f L ε δ) := by
  simp only [scaleM, evalExact_bind, evalExact_ask, evalOp, Rat.cast_zero,
    eval_gather, edge_eval, sumListM_eval]
  rw [← List.sum_toFinset _ (List.nodup_finRange I.m), List.toFinset_finRange]
  simp [Expr.run_eval, combine, edge, Expr.model, BlockInstance.R, BlockInstance.edgeScale, one_div]

theorem scale_within [Inhabited V] (n : ℕ) (lo hi a f : Fin m → V)
    (L ε δ value : V) (hCost : ℕ) :
    (scaleM n lo hi a f L ε δ value).Within (opFee hCost) (1 + (13*m + (m + 14))) := by
  unfold scaleM
  refine (Method.within_ask (R := OpRet V) (.const 0) (opFee hCost)).bind
    (m := 13*m + (m + 14)) ?_
  intro zero
  have he (e : Fin m) :
      (edge (lo e) (hi e) (a e) (f e)).run.Within (opFee hCost) 13 :=
    Expr.run_within _ hCost
  have hg := gather_within_sum (fee := fun _ => 13) he
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.mul_comm m 13] at hg
  refine hg.bind ?_
  intro es
  have hs := sumListM_within zero es (List.finRange m) hCost
  rw [List.length_finRange] at hs
  refine hs.bind ?_
  intro total
  exact Expr.run_within _ hCost

end BlockFlow.Ipm.Nonlinear.Setup
