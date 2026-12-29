import BlockFlow.Applications.Power.Arithmetic.ValueGrad
import BlockFlow.Applications.Power.Arithmetic.Vector
import BlockFlow.Applications.Power.Line
import BlockFlow.Rbcd.Ellipsoid.Solver.DenseExact

/-! # Weighted load power value and gradient

Reuse the existing opaque dot-product method for the load total,
then the shared scalar power and derivative. A single indexed
gradient scaling supplies every coordinate's exact derivative.
-/
namespace BlockFlow.Applications.Power.Arithmetic

open Engine BlockFlow.Spec Gen.Curvature
open BlockFlow.Rbcd.Ellipsoid.Solver.Dense

variable {J : ℕ} {V : Type} [Inhabited V]

def weightedValueGradM (w : Fin J → V) (p : ℕ) (x : Fin J → V) :
    Method (OpRet V) (V × (Fin J → V)) := do
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let total ← dotM zero w x
  let q ← valueGradM p total
  let g ← scaleGradM q.2 w
  pure (q.1,g)

-- Sketch: The weighted line is affine with slope w_j for the
-- j-th basis direction. Apply the ordinary derivative of a power.
theorem weighted_costGrad (w : Fin J → ℝ) (p : ℕ) (x : Fin J → ℝ) (j : Fin J) :
    costGrad (Power.cost w p) x j = (p : ℝ)*(∑ k, w k*x k)^(p-1)*w j := by
  let h : Fin J → ℝ := Pi.single j (1 : ℝ)
  let a := ∑ k, w k*x k
  let b := ∑ k, w k*h k
  have hb : b = w j := by
    classical
    unfold b h
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hne
      simp [Pi.single_eq_of_ne hne]
    · simp
  have hl : HasDerivAt (fun s : ℝ => Power.cost w p (x+s•h))
      (costGrad (Power.cost w p) x j) 0 := by
    have hl' := hasDerivAt_line (Power.cost w p) x h 0 (Power.contDiff_cost w p).contDiffAt
    simpa [costGrad,h] using hl'
  have hpow := ((((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a).pow p)
  rw [Power.line_eq] at hl
  have he := hl.unique hpow
  change costGrad (Power.cost w p) x j = _ at he
  rw [he]
  simp [hb,a]

theorem weightedValueGradM_exact (w : Fin J → ℝ) (p : ℕ) (x : Fin J → ℝ) :
    evalExact (weightedValueGradM w p x) = (Power.cost w p x,costGrad (Power.cost w p) x) := by
  simp only [weightedValueGradM,evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,dotM_eval,
    valueGradM_exact,scaleGradM_exact,evalExact_pure]
  refine Prod.ext rfl ?_
  funext j
  exact (weighted_costGrad w p x j).symm

theorem weightedValueGradM_work (w : Fin J → V) (p : ℕ) (x : Fin J → V) (hCost : ℕ) :
    (weightedValueGradM w p x).Within (opFee hCost) (3*J+2*bits p+5) := by
  have hz : (Method.ask (R := OpRet V) (.const 0)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have hrun : (weightedValueGradM w p x).Within (opFee hCost)
      (1+(2*J+(2*bits p+4+(J+0)))) :=
    hz.bind fun zero => (dotM_within zero w x hCost).bind fun total =>
      (valueGradM_work p total hCost).bind fun q =>
        (scaleGradM_work (V := V) q.2 w hCost).bind (m := 0) fun g => Method.within_pure (q.1,g) _
  exact hrun.mono (by omega)

end BlockFlow.Applications.Power.Arithmetic
