import BlockFlow.Applications.Power.Arithmetic.Weighted
import BlockFlow.Applications.Power.Arithmetic.Sum
import BlockFlow.Applications.Weights

/-! # Arithmetic for an actual weighted-power block

Compose weighted load evaluation with the value/gradient summation
service over all rows of a block, including empty row families.
-/
namespace BlockFlow.Applications.Power.Arithmetic

open Engine BlockFlow.Spec Gen.Curvature

variable {m J K n : ℕ} {V : Type} [Inhabited V]

def rowsValueGradM (w : Fin n → Fin J → V) (p : ℕ) (x : Fin J → V) :
    Method (OpRet V) (Pair V J) :=
  sumValueGradM (fun i => weightedValueGradM (w i) p x)

theorem rowsValueGradM_exact (w : Fin n → Fin J → ℝ) (p : ℕ) (x : Fin J → ℝ) :
    evalExact (rowsValueGradM w p x) =
      ((∑ i, Power.cost (w i) p x),costGrad (fun y => ∑ i, Power.cost (w i) p y) x) := by
  rw [rowsValueGradM,sumValueGradM_exact]
  simp only [weightedValueGradM_exact]
  refine Prod.ext ?_ ?_
  · exact Prod.fst_sum
  · rw [costGrad_sum]
    · exact Prod.snd_sum
    · intro i
      exact ((Power.contDiff_cost (w i) p).contDiffAt).differentiableAt (by norm_num)

theorem rowsValueGradM_work (w : Fin n → Fin J → V) (p : ℕ) (x : Fin J → V) (hCost : ℕ) :
    (rowsValueGradM w p x).Within (opFee hCost) (1+n*(4*J+2*bits p+6)) := by
  apply (sumValueGradM_work (fun i => weightedValueGradM (w i) p x) hCost
    (3*J+2*bits p+5) (fun i => weightedValueGradM_work (w i) p x hCost)).mono
  have h : 3*J+2*bits p+5+J+1 = 4*J+2*bits p+6 := by omega
  rw [h]

theorem block_exact {P : Partition m J K} (W : Weights P n) (N : Network n' m) (p : ℕ)
    (B : Fin K) (x : Fin J → ℝ) :
    evalExact (rowsValueGradM (W.row B) p x) =
      ((W.problem N p).cost B x,costGrad ((W.problem N p).cost B) x) :=
  rowsValueGradM_exact (W.row B) p x

end BlockFlow.Applications.Power.Arithmetic
