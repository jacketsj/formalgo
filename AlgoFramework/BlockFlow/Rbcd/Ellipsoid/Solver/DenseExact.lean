import BlockFlow.Rbcd.Ellipsoid.Solver.DenseArithmetic

/-! Exact observation of the charged dense operations. The computed
matrix-vector product and rank-one correction are the ordinary
coordinate formula, with only the root supplied externally. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Dense
open Engine BlockFlow.Spec
open scoped BigOperators

variable {n : Nat}

private theorem dot_eval_list (a b : Vec ℝ n) (xs : List (Fin n)) (z : ℝ) :
    evalExact (xs.foldlM (dotStep a b) z)=z+(xs.map (fun i=>a i*b i)).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldlM_cons,evalExact_bind]
    change evalExact (xs.foldlM (dotStep a b) (z+a i*b i))=_
    rw [ih,List.map_cons,List.sum_cons]
    ring

-- Sketch: The full finite-range scan evaluates the ordinary dot
-- product by the seeded fold equation.
theorem dotM_eval (a b : Vec ℝ n) :
    evalExact (dotM 0 a b)=∑ i,a i*b i := by
  rw [dotM,dot_eval_list,zero_add]
  rw [← List.ofFn_eq_map,List.sum_ofFn]

noncomputable def matVec (P : Mat ℝ n) (a : Vec ℝ n) : Vec ℝ n :=
  fun i=>∑ j,P i j*a j

theorem matVecM_eval (P : Mat ℝ n) (a : Vec ℝ n) :
    evalExact (matVecM 0 P a)=matVec P a := by
  rw [matVecM,eval_gather]
  funext i
  exact dotM_eval (P i) a

-- Sketch: The scalar constants are the exact public coefficients.
theorem coeffM_eval (root : ℝ → Method (OpRet ℝ) ℝ) (n : Nat) (t : ℝ)
    (hr : ∀ z, evalExact (root z)=Real.sqrt z) :
    evalExact (coeffM root n t)=
      ⟨((n:ℝ)+1)*Real.sqrt t,2/(((n:ℝ)+1)*t),(n:ℝ)^2/((n:ℝ)^2-1)⟩ := by
  unfold coeffM
  simp only [evalExact_bind,evalExact_ask,evalOp,hr,evalExact_pure]
  push_cast
  rfl

theorem centerM_eval (c u : Vec ℝ n) (d : ℝ) :
    evalExact (centerM c u d)=(fun i=>c i-u i/d) := by
  rw [centerM,eval_gather]
  funext i
  simp [evalOp]; rfl

theorem shapeM_eval (P : Mat ℝ n) (u : Vec ℝ n) (rank σ : ℝ) :
    evalExact (shapeM P u rank σ)=(fun i j=>σ*(P i j-rank*(u i*u j))) := by
  rw [shapeM,eval_gather]
  funext i
  rw [eval_gather]
  funext j
  simp [evalOp]; rfl

noncomputable def cut (s : Frame ℝ n) (a : Vec ℝ n) : Frame ℝ n :=
  let u := matVec s.2 a
  let t := ∑ i,a i*u i
  ((fun i=>s.1 i-u i/(((n:ℝ)+1)*Real.sqrt t)),
    (fun i j=>((n:ℝ)^2/((n:ℝ)^2-1))*(s.2 i j-(2/(((n:ℝ)+1)*t))*(u i*u j))))

-- Sketch: The two result columns reuse the one exact matrix-vector
-- product, scalar mass, and root/ratio preparation.
theorem cutM_eval (root : ℝ → Method (OpRet ℝ) ℝ) (s : Frame ℝ n) (a : Vec ℝ n)
    (hr : ∀ z,evalExact (root z)=Real.sqrt z) :
    evalExact (cutM root s a)=cut s a := by
  unfold cutM cut
  simp only [evalExact_bind,evalExact_ask,evalOp, Rat.cast_zero,matVecM_eval,dotM_eval,
    coeffM_eval _ _ _ hr,centerM_eval,shapeM_eval,evalExact_pure]

end BlockFlow.Rbcd.Ellipsoid.Solver.Dense
