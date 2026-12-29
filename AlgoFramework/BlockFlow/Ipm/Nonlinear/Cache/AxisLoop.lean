import BlockFlow.Ipm.Nonlinear.Cache.AxisArithmetic
import BlockFlow.Rbcd.Ellipsoid.Solver.DenseProbeExact
import BlockFlow.Rbcd.Ellipsoid.Solver.RoundedSolve

/-!
# Permutation invariance of the finite rounded search

Permuting the physical coordinates preserves each squared-norm
branch. Callbacks that commute with that permutation produce the
same sequence of cut states up to renaming, including exhaustion.
-/
namespace BlockFlow.Ipm.Nonlinear.Cache
open Engine BlockFlow.Spec BlockFlow.Rbcd.Ellipsoid.Solver.Dense

variable {n : ℕ}

/-- Rename the optional accepted point and the retained dense state. -/
def permResult {V : Type} (e : Equiv.Perm (Fin n)) (z : DenseResult V n) : DenseResult V n :=
  (z.1.map (permVec e),permFrame e z.2)

-- Sketch: A domain cut is renamed; otherwise the gradient is
-- renamed and its squared norm is unchanged.
theorem insideM_perm (e : Equiv.Perm (Fin n)) (d₁ d₂ : DomainCall ℝ n) (g₁ g₂ : GradCall ℝ n)
    (hd : ∀ x, evalExact (d₂ (permVec e x)) = (evalExact (d₁ x)).map (permVec e))
    (hg : ∀ x, evalExact (g₂ (permVec e x)) = permVec e (evalExact (g₁ x)))
    (tolSq : ℝ) (x : Vec ℝ n) :
    evalExact (insideM d₂ g₂ 0 tolSq (permVec e x)) =
      (evalExact (insideM d₁ g₁ 0 tolSq x)).map (permVec e) := by
  unfold insideM
  rw [evalExact_bind,evalExact_bind,hd]
  cases he : evalExact (d₁ x) with
  | some a => rfl
  | none =>
    simp only [Option.map_none,evalExact_bind,hg,dotM_eval,dot_perm,evalExact_ask,evalOp]
    by_cases h : (∑ i, evalExact (g₁ x) i*evalExact (g₁ x) i) ≤ tolSq <;> simp [h,evalExact_pure]

-- Sketch: Coordinate differences are renamed pointwise; their
-- squared norm is unchanged so both probes enter the same branch.
theorem probeM_perm (e : Equiv.Perm (Fin n)) (d₁ d₂ : DomainCall ℝ n) (g₁ g₂ : GradCall ℝ n)
    (hd : ∀ x, evalExact (d₂ (permVec e x)) = (evalExact (d₁ x)).map (permVec e))
    (hg : ∀ x, evalExact (g₂ (permVec e x)) = permVec e (evalExact (g₁ x)))
    (radiusSq tolSq : ℝ) (c x : Vec ℝ n) :
    evalExact (probeM d₂ g₂ 0 radiusSq tolSq (permVec e c) (permVec e x)) =
      (evalExact (probeM d₁ g₁ 0 radiusSq tolSq c x)).map (permVec e) := by
  unfold probeM
  simp only [evalExact_bind,differenceM_eval]
  have hdelta : (fun i => permVec e x i-permVec e c i) = permVec e (fun i => x i-c i) := rfl
  rw [hdelta,dotM_eval,dotM_eval,dot_perm]
  simp only [evalExact_bind,evalExact_ask,evalOp]
  by_cases h : (∑ i, (x i-c i)*(x i-c i)) ≤ radiusSq
  · simp only [h,decide_true,if_true]
    exact insideM_perm e d₁ d₂ g₁ g₂ hd hg tolSq x
  · simp [h]

-- Sketch: The probe either accepts the renamed center or returns
-- the renamed cut. The arithmetic permutation lemma handles updates.
theorem roundedRunM_perm (e : Equiv.Perm (Fin n)) (p₁ p₂ : DomainCall ℝ n)
    (hp : ∀ x, evalExact (p₂ (permVec e x)) = (evalExact (p₁ x)).map (permVec e))
    (M k : ℕ) (s : Frame ℝ n) :
    evalExact (roundedRunM p₂ M k (permFrame e s)) =
      permResult e (evalExact (roundedRunM p₁ M k s)) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [roundedRunM,evalExact_bind]
    have hc : (permFrame e s).1 = permVec e s.1 := rfl
    rw [hc,hp]
    cases he : evalExact (p₁ s.1) with
    | none => rfl
    | some a =>
      simp only [Option.map_some,evalExact_bind,roundedCutM_perm]
      exact ih _

-- Sketch: The starting shape is a scalar times the identity,
-- independent of the coordinate order.
theorem initialM_evalVec (c : Vec ℝ n) (R tol : ℝ) :
    evalExact (initialM c R tol) = ⟨0,R*R,tol*tol,(c,fun i j => if i=j then R*R else 0)⟩ := by
  unfold initialM
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,eval_gather,evalExact_pure]

-- Sketch: Initialization, probe, and update invariance give the
-- full finite-root solve under the renamed axes.
theorem roundedSolveM_perm (e : Equiv.Perm (Fin n)) (d₁ d₂ : DomainCall ℝ n) (g₁ g₂ : GradCall ℝ n)
    (hd : ∀ x, evalExact (d₂ (permVec e x)) = (evalExact (d₁ x)).map (permVec e))
    (hg : ∀ x, evalExact (g₂ (permVec e x)) = permVec e (evalExact (g₁ x)))
    (c : Vec ℝ n) (R tol : ℝ) (B b : ℕ) :
    evalExact (roundedSolveM d₂ g₂ (permVec e c) R tol B b) =
      permResult e (evalExact (roundedSolveM d₁ g₁ c R tol B b)) := by
  unfold roundedSolveM
  simp only [evalExact_bind,initialM_evalVec]
  have hframe : ((permVec e c, fun i j => if i=j then R*R else 0) : Frame ℝ n) =
      permFrame e (c,fun i j => if i=j then R*R else 0) := by
    apply Prod.ext
    · rfl
    · funext i j
      change (if i=j then R*R else 0) = if e i=e j then R*R else 0
      simp [e.injective.eq_iff]
  rw [hframe]
  exact roundedRunM_perm e _ _ (probeM_perm e d₁ d₂ g₁ g₂ hd hg (R*R) (tol*tol) c) _ _ _

end BlockFlow.Ipm.Nonlinear.Cache
