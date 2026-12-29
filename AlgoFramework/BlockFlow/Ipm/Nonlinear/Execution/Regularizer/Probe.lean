import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Trace
import BlockFlow.Rbcd.Ellipsoid.Solver.DenseProbeExact
import BlockFlow.Rbcd.Ellipsoid.Solver.RoundedSolve

/-! # Regularizer range preserved by the local probe guard

The actual dense probe first checks its starting ball. Thus every
gradient request that reaches the H callback is on a bounded vector,
even if the current ellipsoid center itself is far outside the ball.
Every returned vector must have passed the same test. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Regularizer

open Engine Spec BlockFlow.Rbcd.Ellipsoid.Solver.Dense Finset

variable {n : Nat}

def ProbeBox (R : ℝ) (x : Vec ℝ n) : Prop := ∀ j, |x j| ≤ R

theorem square_box {R : ℝ} {x : Vec ℝ n} (hR : 0 ≤ R)
    (h : evalExact (dotM 0 x x) ≤ R * R) : ProbeBox R x := by
  rw [dotM_eval] at h
  intro j
  have hj : x j*x j ≤ ∑ i, x i*x i :=
    single_le_sum (fun i _ => mul_self_nonneg (x i)) (mem_univ j)
  have hsq : |x j|^2 ≤ R^2 := by
    rw [sq_abs]
    simpa only [pow_two] using hj.trans h
  exact (sq_le_sq₀ (abs_nonneg _) hR).mp hsq

-- Sketch: A successful probe necessarily followed its true radius
-- comparison, and that comparison is the sum of squared coordinates.
theorem probe_none_box {R : ℝ} (hR : 0 ≤ R) (domain : DomainCall ℝ n)
    (grad : GradCall ℝ n) (tol : ℝ) (x : Vec ℝ n)
    (h : evalExact (probeM domain grad 0 (R * R) tol (fun _ => 0) x) = none) :
    ProbeBox R x := by
  unfold probeM at h
  rw [evalExact_bind,differenceM_eval] at h
  simp only [sub_zero,evalExact_bind] at h
  by_cases hi : evalExact (dotM 0 x x) ≤ R * R
  · exact square_box hR hi
  · change evalExact (if decide (evalExact (dotM 0 x x) ≤ R * R) then _
      else pure (some x)) = none at h
    simp [hi] at h

-- Sketch: A successful run returned one of its actual probe centers.
-- This argument does not assume convergence of the rounded solver.
theorem roundedRunM_box (probe : DomainCall ℝ n) (R : ℝ)
    (hp : ∀ x, evalExact (probe x) = none → ProbeBox R x)
    (M k : Nat) (s : Frame ℝ n) (x : Vec ℝ n)
    (hx : (evalExact (roundedRunM probe M k s)).1 = some x) : ProbeBox R x := by
  induction k generalizing s with
  | zero => simp [roundedRunM] at hx
  | succ k ih =>
    rw [roundedRunM,evalExact_bind] at hx
    generalize he : evalExact (probe s.1) = out at hx
    cases out with
    | none =>
      have h := hp s.1 he
      simp only [evalExact_pure,Option.some.injEq] at hx
      exact hx ▸ h
    | some a =>
      rw [evalExact_bind] at hx
      exact ih _ hx

theorem roundedSolveM_box {R : ℝ} (hR : 0 ≤ R) (domain : DomainCall ℝ n)
    (grad : GradCall ℝ n) (tol : ℝ) (B b : Nat) (x : Vec ℝ n)
    (hx : (evalExact (roundedSolveM domain grad (fun _ => 0) R tol B b)).1 = some x) :
    ProbeBox R x := by
  unfold roundedSolveM at hx
  rw [evalExact_bind] at hx
  apply roundedRunM_box _ R ?_ _ _ _ x hx
  have he : (evalExact (initialM (fun _ : Fin n=>0) R tol)).zero = 0 ∧
      (evalExact (initialM (fun _ : Fin n=>0) R tol)).radiusSq = R * R := by
    simp only [initialM,evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,eval_gather,
      evalExact_pure]
    exact ⟨trivial,trivial⟩
  rw [he.1,he.2]
  intro y hy
  exact probe_none_box hR _ _ _ _ hy

-- Sketch: All probe setup requests are ordinary field operations.
-- The selected inside branch invokes the gradient only after its
-- original scalar comparison and domain guard have passed.
theorem probe_trace (f : Nat) {R : ℝ} (hR : 0 ≤ R)
    (domain : DomainCall ℝ n) (grad : GradCall ℝ n) (tol : ℝ)
    (hd : ∀ x, Trace (Supported f) (domain x))
    (hg : ∀ x, ProbeBox R x → Trace (Supported f) (grad x))
    (x : Vec ℝ n) :
    Trace (Supported f) (probeM domain grad 0 (R * R) tol (fun _ => 0) x) := by
  unfold probeM
  refine (Trace.supported_of_within f (differenceM_within x _)).bind ?_
  rw [differenceM_eval]
  simp only [sub_zero]
  refine (Trace.supported_of_within f (dotM_within _ x x)).bind ?_
  let q := evalExact (dotM 0 x x)
  refine (Trace.ask (P := Supported f) (q:=.le q (R * R)) trivial).bind ?_
  change Trace (Supported f) (if decide (q ≤ R * R) then _ else _)
  by_cases hq : q ≤ R * R
  · simp only [hq,decide_true,if_true]
    unfold insideM
    refine (hd x).bind ?_
    generalize he : evalExact (domain x) = a
    cases a with
    | some a => exact Trace.pure _
    | none =>
      refine (hg x (square_box hR hq)).bind ?_
      exact (Trace.supported_of_within f (dotM_within _ _ _)).bind
        ((Trace.ask (P:=Supported f) (q:=.le _ _) trivial).bind (by
          split <;> exact Trace.pure _))
  · simp only [hq,decide_false,Bool.false_eq_true,if_false]
    exact Trace.pure _

end BlockFlow.Ipm.Nonlinear.Execution.Regularizer
