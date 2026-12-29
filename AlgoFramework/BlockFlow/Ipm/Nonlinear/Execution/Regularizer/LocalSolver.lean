import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Probe
import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.TraceFold
import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Magnitude
import BlockFlow.Rbcd.BlockSolver.Arithmetic.Service

/-! # All-path regularizer support of the rounded local solver

Each actual gradient request comes after the original ball and
domain checks. The normalization and rounded cuts contain ordinary
field arithmetic only. The local objective provider is independent
and supplies its own query trace contract. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Regularizer

open Engine Spec Rbcd Ellipsoid.Solver.Dense BlockSolver.Arithmetic

variable {n : Nat}

theorem roundedRun_trace (f : Nat) (probe : DomainCall ℝ n) (M k : Nat)
    (hp : ∀ x, Trace (Supported f) (probe x)) (s : Frame ℝ n) :
    Trace (Supported f) (roundedRunM probe M k s) := by
  induction k generalizing s with
  | zero => exact Trace.pure _
  | succ k ih =>
    rw [roundedRunM]
    refine (hp s.1).bind ?_
    cases evalExact (probe s.1) with
    | none => exact Trace.pure _
    | some a =>
      exact (Trace.supported_of_within f (roundedCutM_within M s a)).bind (ih _)

theorem roundedSolve_trace (f : Nat) {R : ℝ} (hR : 0 ≤ R)
    (domain : DomainCall ℝ n) (grad : GradCall ℝ n) (tol : ℝ) (B b : Nat)
    (hd : ∀ x, Trace (Supported f) (domain x))
    (hg : ∀ x, ProbeBox R x → Trace (Supported f) (grad x)) :
    Trace (Supported f) (roundedSolveM domain grad (fun _ => 0) R tol B b) := by
  unfold roundedSolveM
  refine (Trace.supported_of_within f (initialM_within _ R tol)).bind ?_
  have he : (evalExact (initialM (fun _ : Fin n => 0) R tol)).zero = 0 ∧
      (evalExact (initialM (fun _ : Fin n => 0) R tol)).radiusSq = R * R := by
    simp only [initialM,evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,eval_gather,
      evalExact_pure]
    exact ⟨trivial,trivial⟩
  rw [he.1,he.2]
  exact roundedRun_trace f _ _ _ (probe_trace f hR domain grad _ hd hg) _

variable {S : SaddleSystem} {i : Fin S.q}

theorem gradientCell_trace (f : Nat) (axis : Layout S i) (rate : ℝ)
    (rhs : BlockSolver.Fiber S i → ℝ) (x : Vec ℝ (BlockSolver.dim S i))
    (fx : BlockSolver.Fiber S i → ℝ) (j : Fin (BlockSolver.dim S i))
    (hx : Supported f (.H (x j))) :
    Trace (Supported f) (gradientCellM axis rate rhs x fx j) := by
  unfold gradientCellM
  refine (Trace.ask hx).bind ?_
  cases axis.symm j
  · exact Trace.pure _
  · simp only [Trace.bind_iff,Trace.ask_iff,Supported,true_and]
    exact Trace.ask trivial

theorem gradient_trace (f : Nat) {R : ℝ} (axis : Layout S i)
    (FCall : BlockCall S i ℝ) (rate : ℝ) (rhs : BlockSolver.Fiber S i → ℝ)
    (hF : ∀ x, Trace (Supported f) (FCall x))
    (hR : R + 1 ≤ (exponentCap f : ℝ)) (x : Vec ℝ (BlockSolver.dim S i))
    (hx : ProbeBox R x) :
    Trace (Supported f) (gradientM axis FCall rate rhs x) := by
  unfold gradientM
  refine (hF _).bind ?_
  exact Trace.gather _ (fun j => gradientCell_trace f axis rate rhs x _ j
    (small_H (by linarith [hx j])))

theorem service_trace (f : Nat) {R : ℝ} (hR : 0 ≤ R)
    (axis : Layout S i) (lo : BlockSolver.Fiber S i → ℝ)
    (FCall : BlockCall S i ℝ) (rate : ℝ) (rhs : BlockSolver.Fiber S i → ℝ)
    (tol : ℝ) (B b : Nat) (hF : ∀ x, Trace (Supported f) (FCall x))
    (hc : R + 1 ≤ (exponentCap f : ℝ)) :
    Trace (Supported f) (serviceM axis lo FCall rate rhs R tol B b) := by
  unfold serviceM
  refine (Trace.ask (P := Supported f) (q:=.const 0) trivial).bind ?_
  have hz : evalExact (Method.ask (R:=OpRet ℝ) (.const 0)) = (0:ℝ) := by
    change ((0:ℚ):ℝ) = 0
    norm_num
  rw [hz]
  exact roundedSolve_trace f hR (domainM axis lo) (gradientM axis FCall rate rhs) tol B b
    (fun x=>Trace.supported_of_within f (domainM_within axis lo x))
    (gradient_trace f axis FCall rate rhs hF hc)

/-- Every actual accepted local response is bounded by its starting
ball. No assumption that the local solve must succeed is needed. -/
theorem service_box {R : ℝ} (hR : 0 ≤ R) (axis : Layout S i)
    (lo : BlockSolver.Fiber S i → ℝ) (FCall : BlockCall S i ℝ) (rate : ℝ)
    (rhs : BlockSolver.Fiber S i → ℝ) (tol : ℝ) (B b : Nat)
    (x : Vec ℝ (BlockSolver.dim S i))
    (hx : (evalExact (serviceM axis lo FCall rate rhs R tol B b)).1 = some x) :
    ProbeBox R x := by
  unfold serviceM at hx
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero] at hx
  exact roundedSolveM_box hR _ _ tol B b x hx

end BlockFlow.Ipm.Nonlinear.Execution.Regularizer
