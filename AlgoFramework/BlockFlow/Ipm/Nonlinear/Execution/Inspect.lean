import BlockFlow.Ipm.Nonlinear.Execution.Program
import BlockFlow.Ipm.Nonlinear.Parameters.TrimWork
import BlockFlow.Ipm.Nonlinear.Parameters.Ready

/-! # Obtain the trimmed coordinates and perform the arithmetic readiness test -/
namespace BlockFlow.Ipm.Nonlinear.Execution

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed

variable {I : BlockInstance} {d : Problem I} {a : ℕ}

open Parameters

variable (d : Problem I) (s : IpmState I)

noncomputable def inspect : Method (OpRet ℝ) (IpmState I × Bool) := do
  let x ← trimStateM (trimSourceContext I (fun _ => s.st.tau)) (Impl.Stage.view s) s.Γ
    (75 * scaleBits d.R)
  let t := restore s.st (x.value.1.point, x.value.2)
  let ok ← readyGuardM I.group I.coeff (I.flowOf t.X) (I.slackOf t.X) (I.loadOf t.X)
    t.Γ t.st.tau (scaleSource d.R).lo (scaleSource d.R).hi
  pure (t,ok)

-- Sketch: Restore the primal and price arrays before the range test.
-- The original stage is unchanged throughout the trim operation.
theorem inspect_eq :
    (evalExact (inspect d s)).1 = point d s ∧
      ((evalExact (inspect d s)).2 = true ↔ Ready d s) := by
  have he : restore s.st ((Impl.Stage.view (point d s)).point, (point d s).Γ) = point d s :=
    restore_eq (point d s)
  simp only [inspect, evalExact_bind, trimStateM_eval, evalExact_pure, point] at he ⊢
  rw [he]
  exact ⟨rfl,readyGuardM_raw d s⟩

noncomputable def inspectFee (d : Problem I) :=
  nonlinearTrimFee I.m I.J (75 * scaleBits d.R) + (5 + 7*I.m + 4*I.J)

theorem inspect_within (hCost : ℕ) :
    (inspect d s).Within (opFee hCost) (inspectFee d) := by
  unfold inspect inspectFee
  refine (trimStateM_within _ _ _ _ _ (trimSourceContext_sparse _ _)).bind ?_
  intro x
  exact (readyGuardM_within _ _ _ _ _ _ _ _ _ _).bind (m := 0) fun _ => Method.within_pure _ _

def Matches (z : IpmState I × Bool) := z.1 = point d s ∧ (z.2 = true ↔ Ready d s)

noncomputable def entry : Code {z // Matches d s z} :=
  checked ((inspect d s).link exact) (Matches d s) (by
    rw [observe_link]
    exact inspect_eq d s)

theorem entry_within (hCost : ℕ) : (entry d s).Within (opFee hCost) (inspectFee d) :=
  checked_within _ _ _ (link_exact_within (inspect_within d s hCost))

end BlockFlow.Ipm.Nonlinear.Execution
