import BlockFlow.Ipm.Nonlinear.Words.Runtime.Driver
import BlockFlow.Ipm.Nonlinear.Tape.Backend

/-! # Shared fair-bit input to the installed stored trial

The existing packed program receives the identical independent
pair tables used by the nonlinear call plan. Reserve all retry
tables at their declared widths, then run the packed execution. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.Service
open Engine Engine.Independent BlockFlow.Gen BinaryReplay BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Nonlinear.Refine

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : Nat}
    {c : Call d q overlap} {hk : BlockWidth I k} (u : Service c hk)

/-- Run the installed packed trial on its actual shared bit slice. -/
noncomputable def callM (t : Nat) : Method Ret (Option c.Accepted) :=
  u.decode <$> Tape.trialsM (callPlan c k).bits (callPlan c k).K (2*t)

-- Sketch: the loader's trial table law is exactly the one supplied
-- to the installed program's correctness theorem.
theorem callM_law (t : Nat) : (u.callM t).interpret fair=u.law t := by
  unfold callM law
  rw [Method.interpret_pmf_map]
  exact congrArg (PMF.map u.decode) (Tape.trialsM_law _ _ _)

-- Sketch: the packed trial consumes no random digits beyond the
-- fixed retry table allocation.
theorem callM_within (t : Nat) :
    (u.callM t).Within (fun _=>1) (Tape.allowance c k t) :=
  (Tape.trialsM_within _ _ _).map _

-- Sketch: the existing contiguous bit decoder supplies both the
-- exact tables and the actual cursor after every possible tape.
theorem callM_run (xs : List Nat) (i t : Nat) :
    run xs (u.callM t) i =
      (u.decode (Tape.trialsAt xs i (callPlan c k).bits (callPlan c k).K (2*t)),
        i+Tape.allowance c k t) := by
  rw [callM,run_map,Tape.trialsM_run]

theorem callM_almost (t : Nat) :
    Almost ((u.callM t).interpret fair) (fun o=>o≠none) (ENNReal.ofReal ((1/4:ℝ)^t)) := by
  rw [callM_law]
  exact u.law_almost t

end BlockFlow.Ipm.Nonlinear.Words.Runtime.Service
