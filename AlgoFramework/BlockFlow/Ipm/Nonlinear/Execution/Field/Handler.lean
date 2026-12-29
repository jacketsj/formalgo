import BlockFlow.Ipm.Nonlinear.Execution.Field.Trace
import BlockFlow.Ipm.Nonlinear.Execution.Launch

/-! # Propagate a numerical range guarantee through the launch gate

Only the branch with validated cuts and a sufficient budget needs
a proof about the numerical queries. -/
namespace BlockFlow.Ipm.Nonlinear.Execution.Field

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed
open Regularizer Validated

variable {I : BlockInstance} {d : Problem I} {a f : ℕ}

open Parameters Rbcd BlockSolver Cache Sparse

def Numerical (v : Services d a) (f : ℕ) : Prop :=
  ∀ (j : Job d a) (rows : CutRows j), Impl.Layout.Rows j.cuts rows →
    ∀ (p : Phase) (r : ℕ), Reachable.GammaInv d.schedule (.active p (r+1) j.state) →
    ∀ xs i, Trace (Supported f) (payloadM v j rows
      (Parameters.Dispatch.sourceOutput d a j.state j.cuts).1
      (config d a j.ok j.cuts) (settings j) xs i)

variable {v : Services d a} (hv : Numerical v f)
include hv

theorem funded_safe (j : Job d a) (rows : CutRows j) (hr : Impl.Layout.Rows j.cuts rows)
    (p : Phase) (r : ℕ) (hs : Reachable.GammaInv d.schedule (.active p (r+1) j.state))
    (xs : List ℕ) (i : ℕ) :
    Safe (Supported f) (funded v j rows (Parameters.Dispatch.sourceOutput d a j.state j.cuts)
      xs i) := by
  have he := Parameters.Dispatch.sourceOutput_settings d a j.ok j.cuts
  unfold funded
  refine (Safe.support f (Safe.uniform
    (fun u => link_exact_within (controls_within _ _ _ _ _ u)))).bind ?_
  rw [observe_link,controls_eval j _ he,he]
  exact Safe.link _ (hv j rows hr p r hs xs i)

-- Sketch: All field operations in the gate have a uniform price.
-- Identify its returned settings before entering the funded branch.
theorem handler_safe (p : Phase) (r : ℕ) (s : IpmState I)
    (hs : Reachable.GammaInv d.schedule (.active p (r+1) s)) :
    ∀ h cs rows hr good hg xs i,
      Safe (Supported f) (handle v s h cs rows hr good hg xs i) := by
  intro h cs rows hr good hg xs i
  unfold handle
  refine (Safe.support f (Safe.uniform (fun u =>
    checked_within _ _ (approved h cs a good hg)
      (link_exact_within (gate_within d a h cs good u))))).bind ?_
  generalize hz : observe (checked _ _ _) = z
  have he := congrArg Subtype.val hz.symm
  rw [observe_checked] at he
  change z.val = observe ((gate d a h cs good).link exact) at he
  rw [observe_link, gate_eval d a h cs good hg hs] at he
  rcases z with ⟨z,hz'⟩
  dsimp only at he
  split at he
  next hf =>
    subst z
    exact funded_safe hv ⟨s,h,cs,hf.1⟩ rows hr p r hs xs i
  next =>
    subst z
    exact Safe.pure _

end BlockFlow.Ipm.Nonlinear.Execution.Field
