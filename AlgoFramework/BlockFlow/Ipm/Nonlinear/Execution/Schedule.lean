import BlockFlow.Ipm.Nonlinear.Execution.Counts
import BlockFlow.Ipm.Nonlinear.Execution.Validated.Bound

/-! # Wire the computed loop bounds into the sampler and numerical gate -/
namespace BlockFlow.Ipm.Nonlinear.Execution

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed

variable {I : BlockInstance} {d : Problem I} {a : ℕ}

open Parameters Validated

def Counts.actions (p : Counts) := (8*p.ell + 12*p.ell + 2) * (169*p.ell + 1)

noncomputable def shape (I : BlockInstance) (a : ℕ) (p : Counts) (n : ℕ) :
    Parameters.Dispatch.Shape :=
  let j := cutDegree a
  let digits := (39*j + max (j+20) (Tape.blockExponent I) + 1023) * p.ell
  let retries := (a+15) * p.ell
  ⟨I.m,I.J,I.K,n,Approx.Level.levelCountBound (2^(35*p.ell)),width I,
    refineFuel j p.ell,digits,Work.precisionFactor a * p.ell,retries,
    Tape.retryBits digits p.steps (2 * retries)⟩

variable (d : Problem I) (a : ℕ)

noncomputable abbrev Plan (d : Problem I) (a : ℕ) := {p : Counts // p = counts d a}

noncomputable def test (p : Plan d a) {s : IpmState I} (h : Ready d s) (cs : Cuts I)
    (good : Bool) :=
  gateM (shape I a p.val cs.length) I.n p.val.ell a
    (Parameters.Dispatch.sourceInput d a h cs true true).axis s.Γ d.L d.ε good

theorem test_eq (p : Plan d a) {s : IpmState I} (h : Ready d s) (cs : Cuts I) (good : Bool) :
    test d a p h cs good = gate d a h cs good := by
  rcases p with ⟨_,rfl⟩
  rfl

noncomputable def scheduledHandler (p : Plan d a) (c : Costs I) : Handler d :=
  fun _ h cs rows _ good hg xs i => do
    let z ← checked ((test d a p h cs good).link exact) (Approved h cs a) (by
      rw [test_eq]
      exact approved h cs a good hg)
    launch (services d a c) h cs rows xs i z

theorem scheduledHandler_eq (p : Plan d a) (c : Costs I) :
    scheduledHandler d a p c = handle (services d a c) := by
  rcases p with ⟨_,rfl⟩
  rfl

/-- Retain the initialized parameters, and use the two arithmetic
counts for the refinement slots and the full adaptive loop. -/
noncomputable def scheduled (p : Plan d a) (c : Costs I) (xs : List ℕ) :
    Code (Reply (ExitResult I)) := do
  let f := validatedRefine d a (scheduledHandler d a p c)
  let init ← (Stage.startM d c.calls).link exact
  let s : State I := .active (.penalty 0) (169 * p.val.ell) init.real
  let z ← iterate c f d init.st xs p.val.actions 0 s
  let result ← (Stage.checkM c.calls d (Raw.output z.1)).link exact
  pure (result,z.2)

theorem scheduled_eq (p : Plan d a) (c : Costs I) (xs : List ℕ) :
    scheduled d a p c xs =
      execute c (validatedRefine d a (handle (services d a c))) d xs 0 := by
  rcases p with ⟨_,rfl⟩
  rfl

end BlockFlow.Ipm.Nonlinear.Execution
