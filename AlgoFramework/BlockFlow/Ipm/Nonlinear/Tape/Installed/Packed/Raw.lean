import BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed.Call
import BlockFlow.Ipm.Nonlinear.Tape.TrialRaw

/-! # Raw packed trial provider behind the existing numerical guard

A raw program is constructed from the numerical stage and cut list
using the existing public guard. Its program must agree with the
installed family on good reference jobs. Poor sampled cuts may also
enter this raw program; no correctness or quality test on those
cuts is required to construct it. -/
namespace BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed
open Engine BlockFlow.Gen BinaryReplay Driver Loop Gen.Curvature Raw
open BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
open scoped Classical

variable {I : BlockInstance} {d : Problem I} {a : Nat} {hk : BlockWidth I (width I)}

/-- The program supplied to the actual raw controller. The equality
on valid jobs relates it to the family used only for the proof. -/
structure Programs (f : Family d a hk) where
  build : ∀ {s : IpmState I} (h : Ready d s) (cs : Cuts I),
    Tape.Funded d a h cs → Program
  good : ∀ c : Work.ActiveJob d a,
    build (ready d c.active) c.cuts (fits_good d a c) = (f.provide c.toCall).program

variable {f : Family d a hk} (p : Programs f)
variable {s : IpmState I} (h : Ready d s) (cs : Cuts I)

/-- Execute the packed program on the actual raw trial tables and
update the IPM state from its checked output. The final driver check
is still required for arbitrary raw cut replies. -/
noncomputable def observeTrial (program : Program)
    (gs : List (Tape.Trial (config d a h cs).b.bits (config d a h cs).b.K)) : Option (IpmState I) :=
  (program.execute gs).map (fun z=>
    let w := observe (saddle d a h cs) program.grid z
    refineResultNum (point d s) cs (params d s (cutQuality d.R a) cs) w.1 w.2)

/-- Only the packed execution changes; query the original table source. -/
noncomputable def rawTrialM (program : Program) : Method Ret (Option (IpmState I)) :=
  observeTrial h cs program <$>
    trialsM (config d a h cs).b.bits (config d a h cs).b.K (2*chosenRetries d.R a)

-- Sketch: the number of consumed digits is independent of the
-- packed solver outcome, including an early success or failure.
theorem rawTrialM_within (program : Program) :
    (rawTrialM (a:=a) h cs program).Within (fun _=>1) (requestedBits d a h cs) :=
  (trialsM_within _ _ _).map _

theorem rawTrialM_run (program : Program) (xs : List Nat) (i : Nat) :
    run xs (rawTrialM (a:=a) h cs program) i =
      (observeTrial h cs program (trialsAt xs i (config d a h cs).b.bits (config d a h cs).b.K
        (2*chosenRetries d.R a)),i+requestedBits d a h cs) := by
  rw [rawTrialM,run_map,trialsM_run]
  rfl

/-- The original guard is tested before allocating any digit. -/
noncomputable def fundedTrialM : Method Ret (Option (IpmState I)) := by
  classical
  exact if hf : Tape.Funded d a h cs then rawTrialM (a:=a) h cs (p.build h cs hf) else pure none

theorem fundedTrialM_within :
    (fundedTrialM p h cs).Within (fun _=>1) (numericalBudget d a) := by
  unfold fundedTrialM
  split
  · rename_i hf
    exact (rawTrialM_within (a:=a) h cs _).mono hf.2
  · exact Method.within_pure _ _

-- Sketch: both the allocated digit positions and the actual packed
-- execution are explicit. A rejected budget makes no query.
theorem fundedTrialM_run (xs : List Nat) (i : Nat) :
    run xs (fundedTrialM p h cs) i =
      if hf : Tape.Funded d a h cs then
        (observeTrial h cs (p.build h cs hf)
          (trialsAt xs i (config d a h cs).b.bits (config d a h cs).b.K (2*chosenRetries d.R a)),
          i+requestedBits d a h cs)
      else (none,i) := by
  classical
  unfold fundedTrialM
  split
  · rw [rawTrialM_run]
  · rfl

-- Sketch: on a good call the raw plan and packed program coincide
-- with the family's. Erasing acceptance evidence gives the exact
-- same state update for each allocated table.
theorem fundedTrialM_good (c : Work.ActiveJob d a) :
    fundedTrialM p (ready d c.active) c.cuts =
      (fun z=>z.map fun w=>(c.update w).val) <$>
        ((f.provide c.toCall).service (f.ready c.toCall)).callM (chosenRetries d.R a) := by
  rw [fundedTrialM,dif_pos (fits_good d a c),p.good c]
  unfold rawTrialM Service.callM
  rw [Functor.map_map]
  congr 1
  funext gs
  let u := (f.provide c.toCall).service (f.ready c.toCall)
  change observeTrial (ready d c.active) c.cuts u.program gs =
    (u.decode gs).map (fun z=>(c.update z).val)
  let post : Engine.FixedGrid.Storage.Mutable → IpmState I := fun z=>
    let w := observe c.toCall.saddle u.program.grid z
    refineResultNum c.toCall.trimmed c.cuts c.toCall.params w.1 w.2
  change (u.program.execute gs).map post = _
  unfold Service.decode
  split
  · rename_i he
    exact congrArg (Option.map post) he
  · rename_i z he
    exact congrArg (Option.map post) he


-- Sketch: the actual finite bit method realizes the packed family
-- law after erasing the proof of its accepted reply.
theorem fundedTrialM_good_law (c : Work.ActiveJob d a) :
    (fundedTrialM p (ready d c.active) c.cuts).interpret fair =
      (f.solver.draw c.toCall).map (Option.map fun z=>(c.update z).val) := by
  rw [fundedTrialM_good p c,Method.interpret_pmf_map,Service.callM_law]
  rfl

end BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed
