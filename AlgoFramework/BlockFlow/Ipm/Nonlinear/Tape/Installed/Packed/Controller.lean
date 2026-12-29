import BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed.Refinement
import BlockFlow.Ipm.Nonlinear.Tape.Installed.Run

/-! # Shared adaptive controller for certified refinement methods

Any binary refinement method with the original budget and coverage
law can run through the same stage schedule. The proof carries the
reference states and uses the actual interpretation of the raw bit
method at every step. -/
namespace BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed

open Engine BlockFlow.Gen BinaryReplay Driver Loop Gen.Curvature
open BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup BlockFlow.Ipm.Nonlinear.Refine

variable {I : BlockInstance} {d : Problem I} {a : Nat}

/-- Only the refinement implementation varies. The stage transition,
risk schedule and total bit allocation are those of the original
binary controller. -/
structure Controller (src : CutSource d a) (b : d.Backend a) where
  refine : IpmState I → Method Ret (Option (IpmState I))
  funded : ∀ s,(refine s).Within (fun _=>1) (refinementBudget src)
  covers : ∀ {phase r} {s}, (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase (r+1) s) →
    Covers Subtype.val ((referenceActions src b).refine phase r s hs) ((refine s).interpret fair)

/-- Instantiate the generic controller with packed stored trials. -/
noncomputable def controller {hk : BlockWidth I (Raw.width I)} {f : Family d a hk}
    (p : Programs f) (src : CutSource d a) : Controller src f.solver :=
  ⟨refineM p src,refineM_within p src,fun hs=>covers_refine p src hs⟩

namespace Controller
variable {src : CutSource d a} {b : d.Backend a} (c : Controller src b)

noncomputable def stepM : State I → Method Ret (Option (State I))
  | .finished out => pure (some (.finished out))
  | .active p 0 s => pure (Raw.stage d p s)
  | .active p (r+1) s => Option.map (.active p r) <$> c.refine s

-- Sketch: stage-end and absorbing transitions consume no digits;
-- a refinement uses the existing uniform conditional allowance.
theorem stepM_within (s : State I) :
    (c.stepM s).Within (fun _=>1) (refinementBudget src) := by
  cases s with
  | finished => exact Method.within_pure _ _
  | active p r s =>
    cases r with
    | zero => exact Method.within_pure _ _
    | succ r => exact (c.funded s).map _

noncomputable def runM : Nat → State I → Method Ret (Option (State I))
  | 0,s => pure (some s)
  | n+1,s => do
    match ← c.stepM s with
    | none => pure none
    | some z => runM n z

-- Sketch: after each scheduled action the remaining allowance is
-- the same uniform bound times the remaining action count.
theorem runM_within (n : Nat) (s : State I) :
    (c.runM n s).Within (fun _=>1) (n*refinementBudget src) := by
  induction n generalizing s with
  | zero => exact Method.within_pure _ _
  | succ n ih =>
    rw [runM]
    refine ((c.stepM_within s).bind (m:=n*refinementBudget src) fun o=>?_).mono ?_
    · cases o with
      | none => exact Method.within_pure _ _
      | some z => exact ih z
    · rw [Nat.succ_mul]
      omega

-- Sketch: model the unchanged deterministic stage transition exactly;
-- the refinement coverage transports each valid reference reply into
-- the next raw active state.
theorem covers_step (s : Work.Live d) :
    Covers Subtype.val (advance d.bounds d.facts (referenceActions src b) s)
      ((c.stepM s.val).interpret fair) := by
  rcases s with ⟨s,hs⟩
  cases s with
  | finished out => exact Covers.pure Subtype.val (⟨.finished out,hs⟩ : Work.Live d)
  | active p r s =>
    cases r with
    | zero =>
      change Covers Subtype.val _ (PMF.pure (Raw.stage d p s))
      rw [Raw.stage_eq d hs]
      exact Covers.pure Subtype.val ⟨_,inv_step d.bounds d.facts hs
        ((referenceActions src b).stageEnd p s hs).property⟩
    | succ r =>
      let lift : {t // RefineOK (costGrad I.totalCost) d.ε s t} → Work.Live d :=
        fun t=>⟨.active p r t.val,inv_step d.bounds d.facts hs (.refine p r s t.val t.property)⟩
      have he :
          advance d.bounds d.facts (referenceActions src b) ⟨.active p (r+1) s,hs⟩ =
          ((referenceActions src b).refine p r s hs).map (Option.map lift) := by
        rw [advance]
        congr 1
        funext o
        cases o <;> rfl
      rw [he,stepM,Method.interpret_pmf_map]
      intro T
      exact Covers.map (c.covers hs) lift (.active p r) (g:=Subtype.val) (fun _=>rfl)

-- Sketch: conditional coverage composes through the actual
-- interpreted continuation, with absorbing failed branches.
theorem covers_run (n : Nat) (s : Work.Live d) :
    Covers Subtype.val (runActions d.bounds d.facts (referenceActions src b) n s)
      ((c.runM n s.val).interpret fair) := by
  induction n generalizing s with
  | zero => exact Covers.pure Subtype.val s
  | succ n ih =>
    have he : runActions d.bounds d.facts (referenceActions src b) (n+1) s =
        (advance d.bounds d.facts (referenceActions src b) s).bind
          (Covers.resume (runActions d.bounds d.facts (referenceActions src b) n)) := by
      rw [runActions]
      congr 1
      funext o
      cases o <;> rfl
    have hr : (c.runM (n+1) s.val).interpret fair =
        ((c.stepM s.val).interpret fair).bind
          (Covers.resume (fun z=>(c.runM n z).interpret fair)) := by
      rw [runM,Method.interpret_bind]
      congr 1
      funext o
      cases o <;> rfl
    rw [he,hr]
    intro T
    exact Covers.bind (c.covers_step s) (r:=fun z=>(c.runM n z).interpret fair) ih

end Controller
end BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed
