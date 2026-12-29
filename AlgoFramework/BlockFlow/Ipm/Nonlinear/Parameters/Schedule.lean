import BlockFlow.Ipm.Nonlinear.Parameters.Root
import BlockFlow.Ipm.Driver.ChosenSchedule
import BlockFlow.Ipm.Driver.ExitMargin
import BlockFlow.Ipm.Driver.HierarchyOracle
import Engine.AllowancePost

/-! # Compute the public dyadic schedule from a represented scale

The initial scale is rounded upward once, by a bounded doubling
search. All later stage counts and trim depths use that integer
exponent. The positive-coordinate guard and exit accuracy use
fixed powers of the represented dyadic scale.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Applications.Power.Arithmetic
open BlockFlow.Ipm.Driver BlockFlow.Approx.Level
variable {V : Type}

structure ScaleOutput (V : Type) where
  ell : Nat
  base : V
  lo : V
  hi : V
  precision : V
  exitMargin : V

namespace ScaleOutput
def halvings (s : ScaleOutput V) := 8*s.ell
def doublings (s : ScaleOutput V) := 12*s.ell
def refinements (s : ScaleOutput V) := 169*s.ell
def trimDepth (s : ScaleOutput V) := 75*s.ell
def retries (s : ScaleOutput V) (a : Nat) := (a+15)*s.ell
def cutSize (s : ScaleOutput V) := 2^(35*s.ell)
def overlap (s : ScaleOutput V) := levelCountBound s.cutSize
def quality (s : ScaleOutput V) (a : Nat) := qualityBound s.cutSize (gameExponent (a+1))
end ScaleOutput

noncomputable def scaleSource (R : ℝ) : ScaleOutput ℝ :=
  ⟨scaleBits R,dyadicScale R,1/dyadicScale R^25,dyadicScale R^10,
    precision R,exitMargin R⟩

/-- Fixed powers for the coordinate bounds and the exit margin. -/
def scaleDerivedM (ell : Nat) (B : V) : Method (OpRet V) (ScaleOutput V) := do
  let one : V ← Method.ask (R:=OpRet V) (.const 1)
  let two : V ← Method.ask (R:=OpRet V) (.const 2)
  let blo ← powM one B 25
  let lo : V ← Method.ask (R:=OpRet V) (.div one blo)
  let hi ← powM one B 10
  let p ← powM one B 82
  let precision : V ← Method.ask (R:=OpRet V) (.div one p)
  let ex ← powM one B 18
  let denom : V ← Method.ask (R:=OpRet V) (.mul two ex)
  let margin : V ← Method.ask (R:=OpRet V) (.div one denom)
  pure ⟨ell,B,lo,hi,precision,margin⟩

theorem scaleDerivedM_eval (ell : Nat) (B : ℝ) :
    evalExact (scaleDerivedM ell B)=⟨ell,B,1/B^25,B^10,1/B^82,1/(2*B^18)⟩ := by
  unfold scaleDerivedM
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_one,Rat.cast_ofNat,powM_exact,evalExact_pure]

-- Sketch: Every exponent is a fixed constant. Sum the verified
-- repeated-squaring bounds and the remaining field requests.
theorem scaleDerivedM_within (ell : Nat) (B : V) (hCost : Nat) :
    (scaleDerivedM ell B).Within (opFee hCost) 50 := by
  unfold scaleDerivedM
  refine ((Method.within_ask (R:=OpRet V) (.const 1) (opFee hCost)).bind
    (m:=1+(2*bits 25+(1+(2*bits 10+(2*bits 82+(1+(2*bits 18+(1+1)))))))) ?_).mono
    (by exact of_decide_eq_true rfl)
  intro one
  refine (Method.within_ask (R:=OpRet V) (.const 2) (opFee hCost)).bind ?_
  intro two
  refine (powM_work one B 25 hCost).bind ?_
  intro blo
  refine (Method.within_ask (R:=OpRet V) (.div one blo) (opFee hCost)).bind ?_
  intro lo
  refine (powM_work one B 10 hCost).bind ?_
  intro hi
  refine (powM_work one B 82 hCost).bind ?_
  intro p
  refine (Method.within_ask (R:=OpRet V) (.div one p) (opFee hCost)).bind ?_
  intro precision
  refine (powM_work one B 18 hCost).bind ?_
  intro ex
  exact (Method.within_ask (R:=OpRet V) (.mul two ex) (opFee hCost)).bind fun denom=>
    (Method.within_ask (R:=OpRet V) (.div one denom) (opFee hCost)).bind
      (m:=0) (fun _=>Method.within_pure _ _)

def scheduleM (R : V) (fuel : Nat) : Method (OpRet V) (Option (ScaleOutput V)) := do
  match ← scaleM R fuel with
  | none => pure none
  | some (ell,B) =>
    let s ← scaleDerivedM ell B
    pure (some s)

theorem scheduleM_eval (R : ℝ) (fuel : Nat) :
    evalExact (scheduleM R fuel)=if scaleBits R ≤ fuel then some (scaleSource R) else none := by
  unfold scheduleM
  rw [evalExact_bind,scaleM_eval]
  by_cases h : scaleBits R ≤ fuel
  · simp only [if_pos h,← bind_pure_comp,evalExact_bind,scaleDerivedM_eval,evalExact_pure]
    rfl
  · simp [h]

theorem scheduleM_within (R : V) (fuel hCost : Nat) :
    (scheduleM R fuel).Within (opFee hCost) (2*fuel+52) := by
  unfold scheduleM
  refine ((scaleM_within R fuel hCost).bind (m:=50) ?_).mono (by omega)
  intro out
  cases out with
  | none => exact Method.within_pure _ _
  | some z =>
    exact (scaleDerivedM_within z.1 z.2 hCost).bind (m:=0) (fun _=>Method.within_pure _ _)

theorem scheduleCounts_source (I : BlockInstance) (f0 : Fin I.m→ℝ) (L R : ℝ) :
    (scaleSource R).halvings=(chosenSchedule I f0 L R).halvings ∧
    (scaleSource R).doublings=(chosenSchedule I f0 L R).doublings ∧
    (scaleSource R).refinements=(chosenSchedule I f0 L R).refinements ∧
    (scaleSource R).trimDepth=75*scaleBits R := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem scheduleHierarchy_source (R : ℝ) (a : Nat) :
    (scaleSource R).retries a=chosenRetries R a ∧
    (scaleSource R).overlap=cutOverlap R ∧
    ((scaleSource R).quality a:ℝ)=cutQuality R a := by
  exact ⟨rfl,rfl,rfl⟩

end BlockFlow.Ipm.Nonlinear.Parameters
