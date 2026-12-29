import BlockFlow.Ipm.Nonlinear.Parameters.InputM
import BlockFlow.Ipm.Nonlinear.Parameters.FundedGuard

/-! # Guarded numerical dispatch

Check the two represented cut Booleans before any numerical
work. On a surviving branch compute the refinement input and
settings once, then run the actual bounded numerical guard.
An accepted result retains both computed parameter records for
the subsequent saddle trial.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters.Dispatch
open Engine BlockFlow.Spec BlockFlow.Ipm.Nonlinear.Parameters
variable {V : Type}

/-- All discrete counts supplied to a numerical dispatch. -/
structure Shape where
  m : Nat
  J : Nat
  K : Nat
  cuts : Nat
  overlap : Nat
  width : Nat
  rootFuel : Nat
  countFuel : Nat
  precisionFuel : Nat
  retries : Nat
  budget : Nat

def Shape.prices (s : Shape) := s.cuts+s.J
def Shape.blocks (s : Shape) := s.m+(s.m+s.K)

/-- Actual represented fields, independently of any mathematical
proof of feasibility or cut quality. -/
structure Input (V : Type) where
  shape : Shape
  axis : Fin shape.blocks→Nat
  gamma : V
  curvature : V
  epsilon : V
  quality : V
  stepScale : V
  sparse : Bool
  live : Bool

abbrev Output (V : Type) := RefineOutput V × SettingsOutput V

/-- A successful dispatch returns the actual computed records.
The method never recomputes settings after its guard succeeds. -/
def runM (x : Input V) : Method (OpRet V) (Option (Output V)) := do
  if x.sparse && x.live then
    let s := x.shape
    let d ← refineInputM s.m s.J s.cuts x.gamma x.curvature x.epsilon x.quality
    match ← parametersM d s.prices s.blocks s.overlap s.width s.rootFuel s.countFuel with
    | none => pure none
    | some (p,u) =>
      if ← fundedGuardM u s.width x.axis x.epsilon x.stepScale s.precisionFuel s.retries s.budget x.sparse x.live then
        pure (some (p,u))
      else pure none
  else pure none

/-- Uniform scalar allowance for every path, including rejected
cut data and insufficient search fuel. -/
def fee (s : Shape) :=
  2+refineParameterFee s.rootFuel+200+trialFee s.countFuel+
    36+s.blocks*(2*s.precisionFuel+70)

-- Sketch: Early cut rejection uses no scalar requests. The
-- other branch composes the input, settings, and numerical
-- guard allowances, returning the stored records on success.
set_option maxHeartbeats 1000000 in
theorem runM_within (x : Input V) (hCost : Nat) :
    (runM x).Within (opFee hCost) (fee x.shape) := by
  unfold runM fee
  split
  · refine ((refineInputM_within x.shape.m x.shape.J x.shape.cuts
      x.gamma x.curvature x.epsilon x.quality hCost).bind
    (m:=refineParameterFee x.shape.rootFuel+200+trialFee x.shape.countFuel+
      (36+x.shape.blocks*(2*x.shape.precisionFuel+70))) ?_).mono (by omega)
    intro d
    refine (parametersM_within d x.shape.prices x.shape.blocks x.shape.overlap
      x.shape.width x.shape.rootFuel x.shape.countFuel hCost).bind ?_
    intro out
    cases out with
    | none => exact Method.within_pure _ _
    | some z =>
      exact (fundedGuardM_within z.2 x.shape.width x.axis x.epsilon x.stepScale
        x.shape.precisionFuel x.shape.retries x.shape.budget hCost x.sparse x.live).bind
        (m:=0) (fun ok=>by cases ok <;> exact Method.within_pure _ _)
  · exact Method.within_pure _ _

end BlockFlow.Ipm.Nonlinear.Parameters.Dispatch
