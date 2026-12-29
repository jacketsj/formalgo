import BlockFlow.Rbcd.Ellipsoid.Solver.DenseBridge
import BlockFlow.Rbcd.Ellipsoid.Solver.Probe

/-! # Opaque squared-norm separator test

The starting-ball and gradient tests use sums of squares, with
no numerical square roots. Domain and gradient callbacks remain
separate methods; the gradient callback is invoked only on a
center accepted by the domain callback. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Dense
open Engine BlockFlow.Spec

variable {V : Type} {n : Nat}

abbrev DomainCall (V : Type) (n : Nat) := Vec V n → Method (OpRet V) (Option (Vec V n))
abbrev GradCall (V : Type) (n : Nat) := Vec V n → Method (OpRet V) (Vec V n)

def differenceM [Inhabited V] (x c : Vec V n) : Method (OpRet V) (Vec V n) :=
  Method.gather (fun i=>Method.ask (R := OpRet V) (.sub (x i) (c i)))

theorem differenceM_within [Inhabited V] (x c : Vec V n) (hCost : Nat) :
    (differenceM x c).Within (opFee hCost) n := by
  unfold differenceM
  simpa using gather_within (b := 1) (hCost := hCost)
    (fun i=>Method.within_ask (R := OpRet V) (.sub (x i) (c i)) (opFee hCost))

def insideM (domain : DomainCall V n) (grad : GradCall V n) (zero tolSq : V) (x : Vec V n) :
    Method (OpRet V) (Option (Vec V n)) := do
  let a ← domain x
  match a with
  | some a => pure (some a)
  | none =>
    let g ← grad x
    let normSq ← dotM zero g g
    let small : Bool ← Method.ask (R := OpRet V) (.le normSq tolSq)
    pure (if small then none else some g)

def probeM [Inhabited V] (domain : DomainCall V n) (grad : GradCall V n)
    (zero radiusSq tolSq : V) (c x : Vec V n) : Method (OpRet V) (Option (Vec V n)) := do
  let delta ← differenceM x c
  let q ← dotM zero delta delta
  let inside : Bool ← Method.ask (R := OpRet V) (.le q radiusSq)
  if inside then insideM domain grad zero tolSq x else pure (some delta)

-- Sketch: Domain testing precedes the gradient call. A domain cut
-- skips the gradient and its squared-norm scan.
theorem insideM_within (domain : DomainCall V n) (grad : GradCall V n) (zero tolSq : V) (x : Vec V n)
    (hCost D G : Nat)
    (hD : ∀ x, (domain x).Within (opFee hCost) D)
    (hG : ∀ x, (grad x).Within (opFee hCost) G) :
    (insideM domain grad zero tolSq x).Within (opFee hCost) (D+(G+(2*n+1))) := by
  unfold insideM
  refine (hD x).bind ?_
  intro a
  cases a with
  | some a => exact Method.within_pure _ _
  | none =>
    refine (hG x).bind ?_
    intro g
    refine (dotM_within zero g g hCost).bind ?_
    intro q
    exact (Method.within_ask (R := OpRet V) (.le q tolSq) (opFee hCost)).bind (m := 0)
      fun _ => Method.within_pure _ _

-- Sketch: The one coordinate subtraction, two squared norm scans,
-- and the two comparison requests incur the explicit linear fee,
-- plus the independent domain and gradient callback fees.
theorem probeM_within [Inhabited V] (domain : DomainCall V n) (grad : GradCall V n)
    (zero radiusSq tolSq : V) (c x : Vec V n) (hCost D G : Nat)
    (hD : ∀ x, (domain x).Within (opFee hCost) D)
    (hG : ∀ x, (grad x).Within (opFee hCost) G) :
    (probeM domain grad zero radiusSq tolSq c x).Within (opFee hCost) (5*n+2+D+G) := by
  unfold probeM
  refine ((differenceM_within x c hCost).bind (m := 2*n+(1+(D+(G+(2*n+1))))) ?_).mono (by omega)
  intro delta
  refine (dotM_within zero delta delta hCost).bind ?_
  intro q
  refine (Method.within_ask (R := OpRet V) (.le q radiusSq) (opFee hCost)).bind ?_
  intro ready
  cases ready with
  | false => exact Method.within_pure _ _
  | true => exact insideM_within domain grad zero tolSq x hCost D G hD hG

end BlockFlow.Rbcd.Ellipsoid.Solver.Dense
