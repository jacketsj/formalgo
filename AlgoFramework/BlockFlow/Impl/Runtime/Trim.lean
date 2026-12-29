import BlockFlow.Impl.Runtime.Ticket
import BlockFlow.Impl.TrimLam

/-!
# Performing the primal trim before ticket dispatch

Only the flow array changes. Compute all multipliers with the
verified per-group bisection using the static layout, no cut rows,
and inert values for unused saddle parameters. A second gather uses
the multipliers on each stored edge.
-/

namespace BlockFlow.Impl.Runtime

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Algo

variable {V : Type} [Inhabited V] {N p q : ℕ}

variable {n m J K : ℕ} (b : Context V n m J K) (f : Stage.Frame V n m J)

/-- Cut-independent input for the multiplier service. -/
def trimInput : IpmIn V n m J 0 K :=
  Layout.fill b.base b.index f.params f.point (Vector.replicate 0 [])
    f.params.tau f.params.tau f.params.tau

/-- Compute one new flow coordinate. -/
def shrink (one : V) (lam : Fin J → V) (i : Fin m) : Method (OpRet V) V := do
  let a ← Method.ask (R := OpRet V) (.mul (lam (b.base.group i)) (b.base.coeff i))
  let z ← Method.ask (R := OpRet V) (.mul a (f.point.1 i))
  let u ← Method.ask (R := OpRet V) (.add one z)
  Method.ask (R := OpRet V) (.div (f.point.1 i) u)

/-- Apply the multipliers to the represented point. -/
def adjust (lam : Fin J → V) : Method (OpRet V) (Stage.Frame V n m J) := do
  let one ← Method.ask (R := OpRet V) (.const 1)
  let x ← Method.gather (shrink b f one lam)
  pure ⟨f.params, x, f.point.2⟩

/-- Run the independent trim before looking at the supplied family. -/
def improve (depth : ℕ) (t : Option (Ticket V)) :
    Method (OpRet V) (Option (IpmPoint V n m J)) := do
  let lam ← trimLamM (trimInput b f) depth
  let g ← adjust b f lam
  match t with
  | none => pure none
  | some a => dispatch b g a

omit [Inhabited V] in
-- Sketch: Two products, an addition and a quotient.
theorem shrink_within (one : V) (lam : Fin J → V) (i : Fin m) (hCost : ℕ) :
    (shrink b f one lam i).Within (opFee hCost) 4 := by
  refine (Method.within_ask _ _).bind (m := 3) fun _ => ?_
  refine (Method.within_ask _ _).bind (m := 2) fun _ => ?_
  refine (Method.within_ask _ _).bind (m := 1) fun _ => ?_
  exact Method.within_ask _ _

-- Sketch: Share one constant across the full edge scan.
theorem adjust_within (lam : Fin J → V) (hCost : ℕ) :
    (adjust b f lam).Within (opFee hCost) (1 + m * 4) := by
  unfold adjust
  refine (Method.within_ask _ _).bind fun one => ?_
  exact (gather_within (fun i => shrink_within b f one lam i hCost)).bind (m := 0)
    fun _ => Method.within_pure _ _

end BlockFlow.Impl.Runtime
