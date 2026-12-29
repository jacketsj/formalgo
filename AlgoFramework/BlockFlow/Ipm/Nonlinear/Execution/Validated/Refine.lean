import BlockFlow.Ipm.Nonlinear.Execution.Validated.Draw

/-! # Validated hierarchy-to-numerics continuation

The readiness test is followed by the measured hierarchy, retaining
its actual member rows. Sparse validation supplies the dispatcher's
Boolean and its exact structural interpretation. The numerical
continuation consumes the same suffix of the original tape. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Validated

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed
open Execution.Hierarchy Impl

variable {I : BlockInstance} (d : Problem I) (a : Nat) (k : Handler d)

theorem structural_guard (f : Option (Impl.Sampling.Family (I.n + I.m))) :
    (guardPlan (cutOverlap d.R) f).value = true ↔ Structural d (familyCuts f) :=
  guardPlan_correct (cutOverlap d.R) f

/-- Dispatch on the retained family and its actual structural test. -/
noncomputable def dispatchFamily (s : IpmState I) (h : Ready d s)
    (next : {z : DrawResult (I.n + I.m) // RowGood z.1.1}) (xs : List Nat) :
    Code (Reply (IpmState I)) :=
  let f := next.val.1.1
  let good := (guardPlan (cutOverlap d.R) f).value
  k s h (familyCuts f) (rows f) (rows_rep f next.property)
    good (structural_guard d f) xs next.val.1.2

theorem dispatchFamily_correct (hk : HandlerCorrect k a) (p : Phase) (r : Nat)
    (s : IpmState I) (hs : Reachable.GammaInv d.schedule (.active p (r + 1) s))
    (h : Ready d s) (next : {z : DrawResult (I.n + I.m) // RowGood z.1.1})
    (xs : List Nat) :
    observe (dispatchFamily d k s h next xs) =
      run xs (Tape.fundedTrialM d a h (familyCuts next.val.1.1)) next.val.1.2 :=
  hk p r s hs h _ _ _ _ _ _ _

/-- The actual draw and dispatch share the original indexed family. -/
noncomputable def validatedRefine : Refinement I := fun s xs i => do
  let z ← entry d s
  if hz : z.val.2 = true then
    let next ← familyEntry d a z.val.1.X xs i
    dispatchFamily d k s (z.property.2.mp hz) next xs
  else pure (none,i)

-- Sketch: The actual member-row projection is the installed cut
-- draw on the same tape. The handler sees the exact jointly
-- validated structural predicates and the unchanged cursor.
theorem validatedRefine_correct (hk : HandlerCorrect k a) :
    Correct (validatedRefine d a k) (source d a) := by
  intro p r s hs xs i
  rw [validatedRefine,observe_bind]
  generalize observe (entry d s) = z
  unfold Tape.Installed.refineM
  split
  next hz =>
    have h := z.property.2.mp hz
    rw [dif_pos h,observe_bind,z.property.1,run_bind,
      dispatchFamily_correct d a k hk p r s hs h]
    have he := familyEntry_eval d a (point d s).X h.range xs i
    exact congrArg (fun z : Cuts I × Nat => run xs (Tape.fundedTrialM d a h z.1) z.2) he
  next hz =>
    rw [dif_neg (mt z.property.2.mpr hz)]
    rfl

theorem validatedRefine_scalar_bound {hCost K : Nat} (hk : HandlerBound k hCost K) :
    Bounded (validatedRefine d a k) d hCost (inspectFee d + (chargedFee d a+K)) := by
  intro p r s hs xs i
  unfold validatedRefine
  refine (entry_within d s hCost).bind ?_
  intro z
  split
  next hz =>
    have h := z.property.2.mp hz
    have hr : InRange I d.R z.val.1.X := by rw [z.property.1]; exact h.range
    exact (familyEntry_within d a z.val.1.X hr xs i hCost).bind
      (fun f => show (dispatchFamily d k s h f xs).Within (opFee hCost) K from
        hk p r s hs h _ _ _ _ _ _ _)
  next => exact Method.within_pure _ _

/-- The public allowance includes the separately verified hierarchy
structural and validation charges as well as the scalar dispatch fee. -/
theorem validatedRefine_bounded {hCost K : Nat} (hk : HandlerBound k hCost K) :
    Bounded (validatedRefine d a k) d hCost
      (inspectFee d + (chargedCombinedFee d a+validationFee d+K)) := by
  intro p r s hs xs i
  exact (validatedRefine_scalar_bound d a k hk p r s hs xs i).mono
    (by unfold chargedCombinedFee; omega)

end BlockFlow.Ipm.Nonlinear.Execution.Validated
