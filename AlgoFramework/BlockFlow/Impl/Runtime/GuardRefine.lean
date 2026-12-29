import BlockFlow.Impl.Runtime.GuardRetry
import BlockFlow.Impl.Build.DataWork
import BlockFlow.Impl.Point.UpdateWork
import BlockFlow.Impl.Runtime.Refine

/-!
# Capped refinement with measured sparse stages

Thread one remaining scalar budget through the measured data builder,
indexed retry controller, and measured point update. A failed prefix
never enters a later stage. The fixed-size sparse stages reserve their
verified monotone local envelopes on abort. The retry control keeps
only the actual cursor and guard charges; the numerical state work
uses the finite solver representation.
-/

namespace BlockFlow.Impl.Runtime

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Algo

variable {V : Type} [Inhabited V] {n m J L K it : ℕ}

/-- Capped builder, solver and final point update with exact remaining
scalar credit and local traversal/guard charges. -/
def refineGuardWork (x : IpmIn V n m J L K) (eta rate cut : V)
    (D up down bis hCost dataReserve updateReserve : ℕ)
    (gs : List (Fin it → Fin D × Fin D)) (budget : ℕ) :
    Method (OpRet V) (Charged (Option (Option (IpmPoint V n m J)) × ℕ)) := do
  let d ← Method.capMeasured (opFee hCost) budget dataReserve (Build.dataWork x)
  match d.value.1 with
  | none => pure (Charged.pay (d.cost+2) (none,d.value.2))
  | some data =>
    let s ← solveGuardWork data.1 data.2 x.h eta rate cut D up down bis hCost gs d.value.2
    match s.value.1 with
    | none => pure (Charged.pay (d.cost+s.cost+3) (none,s.value.2))
    | some none => pure (Charged.pay (d.cost+s.cost+3) (some none,s.value.2))
    | some (some (r,v)) =>
      let pt ← Method.capMeasured (opFee hCost) s.value.2 updateReserve (Point.updateWork x r v)
      pure ⟨(pt.value.1.map some,pt.value.2),d.cost+s.cost+pt.cost+4⟩

/-- Projection gives the exact capped numerical refinement trace,
with abort and unsuccessful solve distinguished. -/
-- Sketch: Project the charged builder, indexed retries and charged
-- update in sequence, then identify the retry method.
theorem refineGuardWork_erase (x : IpmIn V n m J L K) (eta rate cut : V)
    (D up down bis hCost dataReserve updateReserve : ℕ)
    (gs : List (Fin it → Fin D × Fin D)) (budget : ℕ) :
    Charged.value <$> refineGuardWork x eta rate cut D up down bis hCost dataReserve
      updateReserve gs budget =
      Method.budgetedTrace (opFee hCost) budget (refineM x eta rate cut D up down bis it gs) := by
  rw [refineM, Method.budgetedTrace_bind, ← Build.dataWork_erase,
    ← Method.capMeasured_erase (opFee hCost) budget dataReserve]
  simp only [refineGuardWork, ←bind_pure_comp, bind_assoc, pure_bind]
  congr 1
  funext d
  cases hd : d.value.1 with
  | none => rfl
  | some data =>
    dsimp only
    rw [Method.budgetedTrace_bind, ← solveIndexed_eq data.1 data.2 x.h eta rate cut
      D up down bis it gs, ← solveGuardWork_erase]
    simp only [←bind_pure_comp, bind_assoc, pure_bind]
    congr 1
    funext s
    cases hs : s.value.1 with
    | none => rfl
    | some o =>
      cases o with
      | none => rfl
      | some pair =>
        rcases pair with ⟨r,v⟩
        dsimp only
        rw [Method.budgetedTrace_bind, ← Point.updateWork_erase,
          ← Method.capMeasured_erase (opFee hCost) s.value.2 updateReserve]
        simp only [←bind_pure_comp, bind_assoc, pure_bind]
        congr 1
        funext pt
        cases pt.value.1 <;> rfl

/-- The measured refinement uses both prescribed sparse reserves
and a controller/guard charge linear in its paid scalar prefix
and retry count, including every abandoned prefix. -/
-- Sketch: Compose the fixed-size guarded allowances and the retry
-- allowance at the successively remaining credits.
theorem refineGuardWork_cost (x : IpmIn V n m J L K) (eta rate cut : V)
    (D up down bis hCost dataReserve updateReserve : ℕ) (hc : 1 ≤ hCost)
    (gs : List (Fin it → Fin D × Fin D)) (budget : ℕ)
    (hdata : Build.dataWorkFee x ≤ dataReserve)
    (hpoint : 200*(n+m+J+L+Point.volume x+1) ≤ updateReserve) :
    (refineGuardWork x eta rate cut D up down bis hCost dataReserve updateReserve gs budget).Ensures
      (fun z => z.value.2 ≤ budget ∧ z.cost ≤ dataReserve+updateReserve+
        8*(budget-z.value.2)+18*gs.length+7) := by
  unfold refineGuardWork
  rw [Method.ensures_bind]
  have h₁ := Method.capMeasured_cost (opFee hCost) (opFee_one_le hCost hc) budget
    dataReserve (Build.dataWork x) ((Build.dataWork_cost x).weaken fun _ h => h.trans hdata)
  refine h₁.weaken ?_
  intro d hd
  cases hval : d.value.1 with
  | none =>
    change d.value.2 ≤ budget ∧ d.cost+2 ≤
      dataReserve+updateReserve+8*(budget-d.value.2)+18*gs.length+7
    omega
  | some data =>
    rw [Method.ensures_bind]
    refine (solveGuardWork_cost data.1 data.2 x.h eta rate cut D up down bis hCost hc gs
      d.value.2).weaken ?_
    intro s hs
    cases hsol : s.value.1 with
    | none =>
      change s.value.2 ≤ budget ∧ d.cost+s.cost+3 ≤
          dataReserve+updateReserve+8*(budget-s.value.2)+18*gs.length+7
      omega
    | some o =>
      cases o with
      | none =>
        change s.value.2 ≤ budget ∧ d.cost+s.cost+3 ≤
          dataReserve+updateReserve+8*(budget-s.value.2)+18*gs.length+7
        omega
      | some pair =>
        rcases pair with ⟨r,v⟩
        rw [Method.ensures_bind]
        have h₂ := Method.capMeasured_cost (opFee hCost) (opFee_one_le hCost hc) s.value.2
          updateReserve (Point.updateWork x r v)
          ((Point.updateWork_cost x r v).weaken fun _ h => h.trans hpoint)
        refine h₂.weaken ?_
        intro pt hpt
        change pt.value.2 ≤ budget ∧ d.cost+s.cost+pt.cost+4 ≤
          dataReserve+updateReserve+8*(budget-pt.value.2)+18*gs.length+7
        omega

/-- Collapse the abort and unsuccessful-solve tags to the existing
fallback value. -/
-- Sketch: Compose the trace erasure and fallback projection.
theorem refineGuardWork_value (x : IpmIn V n m J L K) (eta rate cut : V)
    (D up down bis hCost dataReserve updateReserve : ℕ)
    (gs : List (Fin it → Fin D × Fin D)) (budget : ℕ) :
    (fun z => z.value.1.getD none) <$>
      refineGuardWork x eta rate cut D up down bis hCost dataReserve updateReserve gs budget =
      Method.budgeted (opFee hCost) budget none (refineM x eta rate cut D up down bis it gs) := by
  have h := Method.budgetedTrace_erase (opFee hCost) budget
    (refineM x eta rate cut D up down bis it gs) none
  rw [← refineGuardWork_erase x eta rate cut D up down bis hCost dataReserve updateReserve gs budget,
    Functor.map_map] at h
  exact h

end BlockFlow.Impl.Runtime
