import BlockFlow.Impl.Runtime.IndexedTapeWork
import Engine.MethodBudgetWork

/-!
# Measured indexed trial cursor and scalar guard

Count the numerical guard checks and the bounded local control
work at each visited tape position. Every continuing action has
paid its stopping comparison. Even on abort, work is bounded by
the actual prepaid prefix rather than the full public tape length.
The numerical step's physical state operations are accounted for
by the finite solver representation.
-/

namespace BlockFlow.Impl.Runtime

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Algo

variable {V : Type} [Inhabited V] {N p q K : ℕ}

/-- Every opaque scalar request has a unit minimum when the
nonlinear service's fee is positive. -/
-- Sketch: All ordinary scalar requests have fee one.
theorem opFee_one_le (hCost : ℕ) (hc : 1 ≤ hCost) (u : OpQ V) :
    1 ≤ opFee hCost u := by
  cases u <;> simp [opFee, hc]

/-- Index only the actually visited tape positions and measure
each scalar guard check, including the last partial step. -/
def advanceGuardWork (d : SysData V N p q) (cf : FCoefs V N) (h rate cut : V)
    (D up down bis hCost : ℕ) (g : Fin K → Fin D × Fin D) :
    (fuel i : ℕ) → i+fuel ≤ K → SolverSt V N p q → ℕ →
      Method (OpRet V) (Charged (Option (SolverSt V N p q) × ℕ))
  | 0, _, _, s, b => pure (Charged.pay 1 (some s,b))
  | fuel+1, i, hi, s, b => do
    let z ← Method.budgetedCount (opFee hCost) b
      ((stepM d rate cut D up down bis s (g ⟨i,by omega⟩)).link (fProv cf h))
    match z.value.1 with
    | none => pure (Charged.pay (z.cost+5) (none,z.value.2))
    | some (active,next) =>
      if active then
        let r ← advanceGuardWork d cf h rate cut D up down bis hCost g fuel
          (i+1) (by omega) next z.value.2
        pure ⟨r.value,z.cost+5+r.cost⟩
      else pure (Charged.pay (z.cost+5) (some next,z.value.2))

/-- The metered control produces the exact remaining-credit trace
of the original linked indexed solver. -/
-- Sketch: Substitute the guard projection at each visited action;
-- its stop, abort and continue branches agree exactly.
theorem advanceGuardWork_erase (d : SysData V N p q) (cf : FCoefs V N) (h rate cut : V)
    (D up down bis hCost : ℕ) (g : Fin K → Fin D × Fin D)
    (fuel i : ℕ) (hi : i+fuel ≤ K) (s : SolverSt V N p q) (b : ℕ) :
    Charged.value <$> advanceGuardWork d cf h rate cut D up down bis hCost g fuel i hi s b =
      Method.budgetedTrace (opFee hCost) b
        ((advanceIndexed d rate cut D up down bis g fuel i hi s).link (fProv cf h)) := by
  induction fuel generalizing i s b with
  | zero => rfl
  | succ fuel ih =>
    rw [advanceIndexed, Method.link_bind, Method.budgetedTrace_bind,
      ← Method.budgetedCount_erase]
    simp only [advanceGuardWork, ←bind_pure_comp, bind_assoc, pure_bind]
    congr 1
    funext z
    cases hval : z.value.1 with
    | none => rfl
    | some a =>
      rcases a with ⟨active,next⟩
      cases active
      · rfl
      · simp only [if_true, bind_assoc, pure_bind]
        rw [bind_pure_comp]
        exact ih _ _ next z.value.2

/-- The structural cursor plus guard envelope covers arbitrary
opaque replies when the nonlinear request fee is positive. -/
-- Sketch: A continuing action pays at least one unit, which pays
-- for its control fee and the extra terminal guard count.
theorem advanceGuardWork_cost (d : SysData V N p q) (cf : FCoefs V N) (h rate cut : V)
    (D up down bis hCost : ℕ) (hc : 1 ≤ hCost) (g : Fin K → Fin D × Fin D)
    (fuel i : ℕ) (hi : i+fuel ≤ K) (s : SolverSt V N p q) (b : ℕ) :
    (advanceGuardWork d cf h rate cut D up down bis hCost g fuel i hi s b).Ensures
      (fun z => z.value.2 ≤ b ∧ z.cost ≤ 8*(b-z.value.2+1)+1) := by
  induction fuel generalizing i s b with
  | zero => simp [advanceGuardWork]
  | succ fuel ih =>
    let draw := g ⟨i,by omega⟩
    let p := (stepM d rate cut D up down bis s draw).link (fProv cf h)
    have hcost := Method.budgetedCount_cost (opFee hCost) (opFee_one_le hCost hc) b p
    have hpaid := stepTrace_paid d cf h rate cut D up down bis hCost s draw b
    change (Method.budgetedTrace (opFee hCost) b p).Ensures _ at hpaid
    rw [← Method.budgetedCount_erase, Method.ensures_map] at hpaid
    simp only [advanceGuardWork, Method.ensures_bind]
    refine (Method.ensures_both hcost hpaid).weaken ?_
    intro z hz
    cases hval : z.value.1 with
    | none =>
      change z.value.2 ≤ b ∧ z.cost+5 ≤ 8*(b-z.value.2+1)+1
      omega
    | some a =>
      rcases a with ⟨active,next⟩
      have hspent : 1+z.value.2 ≤ b := hz.2 (by simp [hval])
      cases active
      · change z.value.2 ≤ b ∧ z.cost+5 ≤ 8*(b-z.value.2+1)+1
        omega
      · simp only [if_true, Method.ensures_bind, Method.ensures_pure]
        refine (ih (i+1) (by omega) next z.value.2).weaken ?_
        intro r hr
        omega

end BlockFlow.Impl.Runtime
