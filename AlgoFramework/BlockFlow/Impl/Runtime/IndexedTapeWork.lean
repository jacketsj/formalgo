import BlockFlow.Impl.Runtime.IndexedTape
import Engine.MethodBudgetTrace
import Engine.Library.MergeSort.Work

/-!
# Prefix-safe measured cursor traversal

An iteration begins with a unit-price stopping comparison. Retain the
unused scalar fee across each indexed action. An unaffordable operation
returns an abort tag and preserves the local work already performed.
The cursor control work, including its final partial action, is bounded
by the actually consumed prepaid scalar fee.
-/

namespace BlockFlow.Impl.Runtime

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Algo

variable {V : Type} [Inhabited V] {N p q K : ℕ}

/-- Measured cursor traversal using the remaining scalar credit
at each visited draw. Its local charge covers the index read,
stop/continue selection and cursor record, not the arithmetic
or internal work of the scalar step. -/
def advanceIndexedWork (d : SysData V N p q) (cf : FCoefs V N) (h rate cut : V)
    (D up down bis hCost : ℕ) (g : Fin K → Fin D × Fin D) :
    (fuel i : ℕ) → i + fuel ≤ K → SolverSt V N p q → ℕ →
      Method (OpRet V) (Charged (Option (SolverSt V N p q) × ℕ))
  | 0, _, _, s, b => pure (Charged.pay 1 (some s, b))
  | fuel + 1, i, hi, s, b => do
      let z ← Method.budgetedTrace (opFee hCost) b
        ((stepM d rate cut D up down bis s (g ⟨i, by omega⟩)).link (fProv cf h))
      match z.1 with
      | none => pure (Charged.pay 5 (none, z.2))
      | some (active, next) =>
        if active then
          let r ← advanceIndexedWork d cf h rate cut D up down bis hCost g fuel
            (i + 1) (by omega) next z.2
          pure ⟨r.value, 5 + r.cost⟩
        else pure (Charged.pay 5 (some next, z.2))

/-- A linked solver action that returns success has paid its
initial unit-price stopping comparison. -/
-- Sketch: The scalar reduction sends the first comparison directly
-- to the opaque scalar interface, before any other operation.
theorem stepTrace_paid (d : SysData V N p q) (cf : FCoefs V N) (h rate cut : V)
    (D up down bis hCost : ℕ) (s : SolverSt V N p q) (draw : Fin D × Fin D) (b : ℕ) :
    (Method.budgetedTrace (opFee hCost) b
      ((stepM d rate cut D up down bis s draw).link (fProv cf h))).Ensures
        (fun z => z.1 ≠ none → 1 + z.2 ≤ b) := by
  let k := fun (stopped : Bool) =>
    ((if stopped then pure (false, s)
      else do
        match ← optM d rate D s draw with
        | none => pure (true, s)
        | some k => do
          let s' ← updateM d up down bis s k
          pure (true, s')) : Method (LRet V N) _).link (fProv cf h)
  change (Method.budgetedTrace (opFee hCost) b (Method.call (R := OpRet V) (.le cut s.norm) k)).Ensures _
  exact Method.budgetedTrace_call_paid (R := OpRet V) (opFee hCost) b (.le cut s.norm) k

/-- Projecting away the cursor work yields the original capped
indexed traversal, retaining the identical remaining scalar credit. -/
-- Sketch: Compose the budgeted trace through the current action
-- and recursive tail. An aborted action never enters its tail.
theorem advanceIndexedWork_erase (d : SysData V N p q) (cf : FCoefs V N) (h rate cut : V)
    (D up down bis hCost : ℕ) (g : Fin K → Fin D × Fin D)
    (fuel i : ℕ) (hi : i + fuel ≤ K) (s : SolverSt V N p q) (b : ℕ) :
    Charged.value <$> advanceIndexedWork d cf h rate cut D up down bis hCost g fuel i hi s b =
      Method.budgetedTrace (opFee hCost) b
        ((advanceIndexed d rate cut D up down bis g fuel i hi s).link (fProv cf h)) := by
  induction fuel generalizing i s b with
  | zero => rfl
  | succ fuel ih =>
    rw [advanceIndexed, Method.link_bind, Method.budgetedTrace_bind]
    simp only [advanceIndexedWork, ← bind_pure_comp, bind_assoc]
    congr 1
    funext z
    rcases z with ⟨o, remaining⟩
    cases o with
    | none => rfl
    | some out =>
      rcases out with ⟨active, next⟩
      cases active
      · rfl
      · simp only [if_true, bind_assoc, pure_bind]
        rw [bind_pure_comp]
        exact ih _ _ next remaining

/-- Every prefix, including an aborted partial action, uses at most
a fixed amount of local cursor work per paid scalar request, plus
one final action. A large public trial length does not inflate this
bound until the corresponding actions actually execute. -/
-- Sketch: Every successful action consumes its stopping comparison.
-- For a continuing action add five local operations and apply the
-- induction hypothesis at the remaining scalar allowance.
theorem advanceIndexedWork_cost (d : SysData V N p q) (cf : FCoefs V N) (h rate cut : V)
    (D up down bis hCost : ℕ) (g : Fin K → Fin D × Fin D)
    (fuel i : ℕ) (hi : i + fuel ≤ K) (s : SolverSt V N p q) (b : ℕ) :
    (advanceIndexedWork d cf h rate cut D up down bis hCost g fuel i hi s b).Ensures
      (fun z => z.value.2 ≤ b ∧ z.cost ≤ 5 * (b - z.value.2 + 1) + 1) := by
  induction fuel generalizing i s b with
  | zero =>
    simp only [advanceIndexedWork, Method.ensures_pure, Charged.pay_cost, Charged.pay_value,
      Nat.sub_self, Nat.zero_add, Nat.mul_one]
    omega
  | succ fuel ih =>
    let draw := g ⟨i, by omega⟩
    let m := (stepM d rate cut D up down bis s draw).link (fProv cf h)
    have hrem := Method.budgetedTrace_remaining (opFee hCost) b m
    have hpaid := stepTrace_paid d cf h rate cut D up down bis hCost s draw b
    simp only [advanceIndexedWork, Method.ensures_bind]
    refine (Method.ensures_both hrem hpaid).weaken ?_
    intro z hz
    rcases z with ⟨o, remaining⟩
    cases o with
    | none =>
      rw [Method.ensures_pure]
      exact ⟨hz.1, by simp; omega⟩
    | some out =>
      rcases out with ⟨active, next⟩
      have hcons : 1 + remaining ≤ b := hz.2 (by simp)
      cases active
      · change remaining ≤ b ∧ 5 ≤ 5 * (b - remaining + 1) + 1
        exact ⟨hz.1, by omega⟩
      · simp only [if_true, Method.ensures_bind, Method.ensures_pure]
        exact (ih (i + 1) (by omega) next remaining).weaken (fun _ hr => by omega)

end BlockFlow.Impl.Runtime
