import BlockFlow.Ipm.Nonlinear.Execution.Schedule
import BlockFlow.Ipm.Nonlinear.Execution.Total

/-! # Execute the guarded arithmetic driver from the original edge arrays

The number n counts vertices before joining components. The input
condition identifies the scale computed on those original arrays.
A short tape can exhaust the doubling search before any sampling.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed

variable {I : BlockInstance} {d : Problem I} {a : ℕ}

open Parameters Validated

variable (n : ℕ) (d : Problem I) (a : ℕ) (c : Costs I)

def InputScale : Prop :=
  ∀ fuel, evalExact (Setup.inputM n I.group I.lower I.upper I.coeff d.f0 d.L d.ε d.δ
    c.calls fuel) = if scaleBits d.R ≤ fuel then some (scaleSource d.R) else none

variable (hs : InputScale n d c)

include hs in
theorem counts_result (fuel : ℕ) :
    observe ((countsM n d a c fuel).link exact) =
      if scaleBits d.R ≤ fuel then some (counts d a) else none := by
  rw [observe_link]
  split
  next h => exact counts_eval n d a c fuel ((hs fuel).trans (if_pos h))
  next h =>
    rw [countsM, evalExact_bind, hs fuel, if_neg h]
    rfl

noncomputable def start (hs : InputScale n d c) (fuel : ℕ) :
    Code {z : Option Counts // ∀ p, z = some p → p = counts d a} :=
  checked ((countsM n d a c fuel).link exact) _ (by
    rw [counts_result n d a c hs]
    split <;> simp)

noncomputable def resume (xs : List ℕ) :
    {z : Option Counts // ∀ p, z = some p → p = counts d a} → Code (Reply (ExitResult I))
  | ⟨none,_⟩ => pure (none,0)
  | ⟨some p,hp⟩ => scheduled d a ⟨p,hp p rfl⟩ c xs

noncomputable def solve (hs : InputScale n d c) (xs : List ℕ) : Code (Reply (ExitResult I)) := do
  let z ← start n d a c hs xs.length
  resume d a c xs z

include hs

theorem start_eq :
    observe (start n d a c hs (installedBudget a d)) =
      ⟨some (counts d a),by simp⟩ := by
  apply Subtype.ext
  rw [start, observe_checked]
  exact (counts_result n d a c hs _).trans (if_pos (budget_funds_scale d a))

-- Sketch: Use the calculated schedule for the verified controller.
-- The same cursor and result follow on every tape, including failures.
theorem solve_eq (xs : List ℕ) (hx : xs.length = installedBudget a d) :
    observe (solve n d a c hs xs) = installedTape a d xs 0 := by
  rw [solve, observe_bind, hx, start_eq, resume, scheduled_eq]
  exact execute_eq _ _ _ (validatedRefine_correct _ _ _ (handle_correct _)) _ _

theorem solve_within {hCost T : ℕ} (hH : hCost ≤ Work.bitBudget d a)
    (hc : c.Priced hCost T) (xs : List ℕ) (hx : xs.length = installedBudget a d) :
    (solve n d a c hs xs).Within (opFee hCost) (totalFee d a T) := by
  rw [solve, hx]
  unfold totalFee
  have hu := counts_within n d a c _ ((hs _).trans (if_pos (budget_funds_scale d a))) hc
  have hstart : (start n d a c hs (installedBudget a d)).Within (opFee hCost)
      (countFee d a T (installedBudget a d)) := checked_within _ _ _ hu
  refine hstart.bind_ensures (determined _) ?_
  intro z hz
  rw [hz, start_eq, resume, scheduled_eq]
  exact execute_within _ _ _ (validatedRefine_correct _ _ _ (handle_correct _)) hc
    (validatedRefine_bounded _ _ _ (handle_bound _ (services_prices d a c hH hc))) _ _

end BlockFlow.Ipm.Nonlinear.Execution
