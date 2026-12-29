import BlockFlow.Ipm.Nonlinear.Execution.Field.Basic
import BlockFlow.Ipm.Nonlinear.Execution.Field.Path
import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Payload

/-! # The full scheduled driver uses bounded regularizer arguments -/
namespace BlockFlow.Ipm.Nonlinear.Execution.Field

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed
open Regularizer Validated

variable {I : BlockInstance} {d : Problem I} {a f : ℕ}

variable (d : Problem I) (a : ℕ) (c : Costs I) {T : ℕ} (hc : ∀ u, c.Priced u T)
include hc

-- Sketch: Each local gradient program has a bound independent of
-- the regularizer price. The cache trace handles all other queries.
theorem numerical : Numerical (services d a c) (publicFuel d a) := by
  intro j rows hr p r hs xs i
  refine payload_trace (services d a c) j rows hr hs T hc ?_ xs i
  intro k x
  exact Trace.field_of_within (fun u => CostTable.Provider.jobFCall_within j c.valid
    c.ranks c.ranked c.calls u T (hc u) k x)

theorem startup_uniform (n : ℕ) (hs : InputScale n d c) (fuel u : ℕ) :
    (start n d a c hs fuel).Within (opFee u) (countFee d a T fuel) := by
  unfold start
  apply checked_within
  by_cases h : scaleBits d.R ≤ fuel
  · exact counts_within n d a c _ ((hs _).trans (if_pos h)) (hc u)
  · rw [countsM, Method.link_bind]
    unfold countFee
    have hb := Setup.input_within n I.group I.lower I.upper I.coeff d.f0 d.L d.ε d.δ
      c.calls fuel u T c.valid (hc u)
    refine (link_exact_within hb).bind_ensures (link_exact_eval _) ?_
    intro x hx
    rw [hx,hs,if_neg h]
    exact Method.within_pure _ _

-- Sketch: Even a short tape just makes the initial scale search
-- return none. The successful branch always has the same schedule.
theorem solve_safe (n : ℕ) (hs : InputScale n d c) (xs : List ℕ) :
    Safe (Supported (publicFuel d a)) (solve n d a c hs xs) := by
  unfold solve
  refine (Safe.support _ (Safe.uniform (startup_uniform d a c hc n hs xs.length))).chain ?_
  rintro ⟨_|p,hp⟩
  · exact Safe.pure _
  rw [resume,scheduled_eq]
  exact execute_safe hc (validated_safe (numerical d a c hc))
    (validatedRefine_correct _ _ _ (handle_correct _)) xs 0

noncomputable def fuelFee (d : Problem I) (a T fuel : ℕ) :=
  countFee d a T fuel + executeFee d T (inspectFee d +
    (Hierarchy.chargedCombinedFee d a + validationFee d + handlerFee d a T))

theorem solve_unit (n : ℕ) (hs : InputScale n d c) (xs : List ℕ) :
    (solve n d a c hs xs).Within (opFee 1) (fuelFee d a T xs.length) := by
  unfold solve fuelFee
  refine (startup_uniform d a c hc n hs xs.length 1).bind ?_
  rintro ⟨_|p,hp⟩
  · exact Method.within_pure _ _
  rw [resume,scheduled_eq]
  exact execute_within _ _ _ (validatedRefine_correct _ _ _ (handle_correct _)) (hc 1)
    (validatedRefine_bounded _ _ _
      (handle_bound _ (services_prices d a c (Work.bitBudget_pos d a) (hc 1)))) _ _

end BlockFlow.Ipm.Nonlinear.Execution.Field
