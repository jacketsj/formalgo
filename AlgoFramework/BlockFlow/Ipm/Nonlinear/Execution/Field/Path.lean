import BlockFlow.Ipm.Nonlinear.Execution.Field.Handler
import BlockFlow.Ipm.Nonlinear.Execution.Solve

/-! # Query invariants along the adaptive path of the exact driver -/
namespace BlockFlow.Ipm.Nonlinear.Execution.Field

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed
open Regularizer Validated

variable {I : BlockInstance} {d : Problem I} {a f : ℕ}

def Admissible (step : Refinement I) (d : Problem I) (f : ℕ) : Prop :=
  ∀ (p : Phase) (r : ℕ) (s : IpmState I), Reachable.GammaInv d.schedule (.active p (r+1) s) →
    ∀ xs i, Safe (Supported f) (step s xs i)

theorem dispatch_safe {v : Services d a} (hv : Numerical v f)
    (p : Phase) (r : ℕ) (s : IpmState I)
    (hs : Reachable.GammaInv d.schedule (.active p (r+1) s))
    (h : Ready d s) (next : {z : DrawResult (I.n+I.m) // RowGood z.1.1}) (xs : List ℕ) :
    Safe (Supported f) (dispatchFamily d (handle v) s h next xs) :=
  let b := next.val.1.1
  handler_safe hv p r s hs h (familyCuts b) (rows b) (rows_rep b next.property)
    (guardPlan (cutOverlap d.R) b).value (structural_guard d b) xs next.val.1.2

theorem Safe.chain {A B : Type} {P : OpQ ℝ → Prop} {p : Code A}
    (hp : Safe P p) {g : A → Code B} (hg : ∀ z, Safe P (g z)) :
    Safe P (p >>= g) := hp.bind (hg _)

theorem validated_safe {v : Services d a} (hv : Numerical v f) :
    Admissible (validatedRefine d a (handle v)) d f := by
  intro p r s hs xs i
  unfold validatedRefine
  refine (Safe.support f (Safe.uniform (entry_within d s))).bind ?_
  generalize observe (entry d s) = z
  split
  next hz =>
    have h := z.property.2.mp hz
    have hr : InRange I d.R z.val.1.X := by rw [z.property.1]; exact h.range
    have hh := Safe.support f (Safe.uniform (familyEntry_within d a _ hr xs i))
    refine hh.chain ?_
    intro w
    exact dispatch_safe hv p r s hs h w xs
  next => exact Safe.pure _

variable {c : Costs I} {T : ℕ} {step : Refinement I} {src : CutSource d a}
    (hc : ∀ u, c.Priced u T) (hsafe : Admissible step d f) (he : Correct step src)

include hc hsafe

theorem action_safe (initial : Stage.Params I ℝ) (xs : List ℕ) (i n : ℕ)
    (s : State I) (hs : Live d n s) :
    Safe (Supported f) (action c step d initial xs i s) := by
  cases s with
  | finished => exact Safe.pure _
  | active p r s =>
    cases r with
    | zero =>
      have hp : Stage.phaseIndex p ≤ actionLimit d.schedule :=
        (Nat.le_add_right _ n).trans hs.2
      rw [action]
      refine (Safe.support f (Safe.uniform fun u => link_exact_within
        (Stage.stageM_public_within d c.valid c.calls u T (hc u) initial p s hp))).bind ?_
      exact Safe.pure _
    | succ r =>
      rw [action]
      refine (hsafe p r s hs.1 xs i).bind ?_
      exact Safe.pure _

include he

local notation "initial" => Stage.Params.ofReal d.schedule.initial

-- Sketch: Propagate the live schedule invariant to the successor
-- selected by the exact response, stopping at the first rejection.
theorem iterate_safe (xs : List ℕ) (n i : ℕ) (s : State I) (hs : Live d n s) :
    Safe (Supported f) (iterate c step d initial xs n i s) := by
  induction n generalizing s i with
  | zero => rw [iterate]; exact Safe.pure _
  | succ n ih =>
    rw [iterate]
    refine (action_safe hc hsafe initial xs i _ s hs).bind ?_
    rw [action_eq c step src he xs i s hs.1]
    cases ht : (BinaryReplay.run xs (Tape.Installed.stepM src s) i).1 with
    | none => exact Safe.pure _
    | some t => exact ih _ _ (next_live src xs i n s t hs ht)

theorem execute_safe (xs : List ℕ) (i : ℕ) :
    Safe (Supported f) (execute c step d xs i) := by
  unfold execute
  refine (Safe.support f (Safe.uniform fun u => link_exact_within
    (Stage.startM_public_within d c.valid c.calls u T (hc u)))).bind ?_
  dsimp only
  rw [observe_link, Stage.startM_initial d c.valid c.ranks c.ranked c.calls c.correct,
    Stage.startM_eval d c.valid c.ranks c.ranked c.calls c.correct]
  refine (iterate_safe hc hsafe he xs _ i _ (initial_live d)).bind ?_
  refine (Safe.support f (Safe.uniform fun u => link_exact_within
    (Stage.checkM_public_within d c.valid c.calls u T (hc u) _))).bind ?_
  exact Safe.pure _

end BlockFlow.Ipm.Nonlinear.Execution.Field
