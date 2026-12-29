import BlockFlow.Ipm.Nonlinear.Execution.Field.Solve

/-! # Compute the regularizer fuel from the startup result

The first part needs only arithmetic operations. The second part
takes its fuel from the scale counter computed by that first part.
The installed bit budget enters only the proof of the work bound. -/
namespace BlockFlow.Ipm.Nonlinear.Execution.Field

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed
open Regularizer Validated

variable {I : BlockInstance} {d : Problem I} {a f : ℕ}

theorem run_bind {A B : Type} (p : Basic A) (g : A → Basic B) :
    run (p >>= g) = run (g (run p)) := by
  unfold run
  rw [Method.link_bind,observe_bind]

theorem run_pure {A : Type} (x : A) : run (pure x) = x := rfl

variable (d : Problem I) (a : ℕ) (c : Costs I) {T : ℕ} (hc : ∀ u, c.Priced u T)

def depth (a : ℕ) (p : Counts) := (cutDegree a + 32) * p.ell

noncomputable def bodyFee (d : Problem I) (a T : ℕ) :=
  executeFee d T (inspectFee d +
    (Hierarchy.chargedCombinedFee d a + validationFee d + handlerFee d a T))

include hc

theorem body_safe (p : Plan d a) (xs : List ℕ) :
    Safe (Supported (depth a p.val)) (scheduled d a p c xs) := by
  rw [scheduled_eq]
  rcases p with ⟨_,rfl⟩
  exact execute_safe hc (validated_safe (numerical d a c hc))
    (validatedRefine_correct _ _ _ (handle_correct _)) xs 0

theorem body_bound (p : Plan d a) (xs : List ℕ) :
    (scheduled d a p c xs).Within (opFee 1) (bodyFee d a T) := by
  rw [scheduled_eq]
  exact execute_within _ _ _ (validatedRefine_correct _ _ _ (handle_correct _)) (hc 1)
    (validatedRefine_bounded _ _ _
      (handle_bound _ (services_prices d a c (Work.bitBudget_pos d a) (hc 1)))) _ _

noncomputable def continuation (xs : List ℕ) :
    {z : Option Counts // ∀ p, z = some p → p = counts d a} → Basic (Adaptive.Reply (ExitResult I))
  | ⟨none,_⟩ => pure (none,0)
  | ⟨some p,hp⟩ =>
    let plan : Plan d a := ⟨p,hp p rfl⟩
    compile (depth a p) (scheduled d a plan c xs)
      (body_safe d a c hc plan xs) (body_bound d a c hc plan xs)

noncomputable def driver (n : ℕ) (hs : InputScale n d c) (xs : List ℕ) := do
  let z ← restrict (start n d a c hs xs.length)
    (Safe.uniform (startup_uniform d a c hc n hs xs.length))
  continuation d a c hc xs z

theorem driver_eq (n : ℕ) (hs : InputScale n d c) (xs : List ℕ) :
    run (driver d a c hc n hs xs) = observe (solve n d a c hs xs) := by
  rw [driver, run_bind, solve, observe_bind, run, run, restrict_link]
  generalize observe (start _ _ _ _ _ _) = z
  rcases z with ⟨_|p,hp⟩
  · rfl
  exact compile_eq _ _ _ (body_bound d a c hc ⟨p,hp p rfl⟩ xs)

theorem driver_within (n : ℕ) (hs : InputScale n d c) (xs : List ℕ)
    (hx : xs.length = installedBudget a d) :
    (driver d a c hc n hs xs).Within (fun _ => 1) (totalFee d a T * fee (publicFuel d a)) := by
  unfold driver
  refine ((restrict_within (Safe.uniform (startup_uniform d a c hc n hs xs.length))
    (startup_uniform d a c hc n hs xs.length 1)).bind
    (m := bodyFee d a T * fee (publicFuel d a)) ?_).mono ?_
  · rintro ⟨_|p,hp⟩
    · exact Method.within_pure _ _
    have he := hp p rfl
    subst p
    exact compile_within _ _ _ (body_bound d a c hc ⟨_,rfl⟩ xs)
  · rw [totalFee,hx,Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by unfold fee; omega)) le_rfl

end BlockFlow.Ipm.Nonlinear.Execution.Field
