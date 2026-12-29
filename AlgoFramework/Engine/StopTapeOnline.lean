import Engine.StopTapeLaw

/-!
# Online execution of a bounded early-return loop

Each step chooses its own questions. Under a probability service, a
local equality with a ticket-driven step suffices to identify the
whole output distribution. The executable loop stores no transcript.
-/

namespace Engine.StopTape

variable {Q T S A : Type} {R : Q → Type} (act : S → Method R (S ⊕ A)) (empty : A)

/-- Stop on the first answer or return a fallback at the cap. -/
def online : ℕ → S → Method R A
  | 0, _ => pure empty
  | n + 1, s => do
    match ← act s with
    | .inl t => online n t
    | .inr a => pure a

-- Sketch: Only a continuation reuses the remaining budget.
theorem online_within {price : Q → ℕ} {b : ℕ}
    (h : ∀ s, (act s).Within price b) (n : ℕ) (s : S) :
    (online act empty n s).Within price (n * b) := by
  induction n generalizing s with
  | zero => exact Method.within_pure _ _
  | succ n ih =>
    rw [online, Nat.succ_mul, Nat.add_comm]
    apply (h s).bind
    rintro (t | a)
    · exact ih t
    · exact Method.within_pure _ _

variable (provide : ∀ q, PMF (R q)) (step : S → T → S ⊕ A) (draw : S → PMF T)

-- Sketch: Condition on the first ticket. At a continuing answer
-- use the induction hypothesis at its new state and prepend the
-- ticket in the replay. At a final answer both laws are pure.
theorem online_law
    (ha : ∀ s, (act s).interpret provide = (draw s).map (step s)) (n : ℕ) (s : S) :
    (online act empty n s).interpret provide =
      (tickets step draw n s).map (fun ts => replay step empty ts s) := by
  induction n generalizing s with
  | zero => simp [online, tickets, replay, PMF.map]; rfl
  | succ n ih =>
    rw [online, Method.interpret_bind, ha, tickets, PMF.map_bind]
    simp only [bind, PMF.bind_map]
    congr 1
    funext t
    simp only [Function.comp_apply]
    cases h : step s t with
    | inl s' =>
      rw [PMF.map_comp, ih]
      congr 1
      funext rest
      simp [Function.comp, replay, h]
    | inr a =>
      simp [PMF.map, replay, h]
      rfl

end Engine.StopTape
