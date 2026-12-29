import Engine.StopTapeOnline
import Engine.Charged

/-!
# Bounded early-return loop with accumulated structural charges

A measured action returns either a new state or a final answer
alongside its actual allowance. The loop consumes one fuel unit
per action and sums its meter only along the executed path.
-/

namespace BlockFlow.Impl.Stage

open Engine

variable {Q S A : Type} {R : Q → Type}

/-- Actual bounded early-return loop retaining the action charges. -/
def measuredLoop (act : S → Method R (Charged (S ⊕ A))) (empty : A) :
    ℕ → S → Method R (Charged A)
  | 0, _ => pure ⟨empty, 0⟩
  | fuel + 1, s => do
    let out ← act s
    match out.value with
    | .inr a => pure ⟨a, out.cost⟩
    | .inl t =>
      let rest ← measuredLoop act empty fuel t
      pure ⟨rest.value, out.cost + rest.cost⟩

-- Sketch: Erase each action's charge and recurse exactly when the
-- original early-return loop has a continuing reply.
theorem measuredLoop_value (act : S → Method R (Charged (S ⊕ A))) (empty : A)
    (fuel : ℕ) (s : S) :
    Charged.value <$> measuredLoop act empty fuel s =
      StopTape.online (fun s => Charged.value <$> act s) empty fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    unfold measuredLoop StopTape.online
    rw [← bind_pure_comp, bind_assoc]
    conv_rhs => rw [← bind_pure_comp, bind_assoc]
    apply congrArg (fun f => act s >>= f)
    funext out
    simp only [pure_bind]
    cases h : out.value with
    | inr a => rfl
    | inl t =>
      rw [bind_assoc]
      simp only [pure_bind]
      rw [bind_pure_comp, ih]

-- Sketch: Each visited action fits the uniform allowance. On a
-- continuing branch, the remaining fuel pays the continuation.
theorem measuredLoop_work (act : S → Method R (Charged (S ⊕ A))) (empty : A)
    (fuel : ℕ) (s : S) (B : ℕ)
    (h : ∀ s, (act s).Ensures (fun out => out.cost ≤ B)) :
    (measuredLoop act empty fuel s).Ensures (fun out => out.cost ≤ fuel * B) := by
  induction fuel generalizing s with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    unfold measuredLoop
    rw [Method.ensures_bind]
    refine (h s).weaken ?_
    intro out hout
    rw [Nat.succ_mul]
    cases hv : out.value with
    | inr a => exact hout.trans (Nat.le_add_left _ _)
    | inl t =>
      rw [Method.ensures_bind]
      refine (ih t).weaken ?_
      intro rest hrest
      exact (Method.ensures_pure _ _).mpr
        ((Nat.add_le_add hout hrest).trans_eq (by rw [Nat.add_comm]))

-- Sketch: Linking a bounded loop replaces its local action at each
-- reached state, retaining its branch and fuel consumption.
theorem online_link {J : Type} {T : J → Type} (impl : Method.Reduction R T)
    (act : S → Method R (S ⊕ A)) (empty : A) (fuel : ℕ) (s : S) :
    (StopTape.online act empty fuel s).link impl =
      StopTape.online (fun s => (act s).link impl) empty fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [StopTape.online, StopTape.online, Method.link_bind]
    apply congrArg (fun f => (act s).link impl >>= f)
    funext out
    cases out with
    | inr a => rfl
    | inl t => exact ih t

end BlockFlow.Impl.Stage
