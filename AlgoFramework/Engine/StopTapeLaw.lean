import Engine.StopTape

/-!
# Conditional ticket laws for early-return methods

At a continuing state the next ticket may depend on that state.
The proof charges the conditional risk once and spends one unit of
rank. The resulting trace is bounded even on unsuccessful paths.
-/

namespace Engine.StopTape

open scoped ENNReal

variable {T S A : Type} (step : S → T → S ⊕ A) (draw : S → PMF T)

/-- Generate tickets until the first return or the length cap. -/
noncomputable def tickets : ℕ → S → PMF (List T)
  | 0, _ => PMF.pure []
  | n + 1, s => (draw s).bind fun t =>
    match step s t with
    | .inl s' => (tickets n s').map (t :: ·)
    | .inr _ => PMF.pure [t]

-- Sketch: A return needs only one ticket, and a continuation
-- prepends one to the trace of its successor.
theorem length_le (n : ℕ) (s : S) (ts : List T) (ht : ts ∈ (tickets step draw n s).support) :
    ts.length ≤ n := by
  induction n generalizing ts s with
  | zero =>
    simp only [tickets, PMF.support_pure, Set.mem_singleton_iff] at ht
    subst ts
    exact le_rfl
  | succ n ih =>
    rw [tickets, PMF.mem_support_bind_iff] at ht
    obtain ⟨t, _, ht⟩ := ht
    split at ht
    · rw [PMF.mem_support_map_iff] at ht
      obtain ⟨rest, hr, rfl⟩ := ht
      exact Nat.succ_le_succ (ih _ rest hr)
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at ht
      subst ts
      simp

variable (live : S → Prop) (rank : S → ℕ) (goal : A → Prop)

/-- Good steps terminate correctly or decrease rank while remaining live. -/
def progress (s : S) : S ⊕ A → Prop
  | .inl s' => live s' ∧ rank s' < rank s
  | .inr a => goal a

-- Sketch: The conditional union bound applies after every good step.
-- Positive live rank excludes a successful path running out of tickets.
theorem replay_almost {risk : ℝ≥0∞}
    (pos : ∀ s, live s → 0 < rank s)
    (ok : ∀ s, live s → Almost (draw s) (fun t =>
      progress live rank goal s (step s t)) risk)
    (empty : A) (n : ℕ) (s : S) (hs : live s) (hn : rank s ≤ n) :
    Almost (tickets step draw n s) (fun ts => goal (replay step empty ts s))
      (n * risk) := by
  induction n generalizing s with
  | zero => exact False.elim ((Nat.not_lt_of_le hn) (pos s hs))
  | succ n ih =>
    rw [tickets, Nat.cast_succ, add_mul, one_mul, add_comm]
    apply (ok s hs).bind
    intro t _ ht
    cases he : step s t with
    | inl s' =>
      rw [he] at ht
      obtain ⟨hs', hr⟩ := ht
      apply Almost.map
      simpa only [replay, he, Sum.elim_inl] using ih s' hs' (by omega)
    | inr a =>
      rw [he] at ht
      change goal a at ht
      unfold Almost
      simp [PMF.toOuterMeasure_pure_apply, replay, he, ht]

end Engine.StopTape
