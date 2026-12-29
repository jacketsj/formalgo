import Engine.StoppedHistory

/-! A specification may retain both states at phase entry in an
invariant and a rank. The update does not have to store those states. -/

namespace Engine.History

/-- A natural rank bounds the number of genuine steps before stopping. -/
theorem runWhile_rank {S : Type} (more : S → Prop) [DecidablePred more]
    (next : S → S) (init : S) (T : Nat) (P : S → Prop) (rank : S → Nat)
    (start : P init) (cap : rank init ≤ T)
    (progress : ∀ s, P s → more s → P (next s) ∧ rank (next s) < rank s) :
    P (runWhile more next init T) ∧ ¬ more (runWhile more next init T) := by
  obtain ⟨stopped, _, _, hp, _⟩ :=
    runWhile_deadline more next init T (fun k s => P s ∧ k + rank s ≤ T)
      (by simpa using And.intro start cap)
      (by
        intro k _ s ⟨hp, hb⟩ active
        obtain ⟨hp', hr⟩ := progress s hp active
        exact ⟨hp', by omega⟩)
      (by
        intro s ⟨hp, hb⟩ active
        have hr := (progress s hp active).2
        omega)
  exact ⟨hp, stopped⟩

/-- Paired updates that preserve a relation on each input preserve it on a batch. -/
theorem fold_relate {A C I : Type*} {R : A → C → Prop} {valid : I → Prop}
    {update : A → I → A} {step : C → I → C}
    (preserve : ∀ a c i, R a c → valid i → R (update a i) (step c i))
    {a : A} {c : C} {xs : List I}
    (initial : R a c) (inputs : ∀ i ∈ xs, valid i) :
    R (xs.foldl update a) (xs.foldl step c) := by
  induction xs generalizing a c with
  | nil => exact initial
  | cons i xs ih =>
    exact ih (preserve a c i initial (inputs i (by simp)))
      (fun j hj => inputs j (by simp [hj]))

/-- Realize each abstract update by a guarded phase whose invariant and rank
may depend on the abstract and concrete states at entry. -/
theorem fold_rank {A C I : Type*} {S : Type}
    {R : A → C → Prop} {valid : I → Prop} {update : A → I → A}
    (enter : C → I → S) (more : I → S → Prop) [∀ i, DecidablePred (more i)]
    (next : I → S → S) (horizon : C → I → Nat) (exit : I → S → C)
    (P : A → C → I → S → Prop) (rank : A → C → I → S → Nat)
    (start : ∀ a c i, R a c → valid i → P a c i (enter c i))
    (cap : ∀ a c i, R a c → valid i → rank a c i (enter c i) ≤ horizon c i)
    (progress : ∀ a c i, R a c → valid i → ∀ s, P a c i s → more i s →
      P a c i (next i s) ∧ rank a c i (next i s) < rank a c i s)
    (finish : ∀ a c i, R a c → valid i → ∀ s, P a c i s → ¬ more i s →
      R (update a i) (exit i s))
    {a : A} {c : C} {xs : List I}
    (initial : R a c) (inputs : ∀ i ∈ xs, valid i) :
    R (xs.foldl update a)
      (xs.foldl (fun c i => exit i (runWhile (more i) (next i) (enter c i) (horizon c i))) c) := by
  apply fold_relate _ initial inputs
  intro a c i related hi
  obtain ⟨hp, stopped⟩ := runWhile_rank (more i) (next i) (enter c i) (horizon c i)
    (P a c i) (rank a c i) (start a c i related hi) (cap a c i related hi)
    (progress a c i related hi)
  exact finish a c i related hi _ hp stopped

end Engine.History
