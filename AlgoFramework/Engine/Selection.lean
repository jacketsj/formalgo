import Mathlib.Data.List.Basic
import Mathlib.Order.Basic

/-! Ranked search driven by a deterministic selector. -/

namespace Engine.Selection

variable {S A : Type*}

private def iterate (choose : S → Option A) (step : S → A → S) : ℕ → S → S × ℕ
  | 0, s => (s, 0)
  | n + 1, s =>
    match choose s with
    | none => (s, 0)
    | some x =>
      let (t, k) := iterate choose step n (step s x)
      (t, k + 1)

/-- Search up to the initial rank. Return the final state and number of selections. -/
def run (choose : S → Option A) (step : S → A → S) (rank : S → ℕ) (s : S) : S × ℕ :=
  iterate choose step (rank s) s

/-- The invariant holds at termination, the selector is exhausted, and the
selection count is bounded by the initial rank. -/
theorem run_spec (choose : S → Option A) (step : S → A → S) (rank : S → ℕ)
    (invariant : S → Prop)
    (progress : ∀ s x, invariant s → choose s = some x →
      invariant (step s x) ∧ rank (step s x) < rank s)
    (s : S) (hs : invariant s) :
    invariant (run choose step rank s).1 ∧
      choose (run choose step rank s).1 = none ∧ (run choose step rank s).2 ≤ rank s := by
  have go (n : ℕ) (s : S) (hs : invariant s) (hf : rank s ≤ n) :
      invariant (iterate choose step n s).1 ∧
        choose (iterate choose step n s).1 = none ∧ (iterate choose step n s).2 ≤ n := by
    induction n generalizing s with
    | zero =>
      refine ⟨hs, ?_, Nat.le_refl _⟩
      change choose s = none
      cases h : choose s with
      | none => rfl
      | some x =>
        have := (progress s x hs h).2
        omega
    | succ n ih =>
      cases hc : choose s with
      | none => exact ⟨by simpa [iterate, hc] using hs, by simp [iterate, hc], by simp [iterate, hc]⟩
      | some x =>
        obtain ⟨ht, hd⟩ := progress s x hs hc
        obtain ⟨hp, hn, hk⟩ := ih (step s x) ht (by omega)
        simpa [iterate, hc] using And.intro hp (And.intro hn (Nat.succ_le_succ hk))
  exact go (rank s) s hs (Nat.le_refl _)

variable {K : Type*} [LinearOrder K]

/-- Select the first element of minimum key, if the list is nonempty. -/
def chooseMin (key : A → K) : List A → Option A
  | [] => none
  | x :: xs =>
    match chooseMin key xs with
    | none => some x
    | some y => some (if key x ≤ key y then x else y)

@[simp] theorem chooseMin_eq_none (key : A → K) (xs : List A) :
    chooseMin key xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [chooseMin]
  | cons x xs => cases h : chooseMin key xs <;> simp [chooseMin, h]

theorem chooseMin_spec (key : A → K) {xs : List A} {x : A}
    (hx : chooseMin key xs = some x) : x ∈ xs ∧ ∀ y ∈ xs, key x ≤ key y := by
  induction xs generalizing x with
  | nil => simp [chooseMin] at hx
  | cons y ys ih =>
    cases htail : chooseMin key ys with
    | none =>
      have hempty := (chooseMin_eq_none key ys).mp htail
      subst ys
      simp [chooseMin] at hx
      subst x
      simp
    | some z =>
      obtain ⟨hz, hmin⟩ := ih htail
      by_cases h : key y ≤ key z
      · simp [chooseMin, htail, h] at hx
        subst x
        exact ⟨List.mem_cons_self, fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht
          · exact le_rfl
          · exact le_trans h (hmin t ht)⟩
      · simp [chooseMin, htail, h] at hx
        subst x
        exact ⟨List.mem_cons_of_mem _ hz, fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht
          · exact le_of_not_ge h
          · exact hmin t ht⟩

/-- Repeatedly apply a minimum-key choice. -/
def greedy (options : S → List A) (key : A → K) (step : S → A → S)
    (rank : S → ℕ) (s : S) : S × ℕ :=
  run (fun t => chooseMin key (options t)) step rank s

/-- Prove a local descent for any minimum. Exhaustion follows from descent. -/
theorem greedy_spec (options : S → List A) (key : A → K) (step : S → A → S)
    (rank : S → ℕ) (invariant : S → Prop)
    (progress : ∀ s x, invariant s → x ∈ options s → (∀ y ∈ options s, key x ≤ key y) →
      invariant (step s x) ∧ rank (step s x) < rank s)
    (s : S) (hs : invariant s) :
    invariant (greedy options key step rank s).1 ∧
      options (greedy options key step rank s).1 = [] ∧
      (greedy options key step rank s).2 ≤ rank s := by
  obtain ⟨ok, done, count⟩ := run_spec (fun t => chooseMin key (options t))
    step rank invariant (fun t x ht hx =>
      let h := chooseMin_spec key hx
      progress t x ht h.1 h.2) s hs
  exact ⟨ok, (chooseMin_eq_none _ _).mp done, count⟩

end Engine.Selection

namespace Engine.Selection
variable {S A K : Type*} [LinearOrder K]

/-- Verify a greedy computation by its invariant and the exhausted case.
The result expression stays inside the theorem during both local proofs. -/
theorem greedy_post {options : S → List A} {key : A → K} {step : S → A → S}
    {rank : S → ℕ} {s : S} (invariant post : S → Prop)
    (start : invariant s)
    (progress : ∀ t x, invariant t → x ∈ options t → (∀ y ∈ options t, key x ≤ key y) →
      invariant (step t x) ∧ rank (step t x) < rank t)
    (finish : ∀ t, invariant t → options t = [] → post t) :
    post (greedy options key step rank s).1 ∧ (greedy options key step rank s).2 ≤ rank s := by
  obtain ⟨ok, done, count⟩ := greedy_spec options key step rank invariant progress s start
  exact ⟨finish _ ok done, count⟩
end Engine.Selection
