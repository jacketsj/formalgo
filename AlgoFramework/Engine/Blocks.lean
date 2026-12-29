import Engine.Iteration

/-! Reason locally about a fixed number of transitions. -/
namespace Engine.Iteration
open Formalgo

variable {S O : Type} {a : Iteration S O} {goal : IOSpec S O}

/-- Weakest precondition for at most n transitions. Early exits use the
terminal predicate. Only fully executed blocks need the continuation. -/
def block (a : Iteration S O) (exit cont : S → Prop) : ℕ → S → Prop
  | 0, s => cont s
  | n+1, s => if a.test s = 0 then exit s else block a exit cont n (a.next s)

/-- Unroll a fixed number of steps and check the postcondition once. -/
theorem bounded {b : S → ℕ}
    (h : ∀ s, a.block (fun y => goal.valid s (a.result y))
      (fun y => a.test y = 0 ∧ goal.valid s (a.result y)) (b s) s) :
    a.Solves goal b := by
  intro s
  specialize h s
  have aux {k : ℕ} {x : S} (ok : a.block (fun y => goal.valid s (a.result y))
      (fun y => a.test y = 0 ∧ goal.valid s (a.result y)) k x) :
      ∃ y j, a.Stops x y j ∧ j ≤ k ∧ goal.valid s (a.result y) := by
    induction k generalizing x with
    | zero => exact ⟨_,_,.done ok.1,Nat.le_refl _,ok.2⟩
    | succ k ih =>
      rw [block] at ok
      split at ok
      · exact ⟨_,_,.done ‹_›,Nat.zero_le _,ok⟩
      · obtain ⟨_,_,hs,hj,hy⟩ := ih ok
        exact ⟨_,_,.step ‹_› hs, by omega,hy⟩
  exact aux h

/-- A local implication for every fully executed block. -/
def after (a : Iteration S O) (p : S → Prop) : ℕ → S → Prop
  | 0, s => p s
  | k+1, s => a.test s ≠ 0 → after a p k (a.next s)

theorem byBlocks (a : Iteration S O) (goal : IOSpec S O) (k : ℕ) (rank : S → ℕ)
    (finish : ∀ s, a.test s = 0 → goal.valid s (a.result s))
    (preserve : ∀ s, a.test s ≠ 0 → ∀ y, goal.valid (a.next s) y → goal.valid s y)
    (base : ∀ s, rank s = 0 → a.test s = 0)
    (progress : ∀ s, a.after (fun t => rank t < rank s) k s) :
    a.Solves goal (fun s => k * rank s) := by
  intro s
  induction s using (measure rank).wf.induction with
  | h s ih =>
    by_cases hz : rank s = 0
    · exact ⟨_,_,.done (base s hz),Nat.zero_le _,finish s (base s hz)⟩
    let rest := k * (rank s - 1)
    have he : k * rank s = k + rest := by
      dsimp [rest]
      conv => lhs; rw [show rank s = rank s - 1 + 1 by omega, Nat.mul_succ, Nat.add_comm]
    dsimp only
    rw [he]
    suffices ∀ n x, a.after (fun t => rank t < rank s) n x →
        ∃ y j, a.Stops x y j ∧ j ≤ n + rest ∧ goal.valid x (a.result y) from
      this k s (progress s)
    intro n
    induction n with
    | zero =>
      intro x hx
      change rank x < rank s at hx
      obtain ⟨y,j,hs,hj,hy⟩ := ih x hx
      rw [Nat.zero_add]
      exact ⟨_,_,hs,Nat.le_trans hj (Nat.mul_le_mul_left k (show rank x ≤ rank s - 1 by omega)),hy⟩
    | succ n aux =>
      intro x hx
      by_cases h : a.test x = 0
      · exact ⟨_,_,.done h,Nat.zero_le _,finish x h⟩
      obtain ⟨y,j,hs,hj,hy⟩ := aux _ (hx h)
      exact ⟨_,_,.step h hs,by omega,preserve x h _ hy⟩

end Engine.Iteration

namespace Engine.Iteration
open Formalgo
variable {S O : Type}

/-- Geometric decrease over k transitions gives a logarithmic bound. -/
theorem byHalving (a : Iteration S O) (goal : IOSpec S O) (k : ℕ) (rank : S → ℕ)
    (finish : ∀ s, a.test s = 0 → goal.valid s (a.result s))
    (preserve : ∀ s, a.test s ≠ 0 → ∀ y, goal.valid (a.next s) y → goal.valid s y)
    (base : ∀ s, rank s = 0 → a.test s = 0)
    (progress : ∀ s, a.after (fun t => 2 * rank t < rank s) k s) :
    a.Solves goal (fun s => k * (rank s).size) := by
  apply a.byBlocks goal k (fun s => (rank s).size) finish preserve
  · exact fun s h => base s (by
      have hx := Nat.lt_size_self (rank s)
      rw [h, Nat.pow_zero] at hx
      omega)
  intro s
  have aux (n : ℕ) (x : S) (hx : a.after (fun t => 2 * rank t < rank s) n x) :
      a.after (fun t => (rank t).size < (rank s).size) n x := by
    induction n generalizing x with
    | zero =>
      change 2 * rank x < rank s at hx
      change (rank x).size < (rank s).size
      have h := Nat.lt_size_self (rank s)
      cases hs : (rank s).size with
      | zero => rw [hs, Nat.pow_zero] at h; omega
      | succ m =>
        rw [hs, Nat.pow_succ] at h
        exact Nat.lt_succ_of_le (Nat.size_le.mpr (by omega))
    | succ n ih => exact fun h => ih _ (hx h)
  exact aux k s (progress s)

end Engine.Iteration

/-- Evaluate bounded guarded transitions before sending arithmetic to the solver. -/
macro "solve_iteration" "[" ds:ident,+ "]" : tactic =>
  `(tactic| (
    apply Engine.Iteration.bounded
    intro s
    unfold $ds*
    simp [Engine.Iteration.block] <;> grind))
