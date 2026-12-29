import Engine.Independent

namespace Engine.Independent


variable {Ω : Type*} [Fintype Ω]

/-- Fix one draw at a time by minimizing the conditional expected charge
over the explicitly enumerated outcomes. Ties follow the enumeration. -/
def select (d : Law Ω) (a : Ω) (as : List Ω) : ℕ → (List Ω → ℚ) → List Ω
  | 0, _ => []
  | T+1, f =>
    let x := ((a :: as).argmin fun y => d.average T (fun zs => f (y :: zs))).getD a
    x :: select d a as T (fun zs => f (x :: zs))

theorem select_spec (d : Law Ω) (a : Ω) (as : List Ω)
    (enumerates : ∀ x, x ∈ a :: as) (T : ℕ) (f : List Ω → ℚ) :
    (select d a as T f).length = T ∧ f (select d a as T f) ≤ d.average T f := by
  induction T generalizing f with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ T ih =>
    let mean (y : Ω) := d.average T (fun zs => f (y :: zs))
    cases h : (a :: as).argmin mean with
    | none =>
      exact False.elim (List.cons_ne_nil _ _ (List.argmin_eq_none.mp h))
    | some x =>
      have min (y) : mean x ≤ mean y :=
        List.le_of_mem_argmin (enumerates y) (by simp [h])
      have decrease : mean x ≤ d.average (T+1) f := by
        rw [Law.average_succ]
        calc
          _ = ∑ y, d.mass y * mean x := by rw [← Finset.sum_mul, d.total, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (min y) (d.nonneg y)
      obtain ⟨hlen, hle⟩ := ih (fun zs => f (x :: zs))
      have selected : select d a as (T+1) f = x :: select d a as T (fun zs => f (x :: zs)) := by
        change ((a :: as).argmin mean).getD a :: select d a as T
          (fun zs => f (((a :: as).argmin mean).getD a :: zs)) = _
        rw [h]
        rfl
      rw [selected]
      exact ⟨by simp [hlen], hle.trans decrease⟩

end Engine.Independent
