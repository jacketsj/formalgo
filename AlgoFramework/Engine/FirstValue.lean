import Mathlib.Data.List.Basic

/-! A left fold that retains the first value distinct from its default. -/

namespace Engine.FirstValue

variable {α β γ : Type*} [DecidableEq β]

/-- Take the first nondefault value, or the default if every entry has it. -/
def pick (z : β) (xs : List α) (f : α → β) : β :=
  xs.foldl (fun b x => if b = z then f x else b) z

@[simp] theorem pick_nil (z : β) (f : α → β) : pick z [] f = z := rfl

@[simp] theorem pick_cons (z : β) (x : α) (xs : List α) (f : α → β) :
    pick z (x :: xs) f = if f x = z then pick z xs f else f x := by
  by_cases hx : f x = z
  · simp [pick, hx]
  · simp only [pick, List.foldl_cons, if_true, if_neg hx]
    induction xs with
    | nil => rfl
    | cons y ys ih => simpa only [List.foldl_cons, if_neg hx] using ih

@[simp] theorem pick_map (z : β) (xs : List α) (g : α → γ) (f : γ → β) :
    pick z (xs.map g) f = pick z xs (fun x => f (g x)) := by
  rw [pick, List.foldl_map]
  rfl

/-- The fold returns the default exactly when all entries give it. -/
theorem eq_default_iff (z : β) (xs : List α) (f : α → β) :
    pick z xs f = z ↔ ∀ x ∈ xs, f x = z := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : f x = z <;> simp [hx, ih]

/-- A nondefault result was supplied by an entry of the list. -/
theorem of_ne_default {z : β} {xs : List α} {f : α → β}
    (h : pick z xs f ≠ z) : ∃ x ∈ xs, f x = pick z xs f := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : f x = z
    · rw [pick_cons, if_pos hx] at h ⊢
      obtain ⟨y, hy, he⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, he⟩
    · rw [pick_cons, if_neg hx]
      exact ⟨x, by simp, rfl⟩

/-- If a value occurs and every nondefault value equals it, the fold
returns that value. -/
theorem eq_of_unique {z v : β} {xs : List α} {f : α → β}
    (occurs : ∃ x ∈ xs, f x = v)
    (unique : ∀ x ∈ xs, f x ≠ z → f x = v) :
    pick z xs f = v := by
  by_cases h : pick z xs f = z
  · obtain ⟨x, hx, hv⟩ := occurs
    exact h.trans (((eq_default_iff z xs f).mp h x hx).symm.trans hv)
  · obtain ⟨x, hx, he⟩ := of_ne_default h
    exact he.symm.trans (unique x hx (fun hz => h (he.symm.trans hz)))

/-- Pointwise agreement on the supplied entries suffices for equal
results. -/
theorem congr {z : β} {xs : List α} {f g : α → β}
    (agree : ∀ x ∈ xs, f x = g x) :
    pick z xs f = pick z xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pick_cons, pick_cons, agree x (by simp), ih (fun y hy => agree y (by simp [hy]))]

end Engine.FirstValue

