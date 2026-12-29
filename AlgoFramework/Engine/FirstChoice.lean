import Engine.FirstValue

/-! A finite choice based on a predicate, retaining the first matching
entry's associated value. -/

namespace Engine.FirstValue

variable {α β γ : Type*}

/-- Choose the first matching value, or the supplied fallback. A separate
indicator records whether the first match has already been found. -/
def choose (fallback : β) (xs : List α) (p : α → Prop) [DecidablePred p]
    (value : α → β) : β :=
  (xs.foldl (fun acc x =>
    if acc.1 = 0 then if p x then (1, value x) else acc else acc) ((0 : Nat), fallback)).2

@[simp] theorem choose_nil (fallback : β) (p : α → Prop) [DecidablePred p] (value : α → β) :
    choose fallback [] p value = fallback := rfl

@[simp] theorem choose_cons (fallback : β) (x : α) (xs : List α) (p : α → Prop)
    [DecidablePred p] (value : α → β) :
    choose fallback (x :: xs) p value =
      if p x then value x else choose fallback xs p value := by
  by_cases hx : p x
  · simp only [choose, List.foldl_cons, if_true, if_pos hx]
    induction xs with
    | nil => rfl
    | cons y ys ih => simpa only [List.foldl_cons, Nat.one_ne_zero, if_false] using ih
  · simp [choose, hx]

@[simp] theorem choose_map (fallback : β) (xs : List α) (g : α → γ) (p : γ → Prop)
    [DecidablePred p] (value : γ → β) :
    choose fallback (xs.map g) p value =
      choose fallback xs (fun x => p (g x)) (fun x => value (g x)) := by
  rw [choose, List.foldl_map]
  rfl

/-- A choice is either the fallback or a value supplied by a matching entry. -/
theorem choose_cases (fallback : β) (xs : List α) (p : α → Prop) [DecidablePred p]
    (value : α → β) :
    choose fallback xs p value = fallback ∨
      ∃ x ∈ xs, p x ∧ choose fallback xs p value = value x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [choose_cons]
    by_cases hx : p x
    · rw [if_pos hx]
      exact Or.inr ⟨x, by simp, hx, rfl⟩
    · rw [if_neg hx]
      rcases ih with he | ⟨y, hy, hp, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hp, he⟩

/-- A property of the fallback and every value from a matching entry
is preserved by finite choice. -/
theorem choose_spec {fallback : β} {xs : List α} {p : α → Prop} [DecidablePred p]
    {value : α → β} {Q : β → Prop}
    (initial : Q fallback) (valid : ∀ x ∈ xs, p x → Q (value x)) :
    Q (choose fallback xs p value) := by
  rcases choose_cases fallback xs p value with
    he | ⟨x, hx, hp, he⟩
  · simpa only [he] using initial
  · rw [he]
    exact valid x hx hp

/-- The choice depends on the predicate at list entries and on their
associated values whenever the predicate holds. -/
@[congr] theorem choose_congr {fallback fallback' : β} {xs xs' : List α}
    {p p' : α → Prop} [DecidablePred p] [DecidablePred p'] {value value' : α → β}
    (hf : fallback = fallback') (hl : xs = xs')
    (hp : ∀ x ∈ xs', p x ↔ p' x)
    (hv : ∀ x ∈ xs', p' x → value x = value' x) :
    choose fallback xs p value = choose fallback' xs' p' value' := by
  subst fallback'
  subst xs'
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [choose_cons, choose_cons]
    by_cases hx : p' x
    · rw [if_pos ((hp x (by simp)).mpr hx), if_pos hx]
      exact hv x (by simp) hx
    · rw [if_neg (fun h => hx ((hp x (by simp)).mp h)), if_neg hx]
      exact ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
        (fun y hy => hv y (List.mem_cons_of_mem _ hy))

end Engine.FirstValue
