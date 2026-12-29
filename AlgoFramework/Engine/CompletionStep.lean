import Engine.PhaseHistory

/-! A phase can either return a result or refine its current approximation.
The progress measure and the specification of each prefix are proof data. -/

namespace Engine.History

variable {S A I : Type*}

/-- Execute at most `fuel` steps, committing the output of the first step
that signals completion. A step may compute its decision and update together. -/
def repeatUntil (step : S → Bool × S) (start : S) (fuel : Nat) : S :=
  ((fun z : Bool × S => if z.1 then z else step z.2)^[fuel] (false, start)).2

@[simp] theorem repeatUntil_zero (step : S → Bool × S) (s : S) :
    repeatUntil step s 0 = s := rfl

theorem repeatUntil_succ (step : S → Bool × S) (s : S) (k : Nat) :
    repeatUntil step s (k + 1) =
      if (step s).1 then (step s).2 else repeatUntil step (step s).2 k := by
  let f := fun z : Bool × S => if z.1 then z else step z.2
  change (f^[k+1] (false, s)).2 = _
  rw [Function.iterate_succ_apply]
  change (f^[k] (step s)).2 = _
  cases h : step s with
  | mk b t =>
    cases b
    · rfl
    · have same : f (true,t) = (true,t) := rfl
      rw [Function.iterate_fixed same]
      rfl

/-- Each continuation spends at least one unit of credit. The final step
may change the state, and the credit need not be stored or computable. -/
theorem repeatUntil_spec (step : S → Bool × S) {start : S} {fuel : Nat}
    (inv : S → Nat → Prop) (post : S → Prop)
    (progress : ∀ s r, inv s r →
      let t := step s
      if t.1 then post t.2 else ∃ r' < r, inv t.2 r')
    {credit : Nat} (init : inv start credit) (enough : credit < fuel) :
    post (repeatUntil step start fuel) := by
  induction fuel generalizing start credit with
  | zero => omega
  | succ k ih =>
    have h := progress start credit init
    dsimp only at h
    rw [repeatUntil_succ]
    split
    next done => rwa [if_pos done] at h
    next more =>
      rw [if_neg more] at h
      obtain ⟨r, hr, hi⟩ := h
      exact ih hi (by omega)

/-- A common special case uses a rank that can be read from the state. -/
theorem repeatUntil_rank (step : S → Bool × S) {start : S} {fuel : Nat}
    (inv post : S → Prop) (rank : S → Nat)
    (progress : ∀ s, inv s →
      let t := step s
      if t.1 then post t.2 else inv t.2 ∧ rank t.2 < rank s)
    (init : inv start) (enough : rank start < fuel) :
    post (repeatUntil step start fuel) := by
  apply repeatUntil_spec step (fun s r => inv s ∧ rank s = r) post _ ⟨init, rfl⟩ enough
  rintro s _ ⟨hi, rfl⟩
  have h := progress s hi
  dsimp only at h ⊢
  split
  next done => rwa [if_pos done] at h
  next more =>
    rw [if_neg more] at h
    exact ⟨_, h.2, h.1, rfl⟩

/-- For an inflationary summary, a bound on the final value justifies
each intermediate update. The implementation need only refine the update
inside the given bound. The two folds may have different state types. -/
theorem fold_relate_bounded [Preorder A] {update : A → I → A}
    {step : S → I → S} {R : A → S → Prop} {limit : A}
    (grows : ∀ a i, a ≤ update a i)
    {xs : List I}
    (preserve : ∀ a s i, i ∈ xs → R a s → update a i ≤ limit →
      R (update a i) (step s i))
    {a : A} {s : S} (init : R a s) (bound : xs.foldl update a ≤ limit) :
    R (xs.foldl update a) (xs.foldl step s) := by
  have first (ys : List I) (u : A) : u ≤ ys.foldl update u := by
    induction ys generalizing u with
    | nil => exact le_rfl
    | cons i ys ih => exact (grows u i).trans (ih _)
  induction xs generalizing a s with
  | nil => exact init
  | cons i xs ih =>
    exact ih (fun a s j hj => preserve a s j (List.mem_cons_of_mem _ hj))
      (preserve a s i List.mem_cons_self init ((first _ _).trans bound)) bound

end Engine.History
