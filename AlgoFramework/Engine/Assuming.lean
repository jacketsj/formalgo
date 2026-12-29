import Engine.Call

/-! A priced recurrence can assume a property of its original input.
The executable kernel remains defined on the representation, while the
correctness and time theorem concerns only the chosen mathematical domain. -/
namespace Engine.Kernel

variable {A S B : Type}

/-- The pointwise resource argument, with the input hypothesis available
in the logical context. The surcharge in each body's physical price and
the guard test are absorbed by a uniform coefficient. -/
private theorem charging (valid : A → Prop)
    (start : A → S) (build : A → Nat) (more : S → Prop) (next : S → S)
    (fee : S → Nat) (answer : S → B) (inv : A → S → Prop) (reserve : A → S → Nat)
    {goal : A → B → Prop} {time : A → Nat}
    (initial : ∀ x, valid x → inv x (start x) ∧ build x + reserve x (start x) ≤ time x)
    (step : ∀ x s, valid x → inv x s → more s → inv x (next s) ∧
      fee s + 1 + reserve x (next s) ≤ reserve x s)
    (finish : ∀ x s, valid x → inv x s → ¬ more s → goal x (answer s)) :
    (iterateCalls start build more next fee answer).Triple
      (fun x a => x = a ∧ valid x) goal time := by
  refine ⟨3, ?_⟩
  rintro x _ ⟨rfl, hx⟩
  obtain ⟨hi, hbudget⟩ := initial x hx
  have move : ∀ s, inv x s → more s → ∃ t k,
      (call next fee).run s t k ∧ inv x t ∧
        1 + k + 2 * reserve x t ≤ 2 * reserve x s := by
    intro s hs hg
    obtain ⟨hn, hp⟩ := step x s hx hs hg
    exact ⟨next s, fee s + 1, call_run next fee s, hn, by omega⟩
  have ready := meets_call (f := start) (time := build) (x := x)
    (post := fun s => s = start x) rfl
  have work : ((call start build).thenDo (loop more (call next fee))).Meets x
      (fun s => inv x s ∧ ¬ more s) (build x + 1 + (2 * reserve x (start x) + 1)) :=
    ready.thenDo (by
      rintro _ rfl
      exact meets_loop (inv x) (fun s => 2 * reserve x s) move hi)
  refine (work.map answer (fun s hs => finish x s hx hs.1 hs.2)).weaken
    (fun _ hy => hy) ?_
  omega

/-- Establish correctness and a uniform time estimate only on the
inputs satisfying the stated mathematical hypothesis. -/
theorem runs_assuming (valid : A → Prop) (sample : Subtype valid)
    (start : A → S) (build : A → Nat) (more : S → Prop) (next : S → S)
    (fee : S → Nat) (answer : S → B) (inv : A → S → Prop) (reserve : A → S → Nat)
    {goal : A → B → Prop} {time : A → Nat}
    (initial : ∀ x, valid x → inv x (start x) ∧ build x + reserve x (start x) ≤ time x)
    (step : ∀ x s, valid x → inv x s → more s → inv x (next s) ∧
      fee s + 1 + reserve x (next s) ≤ reserve x s)
    (finish : ∀ x s, valid x → inv x s → ¬ more s → goal x (answer s)) :
    (iterateCalls start build more next fee answer).RunsOn (Domain.subtype valid sample)
      (fun x => goal x.val) time :=
  (charging valid start build more next fee answer inv reserve initial step finish).restrict sample

/-- Price a recurrence on every input using a single mathematical
reserve for both termination and total work. -/
theorem runs_charging (start : A → S) (build : A → Nat) (more : S → Prop) (next : S → S)
    (fee : S → Nat) (answer : S → B) (inv : A → S → Prop) (reserve : A → S → Nat)
    {goal : A → B → Prop} {time : A → Nat}
    (initial : ∀ x, inv x (start x) ∧ build x + reserve x (start x) ≤ time x)
    (step : ∀ x s, inv x s → more s → inv x (next s) ∧
      fee s + 1 + reserve x (next s) ≤ reserve x s)
    (finish : ∀ x s, inv x s → ¬ more s → goal x (answer s)) :
    (iterateCalls start build more next fee answer).RunsIn goal time := by
  obtain ⟨K, h⟩ := charging (fun _ => True) start build more next fee answer inv reserve
    (fun x _ => initial x) (fun x s _ => step x s) (fun x s _ => finish x s)
  exact ⟨K, fun x => h x x ⟨rfl, trivial⟩⟩

/-- If the recurrence must finish on all inputs, the invariant and
its result theorem may still be conditional on validity. -/
theorem runs_under (valid : A → Prop)
    (start : A → S) (build : A → Nat) (more : S → Prop) (next : S → S)
    (fee : S → Nat) (answer : S → B) (inv : A → S → Prop) (reserve : A → S → Nat)
    {goal : A → B → Prop} {time : A → Nat}
    (initial : ∀ x, (valid x → inv x (start x)) ∧ build x + reserve x (start x) ≤ time x)
    (step : ∀ x s, (valid x → inv x s) → more s → (valid x → inv x (next s)) ∧
      fee s + 1 + reserve x (next s) ≤ reserve x s)
    (finish : ∀ x s, valid x → inv x s → ¬ more s → goal x (answer s)) :
    (iterateCalls start build more next fee answer).RunsIn (fun x y => valid x → goal x y) time :=
  runs_charging start build more next fee answer (fun x s => valid x → inv x s) reserve
    initial step (fun x s hs hg hx => finish x s hx (hs hx) hg)

end Engine.Kernel
