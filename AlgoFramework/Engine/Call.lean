import Engine.RealizeDynamics
import Engine.TripleDomain
import Engine.Expansion

/-! A caller may specify an ordinary mathematical function and the work
it allocates to that call. The implementation remains a separate proof.
A valid plan must compute the function and fit the allocation uniformly. -/
namespace Engine
namespace Kernel
variable {A B S X : Type} {f : A → B} {time : A → Nat}

/-- A deterministic call in the abstract work account. The extra unit
keeps constant-work calls composable, even at zero size. -/
def call (f : A → B) (time : A → Nat) : Kernel A B where
  run a b k := b = f a ∧ k = time a + 1

theorem call_run (f : A → B) (time : A → Nat) (x : A) :
    (call f time).run x (f x) (time x + 1) := ⟨rfl, rfl⟩

theorem meets_call {x : A} {post : B → Prop} (h : post (f x)) :
    (call f time).Meets x post (time x + 1) :=
  ⟨_, _, call_run f time x, h, le_rfl⟩

theorem Triple.call {P : X → A → Prop} {Q : X → B → Prop} {fee : X → Nat}
    (post : ∀ x a, P x a → Q x (f a)) (price : ∀ x a, P x a → time a ≤ fee x) :
    (Kernel.call f time).Triple P Q fee :=
  ⟨1, fun x a ha => (meets_call (f := f) (time := time) (post x a ha)).weaken
    (fun _ hb => hb) (by simp only [Nat.one_mul]; exact Nat.add_le_add_right (price x a ha) 1)⟩

/-- Initialize and repeatedly apply ordinary functions, each with its
own price. A projection of the final state supplies the answer. -/
def iterateCalls (start : A → S) (build : A → Nat) (more : S → Prop) (next : S → S)
    (fee : S → Nat) (answer : S → B) : Kernel A B :=
  recurrenceFrom (call start build) more (call next fee) answer

/-- The rank pays for successful iterations and their input-dependent
charges. No per-instruction constants occur in the local argument. -/
theorem runs_calls (start : A → S) (build : A → Nat) (more : S → Prop) (next : S → S)
    (fee : S → Nat) (answer : S → B) (inv : A → S → Prop) (rank : A → S → Nat)
    {goal : A → B → Prop}
    (initial : ∀ x, inv x (start x))
    (move : ∀ x s, inv x s → more s → inv x (next s) ∧ rank x (next s) < rank x s ∧
      fee s + rank x (next s) ≤ rank x s)
    (finish : ∀ x s, inv x s → ¬ more s → goal x (answer s)) :
    (iterateCalls start build more next fee answer).RunsIn goal
      (fun x => build x + rank x (start x)) := by
  apply runs_recurrenceFrom _ _ _ _ inv rank 2
    (build := build) (estimate := fun x => rank x (start x)) _ _ finish
  · exact ⟨1, fun x => (meets_call (f := start) (time := build)
      (post := fun s => inv x s ∧ rank x s ≤ rank x (start x))
      ⟨initial x, le_rfl⟩).weaken (fun _ h => h) (by simp)⟩
  · intro x s hi hg
    obtain ⟨hn, hd, hp⟩ := move x s hi hg
    exact ⟨_, _, call_run next fee s, hn, hd, by omega⟩

end Kernel

/-- A verifier must discharge this comparison for each priced call.
The factor is uniform over all invocations, including those inside loops. -/
theorem Algorithm.expansion {A B : Type} {f : A → B} {time : A → Nat}
    (a : Algorithm f) (price : Dominated a.cost time) :
    Kernel.Expansion (Kernel.call f time) a.kernel price.choose where
  run := by
    intro x y k h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨b, j, hr, rfl, hj⟩ := a.correct x
    exact ⟨j, hr, Nat.le_trans hj (price.choose_spec x)⟩

end Engine
