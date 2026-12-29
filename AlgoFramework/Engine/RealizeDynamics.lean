import Engine.PathBudget
import Engine.PathCost
import Engine.Recurrence
import Engine.Triple

/-! A proof about arbitrary mathematical trajectories can be applied to a
particular implementation. Only the local simulation sees the representation.
The time argument bounds mathematical prefixes, independently of the
invariant used to establish the answer. -/
namespace Engine
variable {X S O A : Type} {d : Dynamics S O} {init : X → S}
  {cap build : X → Nat} {goal : X → O → Prop} {setup : Kernel X A}
  {body : Kernel A A}

namespace Kernel.Triple

/-- A body call may stand for a complete subalgorithm. A bound on all
weighted prefixes suffices for both termination and total work. -/
theorem traverse {rep : S → A → Prop} (g : A → Prop) (cost : S → Nat)
    (bound : d.Budget init (fun s _ => cost s + 1) cap)
    (move : body.Triple (fun s a => rep s a ∧ g a)
      (fun s a => ∃ t, d.step s t ∧ rep t a) cost) :
    (Kernel.loop g body).Triple (fun x => rep (init x))
      (fun x a => ¬ g a ∧ ∃ t, d.Reach (init x) t ∧ rep t a) cap := by
  have one : body.Pays (fun s a i => Free rep s a i ∧ g a)
      (fun s b j => ∃ t, d.step s t ∧ Free rep t b j) cost := by
    refine move.paid.use ?_
    rintro s a i ⟨⟨ha, hi⟩, hg⟩
    refine ⟨s, i, ⟨⟨ha, hg⟩, hi⟩, le_rfl, le_rfl, ?_⟩
    rintro b j ⟨⟨t, ht, hb⟩, hj⟩
    exact ⟨j, ⟨t, ht, hb, hj⟩, by omega⟩
  apply Pays.forget
  refine (Pays.traverse g d init cost bound one).use ?_
  intro x a i ha
  refine ⟨x, i, ha, le_rfl, le_rfl, ?_⟩
  rintro b j ⟨hg, t, path, hb, hj⟩
  exact ⟨j, ⟨⟨hg, t, path, hb⟩, hj⟩, by omega⟩

end Kernel.Triple

namespace Dynamics.Budget

/-- Combine an existing time argument, a mathematical correctness
theorem, and three local implementation laws. State sizes and cost
constants are absent from the statement. -/
theorem realize {cost : S → Nat}
    (bound : d.Budget init (fun s _ => cost s + 1) cap)
    (correct : ∀ ⦃x s o⦄, d.Reach (init x) s → d.returns s o → goal x o)
    (rep : S → A → Prop) (g : A → Prop) (result : A → O)
    (start : setup.Triple Eq (fun x => rep (init x)) build)
    (move : body.Triple (fun s a => rep s a ∧ g a)
      (fun s a => ∃ t, d.step s t ∧ rep t a) cost)
    (stop : ∀ s a, rep s a → ¬ g a → d.returns s (result a)) :
    (Kernel.recurrenceFrom setup g body result).RunsIn goal (fun x => build x + cap x) := by
  have pass := Kernel.Triple.traverse g cost bound move
  apply Kernel.Triple.close
  refine (start.thenDo pass).map result ?_
  rintro x a ⟨hg, s, path, hs⟩
  exact correct path (stop s a hs hg)

/-- When each update has constant work the weighted estimate is just
a count of the allowed moves. -/
theorem actions (bound : d.Budget init (fun _ _ => 1) cap)
    (correct : ∀ ⦃x s o⦄, d.Reach (init x) s → d.returns s o → goal x o)
    (rep : S → A → Prop) (start : X → A) (g : A → Prop) (update : A → A) (result : A → O)
    (initial : ∀ x, rep (init x) (start x))
    (move : ∀ s a, rep s a → g a → ∃ t, d.step s t ∧ rep t (update a))
    (stop : ∀ s a, rep s a → ¬ g a → d.returns s (result a)) :
    (Kernel.recurrence start g (Kernel.act update) result).RunsIn goal cap := by
  have h := realize (cost := fun _ => 0) (build := fun _ => 0) bound correct rep g result
    (.action start (by rintro x _ rfl; exact initial x))
    (.action update (fun s a h => move s a h.1 h.2)) stop
  simpa only [Kernel.recurrence, Nat.zero_add] using h

end Dynamics.Budget
end Engine
