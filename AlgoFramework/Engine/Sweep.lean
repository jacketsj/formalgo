import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Iterate

namespace Engine

/-- An unfinished step consumes at least one unit of natural-number credit. -/
theorem iterate_by_drift {S : Type*} (f : S → S) (start : S)
    (good done : S → Prop) (m p : S → Nat) (B : Nat)
    (init : good start)
    (preserve : ∀ s, good s → good (f s))
    (closed : ∀ s, good s → done s → done (f s))
    (limit : ∀ s, good s → m s ≤ B)
    (advance : ∀ s, good s → ¬done s →
      m s ≤ m (f s) ∧ p (f s) + m s ≤ p s + m (f s) ∧
        (m s = m (f s) → p (f s) < p s))
    {n : Nat} (hn : 2 * B + p start ≤ n) :
    good (f^[n] start) ∧ done (f^[n] start) := by
  let credit (s : S) := 2 * (B - m s) + p s
  have hdrop : ∀ s, good s → ¬done s → credit (f s) < credit s := by
    intro s hs hd
    obtain ⟨hm, hp, hstrict⟩ := advance s hs hd
    have hlim := limit s hs
    have hlim' := limit (f s) (preserve s hs)
    dsimp [credit]
    by_cases heq : m s = m (f s)
    · have := hstrict heq
      omega
    · omega
  have aux : ∀ k s, good s →
      good (f^[k] s) ∧ (done s ∨ credit s ≤ k → done (f^[k] s)) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      simp only [Function.iterate_zero_apply]
      refine ⟨hs, ?_⟩
      intro h
      rcases h with hd | hc
      · exact hd
      · by_contra hd
        have := hdrop s hs hd
        omega
    | succ k ih =>
      intro s hs
      rw [Function.iterate_succ_apply]
      obtain ⟨hg, hd⟩ := ih (f s) (preserve s hs)
      refine ⟨hg, ?_⟩
      intro h
      apply hd
      by_cases hds : done s
      · exact Or.inl (closed s hs hds)
      · right
        rcases h with h | h
        · exact False.elim (hds h)
        · have := hdrop s hs hds
          omega
  have hbound : credit start ≤ n := by
    dsimp [credit]
    omega
  obtain ⟨hg, hd⟩ := aux n start init
  exact ⟨hg, hd (Or.inr hbound)⟩

namespace Sweep

/-- The local step assumptions need only hold for elements of the sweep. -/
theorem complete_of_mem {S α : Type*} (step : S → α → S) (P : S → Prop)
    (I : α → S → Prop) (xs : List α) (s : S) (start : P s)
    (preserve : ∀ s a, a ∈ xs → P s → P (step s a))
    (install : ∀ s a, a ∈ xs → P s → I a (step s a))
    (keep : ∀ s a b, a ∈ xs → b ∈ xs → P s → I b s → I b (step s a)) :
    P (xs.foldl step s) ∧ ∀ a ∈ xs, I a (xs.foldl step s) := by
  have aux : ∀ ys : List α, (∀ a ∈ ys, a ∈ xs) → ∀ t : S, P t →
      P (ys.foldl step t) ∧
        (∀ b ∈ xs, (I b t ∨ b ∈ ys) → I b (ys.foldl step t)) := by
    intro ys
    induction ys with
    | nil =>
      intro _ t ht
      simp only [List.foldl_nil]
      refine ⟨ht, ?_⟩
      intro b _ h
      rcases h with hi | hm
      · exact hi
      · simp at hm
    | cons a ys ih =>
      intro hsub t ht
      have ha : a ∈ xs := hsub a (List.mem_cons_self ..)
      have htail : ∀ b ∈ ys, b ∈ xs := fun b hb =>
        hsub b (List.mem_cons_of_mem _ hb)
      obtain ⟨hp, hi⟩ := ih htail (step t a) (preserve t a ha ht)
      simp only [List.foldl_cons]
      refine ⟨hp, ?_⟩
      intro b hb h
      apply hi b hb
      rcases h with hi' | hm
      · exact Or.inl (keep t a b ha hb ht hi')
      · rcases List.mem_cons.mp hm with hba | hb'
        · exact Or.inl (hba.symm ▸ install t a ha ht)
        · exact Or.inr hb'
  obtain ⟨hp, hi⟩ := aux xs (fun _ ha => ha) s start
  exact ⟨hp, fun a ha => hi a ha (Or.inr ha)⟩

/-- A left-to-right sweep installs every visited obligation and preserves it. -/
theorem complete {S α : Type*} (step : S → α → S) (P : S → Prop)
    (I : α → S → Prop) (xs : List α) (s : S) (start : P s)
    (preserve : ∀ s a, P s → P (step s a))
    (install : ∀ s a, P s → I a (step s a))
    (keep : ∀ s a b, P s → I b s → I b (step s a)) :
    P (xs.foldl step s) ∧ ∀ a ∈ xs, I a (xs.foldl step s) := by
  exact complete_of_mem step P I xs s start
    (fun s a _ hs => preserve s a hs)
    (fun s a _ hs => install s a hs)
    (fun s a b _ _ hs hi => keep s a b hs hi)

end Sweep
end Engine
