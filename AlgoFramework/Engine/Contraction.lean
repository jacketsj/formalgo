import Engine.Recurrence

/-! Natural-valued contraction bounds for ordinary guarded recurrences. -/

namespace Engine.Kernel

variable {A S B : Type}

private theorem log2_drop {m n : Nat} (hm : 0 < m) (h : 2 * m ≤ n) :
    m.log2 + 1 ≤ n.log2 := by
  apply (Nat.le_log2 (show n ≠ 0 by omega)).2
  rw [Nat.pow_succ]
  have hm' := Nat.log2_self_le (show m ≠ 0 by omega)
  omega

/-- A halving step pays for its guard and action. A step that stops may
leave any measure, and the final guard is counted even at measure zero. -/
theorem meets_halving {g : S → Prop} (next : S → S) (I : S → Prop) (measure : S → Nat)
    (preserve : ∀ s, I s → g s → I (next s))
    (positive : ∀ s, I s → g s → 0 < measure s)
    (half : ∀ s, I s → g s → g (next s) → 2 * measure (next s) ≤ measure s)
    {s : S} (hs : I s) :
    (loop g (act next)).Meets s (fun t => I t ∧ ¬ g t) (2 * ((measure s).log2 + 1) + 1) := by
  classical
  let credit := fun s => if g s then 2 * ((measure s).log2 + 1) else 0
  have advance : ∀ s, I s → g s → ∃ t k,
      (act next).run s t k ∧ I t ∧ 1 + k + credit t ≤ credit s := by
    intro s hs hg
    have ht := preserve s hs hg
    refine ⟨next s, 1, ⟨rfl, rfl⟩, ht, ?_⟩
    by_cases hgt : g (next s)
    · have hd := log2_drop (positive _ ht hgt) (half s hs hg hgt)
      simp only [credit, if_pos hg, if_pos hgt]
      omega
    · simp [credit, hg, hgt]
      omega
  refine (meets_loop I credit advance hs).weaken (fun _ ht => ht) ?_
  by_cases hg : g s <;> simp [credit, hg]

/-- Two consecutive successful tests and continued activity require halving
by the end of the pair. Either step may instead terminate. -/
theorem meets_halving₂ {g : S → Prop} (next : S → S) (I : S → Prop) (measure : S → Nat)
    (preserve : ∀ s, I s → g s → I (next s))
    (positive : ∀ s, I s → g s → 0 < measure s)
    (half : ∀ s, I s → g s → g (next s) → g (next (next s)) →
      2 * measure (next (next s)) ≤ measure s)
    {s : S} (hs : I s) :
    (loop g (act next)).Meets s (fun t => I t ∧ ¬ g t) (4 * ((measure s).log2 + 1) + 1) := by
  suffices run : ∀ n s, (measure s).log2 = n → I s →
      (loop g (act next)).Meets s (fun t => I t ∧ ¬ g t) (4 * (n + 1) + 1) from
    run _ s rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hs
    by_cases hg : g s
    · have ht := preserve s hs hg
      by_cases hgt : g (next s)
      · have hu := preserve _ ht hgt
        by_cases hgu : g (next (next s))
        · have hd := log2_drop (positive _ hu hgu) (half s hs hg hgt hgu)
          obtain ⟨z, k, hz, hpost, hk⟩ := ih _ (by omega) _ rfl hu
          exact ⟨z, 1 + 1 + (1 + 1 + k),
            Repeat.step (body := act next) hg ⟨rfl, rfl⟩
              (Repeat.step hgt ⟨rfl, rfl⟩ hz), hpost, by omega⟩
        · exact ⟨next (next s), 5,
            Repeat.step (body := act next) hg ⟨rfl, rfl⟩
              (Repeat.step hgt ⟨rfl, rfl⟩ (Repeat.stop hgu)),
            ⟨hu, hgu⟩, by omega⟩
      · exact ⟨next s, 3, Repeat.step (body := act next) hg ⟨rfl, rfl⟩ (Repeat.stop hgt),
          ⟨ht, hgt⟩, by omega⟩
    · exact ⟨s, 1, Repeat.stop hg, ⟨hs, hg⟩, by omega⟩

/-- One-step halving gives logarithmic work for an ordinary recurrence. -/
theorem runs_halving (init : A → S) (g : S → Prop) (next : S → S) (result : S → B)
    (I : A → S → Prop) (measure : S → Nat) {goal : A → B → Prop}
    (initial : ∀ x, I x (init x))
    (preserve : ∀ x s, I x s → g s → I x (next s))
    (positive : ∀ x s, I x s → g s → 0 < measure s)
    (half : ∀ x s, I x s → g s → g (next s) → 2 * measure (next s) ≤ measure s)
    (finish : ∀ x s, I x s → ¬ g s → goal x (result s)) :
    (recurrence init g (act next) result).RunsIn goal (fun x => (measure (init x)).log2) := by
  refine ⟨5, fun x => ?_⟩
  have start : (act init).Meets x (fun s => s = init x) 1 := meets_act init rfl
  have started := start.thenDo fun s hs => by
    subst s
    exact meets_halving next (I x) measure (preserve x) (positive x) (half x) (initial x)
  exact (started.map result (fun s hs => finish x s hs.1 hs.2)).weaken
    (fun _ h => h) (by
      change 1 + (2 * ((measure (init x)).log2 + 1) + 1) + 1 ≤
        5 * ((measure (init x)).log2 + 1)
      omega)

/-- Halving every two continuing steps gives logarithmic work without adding
an iteration counter or a rank to the recurrence state. -/
theorem runs_halving₂ (init : A → S) (g : S → Prop) (next : S → S) (result : S → B)
    (I : A → S → Prop) (measure : S → Nat) {goal : A → B → Prop}
    (initial : ∀ x, I x (init x))
    (preserve : ∀ x s, I x s → g s → I x (next s))
    (positive : ∀ x s, I x s → g s → 0 < measure s)
    (half : ∀ x s, I x s → g s → g (next s) → g (next (next s)) →
      2 * measure (next (next s)) ≤ measure s)
    (finish : ∀ x s, I x s → ¬ g s → goal x (result s)) :
    (recurrence init g (act next) result).RunsIn goal (fun x => (measure (init x)).log2) := by
  refine ⟨7, fun x => ?_⟩
  have start : (act init).Meets x (fun s => s = init x) 1 := meets_act init rfl
  have started := start.thenDo fun s hs => by
    subst s
    exact meets_halving₂ next (I x) measure (preserve x) (positive x) (half x) (initial x)
  exact (started.map result (fun s hs => finish x s hs.1 hs.2)).weaken
    (fun _ h => h) (by
      change 1 + (4 * ((measure (init x)).log2 + 1) + 1) + 1 ≤
        7 * ((measure (init x)).log2 + 1)
      omega)

end Engine.Kernel
