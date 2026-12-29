import Engine.WalkFacts

namespace Engine.Access

/-- Prove an invariant once per visit. No assumption about termination is needed. -/
theorem walk_preserves {f : Request} {n x : ℕ} (P : ℕ → Array ℕ → Prop)
    (step : ∀ i a, i ≠ 0 → P i a → let r := (f n i x).run a; P r.1 r.2)
    (fuel i : ℕ) (a : Array ℕ) (init : P i a) :
    let out := (walk f n x fuel i).run a
    P out.1 out.2 := by
  apply walk_induction f n x (fun _ i a r => P i a → P r.1 r.2) _ _ _ fuel i a init
  · exact fun _ _ h => h
  · exact fun _ _ h => h
  · exact fun _ i a hi ih h => ih (step i a hi h)

/-- A decreasing rank ensures arrival at a zero cursor before the visit limit. -/
theorem walk_done {f : Request} {n x : ℕ}
    (P : ℕ → Array ℕ → Prop) (rank : ℕ → Array ℕ → ℕ)
    (step : ∀ i a, i ≠ 0 → P i a → let r := (f n i x).run a;
      P r.1 r.2 ∧ rank r.1 r.2 < rank i a)
    {fuel i : ℕ} {a : Array ℕ} (init : P i a) (enough : rank i a ≤ fuel) :
    let out := (walk f n x fuel i).run a
    out.1 = 0 ∧ P 0 out.2 := by
  refine walk_induction f n x
    (fun k j b r => P j b → rank j b ≤ k → r.1 = 0 ∧ P 0 r.2) ?_ ?_ ?_ fuel i a init enough
  · intro j b h hk
    by_cases hz : j = 0
    · exact ⟨hz, hz ▸ h⟩
    · have := (step j b hz h).2
      omega
  · exact fun _ _ h _ => ⟨rfl, h⟩
  · intro k j b hj r out ih h hk
    obtain ⟨hp, hd⟩ := step j b hj h
    exact ih hp (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hd hk))

/-- Match a concrete cursor traversal to any independently defined iteration.
An inactive abstract state stutters. -/
theorem walk_simulates {S : Type} {f : Request} {n x : ℕ}
    (next : S → S) (iterate : ℕ → S → S)
    (base : ∀ s, iterate 0 s = s)
    (more : ∀ k s, iterate (k+1) s = iterate k (next s))
    (rep : ℕ → Array ℕ → S → Prop)
    (stop : ∀ a s, rep 0 a s → next s = s)
    (step : ∀ i a s, i ≠ 0 → rep i a s → let r := (f n i x).run a; rep r.1 r.2 (next s))
    (fuel : ℕ) {i : ℕ} {a : Array ℕ} {s : S} (init : rep i a s) :
    let out := (walk f n x fuel i).run a
    rep out.1 out.2 (iterate fuel s) := by
  induction fuel generalizing i a s with
  | zero => rw [walk_run_zero_fuel, base]; exact init
  | succ k ih =>
    rw [more]
    by_cases hi : i = 0
    · subst i
      rw [stop _ _ init, walk_run_zero_cursor]
      have := ih init
      rw [walk_run_zero_cursor] at this
      exact this
    · rw [walk_run_succ _ _ _ _ _ _ hi]
      exact ih (step i a s hi init)

/-- Keep direct array lookups and the accessor notation interchangeable. -/
theorem lookup_write (a : Array ℕ) (i x j : ℕ) :
    (a.setIfInBounds i x)[j]?.getD 0 = if i < a.size ∧ j = i then x else a[j]?.getD 0 :=
  cell_write a i x j

/-- Equality of transaction outcomes, scoped to clients opening this namespace. -/
scoped instance : DecidableEq (Id (ℕ × Array ℕ)) :=
  inferInstanceAs (DecidableEq (ℕ × Array ℕ))

end Engine.Access

/-- Normalize the effect of one visit, splitting branches only when needed.
Leaves non-arithmetic goals for the caller. -/
macro "visit_step" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    repeat' first
    | walk_step [Engine.Access.lookup_write, $ds,*]
    | assumption
    | omega
    | split))
