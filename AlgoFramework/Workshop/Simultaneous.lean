import Workshop.Moment

open scoped BigOperators
open Engine.Independent Workshop.Moment

namespace Workshop.Simultaneous

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

omit [Fintype Ω] in
private theorem miss_prod (p : Ω → Bool) (xs : List Ω) :
    (if hits p xs = 0 then (1 : ℚ) else 0) =
      (xs.map fun x => if p x then (0 : ℚ) else 1).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;> simp [hits, hx, ← ih]

private theorem average_miss (d : Law Ω) (p : Ω → Bool) (T : ℕ) :
    d.average T (fun xs => if hits p xs = 0 then (1 : ℚ) else 0) =
      (1 - hitProbability d p) ^ T := by
  simp only [miss_prod, d.average_prod]
  congr 1
  calc
    _ = ∑ x, (d.mass x - d.mass x * (if p x then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro x _
      cases p x <;> simp
    _ = _ := by rw [Finset.sum_sub_distrib, d.total, hitProbability]

theorem exists_simultaneous (d : Law Ω) (hit load : I → Ω → Bool) (T B : ℕ)
    (h : ∑ i, ((1 - hitProbability d (hit i)) ^ T +
      (1 + hitProbability d (load i)) ^ T / 2 ^ (B + 1)) < 1) :
    ∃ xs : List Ω, xs.length = T ∧
      ∀ i, 1 ≤ hits (hit i) xs ∧ hits (load i) xs ≤ B := by
  classical
  let miss (i : I) (xs : List Ω) : ℚ := if hits (hit i) xs = 0 then 1 else 0
  let overload (i : I) (xs : List Ω) : ℚ := if B < hits (load i) xs then 1 else 0
  have hm (i : I) (xs : List Ω) : 0 ≤ miss i xs := by
    unfold miss
    split <;> norm_num
  have ho (i : I) (xs : List Ω) : 0 ≤ overload i xs := by
    unfold overload
    split <;> norm_num
  obtain ⟨xs, hlen, hgood⟩ := d.exists_list_forall_of_sum_lt_one Finset.univ
    (good := fun i xs => 1 ≤ hits (hit i) xs ∧ hits (load i) xs ≤ B)
    (charge := fun i xs => miss i xs + overload i xs)
    (fun i _ xs _ => add_nonneg (hm i xs) (ho i xs)) (by
      intro i _ xs _ hfail
      by_cases hz : hits (hit i) xs = 0
      · simpa [miss, hz] using add_le_add_left (ho i xs) 1
      · have hb : B < hits (load i) xs := by
          apply Nat.lt_of_not_ge
          intro hload
          exact hfail ⟨by omega, hload⟩
        simpa [overload, hb] using add_le_add_right (hm i xs) 1) (by
      refine lt_of_le_of_lt (Finset.sum_le_sum ?_) h
      intro i _
      rw [d.average_add]
      exact add_le_add (average_miss d (hit i) T).le (tail_le d (load i) T B))
  exact ⟨xs, hlen, fun i => hgood i (Finset.mem_univ i)⟩

end Workshop.Simultaneous
