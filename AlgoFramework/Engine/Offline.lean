import Engine.OfflineSource
import Engine.AccessTree
import Engine.Potential

namespace Engine.Access.Offline

private def potential (n : ℕ) (a : Array ℕ) := if cell a 0 = 0 then n else 0

private theorem denote_size (t : Tree) (n i x : ℕ) (vs : List ℕ) (a : Array ℕ) :
    ((t.denote n i x vs).run a).2.size = a.size := by
  induction t generalizing vs a with
  | finish y => rfl
  | fetch key t ih =>
    exact ih (vs ++ [cell a (key.eval n i x vs)]) a
  | put key val t ih =>
    rw [Tree.denote, write_bind, ih, Array.size_setIfInBounds]
  | branch c t e it ie =>
    simp only [Tree.denote, Value.select_eq]
    split
    · exact ie vs a
    · exact it vs a

private theorem walk_size (t : Tree) (n x fuel i : ℕ) (a : Array ℕ) :
    ((walk t.request n x fuel i).run a).2.size = a.size := by
  induction fuel generalizing i a with
  | zero => rfl
  | succ fuel ih =>
    by_cases hi : i = 0
    · simp [hi, walk_run_zero_cursor]
    · rw [walk_run_succ _ _ _ _ _ _ hi]
      exact (ih _ _).trans (denote_size t n i x [] a)

theorem linear (t : Tree) : (program t.request).Linear := by
  apply Traversal.byPotential _ (fun n a => a.size = n) potential 1
  · intro n
    simp [potential]
  · intro n i x a hs
    have cost := visits_le t.request n x n i a
    have cost₀ (b : Array ℕ) : visits t.request n x n 0 b = 0 := by
      cases n <;> simp [visits]
    by_cases hf : cell a 0 = 0 <;> by_cases hx : x = 0
    · subst x
      walk_step [program, Traversal.count, beginRequest, endRequest, hf, eq_self]
      have hsize := (walk_size t n 0 n i a).trans hs
      refine ⟨hsize, ?_⟩
      simp only [potential, hf, if_true, cell_write, hsize, and_true]
      by_cases hn : 0 < n
      · simp [hn, Nat.le_succ_of_le cost]
      · have : n = 0 := by omega
        simp [this, visits]
    · by_cases hi : i = 0
      · walk_step [program, Traversal.count, beginRequest, endRequest, hf, hx, hi, cost₀]
        exact ⟨hs, by omega⟩
      · walk_step [program, Traversal.count, beginRequest, endRequest, hf, hx, hi, cost₀]
        refine ⟨hs, ?_⟩
        simp [potential, cell_write, Ne.symm hi, hf]
    · subst x
      walk_step [program, Traversal.count, beginRequest, endRequest, hf, cost₀, eq_self]
      refine ⟨hs, ?_⟩
      simp only [potential, hf, if_false, cell_write, hs, and_true, Nat.zero_add]
      by_cases hn : 0 < n
      · simp [hn]
      · have : n = 0 := by omega
        simp [this]
    · walk_step [program, Traversal.count, beginRequest, endRequest, hf, hx, cost₀]
      exact ⟨hs, by omega⟩

end Engine.Access.Offline
