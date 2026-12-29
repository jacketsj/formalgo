import Trials.BFS
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find

namespace BFSTrial

variable {n : ℕ} {edge : Fin n → Fin n → Bool} {root : Fin n}

private theorem shortest_prefix {d : ℕ} {v : Fin n} (hw : Walk edge root d v)
    (hmin : ∀ k, Walk edge root k v → d ≤ k) :
    ∀ i ≤ d, ∃ u, Walk edge root i u ∧ ∀ k, Walk edge root k u → i ≤ k := by
  induction hw with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst i
    exact ⟨root, .zero, fun k _ => Nat.zero_le k⟩
  | @hop d u v hw he ih =>
    intro i hi
    by_cases h : i ≤ d
    · exact ih (fun k hk => by
        have := hmin (k+1) (.hop hk he)
        omega) i h
    · have : i = d + 1 := by omega
      subst i
      exact ⟨v, .hop hw he, hmin⟩

/-- A shortest walk has a different vertex at each prefix length. -/
theorem shortest_lt_card {d : ℕ} {v : Fin n} (hw : Walk edge root d v)
    (hmin : ∀ k, Walk edge root k v → d ≤ k) : d < n := by
  classical
  have hex (i : Fin (d+1)) := shortest_prefix hw hmin i.val (by omega)
  let f (i : Fin (d+1)) := Classical.choose (hex i)
  have hf (i : Fin (d+1)) : Walk edge root i.val (f i) ∧
      ∀ k, Walk edge root k (f i) → i.val ≤ k :=
    Classical.choose_spec (hex i)
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact Nat.le_antisymm ((hf i).2 j.val (h ▸ (hf j).1))
      ((hf j).2 i.val (h ▸ (hf i).1))
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hc
  omega

/-- After n layers the table gives shortest distances and identifies all unreachable vertices. -/
theorem bfs_complete (edge : Fin n → Fin n → Bool) (root : Fin n) (v : Fin n) :
    match (bfs edge root n).result.2[v.val] with
    | none => ∀ k, ¬ Walk edge root k v
    | some d => Walk edge root d v ∧ ∀ k, Walk edge root k v → d ≤ k := by
  classical
  have h := (bfs_spec edge root n).1.2 v
  cases ha : (bfs edge root n).result.2[v.val] with
  | some d =>
    rw [ha] at h
    exact h.2
  | none =>
    rw [ha] at h
    intro k hk
    have hex : ∃ j, Walk edge root j v := ⟨k, hk⟩
    have hs := Nat.find_spec hex
    have hm (j : ℕ) (hj : Walk edge root j v) := Nat.find_min' hex hj
    exact h (Nat.find hex) (Nat.le_of_lt (shortest_lt_card hs hm)) hs

end BFSTrial
