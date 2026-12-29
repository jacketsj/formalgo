import Engine.Library.Compression.Dictionary

/-!
# Invariant of the rank assignment scan

Every index absent from the remaining suffix already points to its
own label. Dictionary entries are all real keys, strictly increasing,
and at most the smallest key still to be processed.
-/

namespace Engine.Library.Compression

open Radix

variable (n : Nat) (f : Nat → Nat)

/-- Two directions of the partial inverse and the remaining capacity. -/
structure Ready (xs ys rs : List Nat) : Prop where
  room : ys.length + xs.length ≤ n
  size : rs.length = n
  sorted : ys.Pairwise (· < ·)
  real : ∀ a ∈ ys, ∃ i < n, f i = a
  future : ∀ i ∈ xs, ∀ a ∈ ys, a ≤ f i
  rank : ∀ i < n, i ∉ xs →
    rs.getD i 0 < ys.length ∧ ys.getD (rs.getD i 0) 0 = f i

-- Sketch: The initial permutation contains every position, so there
-- are no obligations on the initial contents of the rank table.
theorem initial {xs : List Nat} (hp : xs.Perm (List.range n)) :
    Ready n f xs [] (List.replicate n 0) := by
  refine ⟨by simp [hp.length_eq], by simp, by simp, by simp, by simp, ?_⟩
  intro i hi hmiss
  exact False.elim (hmiss (hp.mem_iff.mpr (List.mem_range.mpr hi)))

-- Sketch: Appending at the end preserves every existing valid read.
private theorem retain {ys zs : List Nat} {k r : Nat}
    (he : zs = ys ∨ zs = ys ++ [k]) (hr : r < ys.length) :
    r < zs.length ∧ zs.getD r 0 = ys.getD r 0 := by
  rcases he with rfl | rfl
  · exact ⟨hr, rfl⟩
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hr, hr]
    omega

-- Sketch: Append only if the key changed. Its rank is now the last
-- occupied position. Other assigned ranks keep their old labels.
theorem advance {xs ys rs : List Nat} {i : Nat} (hi : i < n)
    (hs : ∀ j ∈ xs, f i ≤ f j) (h : Ready n f (i :: xs) ys rs) :
    ∃ zs ts, record f (padded n ys, rs) i = (padded n zs, ts) ∧
      Ready n f xs zs ts := by
  have hr := h.room
  rw [List.length_cons] at hr
  obtain ⟨zs, he, hz, hc, ws, hw⟩ := add_spec n (f i) ys (by omega) h.sorted
    (h.future i (by simp))
  let ts := rs.set i (zs.length - 1)
  refine ⟨zs, ts, ?_, ?_, ?_, hz, ?_, ?_, ?_⟩
  · simp only [record, he]
    rfl
  · rcases hc with rfl | rfl
    · omega
    · rw [List.length_append, List.length_singleton]
      omega
  · simp [ts, h.size]
  · intro a ha
    rcases hc with rfl | rfl
    · exact h.real a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.real a ha
    · exact ⟨i, hi, (List.mem_singleton.mp ha).symm⟩
  · intro j hj a ha
    have hh := h.future j (List.mem_cons_of_mem i hj)
    rcases hc with rfl | rfl
    · exact hh a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hh a ha
    · exact (List.mem_singleton.mp ha).symm ▸ hs j hj
  · intro j hj hj'
    by_cases hij : i = j
    · subst j
      have ht : ts.getD i 0 = zs.length - 1 := by
        simp [ts, List.getD_eq_getElem?_getD, h.size, hi]
      rw [ht, hw]
      exact ⟨by simp, last_read _ _⟩
    · have ht : ts.getD j 0 = rs.getD j 0 := by
        simp [ts, List.getD_eq_getElem?_getD, hij]
      rw [ht]
      obtain ⟨hb, hr⟩ := h.rank j hj (by simp [Ne.symm hij, hj'])
      obtain ⟨hb', hr'⟩ := retain hc hb
      exact ⟨hb', hr'.trans hr⟩

end Engine.Library.Compression
