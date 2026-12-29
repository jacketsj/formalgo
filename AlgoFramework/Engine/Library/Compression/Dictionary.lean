import Engine.Library.Compression.Plan
import Engine.Library.Radix.Write
import Mathlib.Data.List.Range

/-!
# Extending a sorted dictionary

The next key is at least the last key in the current ordered list.
An equal key reuses the last rank. A larger one occupies the first
unused slot of the padded table.
-/

namespace Engine.Library.Compression

open Radix

-- Sketch: Each position below the logical length lies in the prefix.
theorem padded_read (n : Nat) (ys : List Nat) (i : Nat) (hi : i < ys.length) :
    (padded n ys).2.getD i 0 = ys.getD i 0 := by
  simp [padded, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

-- Sketch: In a nonempty list the position just before the cursor
-- lies at the first entry of the final singleton.
theorem last_read (ys : List Nat) (a : Nat) :
    (ys ++ [a]).getD ((ys ++ [a]).length - 1) 0 = a := by
  simp [List.getD_eq_getElem?_getD]

-- Sketch: Invoke the same padding lemma as for the radix scans.
theorem add_new (n k : Nat) (ys : List Nat) (h : ys.length < n)
    (hf : ys.length = 0 ∨ (padded n ys).2.getD (ys.length - 1) 0 ≠ k) :
    add k (padded n ys) = padded n (ys ++ [k]) := by
  rw [add, if_pos (by exact hf)]
  exact write_one (fun _ => true) n k ys rfl h

-- Sketch: In the nonempty case split off the last label.
-- Sortedness makes that one comparison sufficient for appending.
theorem add_spec (n k : Nat) (ys : List Nat) (h : ys.length < n)
    (hs : ys.Pairwise (· < ·)) (hu : ∀ a ∈ ys, a ≤ k) :
    ∃ zs, add k (padded n ys) = padded n zs ∧ zs.Pairwise (· < ·) ∧
      (zs = ys ∨ zs = ys ++ [k]) ∧ (∃ ws, zs = ws ++ [k]) := by
  cases ys using List.reverseRecOn with
  | nil =>
    exact ⟨[k], add_new n k [] h (.inl rfl), by simp, .inr rfl, [], rfl⟩
  | append_singleton xs a =>
    have hl : (xs ++ [a]).length - 1 < (xs ++ [a]).length := by simp
    have he := (padded_read n _ _ hl).trans (last_read xs a)
    by_cases hak : a = k
    · subst a
      refine ⟨xs ++ [k], ?_, hs, .inl rfl, xs, rfl⟩
      rw [add, if_neg]
      rintro (hzero | hdiff)
      · exact (Nat.ne_of_gt (by simp : 0 < (xs ++ [k]).length)) hzero
      · exact hdiff he
    · refine ⟨xs ++ [a] ++ [k], add_new _ _ _ h (.inr (fun eq => hak (he.symm.trans eq))),
        ?_, .inr rfl, _, rfl⟩
      have ha := lt_of_le_of_ne (hu a (by simp)) hak
      refine List.pairwise_append.mpr ⟨hs, by simp, ?_⟩
      intro v hv b hb
      obtain rfl := List.mem_singleton.mp hb
      rcases List.mem_append.mp hv with hv | hv
      · exact lt_trans ((List.pairwise_append.mp hs).2.2 v hv a (by simp)) ha
      · obtain rfl := List.mem_singleton.mp hv
        exact ha

end Engine.Library.Compression
