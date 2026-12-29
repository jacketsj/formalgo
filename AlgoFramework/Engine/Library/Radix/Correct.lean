import Engine.Library.Radix.Plan
import Engine.Library.Radix.Digit

/-!
# Correctness of indexed radix sort

The schedule covers every digit of a key bounded by the public
maximum. Even if that maximum was too small, the result is still
a permutation and sorted by the low digits.
-/

namespace Engine.Library.Radix

variable {X : Type} (len bound : X → Nat) (key : X → Nat → Nat)

-- Sketch: The exceptional zero bound still visits the units place.
theorem place_fits (x : X) {t : Nat} (h : t < bits bound x) :
    2 ^ t ≤ bound x + 1 := by
  unfold bits at h
  by_cases hz : bound x = 0
  · simp [hz] at h
    simp [h]
  · exact le_trans ((Nat.le_log2 hz).mp (Nat.le_of_lt_succ h)) (Nat.le_succ _)

-- Sketch: Start with all residues zero and the original order.
-- The capped digit place agrees with the full power at every read.
theorem run_spec (x : X) (t : Nat) (h : t ≤ bits bound x) :
    let a := run len bound key x t
    a.1 = min (bound x + 1) (2 ^ t) ∧ a.2.Perm (List.range (len x)) ∧
      a.2.Pairwise (Prior (fun i => key x i % (2 ^ t))) := by
  induction t with
  | zero =>
    refine ⟨?_, List.Perm.refl _, ?_⟩
    · simp [run]
    · apply (List.pairwise_lt_range (n := len x)).imp
      intro a b hlt
      simp [Prior, hlt]
      omega
  | succ t ih =>
    obtain ⟨hp, hperm, hs⟩ := ih (Nat.le_of_succ_le h)
    rw [min_eq_right (place_fits bound x h)] at hp
    have hn := hperm.length_eq.trans (List.length_range)
    have he : run len bound key x (t + 1) =
        pass len bound key x (2 ^ t, (run len bound key x t).2) := by
      rw [← hp]
      simp only [run, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [he, pass_eq _ _ _ _ _ _ hn]
    rw [Nat.pow_succ]
    exact ⟨by simp only [Nat.mul_comm 2 (2 ^ t)],
      (split_perm key x _ _).trans hperm, split_sorted key x (2 ^ t) (Nat.pow_pos (by decide)) hs⟩

-- Sketch: Forget the digit-order and place invariants.
theorem order_perm (x : X) : (order len bound key x).Perm (List.range (len x)) :=
  (run_spec len bound key x _ (le_refl _)).2.1

-- Sketch: Every index occurs in the original range. At that index
-- the public digit budget covers the entire key.
theorem order_sorted (x : X) (hk : ∀ i, i < len x → key x i ≤ bound x) :
    (order len bound key x).Pairwise (Prior (key x)) := by
  obtain ⟨_, hp, hs⟩ := run_spec len bound key x _ (le_refl _)
  have he (i : Nat) (hi : i ∈ order len bound key x) :
      key x i % 2 ^ bits bound x = key x i :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt (hk i (List.mem_range.mp (hp.mem_iff.mp hi)))
      Nat.lt_log2_self)
  apply hs.imp_of_mem
  intro a b ha hb hab
  simpa only [Prior, he a ha, he b hb] using hab

end Engine.Library.Radix
