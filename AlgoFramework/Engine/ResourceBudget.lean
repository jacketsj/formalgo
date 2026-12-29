import Engine.Orbit
import Engine.ListWork

/-! Persistent resources can fund an operation once, in addition to
the credit already held by the evolving state. -/
namespace Engine.Dynamics.Tracks

open scoped BigOperators

variable {I S O K A : Type*} {d : Dynamics S O} {init : I → S}
  {P : I → Nat → S → Prop} {tracked : S → S → Nat}

/-- Each step pays from stored credit alone or also charges one resource
which finishes on that step. Finished resources stay finished. -/
theorem payOnce (h : d.Tracks init P tracked) (keys : I → Finset K)
    (done : I → S → K → Prop) (value : I → K → Nat) (credit : I → S → Nat)
    (cost : S → S → Nat)
    (keep : ∀ i n s t, P i n s → d.step s t → ∀ k ∈ keys i, done i s k → done i t k)
    (pay : ∀ i n s t, P i n s → d.step s t →
      cost s t + credit i t ≤ credit i s ∨
      ∃ k ∈ keys i, ¬ done i s k ∧ done i t k ∧ cost s t + credit i t ≤ value i k + credit i s) :
    d.Budget init cost (fun i => (∑ k ∈ keys i, value i k) + credit i (init i)) := by
  classical
  let remaining := fun i s => (keys i).filter (fun k => ¬ done i s k)
  have budget := h.budget cost (fun i s => (∑ k ∈ remaining i s, value i k) + credit i s) (by
    intro i n s t hs move
    have subset : remaining i t ⊆ remaining i s := by
      intro k hk
      obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hm, fun hd => hn (keep i n s t hs move k hm hd)⟩
    rcases pay i n s t hs move with hc | ⟨k, hk, hbefore, hafter, hc⟩
    · have hsum := Finset.sum_le_sum_of_subset (f := value i) subset
      omega
    · have hm : k ∈ remaining i s := Finset.mem_filter.mpr ⟨hk, hbefore⟩
      have hn : k ∉ remaining i t := fun he => (Finset.mem_filter.mp he).2 hafter
      have hsum := Finset.sum_le_sum_of_subset (f := value i)
        (Finset.insert_subset_iff.mpr ⟨hm, subset⟩)
      rw [Finset.sum_insert hn] at hsum
      omega)
  exact budget.weaken (fun i => Nat.add_le_add_right
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) _)

private theorem sum_items (xs : List A) (w : A → Nat) :
    (∑ k ∈ Finset.range xs.length, if hk : k < xs.length then w (xs[k]'hk) else 0) =
      (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    change (∑ k ∈ Finset.range (xs.length + 1),
      if hk : k < (a :: xs).length then w ((a :: xs)[k]'hk) else 0) = _
    rw [Finset.sum_range_succ']
    simp only [List.getElem_cons_zero, List.map_cons, List.sum_cons]
    rw [Nat.add_comm, ← ih]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hi := Finset.mem_range.mp hk
    simp [hi]

/-- Use list positions as resources, with each position's value determined
by its original item. The local proof needs only the item's valid index. -/
theorem payItems (h : d.Tracks init P tracked) (data : I → List A)
    (done : I → S → Nat → Prop) (w : A → Nat) (credit : I → S → Nat) (cost : S → S → Nat)
    (keep : ∀ i n s t, P i n s → d.step s t → ∀ k < (data i).length, done i s k → done i t k)
    (pay : ∀ i n s t, P i n s → d.step s t →
      cost s t + credit i t ≤ credit i s ∨
      ∃ k, ∃ hk : k < (data i).length, ¬ done i s k ∧ done i t k ∧
        cost s t + credit i t ≤ w ((data i)[k]'hk) + credit i s) :
    d.Budget init cost (fun i => ((data i).map w).sum + credit i (init i)) := by
  let value := fun i k => if hk : k < (data i).length then w ((data i)[k]'hk) else 0
  refine (h.payOnce (fun i => Finset.range (data i).length) done value credit cost
    (fun i n s t hs move k hk => keep i n s t hs move k (Finset.mem_range.mp hk)) ?_).weaken ?_
  · intro i n s t hs move
    rcases pay i n s t hs move with hc | ⟨k, hk, hbefore, hafter, hc⟩
    · exact Or.inl hc
    · exact Or.inr ⟨k, Finset.mem_range.mpr hk, hbefore, hafter,
        by simpa only [value, dif_pos hk] using hc⟩
  · intro i
    simpa only [value, sum_items] using le_rfl

end Engine.Dynamics.Tracks

namespace Engine.ListWork

/-- The total affine charge on a sequence of lists depends only on
their flattened length and list count. -/
theorem affineFlatten {A : Type*} (xs : List (List A)) (a b : Nat) :
    (xs.map (fun ys => a * ys.length + b)).sum = a * xs.flatten.length + b * xs.length := by
  rw [add, scale, flatten, constant]

end Engine.ListWork
