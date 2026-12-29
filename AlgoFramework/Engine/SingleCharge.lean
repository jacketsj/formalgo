import Engine.PathBudget
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-! A resource with persistent completion status may pay for work only
once. An edge may charge several distinct newly completed resources. -/
namespace Engine

open scoped BigOperators

/-- The designated resources which become complete across an edge. -/
noncomputable def newlyFinished {K : Type*} (keys : Finset K) (before after : K → Prop) :
    Finset K := by
  classical
  exact keys.filter (fun k => ¬ before k ∧ after k)

@[simp] theorem mem_newlyFinished {K : Type*} {keys : Finset K} {before after : K → Prop}
    {k : K} : k ∈ newlyFinished keys before after ↔ k ∈ keys ∧ ¬ before k ∧ after k := by
  classical
  simp [newlyFinished]

namespace Dynamics.Tracks

variable {I S O K : Type*} {d : Dynamics S O} {init : I → S}
  {P : I → Nat → S → Prop} {tracked : S → S → Nat}

/-- Bill any distinct subset of newly completed resources at each step.
The uncompleted resources form a potential paying for every charged edge. -/
theorem singleCharge (h : d.Tracks init P tracked) (keys : I → Finset K)
    (done : I → S → K → Prop) (w : I → K → Nat) (fee : S → S → Nat)
    (persist : ∀ i n s t, P i n s → d.step s t → ∀ k ∈ keys i,
      done i s k → done i t k)
    (pay : ∀ i n s t, P i n s → d.step s t → ∃ paid : Finset K,
      paid ⊆ keys i ∧ (∀ k ∈ paid, ¬ done i s k ∧ done i t k) ∧
        fee s t ≤ ∑ k ∈ paid, w i k) :
    d.Budget init fee (fun i => ∑ k ∈ keys i, w i k) := by
  classical
  let remaining := fun i s => (keys i).filter (fun k => ¬ done i s k)
  have bound := h.budget fee (fun i s => ∑ k ∈ remaining i s, w i k) (by
    intro i n s t hs move
    obtain ⟨paid, subset, fresh, cost⟩ := pay i n s t hs move
    have hd : Disjoint paid (remaining i t) := by
      rw [Finset.disjoint_left]
      intro k hp ht
      exact (Finset.mem_filter.mp ht).2 (fresh k hp).2
    have hu : paid ∪ remaining i t ⊆ remaining i s := by
      intro k hk
      rcases Finset.mem_union.mp hk with hp | ht
      · exact Finset.mem_filter.mpr ⟨subset hp, (fresh k hp).1⟩
      · obtain ⟨hm, hn⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨hm, fun hd => hn (persist i n s t hs move k hm hd)⟩
    have hsum := Finset.sum_le_sum_of_subset (f := w i) hu
    rw [Finset.sum_union hd] at hsum
    exact Nat.le_trans (Nat.add_le_add_right cost _) hsum)
  exact bound.weaken (fun i => Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

/-- Charge any amount up to the total weight of all newly completed
resources on the edge. -/
theorem singleChargeNew (h : d.Tracks init P tracked) (keys : I → Finset K)
    (done : I → S → K → Prop) (w : I → K → Nat) (fee : S → S → Nat)
    (persist : ∀ i n s t, P i n s → d.step s t → ∀ k ∈ keys i,
      done i s k → done i t k)
    (pay : ∀ i n s t, P i n s → d.step s t →
      fee s t ≤ ∑ k ∈ newlyFinished (keys i) (done i s) (done i t), w i k) :
    d.Budget init fee (fun i => ∑ k ∈ keys i, w i k) := by
  apply h.singleCharge keys done w fee persist
  intro i n s t hs move
  exact ⟨newlyFinished (keys i) (done i s) (done i t),
    fun _ hk => (mem_newlyFinished.mp hk).1,
    fun _ hk => (mem_newlyFinished.mp hk).2, pay i n s t hs move⟩

/-- On every positively charged edge, exhibit one resource newly
completed there whose weight covers the entire fee. -/
theorem singleChargeOne (h : d.Tracks init P tracked) (keys : I → Finset K)
    (done : I → S → K → Prop) (w : I → K → Nat) (fee : S → S → Nat)
    (persist : ∀ i n s t, P i n s → d.step s t → ∀ k ∈ keys i,
      done i s k → done i t k)
    (pay : ∀ i n s t, P i n s → d.step s t → fee s t ≠ 0 →
      ∃ k ∈ keys i, ¬ done i s k ∧ done i t k ∧ fee s t ≤ w i k) :
    d.Budget init fee (fun i => ∑ k ∈ keys i, w i k) := by
  classical
  apply h.singleCharge keys done w fee persist
  intro i n s t hs move
  by_cases hz : fee s t = 0
  · exact ⟨∅, Finset.empty_subset _, by simp, by simp [hz]⟩
  · obtain ⟨k, hk, hbefore, hafter, hfee⟩ := pay i n s t hs move hz
    refine ⟨{k}, Finset.singleton_subset_iff.mpr hk, ?_, by simpa using hfee⟩
    intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact ⟨hbefore, hafter⟩

/-- Unit fees paid by newly completed resources are bounded by the
number of available resources. -/
theorem singleChargeUnit (h : d.Tracks init P tracked) (keys : I → Finset K)
    (done : I → S → K → Prop) (fee : S → S → Nat)
    (persist : ∀ i n s t, P i n s → d.step s t → ∀ k ∈ keys i,
      done i s k → done i t k)
    (pay : ∀ i n s t, P i n s → d.step s t → fee s t ≠ 0 →
      ∃ k ∈ keys i, ¬ done i s k ∧ done i t k ∧ fee s t ≤ 1) :
    d.Budget init fee (fun i => (keys i).card) := by
  simpa using h.singleChargeOne keys done (fun _ _ => 1) fee persist pay

end Dynamics.Tracks
end Engine
