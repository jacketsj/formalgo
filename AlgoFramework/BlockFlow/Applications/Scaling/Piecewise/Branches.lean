import Mathlib

/-! # Finite branch changes of a convex scalar argument

The set where a convex scalar argument is at most one is an
interval inside the given positive segment. Only its two
endpoints can obstruct a neighborhood in which the same
clipping branch holds.
-/
namespace BlockFlow.Applications.Scaling.Piecewise

open Set Filter
open scoped Topology

-- Sketch: When u(t)>1, continuity gives the upper branch on a
-- neighborhood. When u(t)≤1 and t is strictly between the
-- infimum and supremum of the sublevel set, two sublevel points
-- surround t and convexity fills their interval.
theorem branch_pieces {u : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn u (Icc a b)) (hv : ConvexOn ℝ (Icc a b) u) :
    ∃ bad : Finset ℝ, ∀ t ∈ Ioo a b, t ∉ bad →
      (∀ᶠ s in 𝓝 t, u s ≤ 1) ∨ (∀ᶠ s in 𝓝 t, 1 < u s) := by
  classical
  let S := {t ∈ Icc a b | u t ≤ 1}
  have hconv : Convex ℝ S := hv.convex_le 1
  have hbelow : BddBelow S := ⟨a,fun _ ht => ht.1.1⟩
  have habove : BddAbove S := ⟨b,fun _ ht => ht.1.2⟩
  refine ⟨{sInf S,sSup S},fun t ht htb => ?_⟩
  by_cases hvalue : u t ≤ 1
  · have htS : t ∈ S := ⟨⟨ht.1.le,ht.2.le⟩,hvalue⟩
    have hne : S.Nonempty := ⟨t,htS⟩
    have hleft : sInf S < t := lt_of_le_of_ne (csInf_le hbelow htS)
      (fun he => htb (by simp [he.symm]))
    have hright : t < sSup S := lt_of_le_of_ne (le_csSup habove htS)
      (fun he => htb (by simp [he]))
    obtain ⟨l,hl,hlt⟩ := exists_lt_of_csInf_lt hne hleft
    obtain ⟨r,hr,htr⟩ := exists_lt_of_lt_csSup hne hright
    left
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo l r from ⟨hlt,htr⟩)] with s hs
    exact (hconv.ordConnected.out hl hr ⟨hs.1.le,hs.2.le⟩).2
  · right
    have hct : ContinuousAt u t :=
      (hc t ⟨ht.1.le,ht.2.le⟩).continuousAt (Icc_mem_nhds ht.1 ht.2)
    exact continuousAt_const.eventually_lt hct (lt_of_not_ge hvalue)

end BlockFlow.Applications.Scaling.Piecewise
