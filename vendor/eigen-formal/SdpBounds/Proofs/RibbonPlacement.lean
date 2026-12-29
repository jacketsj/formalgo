import SdpBounds.Proofs.RotationCycles
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Placing ribbon intervals on the vertex squares

The darts at a vertex are listed in rotation order by `RotationCycles`.
This file places their positive-width half-open intervals consecutively on
`[0,1)`.  It proves containment and pairwise disjointness from the
fractional-matching width bound.  These are the exact metric facts needed
when the edge bands are glued to a side of each unit square.
-/

open scoped BigOperators

namespace SdpBounds
namespace RibbonPlacement

open Multigraph
open RotationCycles

variable {G : Multigraph}

/-- Darts preceding `d` in the chosen linear representative of the cyclic
order at `v`. -/
noncomputable def precedingDarts
    (R : G.RotationSystem) (v : G.Vertex) (d : G.Dart) :
    Finset G.Dart :=
  (dartsAt G v).filter fun x =>
    (cyclicDarts R v).idxOf x < (cyclicDarts R v).idxOf d

/-- The left endpoint of the interval reserved for dart `d`. -/
noncomputable def intervalStart
    (B : RibbonBlueprint G) (d : G.Dart) : ℝ :=
  ∑ x ∈ precedingDarts B.rotationSystem (G.dartVertex d) d,
    B.dartWidth x

/-- The half-open interval assigned to a dart. -/
noncomputable def dartInterval
    (B : RibbonBlueprint G) (d : G.Dart) : Set ℝ :=
  Set.Ico (intervalStart B d) (intervalStart B d + B.dartWidth d)

theorem sum_dartsAt_width
    (B : RibbonBlueprint G) (v : G.Vertex) :
    (∑ d ∈ dartsAt G v, B.dartWidth d) =
      G.weightedDegree B.width v := by
  classical
  calc
    (∑ d ∈ dartsAt G v, B.dartWidth d) =
        ∑ d : {d : G.Dart // G.dartVertex d = v},
          B.dartWidth d := by
      apply Finset.sum_subtype
      intro d
      simp [dartsAt]
    _ = G.weightedDegree B.width v :=
      B.sum_dartWidth_at_vertex v

theorem precedingDarts_subset
    (R : G.RotationSystem) (v : G.Vertex) (d : G.Dart) :
    precedingDarts R v d ⊆ dartsAt G v := by
  intro x hx
  exact (Finset.mem_filter.mp hx).1

theorem self_not_mem_precedingDarts
    (R : G.RotationSystem) (v : G.Vertex) (d : G.Dart) :
    d ∉ precedingDarts R v d := by
  simp [precedingDarts]

theorem preceding_union_self_subset
    (R : G.RotationSystem) (v : G.Vertex) (d : G.Dart)
    (hd : G.dartVertex d = v) :
    precedingDarts R v d ∪ {d} ⊆ dartsAt G v := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact precedingDarts_subset R v d hx
  · simpa only [Finset.mem_singleton.mp hx, mem_dartsAt]

theorem intervalStart_nonneg
    (B : RibbonBlueprint G) (d : G.Dart) :
    0 ≤ intervalStart B d := by
  unfold intervalStart
  exact Finset.sum_nonneg fun x _ => (B.width_pos x.1).le

/-- The first dart in the chosen linear representative starts at zero. -/
theorem intervalStart_eq_zero_of_idxOf_eq_zero
    (B : RibbonBlueprint G) {v : G.Vertex} {d : G.Dart}
    (hd : G.dartVertex d = v)
    (hidx :
      (cyclicDarts B.rotationSystem v).idxOf d = 0) :
    intervalStart B d = 0 := by
  classical
  unfold intervalStart
  rw [hd]
  unfold precedingDarts
  apply Finset.sum_eq_zero
  intro x hx
  have hlt := (Finset.mem_filter.mp hx).2
  rw [hidx] at hlt
  omega

/-- Consecutive darts in the chosen linear representative receive
consecutive closed intervals: the first endpoint is the second start. -/
theorem interval_end_eq_start_of_idxOf_succ
    (B : RibbonBlueprint G) {v : G.Vertex} {d e : G.Dart}
    (hd : G.dartVertex d = v) (he : G.dartVertex e = v)
    (hidx :
      (cyclicDarts B.rotationSystem v).idxOf e =
        (cyclicDarts B.rotationSystem v).idxOf d + 1) :
    intervalStart B d + B.dartWidth d = intervalStart B e := by
  classical
  have hdmem : d ∈ cyclicDarts B.rotationSystem v :=
    (mem_cyclicDarts_iff B.rotationSystem v d).mpr hd
  have hsets :
      precedingDarts B.rotationSystem v e =
        precedingDarts B.rotationSystem v d ∪ {d} := by
    ext x
    simp only [precedingDarts, Finset.mem_filter,
      Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hxv, hxe⟩
      have hle :
          (cyclicDarts B.rotationSystem v).idxOf x ≤
            (cyclicDarts B.rotationSystem v).idxOf d := by
        omega
      rcases hle.eq_or_lt with heq | hlt
      · exact Or.inr
          ((List.idxOf_inj
            ((mem_cyclicDarts_iff
              B.rotationSystem v x).mpr
              ((mem_dartsAt v x).mp hxv))).mp heq)
      · exact Or.inl ⟨hxv, hlt⟩
    · rintro (hx | hxd)
      · exact ⟨hx.1, by omega⟩
      · subst x
        exact ⟨(mem_dartsAt v d).mpr hd, by omega⟩
  have hdisj :
      Disjoint (precedingDarts B.rotationSystem v d) {d} := by
    rw [Finset.disjoint_singleton_right]
    exact self_not_mem_precedingDarts B.rotationSystem v d
  unfold intervalStart
  rw [hd, he]
  rw [hsets, Finset.sum_union hdisj, Finset.sum_singleton]

/-- Every reserved interval lies in `[0,1]`. -/
theorem interval_end_le_one
    (B : RibbonBlueprint G) (d : G.Dart) :
    intervalStart B d + B.dartWidth d ≤ 1 := by
  classical
  let v : G.Vertex := G.dartVertex d
  let s : Finset G.Dart :=
    precedingDarts B.rotationSystem v d
  have hd : G.dartVertex d = v := rfl
  have hdisj : Disjoint s {d} := by
    rw [Finset.disjoint_singleton_right]
    exact self_not_mem_precedingDarts B.rotationSystem v d
  have hsubset : s ∪ {d} ⊆ dartsAt G v :=
    preceding_union_self_subset B.rotationSystem v d hd
  have hsum :
      (∑ x ∈ s ∪ {d}, B.dartWidth x) ≤
        ∑ x ∈ dartsAt G v, B.dartWidth x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro x _ _
    exact (B.width_pos x.1).le
  calc
    intervalStart B d + B.dartWidth d =
        ∑ x ∈ s ∪ {d}, B.dartWidth x := by
      rw [Finset.sum_union hdisj, Finset.sum_singleton]
      rfl
    _ ≤ ∑ x ∈ dartsAt G v, B.dartWidth x := hsum
    _ = G.weightedDegree B.width v := sum_dartsAt_width B v
    _ ≤ 1 := B.widths_fit v

/-- If `d` precedes `e` in the chosen representative, the end of `d`'s
interval is no later than the start of `e`'s interval. -/
theorem interval_end_le_start_of_idxOf_lt
    (B : RibbonBlueprint G) {v : G.Vertex} {d e : G.Dart}
    (hd : G.dartVertex d = v) (he : G.dartVertex e = v)
    (hde :
      (cyclicDarts B.rotationSystem v).idxOf d <
        (cyclicDarts B.rotationSystem v).idxOf e) :
    intervalStart B d + B.dartWidth d ≤ intervalStart B e := by
  classical
  let sd : Finset G.Dart :=
    precedingDarts B.rotationSystem v d
  let se : Finset G.Dart :=
    precedingDarts B.rotationSystem v e
  have hsubset : sd ∪ {d} ⊆ se := by
    intro x hx
    have hxv : G.dartVertex x = v := by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (mem_dartsAt v x).mp
          (precedingDarts_subset B.rotationSystem v d hx)
      · simpa only [Finset.mem_singleton.mp hx] using hd
    apply Finset.mem_filter.mpr
    refine ⟨(mem_dartsAt v x).mpr hxv, ?_⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxd :=
        (Finset.mem_filter.mp hx).2
      exact hxd.trans hde
    · have hxd : x = d := Finset.mem_singleton.mp hx
      simpa only [hxd] using hde
  have hdisj : Disjoint sd {d} := by
    rw [Finset.disjoint_singleton_right]
    exact self_not_mem_precedingDarts B.rotationSystem v d
  have hsum :
      (∑ x ∈ sd ∪ {d}, B.dartWidth x) ≤
        ∑ x ∈ se, B.dartWidth x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro x _ _
    exact (B.width_pos x.1).le
  rw [show intervalStart B d =
      ∑ x ∈ sd, B.dartWidth x by simp [intervalStart, sd, hd],
    show intervalStart B e =
      ∑ x ∈ se, B.dartWidth x by simp [intervalStart, se, he]]
  rw [Finset.sum_union hdisj, Finset.sum_singleton] at hsum
  exact hsum

/-- Distinct darts at one vertex receive disjoint intervals. -/
theorem disjoint_dartInterval
    (B : RibbonBlueprint G) {v : G.Vertex} {d e : G.Dart}
    (hd : G.dartVertex d = v) (he : G.dartVertex e = v)
    (hne : d ≠ e) :
    Disjoint (dartInterval B d) (dartInterval B e) := by
  classical
  have hdm : d ∈ cyclicDarts B.rotationSystem v :=
    (mem_cyclicDarts_iff B.rotationSystem v d).mpr hd
  have hidxne :
      (cyclicDarts B.rotationSystem v).idxOf d ≠
        (cyclicDarts B.rotationSystem v).idxOf e := by
    intro h
    exact hne ((List.idxOf_inj hdm).mp h)
  rcases lt_or_gt_of_ne hidxne with hde | hed
  · have hsep :=
      interval_end_le_start_of_idxOf_lt B hd he hde
    rw [Set.disjoint_left]
    intro x hxd hxe
    exact (not_lt_of_ge (hsep.trans hxe.1)) hxd.2
  · have hsep :=
      interval_end_le_start_of_idxOf_lt B he hd hed
    rw [Set.disjoint_left]
    intro x hxd hxe
    exact (not_lt_of_ge (hsep.trans hxd.1)) hxe.2

end RibbonPlacement
end SdpBounds
