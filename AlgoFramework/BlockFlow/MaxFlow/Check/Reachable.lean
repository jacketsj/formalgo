import BlockFlow.MaxFlow.Check.Directions

/-!
# Correspondence of residual searches

A step on either virtual arc has exactly the public capacity or
reverse-flow condition. Paths include the empty path at the source.
-/

namespace BlockFlow.MaxFlow.Check

open Engine.Library.IndexReach

variable (P : Input) (y : Nat × List Nat)

-- Sketch: Split the key into its forward or backward copy, expose
-- the two finite labels, then apply the matching disjunct.
theorem edge_of_record (i : Nat) (hi : i < (net P y).m) (live : (net P y).use i = true) :
    ∃ u v : Fin P.n, (net P y).tail i = u.val ∧ (net P y).dest i = v.val ∧
      P.ResidualAdj (flow P y) u v := by
  rcases record_cases P y hi with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · obtain ⟨ht, hd, hu⟩ := forward P y e
    exact ⟨_, _, ht, hd, e, .inl ⟨rfl, rfl, hu.mp live⟩⟩
  · obtain ⟨ht, hd, hu⟩ := backward P y e
    exact ⟨_, _, ht, hd, e, .inr ⟨rfl, rfl, hu.mp live⟩⟩

-- Sketch: Every record sequence from the source lifts to a path
-- whose endpoint has the same natural label.
theorem path_of_reached {i : Nat} (h : (net P y).Reached i) :
    ∃ v : Fin P.n, i = v.val ∧ v ∈ P.residualCut (flow P y) := by
  induction h with
  | root => exact ⟨P.s, rfl, P.mem_residualCut.mpr .refl⟩
  | step j hj live _ ih =>
    obtain ⟨u, v, hu, hv, hadj⟩ := edge_of_record P y j hj live
    obtain ⟨w, hw, hm⟩ := ih
    have : w = u := Fin.ext (hw.symm.trans hu)
    subst w
    exact ⟨v, hv, P.mem_residualCut.mpr ((P.mem_residualCut.mp hm).tail hadj)⟩

-- Sketch: Replace each residual edge by its public array position.
theorem reached_of_path {v : Fin P.n} (h : v ∈ P.residualCut (flow P y)) :
    (net P y).Reached v.val := by
  have hsize : (net P y).m = 2 * P.m := by simp [net, residual, graph]
  rw [P.mem_residualCut] at h
  induction h with
  | refl => exact .root
  | tail _ hadj ih =>
    rcases hadj with ⟨e, (⟨rfl, rfl, hp⟩ | ⟨rfl, rfl, hp⟩)⟩
    · obtain ⟨ht, hd, hu⟩ := forward P y e
      rw [← hd]
      exact .step e.val (by omega) (hu.mpr hp) (ht.symm ▸ ih)
    · obtain ⟨ht, hd, hu⟩ := backward P y e
      rw [← hd]
      exact .step (P.m + e.val) (by omega) (hu.mpr hp) (ht.symm ▸ ih)

-- Sketch: Apply the generic marking theorem, then both path translations.
theorem mark_iff (v : Fin P.n) :
    (net P y).explore.getD v.val 0 ≠ 0 ↔ v ∈ P.residualCut (flow P y) := by
  rw [((net P y).explore_spec (net_valid P y)).2]
  refine ⟨fun h => ?_, reached_of_path P y⟩
  obtain ⟨w, he, hm⟩ := path_of_reached P y h
  exact (Fin.ext he : v = w).symm ▸ hm

end BlockFlow.MaxFlow.Check
