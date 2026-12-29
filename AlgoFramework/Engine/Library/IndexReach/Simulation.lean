import Engine.Library.IndexReach.Relation
import Engine.Library.FrontierCorrect

/-!
# Bounded pointer traversal simulates the verified frontier

A nonempty suffix starts at the edge named by the current pointer.
Discovery marks the same destination and saves its full row. A null
pointer corresponds to an exhausted row, so both traversals pop.
-/

namespace Engine.Library.IndexReach.Network

open Engine.Library Frontier PartialMap

variable (g : Network)

-- Sketch: Split on exhaustion. For an enabled edge the two freshness
-- tests agree. Advancing retains the linked suffix, and a fresh
-- vertex supplies a valid new frame at offset zero.
theorem visit_rel (hg : g.Valid) {ms : List Nat} {t : Table Nat}
    {p u j : Nat} {ps : List Nat} {fs : List Frame}
    (hm : Marks g.n ms t) (hf : g.FrameOK p (u, j))
    (hr : List.Forall₂ g.FrameOK ps fs) :
    g.Rel (g.visit g.build ms p ps)
      (Frontier.visit g.rows g.dest g.use t u j fs) := by
  obtain ⟨hu, hp⟩ := hf
  change Follows g.build.2 p ((row g.rows u).drop j) at hp
  by_cases hj : j < (row g.rows u).length
  · rw [List.drop_eq_getElem_cons hj, Follows] at hp
    obtain ⟨rfl, htail⟩ := hp
    let i := (row g.rows u)[j]
    have hv : g.dest i < g.n := by
      have hi : i ∈ row g.rows u := List.getElem_mem hj
      rw [g.row_eq _ hu, g.mem_outgoing] at hi
      exact hg.dest i hi.1
    have hmore : g.FrameOK (g.build.2.getD i 0) (u, j+1) := ⟨hu, htail⟩
    simp only [visit, Frontier.visit, hj, Nat.succ_ne_zero, Nat.add_sub_cancel,
      List.getElem?_eq_getElem hj, Option.getD_some, ↓reduceIte, hm.test]
    split
    · refine ⟨hm.set _ hv _, .cons ?_ (.cons hmore hr)⟩
      exact ⟨hv, g.follows_row _ hv⟩
    · exact ⟨hm, .cons hmore hr⟩
  · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hj), Follows] at hp
    subst p
    simp only [visit, Frontier.visit, hj, ↓reduceIte]
    exact ⟨hm, hr⟩

-- Sketch: Paired lists are simultaneously empty or have a related
-- pair of top frames. The nonempty case uses visit_rel.
theorem advance_rel (hg : g.Valid) {z : View} {w : Frontier.State Nat}
    (h : g.Rel z w) :
    g.Rel (g.advanceView g.build z)
      (Frontier.advance g.rows g.dest g.use w) := by
  rcases z with ⟨ms, ps⟩
  rcases w with ⟨t, fs⟩
  obtain ⟨hm, hs⟩ := h
  change List.Forall₂ g.FrameOK ps fs at hs
  cases hs with
  | nil => exact ⟨hm, .nil⟩
  | @cons p f ps fs hf hr =>
    rcases f with ⟨u, j⟩
    exact g.visit_rel hg hm hf hr

end Engine.Library.IndexReach.Network
