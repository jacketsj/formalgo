import Engine.IncidenceWalk
import Mathlib.Data.Fintype.Card

/-! Removing cycles from finite walks and bounding the length and potential change. -/
namespace Engine.Incidence

variable {V E : Type*} {g : Incidence V E}

/-- A vertex of a walk with distinct vertices begins a suffix walk to its endpoint,
also with distinct vertices. -/
private theorem Walk.simple_suffix {u v w : V} {p : List (Direction E)}
    (hw : g.Walk u p v) (hn : (p.map g.tail ++ [v]).Nodup)
    (hm : w ∈ p.map g.tail ++ [v]) :
    ∃ q, g.Walk w q v ∧ q.Sublist p ∧ (q.map g.tail ++ [v]).Nodup := by
  induction hw with
  | nil u =>
    have he : w = u := List.mem_singleton.mp hm
    subst w
    exact ⟨[], Walk.nil u, List.Sublist.refl [], by simp⟩
  | @cons a p v hw ih =>
    simp only [List.map_cons, List.cons_append, List.mem_cons] at hm
    rcases hm with h | h
    · subst w
      exact ⟨a :: p, Walk.cons a hw, List.Sublist.refl _, hn⟩
    · have hn' : (p.map g.tail ++ [v]).Nodup := (List.nodup_cons.mp
          (show (g.tail a :: (p.map g.tail ++ [v])).Nodup from hn)).2
      obtain ⟨q, hq, hs, hnodup⟩ := ih hn' h
      exact ⟨q, hq, hs.cons a, hnodup⟩

/-- Erasing cycles gives a walk with distinct vertices, using a sublist of the
original directions. The vertex list consists of the step tails and the final vertex. -/
theorem Walk.exists_simple_subwalk {u v : V} {p : List (Direction E)}
    (hw : g.Walk u p v) :
    ∃ q, g.Walk u q v ∧ q.Sublist p ∧ (q.map g.tail ++ [v]).Nodup := by
  classical
  induction hw with
  | nil u =>
    exact ⟨[], Walk.nil u, List.Sublist.refl [], by simp⟩
  | @cons a p v hw ih =>
    obtain ⟨q, hq, hs, hn⟩ := ih
    by_cases hm : g.tail a ∈ q.map g.tail ++ [v]
    · obtain ⟨r, hr, hrs, hrn⟩ := hq.simple_suffix hn hm
      exact ⟨r, hr, (hrs.trans hs).cons a, hrn⟩
    · exact ⟨a :: q, Walk.cons a hq, hs.cons_cons a, by
        simpa only [List.map_cons, List.cons_append, List.nodup_cons] using And.intro hm hn⟩

/-- A walk whose steps are all enabled can be shortened to an enabled walk
using fewer steps than there are vertices. This includes a walk back to its own start. -/
theorem Walk.exists_short_enabled [Fintype V] {enabled : Direction E → Prop}
    {u v : V} {p : List (Direction E)}
    (hw : g.Walk u p v) (he : ∀ a ∈ p, enabled a) :
    ∃ q, g.Walk u q v ∧ (∀ a ∈ q, enabled a) ∧
      q.length ≤ p.length ∧ q.length < Fintype.card V := by
  obtain ⟨q, hq, hs, hn⟩ := hw.exists_simple_subwalk
  have hc := hn.length_le_card
  simp only [List.length_append, List.length_map, List.length_singleton] at hc
  exact ⟨q, hq, fun a ha => he a (hs.subset ha), hs.length_le, by omega⟩

/-- Every shortest enabled walk uses strictly fewer steps than there are vertices. -/
theorem Walk.shortest_length_lt_card [Fintype V] {enabled : Direction E → Prop}
    {u v : V} {p : List (Direction E)}
    (hw : g.Walk u p v) (he : ∀ a ∈ p, enabled a)
    (hmin : ∀ q, g.Walk u q v → (∀ a ∈ q, enabled a) → p.length ≤ q.length) :
    p.length < Fintype.card V := by
  obtain ⟨q, hq, hqe, _, hc⟩ := hw.exists_short_enabled he
  exact lt_of_le_of_lt (hmin q hq hqe) hc

/-- If a potential increases by at most one along every enabled direction,
the existence of an enabled walk bounds its increase by the vertex count minus one. -/
theorem Walk.potential_le_card [Fintype V] {enabled : Direction E → Prop}
    {u v : V} {p : List (Direction E)}
    (hw : g.Walk u p v) (he : ∀ a ∈ p, enabled a)
    (f : V → Nat) (hf : ∀ a, enabled a → f (g.head a) ≤ f (g.tail a) + 1) :
    f v ≤ f u + (Fintype.card V - 1) := by
  obtain ⟨q, hq, hqe, _, hc⟩ := hw.exists_short_enabled he
  have h := Walk.potential_le g hq f (fun a ha => hf a (hqe a ha))
  omega

end Engine.Incidence
