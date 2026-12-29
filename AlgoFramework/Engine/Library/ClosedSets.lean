import Engine.Library.Transport
import Engine.Library.WalkBound

/-! Cut accounting and positive-slack reachability for bounded edge quantities. -/

open scoped BigOperators

namespace Engine.Incidence

variable {V E : Type*} [DecidableEq V] [Fintype E]
variable {g : Incidence V E} {cap x : E → Nat}

/-- A subset closed under all directions with positive available change
has net quantity equal to its outgoing capacity. No conservation hypothesis
at individual vertices is needed. -/
theorem sum_net_eq_crossing_of_closed (S : Finset V)
    (hb : ∀ e, x e ≤ cap e)
    (hc : ∀ a, g.tail a ∈ S → 0 < slack cap x a → g.head a ∈ S) :
    ∑ i ∈ S, g.net (fun e => (x e : Int)) i = g.crossing cap S := by
  unfold crossing
  apply (g.sum_net_eq_crossing_iff S (fun e => (x e : Int))
    (fun e => (cap e : Int)) (fun _ => Int.natCast_nonneg _)
    (fun e => by exact_mod_cast hb e)).2
  constructor
  · intro e hsrc hdst
    have hzero : slack cap x (e, true) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hp
      exact hdst (hc (e, true) (by simpa [tail]) hp)
    have hbe := hb e
    simp [slack] at hzero
    have he : x e = cap e := by omega
    exact_mod_cast he
  · intro e hsrc hdst
    have hzero : slack cap x (e, false) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hp
      exact hsrc (hc (e, false) (by simpa [tail]) hp)
    simpa [slack] using hzero

theorem crossing_nonneg (g : Incidence V E) (cap : E → Nat) (S : Finset V) :
    0 ≤ g.crossing cap S := by
  unfold crossing
  exact Finset.sum_nonneg (fun e _ => Int.natCast_nonneg _)

theorem sum_net_nonneg_of_closed (S : Finset V)
    (hb : ∀ e, x e ≤ cap e)
    (hc : ∀ a, g.tail a ∈ S → 0 < slack cap x a → g.head a ∈ S) :
    0 ≤ ∑ i ∈ S, g.net (fun e => (x e : Int)) i := by
  rw [sum_net_eq_crossing_of_closed S hb hc]
  exact g.crossing_nonneg cap S

/-- A closed subset containing a vertex of strictly negative net quantity
also contains one of strictly positive net quantity. -/
theorem exists_pos_net_of_neg_of_closed (S : Finset V)
    (hb : ∀ e, x e ≤ cap e)
    (hc : ∀ a, g.tail a ∈ S → 0 < slack cap x a → g.head a ∈ S)
    {u : V} (hu : u ∈ S) (hn : g.net (fun e => (x e : Int)) u < 0) :
    ∃ v ∈ S, 0 < g.net (fun e => (x e : Int)) v := by
  by_contra h
  push Not at h
  have hsum := g.sum_net_nonneg_of_closed S hb hc
  have hlt : ∑ i ∈ S, g.net (fun e => (x e : Int)) i < ∑ _i ∈ S, (0 : Int) :=
    Finset.sum_lt_sum h ⟨u, hu, hn⟩
  exact (not_lt_of_ge hsum) (by simpa using hlt)

omit [DecidableEq V] [Fintype E] in
/-- Extend a walk by one direction leaving its endpoint. -/
private theorem Walk.append_direction {u v : V} {p : List (Direction E)}
    (hw : g.Walk u p v) (a : Direction E) (ha : g.tail a = v) :
    g.Walk u (p ++ [a]) (g.head a) := by
  induction hw with
  | nil u =>
    simpa [← ha] using (Walk.cons a (Walk.nil (g.head a)) : g.Walk (g.tail a) [a] (g.head a))
  | cons b hw ih => exact Walk.cons b (ih ha)

/-- From a vertex of negative net quantity, a walk using only positive-slack
directions reaches a vertex of positive net quantity in fewer steps than
there are vertices. -/
theorem exists_short_slack_walk_to_pos_net [Fintype V] {u : V}
    (hb : ∀ e, x e ≤ cap e)
    (hn : g.net (fun e => (x e : Int)) u < 0) :
    ∃ v p, g.Walk u p v ∧ (∀ a ∈ p, 0 < slack cap x a) ∧
      0 < g.net (fun e => (x e : Int)) v ∧ p.length < Fintype.card V := by
  classical
  let S : Finset V := Finset.univ.filter
    (fun v => ∃ p, g.Walk u p v ∧ ∀ a ∈ p, 0 < slack cap x a)
  have hmem (v : V) : v ∈ S ↔ ∃ p, g.Walk u p v ∧ ∀ a ∈ p, 0 < slack cap x a := by
    simp [S]
  have hu : u ∈ S := (hmem u).2 ⟨[], Walk.nil u, by simp⟩
  have hc (a : Direction E) (ht : g.tail a ∈ S) (ha : 0 < slack cap x a) :
      g.head a ∈ S := by
    obtain ⟨p, hw, he⟩ := (hmem (g.tail a)).1 ht
    refine (hmem (g.head a)).2 ⟨p ++ [a], hw.append_direction a rfl, ?_⟩
    intro b hm
    rcases List.mem_append.mp hm with hm | hm
    · exact he b hm
    · have hba : b = a := List.mem_singleton.mp hm
      simpa [hba] using ha
  obtain ⟨v, hv, hp⟩ := g.exists_pos_net_of_neg_of_closed S hb hc hu hn
  obtain ⟨p, hw, he⟩ := (hmem v).1 hv
  obtain ⟨q, hq, hqe, _, hlen⟩ := hw.exists_short_enabled he
  exact ⟨v, q, hq, hqe, hp, hlen⟩

end Engine.Incidence
