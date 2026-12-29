import Bench.Paths
import Engine.Selection

namespace Workshop.Frontier

open DijkstraTrial Engine.Selection

variable {n : ℕ}

def choose (g : Graph n) (s : State n) : Option (Fin n × ℕ) :=
  chooseMin Prod.snd (Paths.candidates g s)

def update (s : State n) (x : Fin n × ℕ) : State n :=
  settle s x.1 x.2

def result (g : Graph n) (source : Fin n) : State n × ℕ :=
  run (choose g) update rank (initial source)

private theorem walk_candidate {g : Graph n} {source : Fin n} {s : State n}
    (hs : Valid g source s) {k v} (walk : Walk g source k v)
    (hv : v ∈ s.unseen) :
    ∃ x ∈ Paths.candidates g s, x.2 ≤ k := by
  induction walk with
  | start => exact (hs.1 hv).elim
  | @extend d w u v prior edge ih =>
    by_cases hu : u ∈ s.unseen
    · obtain ⟨x, hx, hle⟩ := ih hu
      exact ⟨x, hx, by omega⟩
    · have bound := (hs.2 u hu).2 d prior
      exact ⟨(v, s.dist u + w), Paths.mem_candidates.mpr ⟨hv, u, w, hu, edge, rfl⟩,
        Nat.add_le_add_right bound w⟩

private theorem progress (g : Graph n) (source : Fin n) (s : State n)
    (x : Fin n × ℕ) (hs : Valid g source s) (hx : choose g s = some x) :
    Valid g source (update s x) ∧ rank (update s x) < rank s := by
  rcases x with ⟨v, d⟩
  obtain ⟨hm, hmin⟩ := chooseMin_spec Prod.snd hx
  obtain ⟨hv, u, w, hu, edge, hd⟩ := Paths.mem_candidates.mp hm
  have best : Optimal g source d v := by
    refine ⟨?_, ?_⟩
    · rw [hd]
      exact Walk.extend (hs.2 u hu).1 edge
    · intro k walk
      obtain ⟨y, hy, bound⟩ := walk_candidate hs walk hv
      exact (hmin y hy).trans bound
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    exact hs.1 (Finset.mem_of_mem_erase h)
  · intro j hj
    by_cases eq : j = v
    · simpa [update, settle, eq] using best
    · have old : j ∉ s.unseen := fun h => hj (Finset.mem_erase.mpr ⟨eq, h⟩)
      simpa [update, settle, eq] using hs.2 j old
  · exact Finset.card_erase_lt_of_mem hv

private theorem start_valid (g : Graph n) (source : Fin n) :
    Valid g source (initial source) := by
  constructor
  · simp [initial]
  · intro v hv
    have eq : v = source := by simpa [initial] using hv
    subst v
    exact ⟨Walk.start, fun k _ => Nat.zero_le k⟩

theorem result_spec (g : Graph n) (source : Fin n) :
    (∀ v, Distance g source v (answer (result g source).1 v)) ∧
    (result g source).2 ≤ rank (initial source) := by
  have spec : Valid g source (result g source).1 ∧
      choose g (result g source).1 = none ∧ (result g source).2 ≤ rank (initial source) :=
    run_spec (choose g) update rank (Valid g source) (progress g source)
      (initial source) (start_valid g source)
  obtain ⟨valid, done, count⟩ := spec
  refine ⟨?_, count⟩
  intro v
  by_cases hv : v ∈ (result g source).1.unseen
  · rw [answer, if_pos hv]
    intro k walk
    obtain ⟨x, hx, _⟩ := walk_candidate valid walk hv
    have empty := (chooseMin_eq_none Prod.snd _).mp done
    rw [empty] at hx
    exact List.not_mem_nil hx
  · rw [answer, if_neg hv]
    exact valid.2 v hv

end Workshop.Frontier
