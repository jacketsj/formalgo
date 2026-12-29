import Engine.Library.LevelWalk
import Engine.Library.ReducedCosts

/-! Decompositions of incidence walks and finite distance labels from level tables. -/

namespace Engine.Incidence

variable {V E : Type*} {g : Incidence V E}

namespace Walk

theorem nil_iff {u v : V} : g.Walk u [] v ↔ u = v := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Walk.nil u

theorem cons_iff {u v : V} {a : Direction E} {p : List (Direction E)} :
    g.Walk u (a :: p) v ↔ u = g.tail a ∧ g.Walk (g.head a) p v := by
  constructor
  · intro h
    cases h with
    | cons a h => exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact Walk.cons a h

/-- Decompose a walk at its last direction. -/
theorem append_singleton_iff {u v : V} {a : Direction E} {p : List (Direction E)} :
    g.Walk u (p ++ [a]) v ↔ g.Walk u p (g.tail a) ∧ g.head a = v := by
  induction p generalizing u with
  | nil => simp [nil_iff, cons_iff]
  | cons b p ih =>
    simp only [List.cons_append, cons_iff, ih]
    tauto

/-- Extend a walk by a direction whose tail is its endpoint. -/
theorem snoc {u v : V} {p : List (Direction E)}
    (hw : g.Walk u p v) (a : Direction E) (ht : g.tail a = v) :
    g.Walk u (p ++ [a]) (g.head a) :=
  append_singleton_iff.mpr ⟨ht.symm ▸ hw, rfl⟩

/-- A walk between distinct vertices contains a direction leaving its start. -/
theorem exists_step {u v : V} {p : List (Direction E)}
    (hw : g.Walk u p v) (hne : u ≠ v) :
    ∃ a ∈ p, g.tail a = u := by
  cases p with
  | nil => exact (hne (nil_iff.mp hw)).elim
  | cons a p => exact ⟨a, List.mem_cons_self, (cons_iff.mp hw).1.symm⟩

end Walk

end Engine.Incidence

namespace Engine.Library.Frontier.LevelSearch

open Engine PartialMap

variable {V E : Type} [Fintype V]
    {g : Incidence V E} {key : V → Nat} {enabled : Incidence.Direction E → Prop}
    {s : V} {m : Levels.Table} {n : Nat}

/-- A total distance label from a level table, with unreachable vertices
assigned the vertex count. -/
def distance (key : V → Nat) (m : Levels.Table) (v : V) : Nat :=
  (cells m (key v)).getD (Fintype.card V)

theorem distance_of_some {v : V} {d : Nat}
    (hv : cells m (key v) = some d) : distance key m v = d := by
  simp [distance, hv]

theorem distance_of_none {v : V}
    (hv : cells m (key v) = none) : distance key m v = Fintype.card V := by
  simp [distance, hv]

theorem distance_root (h : LevelSearch g key enabled s m n) :
    distance key m s = 0 :=
  distance_of_some h.root

theorem distance_le_card (h : LevelSearch g key enabled s m n) (v : V) :
    distance key m v ≤ Fintype.card V := by
  cases hv : cells m (key v) with
  | none => rw [distance_of_none hv]
  | some d => rw [distance_of_some hv]; exact (h.lt_card hv).le

/-- Values strictly below the vertex count are exactly the reachable vertices. -/
theorem distance_lt_card_iff (h : LevelSearch g key enabled s m n) (v : V) :
    distance key m v < Fintype.card V ↔
      ∃ p, g.Walk s p v ∧ ∀ a ∈ p, enabled a := by
  rw [← h.reachable_iff v]
  cases hv : cells m (key v) with
  | none => simp [distance_of_none hv]
  | some d => simp [distance_of_some hv, h.lt_card hv]

/-- Total distance labels satisfy the unit bounds on every enabled direction. -/
theorem distance_bounds (h : LevelSearch g key enabled s m n) :
    g.DistanceBounds enabled (distance key m) := by
  intro a ha
  change distance key m (g.head a) ≤ distance key m (g.tail a) + 1
  cases ht : cells m (key (g.tail a)) with
  | none =>
    rw [distance_of_none ht]
    exact (h.distance_le_card _).trans (Nat.le_succ _)
  | some d =>
    obtain ⟨k, hk, hle⟩ := h.closed a d ht ha
    rw [distance_of_some ht, distance_of_some hk]
    exact hle

/-- Every enabled walk from the source has length at least the distance label. -/
theorem distance_le_length (h : LevelSearch g key enabled s m n) {v : V}
    {p : List (Incidence.Direction E)} (hp : g.Walk s p v)
    (he : ∀ a ∈ p, enabled a) : distance key m v ≤ p.length := by
  obtain ⟨d, hd, hle⟩ := h.reachable hp he
  rw [distance_of_some hd]
  exact hle

/-- A present level has an attaining walk whose every direction is tight. -/
theorem distance_attained (h : LevelSearch g key enabled s m n)
    {v : V} {d : Nat} (hv : cells m (key v) = some d) :
    ∃ p, g.Walk s p v ∧
      (∀ a ∈ p, g.DistanceTight enabled (distance key m) a) ∧
      p.length = distance key m v := by
  obtain ⟨p, hp, he, hl⟩ := h.attained hv
  have hlen : p.length = distance key m v := hl.trans (distance_of_some hv).symm
  have eq : distance key m v = distance key m s + p.length := by
    rw [h.distance_root, Nat.zero_add, hlen]
  exact ⟨p, hp, (h.distance_bounds.eq_iff hp he).mp eq, hlen⟩

/-- An arbitrary enabled walk from the source reaches its exact distance
precisely when all its steps are tight. -/
theorem distance_eq_length_iff (h : LevelSearch g key enabled s m n)
    {v : V} {p : List (Incidence.Direction E)} (hp : g.Walk s p v)
    (he : ∀ a ∈ p, enabled a) :
    distance key m v = p.length ↔
      ∀ a ∈ p, g.DistanceTight enabled (distance key m) a := by
  simpa only [h.distance_root, Nat.zero_add] using h.distance_bounds.eq_iff hp he

/-- Eliminate the missing-value case using just a bound on the label. -/
theorem distance_attained_of_lt (h : LevelSearch g key enabled s m n)
    {v : V} (hv : distance key m v < Fintype.card V) :
    ∃ p, g.Walk s p v ∧
      (∀ a ∈ p, g.DistanceTight enabled (distance key m) a) ∧
      p.length = distance key m v := by
  cases he : cells m (key v) with
  | none => simp [distance_of_none he] at hv
  | some d => exact h.distance_attained he

end Engine.Library.Frontier.LevelSearch
