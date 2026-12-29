import Engine.Library.Levels
import Engine.Library.WalkBound
import Engine.Library.Adjacency

/-! Interpret the minimum levels of a labelled relation as minimum lengths
of enabled incidence walks. -/

namespace Engine.Library.Frontier

open Engine PartialMap

variable {A V E : Type}

theorem Adjacency.derives_iff_walk {g : Incidence V E} {key : V → Nat}
    {arc : A → Incidence.Direction E} {r : Rows A} {dest : A → Nat}
    (h : Adjacency g key arc r dest) {enabled : Incidence.Direction E → Prop}
    {use : A → Bool}
    (ok : ∀ u a, a ∈ row r u → (use a = true ↔ enabled (arc a)))
    {s v : V} {d : Nat} :
    Levels.Derives dest use (r, key s) (key v) d ↔
      ∃ p, g.Walk s p v ∧ (∀ a ∈ p, enabled a) ∧ p.length = d := by
  constructor
  · intro hd
    have hw := Levels.derives_induct hd
      (fun u k => ∃ w p, key w = u ∧ g.Walk s p w ∧
        (∀ a ∈ p, enabled a) ∧ p.length = k)
      (⟨s, [], rfl, Incidence.Walk.nil s, by simp, rfl⟩) (by
        intro u a t k ih ha
        obtain ⟨w, p, hw, hp, he, hl⟩ := ih
        obtain ⟨hm, hu, ht⟩ := ha
        obtain ⟨hTail, hHead⟩ := h.endpoints u a hm
        have eq : w = g.tail (arc a) := h.inj (hw.trans hTail.symm)
        rw [eq] at hp
        refine ⟨g.head (arc a), p ++ [arc a], hHead.trans ht, ?_, ?_, ?_⟩
        · exact hp.append (Incidence.Walk.cons (arc a) (Incidence.Walk.nil _))
        · intro b hb
          rw [List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact he b hb
          · exact (ok _ _ hm).mp hu
        · simp [hl])
    obtain ⟨w, p, hw, hp, he, hl⟩ := hw
    have eq : w = v := h.inj hw
    subst w
    exact ⟨p, hp, he, hl⟩
  · rintro ⟨p, hp, he, rfl⟩
    have along : ∀ {u t : V} {q : List (Incidence.Direction E)},
        g.Walk u q t → (∀ a ∈ q, enabled a) → ∀ k,
        Levels.Derives dest use (r, key s) (key u) k →
        Levels.Derives dest use (r, key s) (key t) (k + q.length) := by
      intro u t q hw
      induction hw with
      | nil => intro _ k hk; simpa using hk
      | @cons a q t hw ih =>
        intro he k hk
        obtain ⟨b, hb, hab⟩ := h.covers a
        have hu : use b = true := (ok _ _ hb).mpr (hab ▸ he a List.mem_cons_self)
        have ht : dest b = key (g.head a) := by
          rw [← (h.endpoints _ _ hb).2, hab]
        have next := Levels.derives_step hk ⟨hb, hu, ht⟩
        have tail := ih (fun b hb => he b (List.mem_cons_of_mem _ hb)) (k + 1) next
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using tail
    simpa using along hp he 0 (Levels.derives_root dest use (r, key s))

/-- A table of minimum enabled walk lengths, indexed by vertex keys. -/
structure LevelSearch (g : Incidence V E) (key : V → Nat)
    (enabled : Incidence.Direction E → Prop) (s : V) (m : Levels.Table)
    (n : Nat) : Prop where
  length : m.length = n
  root : cells m (key s) = some 0
  closed : ∀ a d, cells m (key (g.tail a)) = some d → enabled a →
    ∃ k, cells m (key (g.head a)) = some k ∧ k ≤ d + 1
  attained : ∀ {v d}, cells m (key v) = some d →
    ∃ p, g.Walk s p v ∧ (∀ a ∈ p, enabled a) ∧ p.length = d
  least : ∀ {v d p}, cells m (key v) = some d →
    g.Walk s p v → (∀ a ∈ p, enabled a) → d ≤ p.length
  absent : ∀ v, cells m (key v) = none ↔
    ¬ ∃ p, g.Walk s p v ∧ (∀ a ∈ p, enabled a)

/-- The mathematical table of levels reports shortest enabled walk lengths. -/
theorem Adjacency.levels {g : Incidence V E} {key : V → Nat}
    {arc : A → Incidence.Direction E} {r : Rows A} {dest : A → Nat}
    (h : Adjacency g key arc r dest) {enabled : Incidence.Direction E → Prop}
    {use : A → Bool}
    (ok : ∀ u a, a ∈ row r u → (use a = true ↔ enabled (arc a))) (s : V) :
    LevelSearch g key enabled s (Levels.compute dest use (r, key s)) r.length := by
  have hs := Levels.compute_spec dest use (r, key s)
  have hv : Levels.valid dest (r, key s) := ⟨h.size s, h.bounded⟩
  refine ⟨hs.1, hs.root hv, ?_, ?_, ?_, ?_⟩
  · intro a d hd he
    obtain ⟨b, hb, hab⟩ := h.covers a
    have hu : use b = true := (ok _ _ hb).mpr (hab ▸ he)
    have ht : dest b = key (g.head a) := by
      rw [← (h.endpoints _ _ hb).2, hab]
    exact hs.closed hv hd ⟨hb, hu, ht⟩
  · intro v d hd
    exact (h.derives_iff_walk ok).mp (hs.attained hv hd)
  · intro v d p hd hp he
    exact hs.least hv hd ((h.derives_iff_walk ok).mpr ⟨p, hp, he, rfl⟩)
  · intro v
    rw [(hs.2 hv).absent (key v)]
    constructor
    · intro hn ⟨p, hp, he⟩
      exact hn ⟨p.length, (h.derives_iff_walk ok).mpr ⟨p, hp, he, rfl⟩⟩
    · intro hn ⟨d, hd⟩
      obtain ⟨p, hp, he, _⟩ := (h.derives_iff_walk ok).mp hd
      exact hn ⟨p, hp, he⟩

namespace LevelSearch

variable {g : Incidence V E} {key : V → Nat}
    {enabled : Incidence.Direction E → Prop}
    {s : V} {m : Levels.Table} {n : Nat}

/-- Every enabled walk bounds the reported level of its endpoint. -/
theorem reachable (h : LevelSearch g key enabled s m n)
    {v : V} {p : List (Incidence.Direction E)}
    (hp : g.Walk s p v) (he : ∀ a ∈ p, enabled a) :
    ∃ d, cells m (key v) = some d ∧ d ≤ p.length := by
  cases eq : cells m (key v) with
  | none => exact ((h.absent v).mp eq ⟨p, hp, he⟩).elim
  | some d => exact ⟨d, rfl, h.least eq hp he⟩

theorem reachable_iff (h : LevelSearch g key enabled s m n) (v : V) :
    cells m (key v) ≠ none ↔ ∃ p, g.Walk s p v ∧ (∀ a ∈ p, enabled a) := by
  constructor
  · intro hv
    cases eq : cells m (key v) with
    | none => exact (hv eq).elim
    | some d =>
      obtain ⟨p, hp, he, _⟩ := h.attained eq
      exact ⟨p, hp, he⟩
  · rintro ⟨p, hp, he⟩
    obtain ⟨d, hd, _⟩ := h.reachable hp he
    simp [hd]

theorem reachable_closed (h : LevelSearch g key enabled s m n)
    {a : Incidence.Direction E} (hd : cells m (key (g.tail a)) ≠ none)
    (he : enabled a) : cells m (key (g.head a)) ≠ none := by
  cases eq : cells m (key (g.tail a)) with
  | none => exact (hd eq).elim
  | some d =>
    obtain ⟨k, hk, _⟩ := h.closed a d eq he
    simp [hk]

/-- The largest finite label is strictly smaller than the vertex count. -/
theorem lt_card [Fintype V] (h : LevelSearch g key enabled s m n)
    {v : V} {d : Nat} (hv : cells m (key v) = some d) :
    d < Fintype.card V := by
  obtain ⟨p, walk, live, len⟩ := h.attained hv
  subst d
  exact walk.shortest_length_lt_card live (fun _ hw he => h.least hv hw he)

end LevelSearch

end Engine.Library.Frontier
