import Engine.Library.ChainWalk
import Engine.Library.FrontierCorrect

namespace Engine.Library.Frontier

variable {A V E : Type}

/-- Rows represent all directed steps of an incidence relation, with injective
vertex keys and labels whose stored endpoints agree with the incidence. -/
structure Adjacency (g : Incidence V E) (key : V → Nat)
    (arc : A → Incidence.Direction E) (r : Rows A) (dest : A → Nat) : Prop where
  inj : Function.Injective key
  size : ∀ v, key v < r.length
  endpoints : ∀ u a, a ∈ row r u →
    key (g.tail (arc a)) = u ∧ key (g.head (arc a)) = dest a
  covers : ∀ d, ∃ a ∈ row r (key (g.tail d)), arc a = d

/-- Every destination stored in a row lies inside the table. -/
theorem Adjacency.bounded {g : Incidence V E} {key : V → Nat}
    {arc : A → Incidence.Direction E} {r : Rows A} {dest : A → Nat}
    (h : Adjacency g key arc r dest) : Bounded r dest := by
  intro u _ a ha
  rw [← (h.endpoints u a ha).2]
  exact h.size _

variable [Inhabited A]

/-- A search table marks the source, is closed under enabled steps, and
provides a bounded trace giving an enabled walk with distinct underlying edges. -/
structure Search (g : Incidence V E) (key : V → Nat)
    (arc : A → Incidence.Direction E) (enabled : Incidence.Direction E → Prop)
    (s : V) (m : Table A) (n : Nat) : Prop where
  length : m.length = n
  root : marked m (key s)
  closed : ∀ d, marked m (key (g.tail d)) → enabled d → marked m (key (g.head d))
  path : ∀ v, marked m (key v) →
    let xs := trace m (key s) (key v)
    g.Walk s (xs.map arc) v ∧ (xs.map (fun a => (arc a).1)).Nodup ∧
      (∀ a ∈ xs, enabled (arc a)) ∧ xs.length ≤ m.length

/-- Exploration of rows with a faithful enablement test gives an incidence
search certificate. -/
theorem Adjacency.search {g : Incidence V E} {key : V → Nat}
    {arc : A → Incidence.Direction E} {r : Rows A} {dest : A → Nat}
    (h : Adjacency g key arc r dest) {enabled : Incidence.Direction E → Prop}
    {use : A → Bool}
    (ok : ∀ u a, a ∈ row r u → (use a = true ↔ enabled (arc a))) (s : V) :
    Search g key arc enabled s (explore r dest use (key s)) r.length := by
  obtain ⟨hl, hc⟩ := explore_spec r dest use (key s) (h.size s) h.bounded
  refine ⟨hl, hc.root, ?_, ?_⟩
  · intro d hd he
    obtain ⟨a, ha, hArc⟩ := h.covers d
    have hUse : use a = true := (ok _ _ ha).mpr (hArc ▸ he)
    have hDest : dest a = key (g.head d) := by
      rw [← (h.endpoints _ _ ha).2, hArc]
    exact hc.closed _ a _ hd ⟨ha, hUse, hDest⟩
  · intro v hv
    obtain ⟨vs, hp⟩ := hc.toForest.trace_chain (key v) hv
    have he : ∀ u a t, edge r dest use u a t →
        key (g.tail (arc a)) = u ∧ key (g.head (arc a)) = t ∧ enabled (arc a) := by
      intro u a t ⟨ha, hUse, hDest⟩
      obtain ⟨ht, hh⟩ := h.endpoints u a ha
      exact ⟨ht, hh.trans hDest, (ok u a ha).mp hUse⟩
    obtain ⟨hw, hn, ha⟩ := hp.walk h.inj he
    exact ⟨hw, hn, ha, hp.length_le⟩

/-- A predicate preserved by all enabled directed steps holds at every
marked vertex if it holds at the source. -/
theorem Search.induct {g : Incidence V E} {key : V → Nat}
    {arc : A → Incidence.Direction E} {enabled : Incidence.Direction E → Prop}
    {s : V} {m : Table A} {n : Nat} (h : Search g key arc enabled s m n)
    {P : V → Prop} (base : P s)
    (step : ∀ d, enabled d → P (g.tail d) → P (g.head d))
    (v : V) (hv : marked m (key v)) : P v := by
  obtain ⟨hw, _, ha, _⟩ := h.path v hv
  have along : ∀ {u t : V} {p : List (Incidence.Direction E)}, g.Walk u p t →
      (∀ d ∈ p, enabled d) → P u → P t := by
    intro u t p hp
    induction hp with
    | nil _ => exact fun _ hP => hP
    | @cons a p t hp ih =>
      intro hEnabled hP
      exact ih (fun d hd => hEnabled d (List.mem_cons_of_mem _ hd))
        (step a (hEnabled a List.mem_cons_self) hP)
  apply along hw _ base
  intro d hd
  obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hd
  exact ha a ha'

end Engine.Library.Frontier
