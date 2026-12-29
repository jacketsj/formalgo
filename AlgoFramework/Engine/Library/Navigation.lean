import Engine.Library.Adjacency

namespace Engine.Library.Frontier

variable {A V E : Type}

/-- Explore labelled rows using an optional label for the source marker. -/
def navigate (r : Rows A) (dest : A → Nat) (use : A → Bool)
    (s : Nat) : Table (Option A) :=
  explore (r.map (List.map some)) (fun a => (a.map dest).getD 0)
    (fun a => (a.map use).getD false) s

/-- Recover the actual labels along a predecessor trace. -/
def route (m : Table (Option A)) (s v : Nat) : List A :=
  (trace m s v).filterMap id

/-- A navigation table certifies closure and enabled walks with distinct edges,
including when the type of labels is empty. -/
structure Navigation (g : Incidence V E) (key : V → Nat)
    (arc : A → Incidence.Direction E) (enabled : Incidence.Direction E → Prop)
    (s : V) (m : Table (Option A)) (n : Nat) : Prop where
  length : m.length = n
  root : marked m (key s)
  closed : ∀ d, marked m (key (g.tail d)) → enabled d → marked m (key (g.head d))
  path : ∀ v, marked m (key v) →
    let xs := route m (key s) (key v)
    g.Walk s (xs.map arc) v ∧ (xs.map (fun a => (arc a).1)).Nodup ∧
      (∀ a ∈ xs, enabled (arc a)) ∧ xs.length ≤ m.length

private theorem row_optional (r : Rows A) (u : Nat) :
    row (r.map (List.map some)) u = (row r u).map some := by
  unfold row
  rw [List.getElem?_map]
  cases r[u]? <;> rfl

private theorem edge_optional {r : Rows A} {dest : A → Nat} {use : A → Bool}
    {u v : Nat} {b : Option A}
    (h : edge (r.map (List.map some)) (fun a => (a.map dest).getD 0)
      (fun a => (a.map use).getD false) u b v) :
    ∃ a, b = some a ∧ edge r dest use u a v := by
  obtain ⟨hb, hu, hv⟩ := h
  rw [row_optional, List.mem_map] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact ⟨a, rfl, ha, hu, hv⟩

private theorem filterMap_getD (xs : List (Option A)) (a₀ : A)
    (h : ∀ a ∈ xs, a.isSome = true) :
    xs.filterMap id = xs.map (fun a => a.getD a₀) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hs := h a List.mem_cons_self
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases a with
    | none => simp at hs
    | some a =>
      change a :: xs.filterMap id = a :: xs.map (fun b => b.getD a₀)
      rw [ht]

/-- A faithful enablement test yields an incidence navigation certificate. -/
theorem Adjacency.navigate {g : Incidence V E} {key : V → Nat}
    {arc : A → Incidence.Direction E} {r : Rows A} {dest : A → Nat}
    (h : Adjacency g key arc r dest) (enabled : Incidence.Direction E → Prop)
    (use : A → Bool)
    (ok : ∀ u a, a ∈ row r u → (use a = true ↔ enabled (arc a))) (s : V) :
    Navigation g key arc enabled s (Frontier.navigate r dest use (key s)) r.length := by
  let r' := r.map (List.map some)
  let dest' := fun (a : Option A) => (a.map dest).getD 0
  let use' := fun (a : Option A) => (a.map use).getD false
  have hb : Bounded r' dest' := by
    intro u hu b hb
    change b ∈ row (r.map (List.map some)) u at hb
    rw [row_optional, List.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    simpa [dest', r'] using h.bounded u (by simpa [r'] using hu) a ha
  have hs : key s < r'.length := by simpa [r'] using h.size s
  let m := explore r' dest' use' (key s)
  obtain ⟨hl, hc⟩ := explore_spec r' dest' use' (key s) hs hb
  change Navigation g key arc enabled s m r.length
  refine ⟨by simpa [m, r'] using hl, hc.root, ?_, ?_⟩
  · intro d hd he
    obtain ⟨a, ha, hArc⟩ := h.covers d
    have hUse : use a = true := (ok _ _ ha).mpr (hArc ▸ he)
    have hDest : dest a = key (g.head d) := by
      rw [← (h.endpoints _ _ ha).2, hArc]
    apply hc.closed _ (some a) _ hd
    refine ⟨?_, hUse, hDest⟩
    change some a ∈ row (r.map (List.map some)) (key (g.tail d))
    rw [row_optional]
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  · intro v hv
    obtain ⟨vs, hp⟩ := hc.toForest.trace_chain (key v) hv
    by_cases hn : Nonempty A
    · let a₀ := Classical.choice hn
      let arc' := fun (a : Option A) => arc (a.getD a₀)
      have he : ∀ u b t, edge r' dest' use' u b t →
          key (g.tail (arc' b)) = u ∧ key (g.head (arc' b)) = t ∧
            (b.isSome = true ∧ enabled (arc' b)) := by
        intro u b t he
        obtain ⟨a, rfl, ha, hUse, hDest⟩ := edge_optional he
        obtain ⟨ht, hh⟩ := h.endpoints u a ha
        exact ⟨ht, hh.trans hDest, rfl, (ok u a ha).mp hUse⟩
      obtain ⟨hw, hn', ha⟩ := hp.walk h.inj he
      have hroute : route m (key s) (key v) =
          (trace m (key s) (key v)).map (fun a => a.getD a₀) :=
        filterMap_getD _ _ (fun b hb => (ha b hb).1)
      rw [hroute]
      simp only [List.map_map, List.length_map]
      refine ⟨hw, hn', ?_, hp.length_le⟩
      intro a ha'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha'
      exact (ha b hb).2
    · have empty : ∀ {u vs xs}, Chain (edge r' dest' use') (key s) m u vs xs →
          u = key s ∧ xs = [] := by
        intro u vs xs hp'
        cases hp' with
        | root _ => exact ⟨rfl, rfl⟩
        | attach _ live _ _ =>
          obtain ⟨a, _, _⟩ := edge_optional live
          exact (hn ⟨a⟩).elim
      obtain ⟨hkey, htrace⟩ := empty hp
      have hvs : v = s := h.inj hkey
      subst v
      change trace m (key s) (key s) = [] at htrace
      simp only [route, htrace, List.filterMap_nil, List.map_nil, List.nodup_nil,
        List.not_mem_nil, false_implies, implies_true, List.length_nil, Nat.zero_le,
        and_true]
      exact Incidence.Walk.nil s

/-- A predicate preserved by enabled steps holds throughout the marked set. -/
theorem Navigation.induct {g : Incidence V E} {key : V → Nat}
    {arc : A → Incidence.Direction E} {enabled : Incidence.Direction E → Prop}
    {s : V} {m : Table (Option A)} {n : Nat} (h : Navigation g key arc enabled s m n)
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
