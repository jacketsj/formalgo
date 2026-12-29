import BlockFlow.Approx.PackedGraph.Capacity

/-!
# Induced routing transport through the incident packing

A routing with induced capacities is zero on every edge leaving the
parent. A compact routing lifts by its retained edge indices and zero
elsewhere, preserving net inflow at every original parent vertex.
Conversely restriction to retained edges preserves the induced routing
at every local parent position. Exterior coordinates remain zero.
All routing witnesses in this module are mathematical.
-/

namespace BlockFlow.Gen.IncidentPack

open BlockFlow.Approx Finset

variable {n m k l : ℕ} {G : Digraph n m} {A : Finset (Fin n)}
variable (p : IncidentPack G A k l)

/-- Expand an edge vector by the retained-edge embedding, zero outside it. -/
noncomputable def liftFlow {R : Type*} [Zero R] (f : Fin l → R) (e : Fin m) : R :=
  if he : ∃ i, p.edge i = e then f he.choose else 0

-- Sketch: Injectivity identifies the chosen preimage with the input index.
theorem liftFlow_edge {R : Type*} [Zero R] (f : Fin l → R) (i : Fin l) :
    p.liftFlow f (p.edge i) = f i := by
  unfold liftFlow
  have he : ∃ j, p.edge j = p.edge i := ⟨i, rfl⟩
  rw [dif_pos he]
  exact congrArg f (p.edge.injective he.choose_spec)

-- Sketch: An omitted edge has no retained preimage.
theorem liftFlow_outside {R : Type*} [Zero R] (f : Fin l → R) (e : Fin m)
    (he : e ∉ incidentEdges G A) : p.liftFlow f e = 0 := by
  unfold liftFlow
  rw [dif_neg (fun h => he ((p.edge_mem e).mp h))]

-- Sketch: Inside the retained set the lift cancels restriction, and off
-- that set both the vector and the lifted restriction vanish.
theorem liftFlow_cap {R : Type*} [Zero R] (f : Fin m → R)
    (hf : ∀ e, e ∉ incidentEdges G A → f e = 0) : p.liftFlow (p.cap f) = f := by
  funext e
  by_cases he : e ∈ incidentEdges G A
  · obtain ⟨i, rfl⟩ := (p.edge_mem e).mpr he
    rw [p.liftFlow_edge]
    rfl
  · rw [p.liftFlow_outside _ e he, hf e he]

-- Sketch: On each retained edge, comparison with a packed parent vertex
-- is equivalent to comparison with the original vertex. Reindex the sum,
-- adding back omitted edge contributions which vanish.
theorem lift_inflow (f : Fin l → ℝ) (v : Fin n) (hv : v ∈ A) :
    G.inflow (p.liftFlow f) v = p.graph.inflow f (p.pack v) := by
  let term := fun e => (if G.head e = v then p.liftFlow f e else 0) -
    (if G.tail e = v then p.liftFlow f e else 0)
  unfold Digraph.inflow
  calc
    _ = ∑ e ∈ incidentEdges G A, term e := by
      symm
      apply sum_subset (subset_univ _)
      intro e _ he
      simp [term, p.liftFlow_outside f e he]
    _ = ∑ i, term (p.edge i) := (p.sum_edges term).symm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      simp [term, p.liftFlow_edge, graph, p.pack_eq_iff hv]

-- Sketch: Any edge incident to a vertex outside the induced set has
-- zero induced capacity, so its bounded flow is zero. All other terms
-- at that vertex are zero by incidence.
omit p in
theorem inflow_outside_zero (c : Fin m → ℝ) {f : Fin m → ℝ} {κ : ℝ}
    (hf : ∀ e, |f e| ≤ κ * indCap G c A e) {v : Fin n} (hv : v ∉ A) :
    G.inflow f v = 0 := by
  unfold Digraph.inflow
  apply sum_eq_zero
  intro e _
  have hz (h : G.tail e = v ∨ G.head e = v) : f e = 0 := by
    have hn : ¬ (G.tail e ∈ A ∧ G.head e ∈ A) := by
      rintro ⟨ht, hh⟩
      rcases h with h | h
      · exact hv (h ▸ ht)
      · exact hv (h ▸ hh)
    have he := hf e
    rw [indCap, if_neg hn, mul_zero] at he
    exact abs_eq_zero.mp (le_antisymm he (abs_nonneg _))
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
    simp [ht, hh, hz, Or.inl, Or.inr]

-- Sketch: The local edge-capacity bound is exactly the induced bound
-- at its original retained index. Omitted edges have zero induced
-- capacity and their expanded flow is zero.
theorem liftFlow_bound (c : Fin m → ℝ) {f : Fin l → ℝ} {κ : ℝ}
    (hf : ∀ i, |f i| ≤ κ * indCap p.graph (p.cap c) p.localA i) (e : Fin m) :
    |p.liftFlow f e| ≤ κ * indCap G c A e := by
  by_cases he : e ∈ incidentEdges G A
  · obtain ⟨i, rfl⟩ := (p.edge_mem e).mpr he
    rw [p.liftFlow_edge, ← p.indCap_eq c]
    exact hf i
  · have hn : ¬ (G.tail e ∈ A ∧ G.head e ∈ A) := by
      intro h
      exact he (mem_filter.mpr ⟨mem_univ _, Or.inl h.1⟩)
    simp [p.liftFlow_outside f e he, indCap, hn]

-- Sketch: Lift the routing witness. At inside vertices its inflow is
-- the corresponding local inflow; exterior vertices vanish by the
-- induced capacity bound.
theorem lift_routable (c : Fin m → ℝ) {b : Fin k → ℝ} {κ : ℝ}
    (h : Routable p.graph (indCap p.graph (p.cap c) p.localA) b κ) :
    Routable G (indCap G c A) (p.expand b) κ := by
  obtain ⟨f, hf, hcap⟩ := h
  have hl := p.liftFlow_bound c hcap
  refine ⟨p.liftFlow f, ?_, hl⟩
  intro v
  by_cases hv : v ∈ A
  · rw [p.lift_inflow f v hv, hf, expand, if_pos hv]
  · rw [inflow_outside_zero c hl hv, expand, if_neg hv]

-- Sketch: A bounded induced flow is zero off the retained edge set.
-- Hence lifting its restriction recovers it exactly. For local parent
-- vertices apply the inverse lookup and the lift-inflow identity;
-- outside local vertices have zero induced inflow.
theorem restrict_routable (c : Fin m → ℝ) {b : Fin n → ℝ} {κ : ℝ}
    (h : Routable G (indCap G c A) b κ) :
    Routable p.graph (indCap p.graph (p.cap c) p.localA) (p.restrict b) κ := by
  obtain ⟨f, hf, hcap⟩ := h
  have hz (e : Fin m) (he : e ∉ incidentEdges G A) : f e = 0 := by
    have hn : ¬ (G.tail e ∈ A ∧ G.head e ∈ A) := by
      intro hv
      exact he (mem_filter.mpr ⟨mem_univ _, Or.inl hv.1⟩)
    have he := hcap e
    rw [indCap, if_neg hn, mul_zero] at he
    exact abs_eq_zero.mp (le_antisymm he (abs_nonneg _))
  have he := p.liftFlow_cap f hz
  have hl (i : Fin l) : |p.cap f i| ≤ κ * indCap p.graph (p.cap c) p.localA i := by
    rw [p.indCap_eq c]
    exact hcap (p.edge i)
  refine ⟨p.cap f, ?_, hl⟩
  intro w
  by_cases hw : w ∈ p.localA
  · let v := p.original w hw
    have hv : v ∈ A := p.original_mem w hw
    have hp : p.pack v = w := p.pack_original w hw
    have hh := p.lift_inflow (p.cap f) v hv
    rw [he, hf, hp] at hh
    rw [restrict, dif_pos hw]
    exact hh.symm
  · rw [inflow_outside_zero (p.cap c) hl hw, restrict, dif_neg hw]

end BlockFlow.Gen.IncidentPack
