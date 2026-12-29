import BlockFlow.Gen.SupportPack.Cuts
import BlockFlow.Approx.FairPair

/-!
# Fair-flow transport under zero-edge packing

Lift a local flow through the retained-edge index embedding, zero on
omitted edges. At supported original vertices the signed inflows agree;
unsupported ones have only zero-capacity incidences. Consequently a
fair cut and flow on the packed auxiliary graph give a fair pair on
the full original auxiliary graph.
-/

namespace BlockFlow.Gen.SupportPack

open BlockFlow.Approx Finset

variable {n m k l : ℕ} {G : Digraph n m} {H : Digraph k l}
variable {c : Fin m → ℝ} {d : Fin l → ℝ} (p : SupportPack G c H d)

/-- Lift a local edge vector by inverse lookup, zero on omitted edges. -/
noncomputable def liftFlow (f : Fin l → ℝ) (e : Fin m) : ℝ :=
  if he : ∃ i, p.edge i = e then f he.choose else 0

-- Sketch: The retained preimage is unique by injectivity.
theorem liftFlow_edge (f : Fin l → ℝ) (i : Fin l) : p.liftFlow f (p.edge i) = f i := by
  unfold liftFlow
  have he : ∃ j, p.edge j = p.edge i := ⟨i, rfl⟩
  rw [dif_pos he]
  exact congrArg f (p.edge.injective he.choose_spec)

-- Sketch: Omitted edge reads equal zero.
theorem liftFlow_omitted (f : Fin l → ℝ) (e : Fin m) (he : ¬ ∃ i, p.edge i = e) :
    p.liftFlow f e = 0 := dif_neg he

-- Sketch: Retained edges have equal capacities, and omitted capacities
-- and flow entries are zero.
theorem liftFlow_bound {f : Fin l → ℝ} (hf : ∀ i, |f i| ≤ d i) (e : Fin m) :
    |p.liftFlow f e| ≤ c e := by
  by_cases he : ∃ i, p.edge i = e
  · obtain ⟨i, rfl⟩ := he
    rw [p.liftFlow_edge, ← p.cap_eq]
    exact hf i
  · rw [p.liftFlow_omitted f e he, p.edge_zero e he, abs_zero]

-- Sketch: At a supported original vertex, its local index uniquely
-- identifies that vertex. Reindex signed incidence terms on retained
-- edges, using zero lift on all omitted edges.
theorem lift_inflow (f : Fin l → ℝ) (v : Fin n) (hv : v ∈ p.A) :
    G.inflow (p.liftFlow f) v = H.inflow f (p.pack v) := by
  let term := fun e => (if G.head e = v then p.liftFlow f e else 0) -
    (if G.tail e = v then p.liftFlow f e else 0)
  unfold Digraph.inflow
  calc
    _ = ∑ e ∈ p.retained, term e := by
      symm
      apply sum_subset (subset_univ _)
      intro e _ he
      have hn : ¬ ∃ i, p.edge i = e := fun h => he ((p.mem_retained e).mpr h)
      simp [term, p.liftFlow_omitted f e hn]
    _ = ∑ i, term (p.edge i) := (p.sum_edges term).symm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      simp [term, p.liftFlow_edge, p.head_eq, p.tail_eq, p.pack_eq_iff hv]

-- Sketch: A nonzero-capacity incidence must be supported at both endpoints,
-- so every edge touching an unsupported vertex has zero capacity and flow.
theorem inflow_outside_zero {f : Fin m → ℝ} (hf : ∀ e, |f e| ≤ c e)
    {v : Fin n} (hv : v ∉ p.A) : G.inflow f v = 0 := by
  unfold Digraph.inflow
  apply sum_eq_zero
  intro e _
  have hz (h : G.tail e = v ∨ G.head e = v) : f e = 0 := by
    have hc : c e = 0 := by
      by_contra hne
      obtain ⟨ht, hh⟩ := p.support e hne
      rcases h with h | h
      · exact hv (h ▸ ht)
      · exact hv (h ▸ hh)
    have he := hf e
    rw [hc] at he
    exact abs_eq_zero.mp (le_antisymm he (abs_nonneg _))
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
    simp [ht, hh, hz, Or.inl, Or.inr]

-- Sketch: The preimage cut has the original terminals on their required
-- sides. Lift the bounded flow and use signed-inflow preservation on
-- supported vertices. Unsupported vertices have zero inflow. The
-- directional fairness inequalities hold on retained edges by the local
-- cut and capacity identities, and on omitted edges because both sides
-- of each inequality are zero.
theorem lift_fair {s t : Fin n} (hs : s ∈ p.A) (ht : t ∈ p.A)
    {α : ℝ} {S : Finset (Fin k)} {f : Fin l → ℝ}
    (h : FairPair H d (p.pack s) (p.pack t) α S f) :
    FairPair G c s t α (p.preimage S) (p.liftFlow f) := by
  obtain ⟨hS, hT, hcap, hcons, hfair⟩ := h
  refine ⟨by simpa [preimage] using hS, by simpa [preimage] using hT,
    p.liftFlow_bound hcap, ?_, ?_⟩
  · intro v hvs hvt
    by_cases hv : v ∈ p.A
    · rw [p.lift_inflow f v hv]
      exact hcons (p.pack v) ((p.pack_eq_iff hs).not.mpr hvs) ((p.pack_eq_iff ht).not.mpr hvt)
    · exact p.inflow_outside_zero (p.liftFlow_bound hcap) hv
  · intro e
    by_cases he : ∃ i, p.edge i = e
    · obtain ⟨i, rfl⟩ := he
      rw [p.liftFlow_edge, ← p.cap_eq]
      simpa [preimage, p.tail_eq, p.head_eq] using hfair i
    · rw [p.edge_zero e he, p.liftFlow_omitted f e he]
      simp

end BlockFlow.Gen.SupportPack
