import BlockFlow.Approx.PackedGraph.Context

/-!
# Transfer mixing and boundary certificates from the packed graph

Local demands supported on the parent correspond bijectively to original
parent demands. Induced routings lift with the same congestion. For a
D19 boundary certificate, map each chosen original source subset to
the local parent and lift its routing; the sink-rate and source
capacity identities hold pointwise.
-/

namespace BlockFlow.Gen.IncidentPack

open BlockFlow.Approx BlockFlow.Gen.CutCoords Finset

variable {n m k l : ℕ} {G : Digraph n m} {A : Finset (Fin n)}
variable (p : IncidentPack G A k l) (c : Fin m → ℝ)

-- Sketch: Restriction is zero outside the local parent. Reindex the
-- remaining sum by the parent bijection, then add the original zero terms.
theorem restrict_zeroSum {b : Fin n → ℝ} (hb : ZeroSum b) (hs : ∀ v, v ∉ A → b v = 0) :
    ZeroSum (p.restrict b) := by
  unfold ZeroSum at *
  calc
    _ = ∑ w ∈ p.localA, p.restrict b w := by
      symm
      apply sum_subset (subset_univ _)
      intro w _ hw
      simp [restrict, hw]
    _ = ∑ v ∈ A, b v := by
      rw [p.sum_lift p.localA Subset.rfl, p.lift_parent]
      exact sum_congr rfl (fun v hv => p.restrict_pack b v hv)
    _ = ∑ v, b v := sum_subset (subset_univ _) (fun v _ hv => hs v hv)
    _ = 0 := hb

-- Sketch: A demand bounded by the expanded weighting is supported in A.
-- Restrict it to the local graph, route with the local mixing guarantee and
-- lift the routing. Inverse lookup recovers exactly the original demand.
theorem lift_mixes {d : Fin k → ℝ} {κ : ℝ} (hd : ∀ w, 0 ≤ d w)
    (h : Mixes p.graph (indCap p.graph (p.cap c) p.localA) d κ) :
    Mixes G (indCap G c A) (p.expand d) κ := by
  intro b hb hbound
  have hs (v : Fin n) (hv : v ∉ A) : b v = 0 := by
    have h := hbound v
    rw [expand, if_neg hv] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  have hl (w : Fin k) : |p.restrict b w| ≤ d w := by
    by_cases hw : w ∈ p.localA
    · obtain ⟨v, hv, rfl⟩ := p.covers w hw
      rw [p.restrict_pack b v hv]
      simpa [expand, hv] using hbound v
    · simpa [restrict, hw] using hd w
  have hroute := p.lift_routable c (h (p.restrict b) (p.restrict_zeroSum hb hs) hl)
  rw [p.expand_restrict b hs] at hroute
  exact hroute

-- Sketch: A local image membership is equivalent to original membership
-- whenever the original vertex is inside the parent and the set is contained.
theorem mem_localSet_pack {U : Finset (Fin n)} (hU : U ⊆ A) {v : Fin n} (hv : v ∈ A) :
    p.pack v ∈ p.localSet U ↔ v ∈ U := by
  have he := p.lift_local hU
  have hmem : v ∈ p.liftSet (p.localSet U) ↔ v ∈ U := by rw [he]
  simpa [liftSet, hv] using hmem

variable {C : CMGContext G c} (q : IncidentPack G C.A k l)

-- Sketch: Pack the chosen original source subset. Its local boundary
-- capacity into the removed cut agrees with the original capTo value.
-- The compact certificate's sinks expand with their weight bound, and
-- its induced routing lifts to the desired source-sink demand.
theorem lift_boundaryCert {U : Finset (Fin k)} {η κ : ℝ}
    (h : CMGBoundaryCert q.graph (q.cap c) q.localA U q.context.weight η κ) :
    CMGBoundaryCert G c C.A (q.liftSet U) C.weight η κ := by
  intro Z hZ
  have hZA : Z ⊆ C.A := hZ.trans sdiff_subset
  let Z' := q.localSet Z
  have hlocal : Z' ⊆ q.localA \ U := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    have h := mem_sdiff.mp (hZ hv)
    exact mem_sdiff.mpr ⟨(q.inside v).mp h.1,
      fun hu => h.2 (mem_filter.mpr ⟨h.1, hu⟩)⟩
  obtain ⟨t, ht, hr⟩ := h Z' hlocal
  let src' := fun w => if w ∈ Z' then capTo q.graph (indCap q.graph (q.cap c) q.localA) U w else 0
  let src := fun v => if v ∈ Z then capTo G (indCap G c C.A) (q.liftSet U) v else 0
  have hsrc : q.expand (fun w => t w - src' w) = fun v => q.expand t v - src v := by
    funext v
    by_cases hv : v ∈ C.A
    · simp [expand, hv, src', src, Z', q.mem_localSet_pack hZA hv, q.capTo_eq c U v hv]
    · have hn : v ∉ Z := fun h => hv (hZA h)
      simp [expand, hv, src, hn]
  have hr' := q.lift_routable c hr
  change Routable G (indCap G c C.A) (q.expand (fun w => t w - src' w)) κ at hr'
  rw [hsrc] at hr'
  refine ⟨q.expand t, ?_, hr'⟩
  intro v
  by_cases hv : v ∈ C.A
  · simpa [expand, hv, q.context_weight v hv] using ht (q.pack v)
  · simp [expand, hv, C.weight_outside hv]

end BlockFlow.Gen.IncidentPack
