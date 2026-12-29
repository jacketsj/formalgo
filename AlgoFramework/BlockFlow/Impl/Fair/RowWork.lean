import BlockFlow.Impl.Fair.RoutingCorrect

/-!
# Sparse work bounds for the represented residual family

Overlap controls both stored vertex and boundary-edge memberships.
The preprocessing scans two incidence lists per represented row
vertex, so its total list-visit count is also proportional to
overlap times the edge count. All these quantities include repeated
cut positions and parallel/loop incidences.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Gen.CutCoords BlockFlow.Gen.IncidentPack
open BlockFlow.Gen BlockFlow.Approx.Level Finset

variable {n m L R : ℕ} {G : Digraph n m} {d : RowData n m L}
variable {cuts : List (Finset (Fin n))} {hL : cuts.length = L}

-- Sketch: Duplicate-free represented rows have length equal to the
-- semantic finite-set cardinality. Apply the overlap total bound.
theorem RowData.Rep.vertexSize_le (h : d.Rep G cuts hL) (ho : Overlap cuts R) :
    d.vertexSize ≤ R * n := by
  subst L
  unfold RowData.vertexSize
  have he (i : Fin cuts.length) : (Buckets.row d.vertices i).length = (cuts.get i).card := by
    have hv := (h.vertices i).1
    have hn := (h.vertices i).2
    change (Buckets.row d.vertices i).toFinset = cuts.get i at hv
    change (Buckets.row d.vertices i).Nodup at hn
    rw [← List.toFinset_card_of_nodup hn, hv]
  simp_rw [he]
  exact ho.total

-- Sketch: Boundary list length equals the crossing edge count. Swap
-- the cut/edge sums and use the endpoint-overlap bound 2R per edge.
theorem RowData.Rep.edgeSize_le (h : d.Rep G cuts hL) (ho : Overlap cuts R) :
    d.edgeSize ≤ 2 * R * m := by
  subst L
  unfold RowData.edgeSize
  have he (i : Fin cuts.length) : (Buckets.row d.edges i).length =
      (univ.filter (G.Crosses (cuts.get i))).card := by
    have hn := h.edge_nodup i
    change (Buckets.row d.edges i).Nodup at hn
    rw [← List.toFinset_card_of_nodup hn]
    congr 1
    ext e
    simpa using h.edges i e
  simp_rw [he, card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  calc
    _ ≤ ∑ _ : Fin m, 2 * R := sum_le_sum (fun e _ => cutEdgeOverlap ho G e)
    _ = _ := by simp [mul_comm]

/-- Total incidence entries visited when precomputing fixed boundary rows. -/
def RowData.incidenceVisits (d : RowData n m L) (inc : Incidence G) : ℕ :=
  ∑ i, ((Buckets.row d.vertices i).map
    (fun v => (inc.outgoing v).length + (inc.incoming v).length)).sum

-- Sketch: Each row is duplicate-free, so reindex its incidence sum
-- using the corresponding finite set. The weighted overlap bound
-- with incidence degrees gives at most 2mR visits.
theorem RowData.Rep.incidenceVisits_le (h : d.Rep G cuts hL) (ho : Overlap cuts R)
    (inc : Incidence G) : d.incidenceVisits inc ≤ 2 * R * m := by
  subst L
  unfold RowData.incidenceVisits
  have he (i : Fin cuts.length) :
      ((Buckets.row d.vertices i).map
        (fun v => (inc.outgoing v).length + (inc.incoming v).length)).sum =
      ∑ v ∈ cuts.get i, incidentEnds G v := by
    have hv := (h.vertices i).1
    have hn := (h.vertices i).2
    change (Buckets.row d.vertices i).toFinset = cuts.get i at hv
    change (Buckets.row d.vertices i).Nodup at hn
    rw [← List.sum_toFinset _ hn, hv]
    simp [incidentEnds, inc.outgoing_length, inc.incoming_length]
  simp_rw [he]
  exact (ho.weighted (incidentEnds G)).trans (le_of_eq (by rw [incidentEnds_total]; ac_rfl))

-- Sketch: Sparse storage bounds give the uniform routing scalar fee,
-- using monotonicity of the count-based price in the two membership
-- volumes.
theorem RowData.Rep.routingFee_le (h : d.Rep G cuts hL) (ho : Overlap cuts R) (K : ℕ) :
    routingFee n m L d.vertexSize d.edgeSize K ≤ routingFee n m L (R * n) (2 * R * m) K := by
  have hv := h.vertexSize_le ho
  have he := h.edgeSize_le ho
  unfold routingFee
  have hs := solveWeightsFee_mono n m (L + 1) K (Nat.add_le_add_right hv n) (Nat.add_le_add_right hv n)
  omega

/-- Setup visit envelope includes the shared incidence index, global
scratch initialization, row cursor/mark passes, and row emission copies.
It excludes all numerical operations, which are separately charged. -/
def RowData.setupVisits (d : RowData n m L) (inc : Incidence G) : ℕ :=
  8 * (n + m + L) + 8 * d.vertexSize + 8 * d.incidenceVisits inc

-- Sketch: Apply the overlap bounds to the actual preprocessing scan
-- lengths, including the visits that do not emit boundary records.
theorem RowData.Rep.setupVisits_le (h : d.Rep G cuts hL) (ho : Overlap cuts R)
    (inc : Incidence G) :
    d.setupVisits inc ≤ 8 * (n + m + L) + 8 * (R * n) + 8 * (2 * R * m) := by
  unfold RowData.setupVisits
  have hv := h.vertexSize_le ho
  have he := h.incidenceVisits_le ho inc
  omega

end BlockFlow.Impl.Fair
