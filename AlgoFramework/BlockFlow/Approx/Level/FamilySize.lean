import BlockFlow.Approx.Level.Family

/-!
# Incidence-size bounds for cut-family enumeration

LRW §4–5. The per-vertex overlap bound charges vertex memberships, and
also the incident edges touched by scanning each cut's vertex list.
Counting both endpoints of every edge gives an upper bound of 2mL on
these scans. Each edge is a crossing edge of at most 2L cut occurrences.
The bounds concern the mathematical representation only.
-/

namespace BlockFlow.Approx.Level

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

/-- Number of edge ends incident to v; a loop contributes two ends. -/
def incidentEnds (G : Digraph n m) (v : Fin n) : ℕ :=
  ((univ : Finset (Fin m)).filter (fun e => G.tail e = v)).card +
    ((univ : Finset (Fin m)).filter (fun e => G.head e = v)).card

-- Sketch: For each of the two endpoint functions, every edge contributes at
-- exactly one vertex. Swap the sums; the total number of ends is 2m.
theorem incidentEnds_total (G : Digraph n m) : ∑ v, incidentEnds G v = 2 * m := by
  have he (f : Fin m → Fin n) :
      (∑ v : Fin n, ((univ : Finset (Fin m)).filter (fun e => f e = v)).card) = m := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  unfold incidentEnds
  rw [Finset.sum_add_distrib, he, he]
  omega

-- Sketch: Apply the weighted overlap bound with the number of incident ends
-- as a vertex's weight and substitute their total 2m.
theorem CutLayers.endpointScan_size {P : ℕ → Fin n → ℕ} {L : ℕ}
    (layers : CutLayers P L) (G : Digraph n m) :
    (∑ k : Fin layers.cuts.length, ∑ v ∈ layers.cuts.get k, incidentEnds G v) ≤ 2 * L * m := by
  have h := layers.weighted_size (incidentEnds G)
  rw [incidentEnds_total] at h
  exact h.trans (le_of_eq (by ring))

-- Sketch: A crossing cut contains one of the edge's endpoints, so its indexed
-- occurrence belongs to the union of the two endpoint-membership filters.
theorem cutEdgeOverlap {𝒞 : List (Finset (Fin n))} {L : ℕ} (h : Overlap 𝒞 L)
    (G : Digraph n m) (e : Fin m) :
    ((univ : Finset (Fin 𝒞.length)).filter (fun k => G.Crosses (𝒞.get k) e)).card ≤ 2 * L := by
  classical
  let E := (univ : Finset (Fin 𝒞.length)).filter (fun k => G.Crosses (𝒞.get k) e)
  let U := (univ : Finset (Fin 𝒞.length)).filter (fun k => G.tail e ∈ 𝒞.get k)
  let V := (univ : Finset (Fin 𝒞.length)).filter (fun k => G.head e ∈ 𝒞.get k)
  have hsub : E ⊆ U ∪ V := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨ht, _⟩ | ⟨_, hh⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
  change E.card ≤ 2 * L
  calc
    _ ≤ (U ∪ V).card := Finset.card_le_card hsub
    _ ≤ U.card + V.card := Finset.card_union_le _ _
    _ ≤ L + L := Nat.add_le_add (h (G.tail e)) (h (G.head e))
    _ = _ := by omega

-- Sketch: Sum the per-edge occurrence count. This also counts the crossing
-- edge lists for all cuts, by exchanging the edge and cut-position sums.
theorem CutLayers.crossingScan_size {P : ℕ → Fin n → ℕ} {L : ℕ}
    (layers : CutLayers P L) (G : Digraph n m) :
    (∑ k : Fin layers.cuts.length,
      ((univ : Finset (Fin m)).filter (fun e => G.Crosses (layers.cuts.get k) e)).card) ≤
        2 * L * m := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter]
  calc
    _ ≤ ∑ _ : Fin m, 2 * L := Finset.sum_le_sum (fun e _ => cutEdgeOverlap layers.overlap G e)
    _ = _ := by simp [mul_comm]

end BlockFlow.Approx.Level
