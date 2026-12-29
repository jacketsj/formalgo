import BlockFlow.Impl.Fair.HierarchyCounts
import BlockFlow.Approx.PackedGraph.Queries

/-!
# Public fair counts for compact auxiliary requests

The total-capacity envelope applies to any retained edge list.
The packed graph has an actual edge embedding into the original
auxiliary graph; its nonnegative capacity total is therefore
bounded by the same uniform original envelope. This avoids a
public size assumption on the packed row representation.
-/

namespace BlockFlow.Impl.Fair

open BlockFlow.Gen BlockFlow.Approx BlockFlow.Approx.Fair BlockFlow.Approx.Level Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- The common numerical counts are valid over any represented
subgraph satisfying the total capacity and row envelope. -/
-- Sketch: The original iteration bound theorem is generic in
-- the cap dimension, and its accuracy/row bounds are unchanged.
theorem publicCounts_valid_generic (p : Params G c) (B r : ℕ) {E : ℕ}
    (hn : n ≤ B) (hm : m ≤ B) (hW : p.W ≤ (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    (cap : Fin E → ℝ)
    (hcap : ∑ e, cap e ≤ p.auxTotalBound)
    (q : ℝ) (hq : 1 ≤ q) (hq' : q ≤ auxQualityBound B r)
    (rows : ℕ) (hrows : 2 * (rows + 1) ≤ fairRowsBound B) :
    (publicCounts B r).Valid cap p.ε q p.γ rows := by
  change (⟨fairCallsBound B r, residualMWUBound B r, correctionMWUBound B r⟩ : FairCounts).Valid
    cap p.ε q p.γ rows
  have hN : 0 < fairCallsBound B r := Nat.succ_pos _
  have hN' : iterationBudget cap (p.ε / 4) p.γ ≤ fairCallsBound B r :=
    (p.iterationBudget_le_bound B r hn hm hW hδ cap hcap).trans (Nat.le_succ _)
  have hq0 : 0 < q := by linarith
  have hη := (accuracy_bounds p.ε_pos (p.ε_le.trans (by norm_num)) hq hN).1
  have hInv := p.invFairAccuracy_le B r hn hm hW hδ
    (N := fairCallsBound B r) le_rfl hq0.le hq'
  have hres := residualMWURounds_le B r hrows hη hInv
  have hcor := correctionMWURounds_le B r hrows hq0 hq'
  have hQ : 0 < auxQualityBound B r := by unfold auxQualityBound; omega
  have hL : 0 < logCount B := logCount_pos B
  have hT := roundBound_ge B r
  have hE : 0 < invEpsBound B r := by
    unfold invEpsBound
    exact Nat.mul_pos (by decide) (pow_pos (by omega : 0 < roundBound B r) _)
  have hI : 0 < invFairAccuracyBound B r :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hN) hQ) hE
  refine ⟨hN, hN', ?_, hres, ?_, hcor⟩
  · exact Nat.mul_pos (Nat.mul_pos (by decide) hL) (pow_pos (Nat.mul_pos (by decide) hI) _)
  · exact Nat.mul_pos (Nat.mul_pos (by decide) hL) (pow_pos (Nat.mul_pos (by decide) hQ) _)


/-- The capacity sum of a packed request is at most the original
request's sum. -/
-- Sketch: Reindex local edges through their injective auxiliary
-- embedding, then extend the sum using nonnegative capacities.
theorem packedCapacity_total_le {k l : ℕ} {s : Prefix n} {x : Request n}
    (pack : IncidentPack G x.A k l) (hx : x.Valid G c s) :
    ∑ e, Request.packedCapacity (c := c) (s := s) pack e ≤
      ∑ e, x.capacity G c s e := by
  calc
    _ = ∑ e ∈ (Finset.univ : Finset (Fin (l + (k + (k + k))))).map pack.auxEdge,
        x.capacity G c s e := by
      rw [Finset.sum_map]
      apply sum_congr rfl
      intro e _
      exact pack.packedAuxCap_eq c s.top x.γ x.source x.sink e
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => hx.nonneg e)

end BlockFlow.Impl.Fair
