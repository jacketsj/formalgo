import BlockFlow.Approx.Level.Risk
import BlockFlow.Approx.Level.BoundsFamily

/-!
# L10: sparse cut oracle from hierarchical clustering

LRW §5.1, Theorem 4.1. Each successful hierarchy yields a list of
nonempty cuts, covering all singletons and meeting the explicit
quality and overlap bounds. The same law works for every valid
enumeration of the refinement cells, including repeated cells on
different levels.
-/

namespace BlockFlow.Approx.Level

open Engine BlockFlow.Gen.CutCoords
open scoped ENNReal

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
variable (p : Params G c) (provider : Prefix n → Service n)
    (enumerate : ∀ P : ℕ → Fin n → ℕ, CutLayers P p.levels)

/-- Sample a hierarchy and enumerate its refinement cells. -/
noncomputable def cutLaw : PMF (List (Finset (Fin n))) :=
  (hierarchyLaw (drawPartition p provider) p.levels).map (fun P => (enumerate P).cuts)

variable {p provider} {B a : ℕ} {δ ε : ℝ≥0∞}

-- Sketch: At the final level the crossing degree vanishes. Use the
-- uniform congestion envelopes and the bound on the level count.
theorem Tuned.guarantee (ht : Tuned p B a) {P : ℕ → Fin n → ℕ}
    (h : Hyp G c P p.levels p.α p.β) (layers : CutLayers P p.levels) :
    SparseGuarantee G c layers.cuts (qualityBound B (gameExponent a)) (levelCountBound B) :=
  layers.sparseGuarantee_bound p.pos h (p.no_cross h)
    (p.levelBudget_le B ht.vertices ht.edges ht.capacity)
    (p.alpha_le_bound _ _ ht.vertices ht.edges ht.capacity ht.accuracy)
    (p.beta_le_bound _ _ ht.vertices ht.edges ht.capacity ht.accuracy)

-- Sketch: Push the hierarchy guarantee through enumeration and
-- absorb all conditional game and repair errors in the target.
theorem cutLaw_almost (ht : Tuned p B a) (h : Available p provider δ ε)
    (hr : δ + ε ≤ 4 * ENNReal.ofReal p.δ) :
    Almost (cutLaw p provider enumerate)
      (fun cuts => SparseGuarantee G c cuts (qualityBound B (gameExponent a)) (levelCountBound B))
      (ENNReal.ofReal (1 / ((B : ℝ) + 1) ^ a)) := by
  apply Almost.map
  exact (h.almost.monoOn (fun P _ hp => ht.guarantee hp (enumerate P))).trans (ht.risk hr)

end BlockFlow.Approx.Level
