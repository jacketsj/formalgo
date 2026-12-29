import BlockFlow.Impl.Level.HierarchyBudget

/-!
# Complete exact-linked represented clustering level

Instantiate every compact node with the actual fair callbacks on the
packed family, using the current certified hierarchy prefix. The
level returns original-index output labels with the probabilistic
mixing/routing guarantee and the explicit all-reply resource bound.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.CutCoords
open BlockFlow.Approx BlockFlow.Approx.Level BlockFlow.Impl.Fair
open scoped ENNReal

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} {s : Prefix n}
variable (p : Params G c) (B r : ℕ) (layers : CutLayers s.labels s.length)
variable (x : Input ℝ G layers.cuts s.length)

/-- Exact scalar parameterization of the actual represented level.
The opaque numerical entry point supplies the same five parameters. -/
noncomputable def hierarchyLevelM : Method (Ret ℝ) (Fin n → ℕ) :=
  let p' := p.atPrefix s
  let roundQ := p'.auxQuality s.length p.α p.β p'.roundβ
  let repairQ := p'.auxQuality s.length p.α p.β p'.repairβ
  levelM x (concreteNode p'.φ p'.ε p'.T (hierarchyProviders B r p'.ε roundQ repairQ)) p'.depth

-- Sketch: The certified prefix and current parent invariant justify
-- both actual local fair callbacks. The represented node and recursive
-- driver transport their resulting split guarantees to the root labels.
theorem hierarchyLevelM_almost (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    (hs : Prefix.Valid G c p.α p.β s) (hL : s.length ≤ levelCountBound B)
    (htop : x.top = s.top) (hc : x.capacity = c) :
    Almost ((hierarchyLevelM p B r layers x).interpret provide)
      (fun Q => Success G c s.top Q p.α p.β)
      (↑(p.depth * n) * ENNReal.ofReal p.δ) :=
  concreteLevel_almost (p.atPrefix s) x htop hc _
    (hierarchyProviders_available p B r hn hm hW hδ hs hL layers x)

-- Sketch: The public parameter bounds apply equally to every prefix;
-- changing the prefix changes only top labels. Use the concrete
-- level's polynomial bound at these round and depth counts.
theorem hierarchyLevelM_within (hCost : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    (hL : s.length ≤ levelCountBound B) :
    (hierarchyLevelM p B r layers x).Within (queryFee hCost)
      (levelPolynomial B r * (1 + n + 2 * m)) :=
  hierarchyLevel_within_poly x B r p.T p.depth hCost hn hm hL
    (p.T_le_roundBound B r hn hm hW hδ) (p.depth_le_depthBound B r hn hm hW hδ)
    _ _ _ _

end BlockFlow.Impl.Level
