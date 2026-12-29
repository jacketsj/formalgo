import BlockFlow.Impl.Level.RoundedNode
import BlockFlow.Impl.Level.PublicLevel

/-!
# Rounded public one-level entry point

All public counts, fair provider qualities and failure exponents
are unchanged. The grid denominator is computed from the same public
round count. The actual local method uses only its fixed-grid replay
and greedy matching, with existing fair and recursive contracts.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Gen.CutCoords BlockFlow.Impl.Fair
open scoped ENNReal

variable {V : Type} [Inhabited V] {n m L : ℕ} {G : Digraph n m}
variable {cuts : List (Finset (Fin n))}

/-- Public rounded level with a grid-specific finite rounding method. -/
def roundedPublicLevelM (round : ℕ → V → Method (OpRet V) V)
    (x : Input V G cuts L) (B r : ℕ) : Method (Ret V) (Fin n → ℕ) := do
  let counts := (levelCountsPlan n m B r).value
  let c ← liftScalar (constantsM counts.rounds counts.depth L)
  let calls : Providers V n m := (hierarchyProviderPlan (n := n) (m := m) B r c.ε c.roundQ c.repairQ).value
  levelM x (roundedConcreteNode c.φ c.ε counts.rounds (round (cmgGrid B r counts.rounds)) calls) counts.depth

variable {c : Fin m → ℝ} {s : Prefix n} (p : Params G c)
variable (B r : ℕ) (layers : CutLayers s.labels s.length)
variable (x : Input ℝ G layers.cuts s.length)

-- Sketch: The public setup evaluates to the original parameters.
-- Apply the rounded concrete-level law with the same fair provider
-- guarantees at each certified parent.
theorem roundedPublicLevel_almost (round : ℕ → ℝ → Method (OpRet ℝ) ℝ)
    (hround : ∀ D z, evalExact (round D z) = gridFloorReal D z)
    (hn : n ≤ B) (hm : m ≤ B) (hW : p.W = (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    (hs : Prefix.Valid G c p.α p.β s) (hL : s.length ≤ levelCountBound B)
    (htop : x.top = s.top) (hc : x.capacity = c) :
    Almost ((roundedPublicLevelM round x B r).interpret provide)
      (fun Q => Success G c s.top Q p.α p.β) (↑(p.depth * n) * ENNReal.ofReal p.δ) := by
  unfold roundedPublicLevelM
  rw [levelCountsPlan_value p B r hW hδ, Method.interpret_bind, liftScalar_interpret, constantsM_eval p]
  change Almost ((PMF.pure _).bind _) _ _
  rw [PMF.pure_bind, hierarchyProviderPlan_value]
  exact roundedConcreteLevel_almost (p.atPrefix s) x htop hc _ _
    (hierarchyProviders_available p B r hn hm hW.le hδ hs hL layers x)
    B r hn hm hW.le hδ (hround _)

end BlockFlow.Impl.Level
