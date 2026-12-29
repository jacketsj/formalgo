import BlockFlow.Impl.Level.HierarchyLevel
import BlockFlow.Impl.Level.CountsWork
import BlockFlow.Impl.Level.Constants
import BlockFlow.Impl.Fair.ProviderSchedule

/-!
# Opaque one-level entry point with materialized public setup

Derive the exact round/depth counts from the original input dimensions,
size envelope and per-game error exponent. Inject the public rational
parameters once, retain the actual fair schedule, and execute the
represented compact recursion. All opaque numerical operations use the
scalar interface; local sign tapes request only their actual dimensions.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Gen.CutCoords BlockFlow.Impl.Fair
open scoped ENNReal

variable {V : Type} [Inhabited V] {n m L : ℕ} {G : Digraph n m}
variable {cuts : List (Finset (Fin n))}

/-- Executable represented level with the public numerical setup. -/
def publicLevelM (x : Input V G cuts L) (B r : ℕ) : Method (Ret V) (Fin n → ℕ) := do
  let counts := (levelCountsPlan n m B r).value
  let c ← liftScalar (constantsM counts.rounds counts.depth L)
  let calls : Providers V n m := (hierarchyProviderPlan (n := n) (m := m) B r c.ε c.roundQ c.repairQ).value
  levelM x (concreteNode c.φ c.ε counts.rounds calls) counts.depth

variable {c : Fin m → ℝ} {s : Prefix n} (p : Params G c)
variable (B r : ℕ) (layers : CutLayers s.labels s.length)
variable (x : Input ℝ G layers.cuts s.length)

-- Sketch: The integer setup computes the exact prescribed counts,
-- the constant injections evaluate to their exact real values, and
-- the retained fair schedule is the certified concrete provider.
theorem publicLevelM_law (hW : p.W = (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    (publicLevelM x B r).interpret provide =
      (hierarchyLevelM p B r layers x).interpret provide := by
  unfold publicLevelM
  rw [levelCountsPlan_value p B r hW hδ, Method.interpret_bind, liftScalar_interpret,
    constantsM_eval p]
  change (PMF.pure _).bind _ = _
  rw [PMF.pure_bind, hierarchyProviderPlan_value]
  rfl

-- Sketch: Substitute the exact-linked setup law into the one-level
-- correctness theorem at the currently certified prefix.
theorem publicLevelM_almost (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W = (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    (hs : Prefix.Valid G c p.α p.β s) (hL : s.length ≤ levelCountBound B)
    (htop : x.top = s.top) (hc : x.capacity = c) :
    Almost ((publicLevelM x B r).interpret provide)
      (fun Q => Success G c s.top Q p.α p.β) (↑(p.depth * n) * ENNReal.ofReal p.δ) := by
  rw [publicLevelM_law p B r layers x hW hδ]
  exact hierarchyLevelM_almost p B r layers x hn hm hW.le hδ hs hL htop hc

-- Sketch: The public constant setup injects four scalar values.
-- The counts and fair schedule are fixed on every reply path; apply
-- the concrete level fee to arbitrary injected values.
theorem publicLevelM_within (hCost : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W = (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    (hL : s.length ≤ levelCountBound B) :
    (publicLevelM x B r).Within (queryFee hCost)
      (4 + levelPolynomial B r * (1 + n + 2 * m)) := by
  unfold publicLevelM
  rw [levelCountsPlan_value p B r hW hδ]
  refine (liftScalar_within (constantsM_within p.T p.depth s.length hCost)).bind ?_
  intro c'
  rw [hierarchyProviderPlan_value]
  exact hierarchyLevel_within_poly x B r p.T p.depth hCost hn hm hL
    (p.T_le_roundBound B r hn hm hW.le hδ) (p.depth_le_depthBound B r hn hm hW.le hδ)
    c'.φ c'.ε c'.roundQ c'.repairQ

end BlockFlow.Impl.Level
