import BlockFlow.Impl.Hierarchy.RationalHierarchyLink
import BlockFlow.Impl.Hierarchy.RoundedWork

/-!
# Finite graph service for rational split weights

The actual trimmed split weights are rational on a shared grid.
Multiply them by exactly the same public dyadic factor as the
original graph service. The rounded finite hierarchy uses the
existing shape and error exponent. Its output's row layout and
sparse cut guarantee transfer back by homogeneity.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec BlockFlow.Approx.Level BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Sampling BlockFlow.Gen.CutCoords

variable {n m : ℕ}

/-- Execute on the actual split graph and its unscaled rational weights.
The outer unsupported-scalar option is propagated as graph failure. -/
def finiteGraphM (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ) :
    Method Level.SignRet (Option (Family n)) := do
  let B := Online.bound ell
  if n ≤ B ∧ m ≤ B then
    let z : ℚ := 2 ^ (25 * ell)
    let y ← finiteBuilder G (fun e => z * w e) B (a + 1)
    pure y.join
  else pure none

-- Sketch: The dyadic scale is positive, the scaled capacity values
-- are in the public envelope, and the coupled finite hierarchy has
-- the same risk and quality. Homogeneity transfers its cut guarantee.
theorem finiteGraph_almost_of_fair (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ)
    (hf : FairLink (Online.bound ell) (gameExponent (a + 1)))
    (hB : 1 ≤ Online.bound ell) (hn : n ≤ Online.bound ell) (hm : m ≤ Online.bound ell)
    (hc : ∀ e, 1 ≤ (2 : ℚ) ^ (25 * ell) * w e)
    (hcap : ∀ e, (2 : ℚ) ^ (25 * ell) * w e ≤ (Online.bound ell : ℚ) + 1) :
    Almost ((finiteGraphM G w ell a).interpret Level.signProvide)
      (Constructed G (fun e => (w e : ℝ)) (Online.bound ell) (a + 1))
      (ENNReal.ofReal (1 / ((Online.bound ell : ℝ) + 1) ^ (a + 1))) := by
  let B := Online.bound ell
  let z : ℚ := 2 ^ (25 * ell)
  have h := finiteBuilder_almost_of_fair G (fun e => z * w e) B (a + 1) hf hB hn hm hc hcap
  unfold finiteGraphM
  rw [if_pos ⟨hn, hm⟩, Method.interpret_bind]
  apply Level.risk_mono (h.bind (ε := 0) ?_) (by rw [add_zero])
  intro y _ hy
  obtain ⟨u, rfl, hu⟩ := hy
  obtain ⟨cuts, xs, hu, hx, hgood⟩ := hu
  apply Almost.pure_of
  refine ⟨cuts, xs, hu, hx, ?_⟩
  have hscaled : (fun e => ((z * w e : ℚ) : ℝ)) = (z : ℝ) • (fun e => (w e : ℝ)) := by
    funext e; simp
  rw [hscaled] at hgood
  apply unscale (show 0 < (z : ℝ) by dsimp [z]; positivity) hgood

end BlockFlow.Impl.Services
