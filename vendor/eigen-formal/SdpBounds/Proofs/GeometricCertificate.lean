import SdpBounds.Proofs.FallbackGram
import SdpBounds.Proofs.UnrestrictedAlgebra
import SdpBounds.Proofs.SdpFromGram

/-!
# Exact finite output of the ribbon-surface argument

This structure is not a hypothesis in either headline theorem.  It records,
without suppressing constants, the precise output that the geometric and
complex-analytic part of the proof must construct for each fractional
matching.  The construction itself belongs in the separate surface proof.
-/

open scoped BigOperators RealInnerProductSpace

namespace SdpBounds

open Multigraph

/-- Equations (13)--(16) after averaging the Hersch-centered sphere map over
the unit vertex squares.  Here `2 * 8π = 16π`.  We retain every zero-weight
edge using the positive padded widths of `RibbonWeights.lean`; since the
original weight is at most twice its padded width, the band bound is
`2 * (57 / 2) * 8π = 456π`. -/
structure GeometricCertificate (G : Multigraph) (g : ℕ)
    (a : G.EdgeWeight) where
  average : G.Vertex → EuclideanSpace ℝ (Fin 3)
  center : ∑ v, average v = 0
  normSq_le_one : ∀ v, normSq (average v) ≤ 1
  deficit_bound :
    ∑ v, (1 - normSq (average v)) ≤
      16 * Real.pi * (g + 1)
  energy_bound :
    G.weightedEnergy a average ≤
      456 * Real.pi * (g + 1)

end SdpBounds
