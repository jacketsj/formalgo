import SdpBounds.Proofs.Internal.Multigraph
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The two embedding SDPs

These are Definitions 1.1 and 1.2 of the supplied paper.  The infimum form is
used here so that existence of a minimizer is a theorem rather than part of a
definition.
-/

open scoped BigOperators

namespace SdpBounds.Multigraph

/-- The paper's Euclidean target `ℝ^|V|`. -/
abbrev Target (G : Multigraph) :=
  EuclideanSpace ℝ (Fin (Fintype.card G.Vertex))

/-- A nonnegative vertex potential in the SDP. -/
abbrev Potential (G : Multigraph) := G.Vertex → ℝ

/-- An assignment of a Euclidean vector to every vertex. -/
abbrev Assignment (G : Multigraph) := G.Vertex → G.Target

/-- Squared Euclidean norm. -/
noncomputable def normSq {E : Type*} [Norm E] (x : E) : ℝ := ‖x‖ ^ 2

/-- The common constraints in Definitions 1.1 and 1.2. -/
def Feasible (G : Multigraph) (f : G.Assignment) (y : G.Potential) : Prop :=
  (∀ v, 0 ≤ y v) ∧
  (∑ v, f v) = 0 ∧
  (∑ v, normSq (f v)) = 1 ∧
  (∀ e, normSq (f (G.source e) - f (G.target e)) ≤
    y (G.source e) + y (G.target e))

/-- The pointwise constraint in the `ξ`-centered SDP. -/
def PointwiseNormBound (G : Multigraph) (ξ : ℝ) (f : G.Assignment) : Prop :=
  ∀ v, normSq (f v) ≤ ξ / Fintype.card G.Vertex

/-- Objective value of a vertex potential. -/
def potentialCost (G : Multigraph) (y : G.Potential) : ℝ := ∑ v, y v

/-- Objective values attained by feasible unrestricted embeddings. -/
def unpointwiseNormValues (G : Multigraph) : Set ℝ :=
  {c | ∃ f y, G.Feasible f y ∧ G.potentialCost y = c}

/-- Objective values attained by feasible `ξ`-centered embeddings. -/
def pointwiseNormValues (G : Multigraph) (ξ : ℝ) : Set ℝ :=
  {c | ∃ f y, G.Feasible f y ∧ G.PointwiseNormBound ξ f ∧
    G.potentialCost y = c}

/-- The unrestricted embedding SDP value `γ⁽ⁿ⁾(G)`. -/
noncomputable def gamma (G : Multigraph) : ℝ :=
  sInf G.unpointwiseNormValues

/-- The `ξ`-centered embedding SDP value `γ⁽ⁿ⁾_ξ(G)`. -/
noncomputable def gammaXi (G : Multigraph) (ξ : ℝ) : ℝ :=
  sInf (G.pointwiseNormValues ξ)

end SdpBounds.Multigraph
