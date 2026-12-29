import Formalgo.Data.MultiDigraph
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.NumberTheory.Harmonic.Defs

/-!
# Directed vertex expansion and edge conductance
Balanced directed vertex expansion, directed edge conductance, and ball-entropy profile.
-/

namespace Formalgo.DirectedCuts

/-- Total vertex measure `π(S) = ∑_{v ∈ S} π(v)`. -/
noncomputable def mass {V : Type*} [Fintype V] (π : V → ℝ) (S : Set V) : ℝ :=
  ∑ v, S.indicator π v

/-- Probability measure `π(v) = w(v) / ∑_u w(u)` induced by vertex weights `w`. -/
noncomputable def normalizeWeight {V : Type*} [Fintype V] (w : V → ℕ) : V → ℝ :=
  fun v => (w v : ℝ) / ∑ u, (w u : ℝ)

/-- Directed vertex expansion `min(π(∂⁺S), π(∂⁺Sᶜ)) / min(π(S), π(Sᶜ))`. -/
noncomputable def vertexExpansion {V E : Type*} [Fintype V]
    (G : MultiDigraph V E) (π : V → ℝ) (S : Set V) : ℝ :=
  min (mass π (G.vertexBoundary S)) (mass π (G.vertexBoundary Sᶜ)) /
    min (mass π S) (mass π Sᶜ)

/-- Total incident capacity `vol(S) = ∑_{v ∈ S} (inflow(v) + outflow(v))`. -/
noncomputable def cutVolume {V E : Type*} [Fintype V] [Fintype E]
    (G : MultiDigraph V E) (cap : G.edgeSet → ℕ) (S : Set V) : ℝ :=
  mass (fun v => ((G.inflow cap v + G.outflow cap v : ℕ) : ℝ)) S

/-- Directed edge conductance `min(cut(S), cut(Sᶜ)) / min(vol(S), vol(Sᶜ))`. -/
noncomputable def edgeConductance {V E : Type*} [Fintype V] [Fintype E]
    (G : MultiDigraph V E) (cap : G.edgeSet → ℕ) (S : Set V) : ℝ :=
  min ((G.cutCapacity cap S : ℕ) : ℝ) ((G.cutCapacity cap Sᶜ : ℕ) : ℝ) /
    min (cutVolume G cap S) (cutVolume G cap Sᶜ)

/-- Closed radius-`r` hop ball `{u | edist_Γ(v, u) ≤ r}` (excluding vertices in other connected
components, where `edist = ⊤`). -/
def hopBall {V : Type*} (Γ : SimpleGraph V) (v : V) (r : ℕ) : Set V :=
  {u | Γ.edist v u ≤ r}

/-- Ball-entropy profile `Ξ_π(Γ) = inf_{r ≥ 1} (∑_v π(v) log(π(B_r(v)) / π(v)) + r) / H_r`,
where `H_r` is the `r`-th harmonic number. Taking `r = 1` gives `Ξ_π(Γ) ≤ 1 + log(Δ + 1)`
for uniform `π` on graphs of maximum degree `Δ`. -/
noncomputable def ballEntropy {V : Type*} [Fintype V] (π : V → ℝ) (Γ : SimpleGraph V) : ℝ :=
  ⨅ r : ℕ+,
    ((∑ v, π v * Real.log (mass π (hopBall Γ v r) / π v)) + (r : ℝ)) / (harmonic r : ℝ)

end Formalgo.DirectedCuts
