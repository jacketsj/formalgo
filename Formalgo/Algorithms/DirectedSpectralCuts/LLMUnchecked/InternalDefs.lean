import Formalgo.Data.MultiDigraph
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.ENNReal.Basic

set_option linter.all false

/-!
# Internal directed spectral expansion and cut definitions
-/

namespace Formalgo.Algorithms.DirectedSpectralCuts

open scoped ENNReal

/-- Total mass `π(S) = ∑_{v ∈ S} π(v)`. -/
noncomputable def mass {n : ℕ} (π : Fin n → ℝ) (S : Set (Fin n)) : ℝ :=
  open Classical in ∑ v : Fin n, if v ∈ S then π v else 0

/-- Probability measure `π(v) = w(v) / ∑_u w(u)` from positive integer vertex weights `w`. -/
noncomputable def normalizeWeight {n : ℕ} (w : Fin n → ℕ) : Fin n → ℝ :=
  fun v => (w v : ℝ) / ∑ u : Fin n, (w u : ℝ)

/-- Extended capacity value (`none ↦ ∞`, `some k ↦ k`). -/
def capVal : Option ℕ → ℝ≥0∞
  | none => ⊤
  | some k => (k : ℝ≥0∞)

/-- Mixed-capacity cut cost `cut_c(S) = ∑_{v ∉ S} min(cV(v), ∑_{e ∈ E(S, v)} cE(e))`
(intended when every arc has a finite `cE` or a finite head `cV`). -/
noncomputable def cutCost {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cV : Fin n → ℝ≥0∞) (cE : G.edgeSet → ℝ≥0∞) (S : Set (Fin n)) : ℝ :=
  open Classical in
  ∑ v ∈ Finset.univ.filter (· ∉ S),
    (min (cV v) (∑ e ∈ (Finset.univ : Finset G.edgeSet).filter fun e =>
      (G.endpoints e).1 ∈ S ∧ (G.endpoints e).2 = v, cE e)).toReal

/-- Directed expansion `ψ⃗_{π,c}(S) = min(cut_c(S), cut_c(Sᶜ)) / min(π(S), π(Sᶜ))`. -/
noncomputable def expansion {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (π : Fin n → ℝ)
    (cV : Fin n → ℝ≥0∞) (cE : G.edgeSet → ℝ≥0∞) (S : Set (Fin n)) : ℝ :=
  min (cutCost G cV cE S) (cutCost G cV cE Sᶜ) / min (mass π S) (mass π Sᶜ)

/-- Capacity-to-measure ratio `M_{c/π} = max_v min(cV(v), cE(δ⁻(v))) / π(v)` (note `G.inflow cE`
includes self-loops). -/
noncomputable def capRatio {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (π : Fin n → ℝ)
    (cV : Fin n → ℝ≥0∞) (cE : G.edgeSet → ℝ≥0∞) : ℝ :=
  open Classical in
  if h : 0 < n then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun v =>
      (min (cV v) (G.inflow cE v)).toReal / π v
  else 0

/-- Shadow graph `Γ_c`: undirected edges `{u, v}` where some arc `(u, v)` or `(v, u)` enters a
vertex-bottlenecked head (`cV(head) < cE(δ⁻(head))`). -/
def shadowGraph {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cV : Fin n → ℝ≥0∞) (cE : G.edgeSet → ℝ≥0∞) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => ∃ e : G.edgeSet, G.endpoints e = (u, v) ∧ cV v < G.inflow cE v

/-- Closed radius-`r` hop ball `{u | dist_Γ(v, u) ≤ r}`. -/
def closedBall {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) (r : ℕ) : Set (Fin n) :=
  {u | Γ.edist v u ≤ r}

/-- Ball-entropy profile `Ξ_π(Γ)`: infimum over hop radii `r ≥ 1` of
`(∑_v π(v) log(π(B_r(v)) / π(v)) + r) / H_r`. Informally, this equals `1` on edgeless graphs,
`O(1 + log Δ)` on max-degree-`Δ` graphs, and `O(log n / log log n)` on general graphs. -/
noncomputable def ballEntropy {n : ℕ} (π : Fin n → ℝ) (Γ : SimpleGraph (Fin n)) : ℝ :=
  sInf {x : ℝ | ∃ r : ℕ, 1 ≤ r ∧
    x = ((∑ v : Fin n, π v * Real.log (mass π (closedBall Γ v r) / π v)) + (r : ℝ)) /
        (∑ i ∈ Finset.Icc 1 r, (1 : ℝ) / (i : ℝ))}

/-- A `c`-bounded circulation on `G`. -/
def IsCirculation {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cV : Fin n → ℝ≥0∞) (cE : G.edgeSet → ℝ≥0∞) (x : G.edgeSet → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ e, ENNReal.ofReal (x e) ≤ cE e) ∧
  (∀ v, G.inflow x v = G.outflow x v) ∧ (∀ v, ENNReal.ofReal (G.inflow x v) ≤ cV v)

/-- `π`-weighted squared `L²`-norm `∑_v π(v) ‖f(v)‖₂²`. -/
def normSq {n k : ℕ} (π : Fin n → ℝ) (f : Fin n → Fin k → ℝ) : ℝ :=
  ∑ v : Fin n, π v * ∑ j : Fin k, (f v j) ^ 2

/-- `f` has zero `π`-weighted mean in every coordinate. -/
def IsCentred {n k : ℕ} (π : Fin n → ℝ) (f : Fin n → Fin k → ℝ) : Prop :=
  ∀ j : Fin k, ∑ v : Fin n, π v * f v j = 0

/-- `f` is `π`-centred, has unit `L²(π)`-norm, and satisfies `‖f(v)‖₂² ≤ κ` pointwise. -/
def IsBalanced {n k : ℕ} (π : Fin n → ℝ) (κ : ℝ≥0∞) (f : Fin n → Fin k → ℝ) : Prop :=
  IsCentred π f ∧ normSq π f = 1 ∧ ∀ v : Fin n, ENNReal.ofReal (∑ j : Fin k, (f v j) ^ 2) ≤ κ

/-- Unit `L²(π)` normalization of `f`. -/
noncomputable def normalizeEmbed {n k : ℕ} (π : Fin n → ℝ) (f : Fin n → Fin k → ℝ) :
    Fin n → Fin k → ℝ :=
  fun v j => f v j / Real.sqrt (normSq π f)

/-- Circulation-reweighted embedding cost `sup_{x ∈ C(G, c)} ∑_e x(e) ‖f(u) - f(v)‖₂²`
(bounded whenever every arc has a finite `cE` or a finite head `cV`). -/
noncomputable def embedCost {n m k : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cV : Fin n → ℝ≥0∞) (cE : G.edgeSet → ℝ≥0∞) (f : Fin n → Fin k → ℝ) : ℝ :=
  open Classical in
  sSup {r : ℝ | ∃ x, IsCirculation G cV cE x ∧
    r = ∑ e : G.edgeSet, x e *
      ∑ j : Fin k, (f (G.endpoints e).1 j - f (G.endpoints e).2 j) ^ 2}

/-- Directed spectral expansion `γ_κ(G, π, c)` (with `κ = ∞` giving `γ_∞`; nonempty whenever
`n ≥ 2` and either `κ = ∞` or `1 ≤ κ` with `π(v) ≤ κ / (1 + κ)` for all `v`). -/
noncomputable def spectralExpansion {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (π : Fin n → ℝ)
    (cV : Fin n → ℝ≥0∞) (cE : G.edgeSet → ℝ≥0∞) (κ : ℝ≥0∞) : ℝ :=
  sInf {r : ℝ | ∃ f : Fin n → Fin n → ℝ, IsBalanced π κ f ∧ r = embedCost G cV cE f}

end Formalgo.Algorithms.DirectedSpectralCuts
