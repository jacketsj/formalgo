import SdpBounds.Proofs.GramFactor
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The finite covering LP, from Farkas separation

For nonnegative edge demands `d`, the dual of

`min ∑ v, y v` subject to `y ≥ 0` and `y(source e)+y(target e) ≥ d e`

is the fractional-matching packing problem.  The proof below uses Mathlib's
general Farkas separation theorem.  The image of the positive cone is closed
only up to the closure built into `ProperCone.map`; that is sufficient for the
infimum form of the SDP and is unpacked quantitatively later.
-/

open scoped BigOperators

namespace SdpBounds
namespace CoveringDual

open Multigraph

variable (G : Multigraph)

/-- Coordinates are, respectively, vertex variables, edge slacks, and the
objective slack.  A function space is used so the order is pointwise. -/
abbrev ConeDomain := (G.Vertex ⊕ G.Edge ⊕ Unit) → ℝ

/-- Coordinates are edge demands and the objective value. -/
abbrev ConeTarget := (G.Edge ⊕ Unit) → ℝ

def domainY (w : ConeDomain G) : G.Potential :=
  fun v => w (.inl v)

def domainZ (w : ConeDomain G) : G.EdgeWeight :=
  fun e => w (.inr (.inl e))

def domainT (w : ConeDomain G) : ℝ :=
  w (.inr (.inr ()))

def packTarget (d : G.EdgeWeight) (B : ℝ) : ConeTarget G
  | .inl e => d e
  | .inr _ => B

@[simp] theorem packTarget_edge (d : G.EdgeWeight) (B : ℝ) (e : G.Edge) :
    packTarget G d B (.inl e) = d e := rfl

@[simp] theorem packTarget_cost (d : G.EdgeWeight) (B : ℝ) :
    packTarget G d B (.inr ()) = B := rfl

def incidencePotential (y : G.Potential) : G.EdgeWeight :=
  fun e => y (G.source e) + y (G.target e)

def coveringMapLinear : ConeDomain G →ₗ[ℝ] ConeTarget G where
  toFun w
    | .inl e => incidencePotential G (domainY G w) e - domainZ G w e
    | .inr _ => (∑ v, domainY G w v) + domainT G w
  map_add' x y := by
    funext i
    cases i with
    | inl e =>
        simp [incidencePotential, domainY, domainZ]
        ring
    | inr u =>
        cases u
        simp [domainY, domainT, Finset.sum_add_distrib]
        ring
  map_smul' c x := by
    funext i
    cases i with
    | inl e => simp [incidencePotential, domainY, domainZ]; ring
    | inr u =>
        cases u
        simp only [domainY, domainT, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [← Finset.mul_sum]
        ring

noncomputable def coveringMap
    [Nonempty G.Vertex] [Nonempty G.Edge] :
    ConeDomain G →L[ℝ] ConeTarget G :=
  ⟨coveringMapLinear G,
    (coveringMapLinear G).continuous_of_finiteDimensional⟩

noncomputable def coveringCone
    [Nonempty G.Vertex] [Nonempty G.Edge] :
    ProperCone ℝ (ConeTarget G) :=
  (ProperCone.positive ℝ (ConeDomain G)).map (coveringMap G)

theorem coveringMap_mem_coveringCone
    [Nonempty G.Vertex] [Nonempty G.Edge]
    (w : ConeDomain G) (hw : 0 ≤ w) :
    coveringMap G w ∈ coveringCone G := by
  change coveringMap G w ∈
    (ProperCone.positive ℝ (ConeDomain G)).map (coveringMap G)
  rw [ProperCone.mem_map]
  apply subset_closure
  change ∃ x ∈ ProperCone.positive ℝ (ConeDomain G),
    (coveringMap G : ConeDomain G →ₗ[ℝ] ConeTarget G) x =
      coveringMap G w
  exact ⟨w, by simpa using hw, rfl⟩

def edgeCoeff [Nonempty G.Edge]
    (φ : StrongDual ℝ (ConeTarget G)) (e : G.Edge) : ℝ :=
  φ (Pi.single (.inl e) 1)

def costCoeff [Nonempty G.Edge]
    (φ : StrongDual ℝ (ConeTarget G)) : ℝ :=
  φ (Pi.single (.inr ()) 1)

theorem target_eq_sum_basis [Nonempty G.Edge]
    (d : G.EdgeWeight) (B : ℝ) :
    packTarget G d B =
      (∑ e, d e • Pi.single (.inl e) 1) +
        B • Pi.single (.inr ()) 1 := by
  classical
  funext i
  cases i with
  | inl e =>
      simp only [packTarget_edge, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      simp
  | inr u =>
      cases u
      simp only [packTarget_cost, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      simp

theorem functional_eval [Nonempty G.Edge]
    (φ : StrongDual ℝ (ConeTarget G)) (d : G.EdgeWeight) (B : ℝ) :
    φ (packTarget G d B) =
      (∑ e, edgeCoeff G φ e * d e) + costCoeff G φ * B := by
  classical
  rw [target_eq_sum_basis G d B, map_add, map_sum, map_smul]
  simp only [map_smul, edgeCoeff, costCoeff, smul_eq_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    ring
  · ring

theorem incidence_single_sum
    (p : G.EdgeWeight) (v : G.Vertex) :
    (∑ e, p e * incidencePotential G
      (Pi.single v (1 : ℝ) : G.Potential) e) =
      G.weightedDegree p v := by
  classical
  unfold Multigraph.weightedDegree
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : G.source e = v
  · have ht : G.target e ≠ v := by
      intro h
      exact G.loopless e (hs.trans h.symm)
    have hsv :
        (Pi.single v (1 : ℝ) : G.Potential) (G.source e) = 1 := by
      rw [hs, Pi.single_eq_same]
    have htv :
        (Pi.single v (1 : ℝ) : G.Potential) (G.target e) = 0 := by
      rw [Pi.single_eq_of_ne]
      exact ht
    simp [incidencePotential, Multigraph.Incident, hs, ht, hsv, htv]
  · by_cases ht : G.target e = v
    · have hsv :
          (Pi.single v (1 : ℝ) : G.Potential) (G.source e) = 0 := by
        rw [Pi.single_eq_of_ne]
        exact hs
      have htv :
          (Pi.single v (1 : ℝ) : G.Potential) (G.target e) = 1 := by
        rw [ht, Pi.single_eq_same]
      simp [incidencePotential, Multigraph.Incident, hs, ht, hsv, htv]
    · have hsv :
          (Pi.single v (1 : ℝ) : G.Potential) (G.source e) = 0 := by
        rw [Pi.single_eq_of_ne]
        exact hs
      have htv :
          (Pi.single v (1 : ℝ) : G.Potential) (G.target e) = 0 := by
        rw [Pi.single_eq_of_ne]
        exact ht
      simp [incidencePotential, Multigraph.Incident, hs, ht, hsv, htv]

def edgeSlackUnit (e : G.Edge) : ConeDomain G :=
  Pi.single (.inr (.inl e)) 1

def costSlackUnit : ConeDomain G :=
  Pi.single (.inr (.inr ())) 1

def vertexUnit (v : G.Vertex) : ConeDomain G :=
  Pi.single (.inl v) 1

theorem coveringMap_edgeSlackUnit
    [Nonempty G.Vertex] [Nonempty G.Edge] (e : G.Edge) :
    coveringMap G (edgeSlackUnit G e) =
      -Pi.single (.inl e) 1 := by
  classical
  funext i
  cases i with
  | inl e' =>
      simp [coveringMap, coveringMapLinear, edgeSlackUnit,
        domainY, domainZ, incidencePotential, Pi.single_apply]
  | inr u =>
      cases u
      simp [coveringMap, coveringMapLinear, edgeSlackUnit,
        domainY, domainT, Pi.single_apply]

theorem coveringMap_costSlackUnit
    [Nonempty G.Vertex] [Nonempty G.Edge] :
    coveringMap G (costSlackUnit G) =
      Pi.single (.inr ()) 1 := by
  classical
  funext i
  cases i with
  | inl e =>
      simp [coveringMap, coveringMapLinear, costSlackUnit,
        domainY, domainZ, incidencePotential, Pi.single_apply]
  | inr u =>
      cases u
      simp [coveringMap, coveringMapLinear, costSlackUnit,
        domainY, domainT, Pi.single_apply]

theorem coveringMap_vertexUnit
    [Nonempty G.Vertex] [Nonempty G.Edge] (v : G.Vertex) :
    coveringMap G (vertexUnit G v) =
      packTarget G
        (incidencePotential G (Pi.single v (1 : ℝ) : G.Potential)) 1 := by
  classical
  funext i
  cases i with
  | inl e =>
      simp [coveringMap, coveringMapLinear, vertexUnit,
        domainY, domainZ, incidencePotential, Pi.single_apply]
  | inr u =>
      cases u
      simp [coveringMap, coveringMapLinear, vertexUnit,
        domainY, domainT, Pi.single_apply]

/-- Farkas alternative in the exact form used below: if every fractional
matching prices `d` by at most `B`, then `(d,B)` belongs to the closed covering
cone. -/
theorem mem_coveringCone_of_forall_fractional
    [Nonempty G.Vertex] [Nonempty G.Edge]
    (d : G.EdgeWeight) (B : ℝ)
    (hdual : ∀ a, G.IsFractionalMatching a → ∑ e, a e * d e ≤ B) :
    packTarget G d B ∈ coveringCone G := by
  by_contra hmem
  obtain ⟨φ, hφcone, hφneg⟩ :=
    (coveringCone G).hyperplane_separation_point hmem
  let p : G.EdgeWeight := edgeCoeff G φ
  let q : ℝ := costCoeff G φ
  have hp (e : G.Edge) : p e ≤ 0 := by
    have hw : 0 ≤ edgeSlackUnit G e :=
      (Pi.single_nonneg.mpr zero_le_one)
    have hc := hφcone (coveringMap G (edgeSlackUnit G e))
      (coveringMap_mem_coveringCone G _ hw)
    rw [coveringMap_edgeSlackUnit, map_neg] at hc
    change 0 ≤ -(p e) at hc
    linarith
  have hq : 0 ≤ q := by
    have hw : 0 ≤ costSlackUnit G :=
      (Pi.single_nonneg.mpr zero_le_one)
    have hc := hφcone (coveringMap G (costSlackUnit G))
      (coveringMap_mem_coveringCone G _ hw)
    rw [coveringMap_costSlackUnit] at hc
    exact hc
  have hdegree (v : G.Vertex) :
      0 ≤ G.weightedDegree p v + q := by
    have hw : 0 ≤ vertexUnit G v :=
      (Pi.single_nonneg.mpr zero_le_one)
    have hc := hφcone (coveringMap G (vertexUnit G v))
      (coveringMap_mem_coveringCone G _ hw)
    rw [coveringMap_vertexUnit, functional_eval G φ] at hc
    change 0 ≤
      (∑ e, p e * incidencePotential G
        (Pi.single v (1 : ℝ) : G.Potential) e) + q * 1 at hc
    simpa only [incidence_single_sum, mul_one] using hc
  have hqpos : 0 < q := by
    apply hq.lt_of_ne
    intro hq0
    have hqzero : q = 0 := hq0.symm
    have hpzero : p = 0 := by
      funext e
      let v := G.source e
      have hdegNonpos : G.weightedDegree p v ≤ 0 := by
        unfold Multigraph.weightedDegree
        exact Finset.sum_nonpos fun e' _ => hp e'
      have hdegZero : G.weightedDegree p v = 0 := by
        have h := hdegree v
        rw [hqzero, add_zero] at h
        exact le_antisymm hdegNonpos h
      have hall :
          ∀ e' ∈ (Finset.univ.filter fun e' => G.Incident v e'),
            p e' = 0 := by
        apply (Finset.sum_eq_zero_iff_of_nonpos
          (fun e' _ => hp e')).mp
        simpa only [Multigraph.weightedDegree] using hdegZero
      exact hall e (Finset.mem_filter.mpr
        ⟨Finset.mem_univ e, G.incident_source e⟩)
    have heval := functional_eval G φ d B
    change φ (packTarget G d B) =
      (∑ e, p e * d e) + q * B at heval
    rw [hpzero, hqzero] at heval
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at heval
    rw [heval] at hφneg
    linarith
  let a : G.EdgeWeight := fun e => -(p e) / q
  have ha : G.IsFractionalMatching a := by
    constructor
    · intro e
      dsimp only [a]
      exact div_nonneg (neg_nonneg.mpr (hp e)) hq
    · intro v
      unfold Multigraph.weightedDegree
      dsimp only [a]
      rw [← Finset.sum_div]
      rw [show
        (∑ e with G.Incident v e, -p e) =
          -(∑ e with G.Incident v e, p e) by
            rw [Finset.sum_neg_distrib]]
      rw [div_le_iff₀ hqpos]
      have hd := hdegree v
      unfold Multigraph.weightedDegree at hd
      linarith
  have hprice := hdual a ha
  have heval := functional_eval G φ d B
  change φ (packTarget G d B) =
    (∑ e, p e * d e) + q * B at heval
  have hstrict : B < ∑ e, a e * d e := by
    rw [heval] at hφneg
    dsimp only [a]
    have hsum :
        (∑ e, (-p e / q) * d e) =
          -(∑ e, p e * d e) / q := by
      calc
        (∑ e, (-p e / q) * d e) =
            ∑ e, (-(p e * d e)) / q := by
              apply Finset.sum_congr rfl
              intro e _
              ring
        _ = (∑ e, -(p e * d e)) / q := by
              rw [Finset.sum_div]
        _ = -(∑ e, p e * d e) / q := by
              rw [Finset.sum_neg_distrib]
    rw [hsum]
    rw [lt_div_iff₀ hqpos]
    linarith
  exact (not_lt_of_ge hprice) hstrict

end CoveringDual
end SdpBounds
