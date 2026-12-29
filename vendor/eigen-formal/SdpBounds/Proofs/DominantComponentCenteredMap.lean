import SdpBounds.Proofs.CenteredOneAtomVertexSquares
import SdpBounds.Proofs.PolygonalComponentSquareMeasure
import SdpBounds.Proofs.PolygonalSurfaceConnected

/-!
# The centered low-pole map on a dominant polygonal component

If one rotation-system component contains more than half of all graph
vertices, its square-area measure is centered together with one atom
representing every remaining vertex.  This file specializes the generic
one-atom theorem to the literal component fibre of the polygonal quotient.
-/

open scoped BigOperators Manifold ContDiff Topology RealInnerProductSpace

namespace SdpBounds
namespace DominantComponentCenteredMap

open Multigraph Jacobians Jacobians.Dolbeault
open PolygonalSurfaceComponents

variable {G : Multigraph}

/-- Extend data on one component by a common value on every vertex
outside it. -/
noncomputable def componentExtendedValue
    {E : Type*}
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (F :
      PolygonalComponentSquareMeasure.ComponentVertex B c → E)
    (z : E) (v : G.Vertex) : E :=
  if h : B.rotationSystem.componentOf v = c then
    F ⟨v, h⟩
  else z

theorem componentSize_le_card
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    ComponentSphereCentering.componentSize B.rotationSystem c ≤
      Fintype.card G.Vertex := by
  classical
  rw [ComponentSphereCentering.componentSize]
  calc
    Set.ncard
        {v : G.Vertex |
          B.rotationSystem.componentOf v = c} ≤
        Set.ncard (Set.univ : Set G.Vertex) :=
      Set.ncard_le_ncard (Set.subset_univ _)
    _ = Nat.card G.Vertex := Set.ncard_univ _
    _ = Fintype.card G.Vertex := Nat.card_eq_fintype_card

/-- Exact finite reindexing of a component sum and its constant
complement. -/
theorem sum_componentExtendedValue
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (F :
      PolygonalComponentSquareMeasure.ComponentVertex B c → E)
    (z : E) :
    (∑ v, componentExtendedValue B c F z v) =
      (∑ v, F v) +
        ((Fintype.card G.Vertex -
          ComponentSphereCentering.componentSize
            B.rotationSystem c : ℕ) : ℝ) • z := by
  classical
  let p : G.Vertex → Prop :=
    fun v => B.rotationSystem.componentOf v = c
  let s : Finset G.Vertex := Finset.univ.filter p
  let t : Finset G.Vertex := Finset.univ.filter fun v => ¬p v
  have hs :
      s.card =
        ComponentSphereCentering.componentSize
          B.rotationSystem c := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [s, p, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_setOf_eq]
  have hpartition :=
    Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset G.Vertex)) p
  have ht :
      t.card =
        Fintype.card G.Vertex -
          ComponentSphereCentering.componentSize
            B.rotationSystem c := by
    change
      (Finset.univ.filter fun v => ¬p v).card =
        Fintype.card G.Vertex -
          ComponentSphereCentering.componentSize
            B.rotationSystem c
    change
      s.card + (Finset.univ.filter fun v => ¬p v).card =
        Fintype.card G.Vertex at hpartition
    omega
  have hin :
      (∑ v ∈ s, componentExtendedValue B c F z v) =
        ∑ v, F v := by
    calc
      (∑ v ∈ s, componentExtendedValue B c F z v) =
          ∑ v :
              PolygonalComponentSquareMeasure.ComponentVertex B c,
            componentExtendedValue B c F z v := by
        apply Finset.sum_subtype
        intro v
        simp only [s, p, Finset.mem_filter, Finset.mem_univ,
          true_and]
      _ = ∑ v, F v := by
        apply Finset.sum_congr rfl
        intro v _
        simp [componentExtendedValue, v.property]
  have hout :
      (∑ v ∈ t, componentExtendedValue B c F z v) =
        t.card • z := by
    calc
      (∑ v ∈ t, componentExtendedValue B c F z v) =
          ∑ _v ∈ t, z := by
        apply Finset.sum_congr rfl
        intro v hv
        have hvnot : ¬p v := by
          simpa only [t, Finset.mem_filter, Finset.mem_univ,
            true_and] using hv
        simp only [componentExtendedValue, p] at hvnot ⊢
        simp [hvnot]
      _ = t.card • z := Finset.sum_const z
  calc
    (∑ v, componentExtendedValue B c F z v) =
        (∑ v ∈ s, componentExtendedValue B c F z v) +
          ∑ v ∈ t, componentExtendedValue B c F z v := by
      symm
      exact Finset.sum_filter_add_sum_filter_not
        Finset.univ p (componentExtendedValue B c F z)
    _ = (∑ v, F v) + t.card • z := by rw [hin, hout]
    _ = (∑ v, F v) +
        ((Fintype.card G.Vertex -
          ComponentSphereCentering.componentSize
            B.rotationSystem c : ℕ) : ℝ) • z := by
      rw [ht, Nat.cast_smul_eq_nsmul]

/-- The exact dominant-component centering statement.  The first summand
is the sum of the literal Euclidean square integrals on the dominant
component.  The second is one common unit vector repeated once for every
vertex outside that component. -/
theorem exists_centered_lowPole
    [Nonempty G.Vertex]
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (hdominant :
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)] :
    ∃ (P : ComponentSurface B c)
        (q : MeromorphicFunction (ComponentSurface B c)) (d : ℕ)
        (a : CenteredLowPole.Sphere3),
      q ∈ linearSystem
          (Finsupp.single P
            ((genus (ComponentSurface B c) : ℤ) + 1)) ∧
      ¬ IsGermConstant q ∧
      polesCount q = (d : ℤ) ∧
      d ≤ genus (ComponentSurface B c) + 1 ∧
      Multigraph.normSq a < 1 ∧
      (∀ x, Multigraph.normSq
        (Hersch.transform a
          (CenteredLowPole.sphereMap q x)) = 1) ∧
      Multigraph.normSq
        (Hersch.transform a StandardSphere.north) = 1 ∧
      (∑ v :
          PolygonalComponentSquareMeasure.ComponentVertex B c,
        ∫ p,
          Hersch.transform a
            (CenteredLowPole.sphereMap q
              (PolygonalComponentSquareMeasure.componentSquareMap
                B c v p))
          ∂SquareEstimate.squareMeasure) +
        ((Fintype.card G.Vertex -
          ComponentSphereCentering.componentSize
            B.rotationSystem c : ℕ) : ℝ) •
          Hersch.transform a StandardSphere.north = 0 := by
  let m :=
    ComponentSphereCentering.componentSize B.rotationSystem c
  let k := Fintype.card G.Vertex - m
  have hmle : m ≤ Fintype.card G.Vertex :=
    componentSize_le_card B c
  have hk :
      k <
        @Fintype.card
          (PolygonalComponentSquareMeasure.componentVertexGraph
            B c).Vertex
          (PolygonalComponentSquareMeasure.componentVertexGraph
            B c).vertexFintype := by
    have hmcard :=
      PolygonalComponentSquareMeasure.componentVertex_card B c
    rw [Fintype.card_eq_nat_card] at hmcard ⊢
    rw [hmcard]
    dsimp only [k]
    omega
  have hnorth :
      Multigraph.normSq StandardSphere.north = 1 := by
    rw [Multigraph.normSq, StandardSphere.norm_north, one_pow]
  exact
    CenteredOneAtomVertexSquares.exists_centered_lowPole_plus_atom
      (PolygonalComponentSquareMeasure.canonicalCharts B c)
      k hk StandardSphere.north hnorth

/-- The same dominant-component centering theorem with the unique possible
pole prescribed in advance.  The realization chooses this point in a cap
interior, which makes every square and strip representation finite on its
entire strict coordinate domain. -/
theorem exists_centered_lowPole_at
    [Nonempty G.Vertex]
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (P : ComponentSurface B c)
    (hdominant :
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)] :
    ∃ (q : MeromorphicFunction (ComponentSurface B c)) (d : ℕ)
        (a : CenteredLowPole.Sphere3),
      q ∈ linearSystem
          (Finsupp.single P
            ((genus (ComponentSurface B c) : ℤ) + 1)) ∧
      ¬ IsGermConstant q ∧
      polesCount q = (d : ℤ) ∧
      d ≤ genus (ComponentSurface B c) + 1 ∧
      Multigraph.normSq a < 1 ∧
      (∀ x, Multigraph.normSq
        (Hersch.transform a
          (CenteredLowPole.sphereMap q x)) = 1) ∧
      Multigraph.normSq
        (Hersch.transform a StandardSphere.north) = 1 ∧
      (∑ v :
          PolygonalComponentSquareMeasure.ComponentVertex B c,
        ∫ p,
          Hersch.transform a
            (CenteredLowPole.sphereMap q
              (PolygonalComponentSquareMeasure.componentSquareMap
                B c v p))
          ∂SquareEstimate.squareMeasure) +
        ((Fintype.card G.Vertex -
          ComponentSphereCentering.componentSize
            B.rotationSystem c : ℕ) : ℝ) •
          Hersch.transform a StandardSphere.north = 0 := by
  let m :=
    ComponentSphereCentering.componentSize B.rotationSystem c
  let k := Fintype.card G.Vertex - m
  have hmle : m ≤ Fintype.card G.Vertex :=
    componentSize_le_card B c
  have hk :
      k <
        @Fintype.card
          (PolygonalComponentSquareMeasure.componentVertexGraph
            B c).Vertex
          (PolygonalComponentSquareMeasure.componentVertexGraph
            B c).vertexFintype := by
    have hmcard :=
      PolygonalComponentSquareMeasure.componentVertex_card B c
    rw [Fintype.card_eq_nat_card] at hmcard ⊢
    rw [hmcard]
    dsimp only [k]
    omega
  have hnorth :
      Multigraph.normSq StandardSphere.north = 1 := by
    rw [Multigraph.normSq, StandardSphere.norm_north, one_pow]
  exact
    CenteredOneAtomVertexSquares.exists_centered_lowPole_plus_atom_at
      (PolygonalComponentSquareMeasure.canonicalCharts B c)
      P k hk StandardSphere.north hnorth

/-- Global form of `exists_centered_lowPole`: extend every square average
outside the dominant component by the same transformed north pole.  The
resulting assignment is exactly centered when summed over *all* graph
vertices. -/
theorem exists_centered_globalSquareAverages
    [Nonempty G.Vertex]
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (hdominant :
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)] :
    ∃ (P : ComponentSurface B c)
        (q : MeromorphicFunction (ComponentSurface B c)) (d : ℕ)
        (a : CenteredLowPole.Sphere3),
      q ∈ linearSystem
          (Finsupp.single P
            ((genus (ComponentSurface B c) : ℤ) + 1)) ∧
      ¬ IsGermConstant q ∧
      polesCount q = (d : ℤ) ∧
      d ≤ genus (ComponentSurface B c) + 1 ∧
      Multigraph.normSq a < 1 ∧
      (∀ x, Multigraph.normSq
        (Hersch.transform a
          (CenteredLowPole.sphereMap q x)) = 1) ∧
      Multigraph.normSq
        (Hersch.transform a StandardSphere.north) = 1 ∧
      ∑ v : G.Vertex,
        componentExtendedValue B c
          (fun w =>
            ∫ p,
              Hersch.transform a
                (CenteredLowPole.sphereMap q
                  (PolygonalComponentSquareMeasure.componentSquareMap
                    B c w p))
              ∂SquareEstimate.squareMeasure)
          (Hersch.transform a StandardSphere.north) v = 0 := by
  obtain ⟨P, q, d, a, hq, hnconst, hpoles, hdegree, ha,
    hunit, hnorth, hcenter⟩ :=
    exists_centered_lowPole B c hdominant
  refine ⟨P, q, d, a, hq, hnconst, hpoles, hdegree, ha,
    hunit, hnorth, ?_⟩
  rw [sum_componentExtendedValue]
  exact hcenter

/-- Global square-average form with a prescribed cap-interior pole. -/
theorem exists_centered_globalSquareAverages_at
    [Nonempty G.Vertex]
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (P : ComponentSurface B c)
    (hdominant :
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)] :
    ∃ (q : MeromorphicFunction (ComponentSurface B c)) (d : ℕ)
        (a : CenteredLowPole.Sphere3),
      q ∈ linearSystem
          (Finsupp.single P
            ((genus (ComponentSurface B c) : ℤ) + 1)) ∧
      ¬ IsGermConstant q ∧
      polesCount q = (d : ℤ) ∧
      d ≤ genus (ComponentSurface B c) + 1 ∧
      Multigraph.normSq a < 1 ∧
      (∀ x, Multigraph.normSq
        (Hersch.transform a
          (CenteredLowPole.sphereMap q x)) = 1) ∧
      Multigraph.normSq
        (Hersch.transform a StandardSphere.north) = 1 ∧
      ∑ v : G.Vertex,
        componentExtendedValue B c
          (fun w =>
            ∫ p,
              Hersch.transform a
                (CenteredLowPole.sphereMap q
                  (PolygonalComponentSquareMeasure.componentSquareMap
                    B c w p))
              ∂SquareEstimate.squareMeasure)
          (Hersch.transform a StandardSphere.north) v = 0 := by
  obtain ⟨q, d, a, hq, hnconst, hpoles, hdegree, ha,
    hunit, hnorth, hcenter⟩ :=
    exists_centered_lowPole_at B c P hdominant
  refine ⟨q, d, a, hq, hnconst, hpoles, hdegree, ha,
    hunit, hnorth, ?_⟩
  rw [sum_componentExtendedValue]
  exact hcenter

end DominantComponentCenteredMap
end SdpBounds
