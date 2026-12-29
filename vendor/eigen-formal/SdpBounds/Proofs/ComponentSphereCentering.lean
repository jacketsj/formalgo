import SdpBounds.Proofs.HerschFinite
import SdpBounds.Proofs.StandardSphere
import SdpBounds.Proofs.RibbonBlueprint
import Mathlib.Data.Fintype.EquivFin

/-!
# Zero-energy centering across small graph components

When every graph component has fewer than half of the vertices, distinct
unit vectors may first be assigned to the components and then Hersch
centered.  The resulting vertex map is constant on every component, has
unit norm, and has exact finite sum zero.  It therefore contributes no
edge or ribbon-band energy.
-/

open scoped BigOperators RealInnerProductSpace

namespace SdpBounds
namespace ComponentSphereCentering

open Multigraph

abbrev Sphere3 := StandardSphere.Sphere3

variable {G : Multigraph}

/-- Number of vertices in a rotation-system component. -/
noncomputable def componentSize
    (R : G.RotationSystem) (c : R.Component) : ℕ :=
  Set.ncard {v : G.Vertex | R.componentOf v = c}

/-- A graph path starting at an isolated vertex is constant. -/
theorem reachable_eq_of_isIsolated
    {v u : G.Vertex} (hv : G.IsIsolated v)
    (hvu : G.Reachable v u) :
    u = v := by
  apply (Relation.reflTransGen_iff_eq ?_).mp hvu
  intro w hvw
  obtain ⟨e, h | h⟩ := hvw
  · exact hv (e, false) (by
      change G.source e = v
      exact h.1)
  · exact hv (e, true) (by
      change G.target e = v
      exact h.2)

/-- The rotation-system component of an isolated vertex contains exactly
that vertex. -/
theorem componentSize_eq_one_of_isIsolated
    (R : G.RotationSystem) (v : G.Vertex)
    (hv : G.IsIsolated v) :
    componentSize R (R.componentOf v) = 1 := by
  unfold componentSize
  rw [Set.ncard_eq_one]
  refine ⟨v, Set.ext ?_⟩
  intro u
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro hcomponent
    exact reachable_eq_of_isIsolated hv
      (R.component_complete v u hcomponent.symm)
  · rintro rfl
    rfl

/-- Every finite component type embeds in the standard unit sphere. -/
noncomputable def componentPlacement
    (R : G.RotationSystem) :
    R.Component ↪ Sphere3 :=
  (Fintype.equivFin R.Component).toEmbedding |>.trans
    Fin.valEmbedding |>.trans
    (Infinite.natEmbedding Jacobians.RiemannSphere) |>.trans
    ⟨StandardSphere.vector, StandardSphere.vector_injective⟩

theorem normSq_componentPlacement
    (R : G.RotationSystem) (c : R.Component) :
    normSq (componentPlacement R c) = 1 := by
  change ‖StandardSphere.vector _‖ ^ 2 = 1
  rw [StandardSphere.norm_vector, one_pow]

theorem placement_vertex_fibre
    (R : G.RotationSystem) (z : Sphere3)
    {c : R.Component}
    (hc : componentPlacement R c = z) :
    {v : G.Vertex |
        componentPlacement R (R.componentOf v) = z} =
      {v : G.Vertex | R.componentOf v = c} := by
  ext v
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hv
    exact (componentPlacement R).injective (hv.trans hc.symm)
  · intro hv
    rw [hv, hc]

theorem placement_vertex_fibre_empty
    (R : G.RotationSystem) (z : Sphere3)
    (hz : ∀ c, componentPlacement R c ≠ z) :
    {v : G.Vertex |
        componentPlacement R (R.componentOf v) = z} = ∅ := by
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  exact hz (R.componentOf v)

/-- If each component contains strictly fewer than half of all vertices,
there is an exactly centered unit-sphere map constant on components. -/
theorem exists_centered_unitMap_of_components_lt_half
    [Nonempty G.Vertex]
    (R : G.RotationSystem)
    (hsmall :
      ∀ c : R.Component,
        2 * componentSize R c < Fintype.card G.Vertex) :
    ∃ F : G.Vertex → Sphere3,
      (∀ v, normSq (F v) = 1) ∧
      (∑ v, F v) = 0 ∧
      ∀ u v, R.componentOf u = R.componentOf v →
        F u = F v := by
  letI : MeasurableSpace G.Vertex := ⊤
  letI : MeasurableSingletonClass G.Vertex :=
    ⟨fun _ => MeasurableSet.of_discrete⟩
  let φ : G.Vertex → Sphere3 :=
    fun v => componentPlacement R (R.componentOf v)
  have hφ : Measurable φ := Measurable.of_discrete
  have hunit : ∀ v, normSq (φ v) = 1 :=
    fun v => normSq_componentPlacement R (R.componentOf v)
  have hhalf :
      ∀ z : Sphere3,
        2 * Set.ncard {v : G.Vertex | φ v = z} <
          Fintype.card G.Vertex := by
    intro z
    by_cases hz : ∃ c, componentPlacement R c = z
    · obtain ⟨c, hc⟩ := hz
      rw [show {v : G.Vertex | φ v = z} =
          {v : G.Vertex | R.componentOf v = c} by
        exact placement_vertex_fibre R z hc]
      exact hsmall c
    · have hz' : ∀ c, componentPlacement R c ≠ z := by
        simpa only [not_exists] using hz
      rw [show {v : G.Vertex | φ v = z} = ∅ by
        exact placement_vertex_fibre_empty R z hz']
      simp only [Set.ncard_empty, mul_zero]
      exact Fintype.card_pos
  obtain ⟨a, _ha, hFa, hcenter⟩ :=
    Hersch.exists_centering_parameter_finite
      G.Vertex φ hφ hunit hhalf
  let F : G.Vertex → Sphere3 :=
    fun v => Hersch.transform a (φ v)
  refine ⟨F, hFa, hcenter, ?_⟩
  intro u v huv
  simp only [F, φ, huv]

/-- If one component contains exactly half of the vertices, that component
and its complement may be placed at antipodal unit vectors. -/
theorem exists_centered_unitMap_of_component_eq_half
    [Nonempty G.Vertex]
    (R : G.RotationSystem) (c : R.Component)
    (hhalf :
      2 * componentSize R c = Fintype.card G.Vertex) :
    ∃ F : G.Vertex → Sphere3,
      (∀ v, normSq (F v) = 1) ∧
      (∑ v, F v) = 0 ∧
      ∀ u v, R.componentOf u = R.componentOf v →
        F u = F v := by
  classical
  let p : G.Vertex → Prop := fun v => R.componentOf v = c
  let F : G.Vertex → Sphere3 :=
    fun v => if p v then StandardSphere.north else -StandardSphere.north
  have hcard₁ :
      (Finset.univ.filter p).card = componentSize R c := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_setOf_eq, p]
  have hpartition :=
    Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset G.Vertex)) p
  have hcard₂ :
      (Finset.univ.filter fun v => ¬p v).card =
        componentSize R c := by
    rw [hcard₁, Finset.card_univ] at hpartition
    let k := componentSize R c
    change (Finset.univ.filter fun v => ¬p v).card = k
    change 2 * k = Fintype.card G.Vertex at hhalf
    change k + (Finset.univ.filter fun v => ¬p v).card =
      Fintype.card G.Vertex at hpartition
    omega
  have hsum :
      (∑ v, F v) =
        ∑ v ∈ Finset.univ with p v, StandardSphere.north +
          ∑ v ∈ Finset.univ with ¬p v, -StandardSphere.north := by
    simpa only [F] using
      (Finset.sum_ite
        (s := (Finset.univ : Finset G.Vertex))
        (p := p)
        (fun _ => StandardSphere.north)
        (fun _ => -StandardSphere.north))
  refine ⟨F, ?_, ?_, ?_⟩
  · intro v
    simp only [F]
    split_ifs
    · rw [normSq, StandardSphere.norm_north, one_pow]
    · rw [normSq, norm_neg, StandardSphere.norm_north, one_pow]
  · rw [hsum]
    simp only [Finset.sum_const]
    rw [show (Finset.filter p Finset.univ).card =
        componentSize R c from hcard₁,
      show (Finset.filter (fun v => ¬p v) Finset.univ).card =
        componentSize R c from hcard₂]
    module
  · intro u v huv
    simp only [F, p, huv]

end ComponentSphereCentering
end SdpBounds
