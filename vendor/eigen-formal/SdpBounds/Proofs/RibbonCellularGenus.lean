import SdpBounds.Proofs.PolygonalSurfaceComponents
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The cellular first Betti number of a rotation system

This file computes, over `ℂ`, the first cellular Betti number of the closed
oriented cell structure encoded by a rotation system.  The calculation is
entirely finite.

The two boundary ranks are proved rather than postulated:

* the vertex--edge incidence map has rank `|V| - |components|`;
* the face--edge boundary map has rank `|2-cells| - |components|`.

Together with the literal Euler identity in `RibbonCellComplex.cellular_euler`
this gives first Betti number `2 * genus`.
-/

open scoped BigOperators

namespace SdpBounds
namespace RibbonCellularGenus

open Multigraph
open RibbonCellComplex

variable {G : Multigraph}

private theorem invariant_zpow
    {α β : Type} (p : Equiv.Perm α) (f : α → β)
    (h : ∀ x, f (p x) = f x) :
    ∀ (k : ℤ) (x : α), f ((p ^ k) x) = f x := by
  intro k
  cases k with
  | ofNat n =>
      induction n with
      | zero => simp
      | succ n ih =>
          intro x
          change f ((p ^ (n + 1)) x) = f x
          rw [pow_succ, Equiv.Perm.mul_apply]
          exact (ih (p x)).trans (h x)
  | negSucc n =>
      have hinv : ∀ x, f (p.symm x) = f x := by
        intro x
        have hx := h (p.symm x)
        rw [p.apply_symm_apply] at hx
        exact hx.symm
      induction n with
      | zero =>
          intro x
          change f (p.symm x) = f x
          exact hinv x
      | succ n ih =>
          intro x
          change f (((p.symm) ^ (n + 2)) x) = f x
          rw [show n + 2 = (n + 1) + 1 by omega, pow_succ,
            Equiv.Perm.mul_apply]
          exact (ih (p.symm x)).trans (hinv x)

private theorem invariant_of_sameOrbit
    {α β : Type} (p : Equiv.Perm α) (f : α → β)
    (h : ∀ x, f (p x) = f x)
    {x y : α} (hxy : p.SameCycle x y) :
    f x = f y := by
  obtain ⟨k, rfl⟩ := hxy
  exact (invariant_zpow p f h k x).symm

/-- The rotation-system component containing a face. -/
noncomputable def faceComponent
    (R : G.RotationSystem) (f : R.Face) : R.Component :=
  R.componentOf
    (G.dartVertex (FaceCycles.baseDartOfFace R f))

theorem faceComponent_eq_componentOf
    (R : G.RotationSystem) (f : R.Face)
    (d : G.Dart) (hd : R.faceOf d = f) :
    faceComponent R f = R.componentOf (G.dartVertex d) := by
  let b := FaceCycles.baseDartOfFace R f
  have hb : R.faceOf b = f :=
    FaceCycles.faceOf_baseDartOfFace R f
  have horbit :
      (FaceCycles.facePerm R).SameCycle b d :=
    R.face_complete b d (hb.trans hd.symm)
  apply invariant_of_sameOrbit (FaceCycles.facePerm R)
    (fun q => R.componentOf (G.dartVertex q))
  · exact fun q =>
      PolygonalSurfaceComponents.componentOf_facePerm R q
  · exact horbit

/-- Component label of a cellular 2-cell. -/
noncomputable def twoCellComponent
    (R : G.RotationSystem) : TwoCell R → R.Component
  | Sum.inl f => faceComponent R f
  | Sum.inr v => R.componentOf v

private theorem reachable_eq_of_isolated
    {u v : G.Vertex} (hu : G.IsIsolated u)
    (h : G.Reachable u v) :
    u = v := by
  rcases Relation.ReflTransGen.cases_head h with huv | ⟨w, huw, _⟩
  · exact huv
  · obtain ⟨e, he | he⟩ := huw
    · exact False.elim (hu (e, false) (by simpa [dartVertex] using he.1))
    · exact False.elim (hu (e, true) (by simpa [dartVertex] using he.2))

/-- Every rotation-system component contains a cellular 2-cell. -/
theorem twoCellComponent_surjective
    (R : G.RotationSystem) :
    Function.Surjective (twoCellComponent R) := by
  intro c
  obtain ⟨v, rfl⟩ := R.component_surjective c
  by_cases hv : G.IsIsolated v
  · exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩
  · simp only [Multigraph.IsIsolated, not_forall, not_ne_iff] at hv
    obtain ⟨d, hd⟩ := hv
    let f := R.faceOf d
    refine ⟨Sum.inl f, ?_⟩
    simpa [twoCellComponent, hd] using
      faceComponent_eq_componentOf R f d rfl

/-- Complex cellular coboundary from vertices to oriented edges. -/
noncomputable def coboundaryZero
    (R : G.RotationSystem) :
    (G.Vertex → ℂ) →ₗ[ℂ] (G.Edge → ℂ) where
  toFun x e := x (G.target e) - x (G.source e)
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring

private theorem potential_eq_of_adjacent
    (R : G.RotationSystem) (x : G.Vertex → ℂ)
    (hx : coboundaryZero R x = 0)
    {u v : G.Vertex} (huv : G.Adjacent u v) :
    x u = x v := by
  obtain ⟨e, he | he⟩ := huv
  · have h := congrFun hx e
    simp only [coboundaryZero, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.zero_apply] at h
    rw [he.1, he.2] at h
    exact (sub_eq_zero.mp h).symm
  · have h := congrFun hx e
    simp only [coboundaryZero, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.zero_apply] at h
    rw [he.1, he.2] at h
    exact sub_eq_zero.mp h

private theorem potential_eq_of_reachable
    (R : G.RotationSystem) (x : G.Vertex → ℂ)
    (hx : coboundaryZero R x = 0)
    {u v : G.Vertex} (huv : G.Reachable u v) :
    x u = x v := by
  induction huv with
  | refl => rfl
  | tail h _ ih =>
      exact ih.trans (potential_eq_of_adjacent R x hx ‹_›)

/-- Componentwise-constant vertex potentials, regarded as elements of the
kernel of the vertex coboundary. -/
noncomputable def componentPotentials
    (R : G.RotationSystem) :
    (R.Component → ℂ) →ₗ[ℂ] LinearMap.ker (coboundaryZero R) where
  toFun φ :=
    ⟨fun v => φ (R.componentOf v), by
      ext e
      simp only [coboundaryZero, LinearMap.coe_mk,
        AddHom.coe_mk, Pi.zero_apply]
      rw [R.component_sound e]
      simp⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem componentPotentials_bijective
    (R : G.RotationSystem) :
    Function.Bijective (componentPotentials R) := by
  constructor
  · intro φ ψ h
    funext c
    obtain ⟨v, rfl⟩ := R.component_surjective c
    have hv := congrArg
      (fun q : LinearMap.ker (coboundaryZero R) =>
        (q : G.Vertex → ℂ) v) h
    simpa [componentPotentials] using hv
  · rintro ⟨x, hx⟩
    let φ : R.Component → ℂ :=
      fun c => x (Classical.choose (R.component_surjective c))
    refine ⟨φ, Subtype.ext ?_⟩
    funext v
    let w := Classical.choose
      (R.component_surjective (R.componentOf v))
    have hw :
        R.componentOf w = R.componentOf v :=
      Classical.choose_spec
        (R.component_surjective (R.componentOf v))
    have hreach : G.Reachable w v :=
      R.component_complete w v hw
    exact potential_eq_of_reachable R x hx hreach

theorem finrank_ker_coboundaryZero
    (R : G.RotationSystem) :
    Module.finrank ℂ (LinearMap.ker (coboundaryZero R)) =
      Fintype.card R.Component := by
  let e :
      (R.Component → ℂ) ≃ₗ[ℂ]
        LinearMap.ker (coboundaryZero R) :=
    LinearEquiv.ofBijective (componentPotentials R)
      (componentPotentials_bijective R)
  rw [← e.finrank_eq]
  simp

theorem finrank_range_coboundaryZero
    (R : G.RotationSystem) :
    Module.finrank ℂ (LinearMap.range (coboundaryZero R)) =
      Fintype.card G.Vertex - Fintype.card R.Component := by
  have h :=
    LinearMap.finrank_range_add_finrank_ker
      (coboundaryZero R)
  rw [finrank_ker_coboundaryZero R] at h
  simp at h
  omega

/-- Cellular boundary from oriented 2-cells to oriented edges.  For an
edge, the coefficient is the face on its `false` side minus the face on its
`true` side.  Isolated-vertex sphere cells have empty boundary. -/
noncomputable def boundaryTwoComplex
    (R : G.RotationSystem) :
    (TwoCell R → ℂ) →ₗ[ℂ] (G.Edge → ℂ) where
  toFun x e :=
    x (Sum.inl (R.faceOf (e, false))) -
      x (Sum.inl (R.faceOf (e, true)))
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring

private theorem faceValue_reverse
    (R : G.RotationSystem) (x : TwoCell R → ℂ)
    (hx : boundaryTwoComplex R x = 0)
    (d : G.Dart) :
    x (Sum.inl (R.faceOf (G.reverseDart d))) =
      x (Sum.inl (R.faceOf d)) := by
  rcases d with ⟨e, b⟩
  have h := congrFun hx e
  simp only [boundaryTwoComplex, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.zero_apply] at h
  cases b
  · simpa [Multigraph.reverseDart] using (sub_eq_zero.mp h).symm
  · simpa [Multigraph.reverseDart] using sub_eq_zero.mp h

private theorem faceValue_rotation
    (R : G.RotationSystem) (x : TwoCell R → ℂ)
    (hx : boundaryTwoComplex R x = 0)
    (d : G.Dart) :
    x (Sum.inl (R.faceOf (R.rotation d))) =
      x (Sum.inl (R.faceOf d)) := by
  let q := G.reverseDart (R.rotation d)
  have hface :
      R.faceOf q = R.faceOf d := by
    have hstep := R.face_step q
    change
      R.faceOf
          (R.rotation.symm
            (G.reverseDart (G.reverseDart (R.rotation d)))) =
        R.faceOf q at hstep
    rcases d with ⟨e, b⟩
    cases b <;>
      simpa [q, Multigraph.reverseDart] using hstep.symm
  calc
    x (Sum.inl (R.faceOf (R.rotation d))) =
        x (Sum.inl (R.faceOf (G.reverseDart q))) := by
          simp [q, Multigraph.reverseDart]
    _ = x (Sum.inl (R.faceOf q)) :=
      faceValue_reverse R x hx q
    _ = x (Sum.inl (R.faceOf d)) := by rw [hface]

private theorem faceValue_eq_at_vertex
    (R : G.RotationSystem) (x : TwoCell R → ℂ)
    (hx : boundaryTwoComplex R x = 0)
    {d k : G.Dart}
    (hvertex : G.dartVertex d = G.dartVertex k) :
    x (Sum.inl (R.faceOf d)) =
      x (Sum.inl (R.faceOf k)) := by
  apply invariant_of_sameOrbit R.rotation
    (fun q => x (Sum.inl (R.faceOf q)))
  · exact faceValue_rotation R x hx
  · exact R.rotation_cyclic d k hvertex

private theorem faceValue_eq_of_reachable
    (R : G.RotationSystem) (x : TwoCell R → ℂ)
    (hx : boundaryTwoComplex R x = 0)
    {u v : G.Vertex} (h : G.Reachable u v)
    (d k : G.Dart)
    (hd : G.dartVertex d = u)
    (hk : G.dartVertex k = v) :
    x (Sum.inl (R.faceOf d)) =
      x (Sum.inl (R.faceOf k)) := by
  induction h generalizing d k with
  | refl =>
      exact faceValue_eq_at_vertex R x hx (hd.trans hk.symm)
  | @tail v w hreach hadj ih =>
      obtain ⟨e, he | he⟩ := hadj
      · let q : G.Dart := (e, false)
        have hqv : G.dartVertex q = v := by
          simpa [q, dartVertex] using he.1
        have hqw : G.dartVertex (G.reverseDart q) = w := by
          simpa [q, dartVertex, Multigraph.reverseDart] using he.2
        calc
          x (Sum.inl (R.faceOf d)) =
              x (Sum.inl (R.faceOf q)) := by
                exact ih d q hd hqv
          _ = x (Sum.inl (R.faceOf (G.reverseDart q))) :=
                (faceValue_reverse R x hx q).symm
          _ = x (Sum.inl (R.faceOf k)) := by
                apply faceValue_eq_at_vertex R x hx
                exact hqw.trans hk.symm
      · let q : G.Dart := (e, true)
        have hqv : G.dartVertex q = v := by
          simpa [q, dartVertex] using he.2
        have hqw : G.dartVertex (G.reverseDart q) = w := by
          simpa [q, dartVertex, Multigraph.reverseDart] using he.1
        calc
          x (Sum.inl (R.faceOf d)) =
              x (Sum.inl (R.faceOf q)) := by
                exact ih d q hd hqv
          _ = x (Sum.inl (R.faceOf (G.reverseDart q))) :=
                (faceValue_reverse R x hx q).symm
          _ = x (Sum.inl (R.faceOf k)) := by
                apply faceValue_eq_at_vertex R x hx
                exact hqw.trans hk.symm

private theorem twoCellValue_eq_of_component
    (R : G.RotationSystem) (x : TwoCell R → ℂ)
    (hx : boundaryTwoComplex R x = 0)
    {σ τ : TwoCell R}
    (hcomp : twoCellComponent R σ = twoCellComponent R τ) :
    x σ = x τ := by
  cases σ with
  | inl f =>
      cases τ with
      | inl k =>
          let d := FaceCycles.baseDartOfFace R f
          let q := FaceCycles.baseDartOfFace R k
          have hdc :
              twoCellComponent R (Sum.inl f) =
                R.componentOf (G.dartVertex d) :=
            faceComponent_eq_componentOf R f d
              (FaceCycles.faceOf_baseDartOfFace R f)
          have hqc :
              twoCellComponent R (Sum.inl k) =
                R.componentOf (G.dartVertex q) :=
            faceComponent_eq_componentOf R k q
              (FaceCycles.faceOf_baseDartOfFace R k)
          have hreach :
              G.Reachable (G.dartVertex d) (G.dartVertex q) :=
            R.component_complete _ _
              (hdc.symm.trans (hcomp.trans hqc))
          have hv :=
            faceValue_eq_of_reachable R x hx hreach d q rfl rfl
          simpa [d, q, FaceCycles.faceOf_baseDartOfFace] using hv
      | inr v =>
          let d := FaceCycles.baseDartOfFace R f
          have hdc :
              twoCellComponent R (Sum.inl f) =
                R.componentOf (G.dartVertex d) :=
            faceComponent_eq_componentOf R f d
              (FaceCycles.faceOf_baseDartOfFace R f)
          have hreach :
              G.Reachable v.1 (G.dartVertex d) :=
            R.component_complete _ _
              ((hcomp.symm.trans hdc))
          have hvd := reachable_eq_of_isolated v.property hreach
          exact False.elim (v.property d hvd.symm)
  | inr v =>
      cases τ with
      | inl f =>
          exact
            (twoCellValue_eq_of_component R x hx hcomp.symm).symm
      | inr w =>
          have hreach : G.Reachable v.1 w.1 :=
            R.component_complete _ _ hcomp
          have hvw := reachable_eq_of_isolated v.property hreach
          have hsub : v = w := Subtype.ext hvw
          simpa [hsub]

/-- Componentwise-constant 2-chains, regarded as 2-cycles. -/
noncomputable def componentTwoChains
    (R : G.RotationSystem) :
    (R.Component → ℂ) →ₗ[ℂ]
      LinearMap.ker (boundaryTwoComplex R) where
  toFun φ :=
    ⟨fun σ => φ (twoCellComponent R σ), by
      ext e
      simp only [boundaryTwoComplex, LinearMap.coe_mk,
        AddHom.coe_mk, Pi.zero_apply]
      have hfalse :=
        faceComponent_eq_componentOf R
          (R.faceOf (e, false)) (e, false) rfl
      have htrue :=
        faceComponent_eq_componentOf R
          (R.faceOf (e, true)) (e, true) rfl
      change
        φ (faceComponent R (R.faceOf (e, false))) -
          φ (faceComponent R (R.faceOf (e, true))) = 0
      rw [hfalse, htrue]
      change
        φ (R.componentOf (G.source e)) -
          φ (R.componentOf (G.target e)) = 0
      rw [R.component_sound e]
      simp⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem componentTwoChains_bijective
    (R : G.RotationSystem) :
    Function.Bijective (componentTwoChains R) := by
  constructor
  · intro φ ψ h
    funext c
    obtain ⟨σ, hσ⟩ := twoCellComponent_surjective R c
    have hv := congrArg
      (fun q : LinearMap.ker (boundaryTwoComplex R) =>
        (q : TwoCell R → ℂ) σ) h
    simpa [componentTwoChains, hσ] using hv
  · rintro ⟨x, hx⟩
    let φ : R.Component → ℂ :=
      fun c => x (Classical.choose (twoCellComponent_surjective R c))
    refine ⟨φ, Subtype.ext ?_⟩
    funext σ
    let τ :=
      Classical.choose
        (twoCellComponent_surjective R (twoCellComponent R σ))
    have hτ :
        twoCellComponent R τ = twoCellComponent R σ :=
      Classical.choose_spec
        (twoCellComponent_surjective R (twoCellComponent R σ))
    exact (twoCellValue_eq_of_component R x hx hτ.symm).symm

theorem finrank_ker_boundaryTwoComplex
    (R : G.RotationSystem) :
    Module.finrank ℂ (LinearMap.ker (boundaryTwoComplex R)) =
      Fintype.card R.Component := by
  let e :
      (R.Component → ℂ) ≃ₗ[ℂ]
        LinearMap.ker (boundaryTwoComplex R) :=
    LinearEquiv.ofBijective (componentTwoChains R)
      (componentTwoChains_bijective R)
  rw [← e.finrank_eq]
  simp

theorem finrank_range_boundaryTwoComplex
    (R : G.RotationSystem) :
    Module.finrank ℂ (LinearMap.range (boundaryTwoComplex R)) =
      Fintype.card (TwoCell R) - Fintype.card R.Component := by
  have h :=
    LinearMap.finrank_range_add_finrank_ker
      (boundaryTwoComplex R)
  rw [finrank_ker_boundaryTwoComplex R] at h
  simp at h
  change
    Module.finrank ℂ (LinearMap.range (boundaryTwoComplex R)) +
        Fintype.card R.Component =
      Fintype.card R.Face + G.isolatedCount at h
  rw [← RibbonCellComplex.card_twoCell R] at h
  have hcard :
      Fintype.card R.Component ≤ Fintype.card (TwoCell R) :=
    Fintype.card_le_of_surjective _ (twoCellComponent_surjective R)
  omega

/-- The signed incidence coefficient of a face at an edge is the indicator
of the `false` dart side minus the indicator of the `true` dart side. -/
theorem faceEdgeCoeff_eq_indicator
    (R : G.RotationSystem) (f : R.Face) (e : G.Edge) :
    faceEdgeCoeff R f e =
      (if R.faceOf (e, false) = f then 1 else 0) -
        (if R.faceOf (e, true) = f then 1 else 0) := by
  classical
  unfold faceEdgeCoeff
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun d : G.Dart => R.faceOf d = f))
    (by simp) (fun d : G.Dart =>
      if d.1 = e then dartSign d else 0)]
  rw [Finset.sum_filter]
  rw [show
    (∑ d : G.Dart,
      if R.faceOf d = f then
        (if d.1 = e then dartSign d else 0)
      else 0) =
    ∑ d : G.Dart,
      if d.1 = e then
        (if R.faceOf d = f then dartSign d else 0)
      else 0 by
        apply Finset.sum_congr rfl
        intro d _
        split_ifs <;> simp_all]
  rw [Fintype.sum_prod_type]
  simp [dartSign]
  split_ifs <;> ring

/-- The direct face-difference formula for `boundaryTwoComplex` agrees
with the signed cellular attaching coefficients already defined over
`ℤ`. -/
theorem boundaryTwoComplex_eq_sum
    (R : G.RotationSystem) (x : TwoCell R → ℂ) (e : G.Edge) :
    boundaryTwoComplex R x e =
      ∑ σ, x σ * (twoCellEdgeCoeff R σ e : ℂ) := by
  classical
  rw [Fintype.sum_sum_type]
  simp only [twoCellEdgeCoeff, mul_zero, Finset.sum_const_zero, add_zero]
  simp_rw [faceEdgeCoeff_eq_indicator R]
  push_cast
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  simp [boundaryTwoComplex]

/-- Complex cellular boundary from oriented edges to vertices. -/
noncomputable def boundaryOneComplex
    (R : G.RotationSystem) :
    (G.Edge → ℂ) →ₗ[ℂ] (G.Vertex → ℂ) where
  toFun x v :=
    ∑ e, x e * (edgeBoundaryCoord G e v : ℂ)
  map_add' _ _ := by
    ext v
    dsimp
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  map_smul' _ _ := by
    ext v
    dsimp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring

/-- The cellular boundary identity `∂₁ ∘ ∂₂ = 0`, now over `ℂ`. -/
theorem boundaryOneComplex_boundaryTwoComplex
    (R : G.RotationSystem) (x : TwoCell R → ℂ) :
    boundaryOneComplex R (boundaryTwoComplex R x) = 0 := by
  classical
  funext v
  simp only [boundaryOneComplex, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.zero_apply]
  simp_rw [boundaryTwoComplex_eq_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    (∑ σ, ∑ e,
        x σ * (twoCellEdgeCoeff R σ e : ℂ) *
          (edgeBoundaryCoord G e v : ℂ)) =
        ∑ σ, x σ *
          (∑ e, (twoCellEdgeCoeff R σ e : ℂ) *
            (edgeBoundaryCoord G e v : ℂ)) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro σ _
      have h :=
        sum_twoCellEdgeCoeff_mul_edgeBoundary_eq_zero R σ v
      have hc :
          (∑ e, (twoCellEdgeCoeff R σ e : ℂ) *
            (edgeBoundaryCoord G e v : ℂ)) = 0 := by
        exact_mod_cast h
      rw [hc, mul_zero]

/-- The standard bilinear coordinate pairing as a map into the algebraic
dual of a finite function space. -/
noncomputable def dotDualMap
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    (ι → ℂ) →ₗ[ℂ] Module.Dual ℂ (ι → ℂ) where
  toFun x :=
    { toFun := fun y => ∑ i, x i * y i
      map_add' := by
        intro y z
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.add_apply]
        ring
      map_smul' := by
        intro c y
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        calc
          (∑ i, x i * (c * y i)) =
              ∑ i, c * (x i * y i) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = c * ∑ i, x i * y i := by
            rw [Finset.mul_sum] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change
      (∑ i, (x + y) i * z i) =
        (∑ i, x i * z i) + ∑ i, y i * z i
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply, LinearMap.add_apply]
    ring
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    change
      (∑ i, (c • x) i * y i) =
        c * ∑ i, x i * y i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

/-- The standard bilinear coordinate pairing as an isomorphism with the
algebraic dual of a finite function space. -/
noncomputable def dotDualEquiv
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    (ι → ℂ) ≃ₗ[ℂ] Module.Dual ℂ (ι → ℂ) := by
  have hL : Function.Injective (dotDualMap ι) := by
    intro x y hxy
    funext i
    have hi := LinearMap.congr_fun hxy
      (fun j => if j = i then 1 else 0)
    simpa [dotDualMap] using hi
  exact (dotDualMap ι).linearEquivOfInjective hL (by simp)

@[simp]
theorem dotDualEquiv_apply
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (x y : ι → ℂ) :
    dotDualEquiv ι x y = ∑ i, x i * y i :=
  rfl

/-- Cellular coboundary from edge cochains to 2-cell cochains, defined as
the finite-dimensional transpose of `boundaryTwoComplex`. -/
noncomputable def coboundaryOne
    (R : G.RotationSystem) :
    (G.Edge → ℂ) →ₗ[ℂ] (TwoCell R → ℂ) :=
  (dotDualEquiv (TwoCell R)).symm.toLinearMap.comp
    ((boundaryTwoComplex R).dualMap.comp
      (dotDualEquiv G.Edge).toLinearMap)

theorem dot_coboundaryOne
    (R : G.RotationSystem)
    (a : G.Edge → ℂ) (x : TwoCell R → ℂ) :
    ∑ σ, coboundaryOne R a σ * x σ =
      ∑ e, a e * boundaryTwoComplex R x e := by
  change
    dotDualEquiv (TwoCell R) (coboundaryOne R a) x =
      dotDualEquiv G.Edge a (boundaryTwoComplex R x)
  simp [coboundaryOne, LinearMap.dualMap_apply]

/-- Vertex coboundaries and edge boundaries are adjoint for the standard
finite coordinate pairings. -/
theorem dot_coboundaryZero
    (R : G.RotationSystem)
    (φ : G.Vertex → ℂ) (a : G.Edge → ℂ) :
    (∑ e, coboundaryZero R φ e * a e) =
      ∑ v, φ v * boundaryOneComplex R a v := by
  classical
  simp only [coboundaryZero, boundaryOneComplex,
    LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  calc
    (φ (G.target e) - φ (G.source e)) * a e =
        a e * (φ (G.target e) - φ (G.source e)) := by ring
    _ =
        a e *
          (∑ v, φ v * (edgeBoundaryCoord G e v : ℂ)) := by
      congr 1
      unfold edgeBoundaryCoord dartBoundaryCoord
      simp only [otherDartVertex_false, dartVertex]
      push_cast
      simp_rw [mul_sub, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_sub_distrib]
      simp
    _ =
        ∑ v, φ v *
          (a e * (edgeBoundaryCoord G e v : ℂ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring

/-- The cellular cochain identity `d¹ ∘ d⁰ = 0`. -/
theorem coboundaryOne_coboundaryZero
    (R : G.RotationSystem) (φ : G.Vertex → ℂ) :
    coboundaryOne R (coboundaryZero R φ) = 0 := by
  apply (dotDualEquiv (TwoCell R)).injective
  apply LinearMap.ext
  intro x
  rw [dotDualEquiv_apply, dotDualEquiv_apply]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  rw [dot_coboundaryOne, dot_coboundaryZero]
  rw [boundaryOneComplex_boundaryTwoComplex]
  simp

theorem finrank_range_coboundaryOne
    (R : G.RotationSystem) :
    Module.finrank ℂ (LinearMap.range (coboundaryOne R)) =
      Module.finrank ℂ (LinearMap.range (boundaryTwoComplex R)) := by
  unfold coboundaryOne
  rw [LinearMap.range_comp,
    LinearEquiv.finrank_map_eq]
  rw [LinearMap.range_comp_of_range_eq_top _
    (LinearEquiv.range (dotDualEquiv G.Edge))]
  exact LinearMap.finrank_range_dualMap_eq_finrank_range _

/-- A vertex coboundary, bundled as a 1-cocycle. -/
noncomputable def coboundaryZeroToCycles
    (R : G.RotationSystem) :
    (G.Vertex → ℂ) →ₗ[ℂ]
      LinearMap.ker (coboundaryOne R) where
  toFun φ :=
    ⟨coboundaryZero R φ,
      coboundaryOne_coboundaryZero R φ⟩
  map_add' _ _ := by
    apply Subtype.ext
    exact (coboundaryZero R).map_add _ _
  map_smul' _ _ := by
    apply Subtype.ext
    exact (coboundaryZero R).map_smul _ _

theorem ker_coboundaryZeroToCycles
    (R : G.RotationSystem) :
    LinearMap.ker (coboundaryZeroToCycles R) =
      LinearMap.ker (coboundaryZero R) := by
  ext φ
  change
    (⟨coboundaryZero R φ,
        coboundaryOne_coboundaryZero R φ⟩ :
          LinearMap.ker (coboundaryOne R)) = 0 ↔
      coboundaryZero R φ = 0
  rw [Subtype.ext_iff]
  rfl

theorem finrank_range_coboundaryZeroToCycles
    (R : G.RotationSystem) :
    Module.finrank ℂ
        (LinearMap.range (coboundaryZeroToCycles R)) =
      Module.finrank ℂ
        (LinearMap.range (coboundaryZero R)) := by
  have hcycles :=
    LinearMap.finrank_range_add_finrank_ker
      (coboundaryZeroToCycles R)
  have hzero :=
    LinearMap.finrank_range_add_finrank_ker
      (coboundaryZero R)
  rw [ker_coboundaryZeroToCycles R] at hcycles
  simpa using hcycles.trans hzero.symm

/-- First cellular cohomology of the closed rotation-system cell
structure: 1-cocycles modulo vertex coboundaries. -/
abbrev CellularHOne
    (R : G.RotationSystem) :=
  LinearMap.ker (coboundaryOne R) ⧸
    LinearMap.range (coboundaryZeroToCycles R)

theorem finrank_ker_coboundaryOne
    (R : G.RotationSystem) :
    Module.finrank ℂ (LinearMap.ker (coboundaryOne R)) +
        Module.finrank ℂ (LinearMap.range (boundaryTwoComplex R)) =
      Fintype.card G.Edge := by
  have h :=
    LinearMap.finrank_range_add_finrank_ker
      (coboundaryOne R)
  rw [finrank_range_coboundaryOne R] at h
  simpa [add_comm] using h

/-- The finite cellular first Betti number, written as
`dim C₁ - rank d₀ - rank ∂₂`.  The equality of the rank of `∂₂` with the
rank of the transposed coboundary is ordinary finite-dimensional duality. -/
noncomputable def cellularFirstBetti
    (R : G.RotationSystem) : ℤ :=
  (Fintype.card G.Edge : ℤ) -
    Module.finrank ℂ (LinearMap.range (coboundaryZero R)) -
    Module.finrank ℂ (LinearMap.range (boundaryTwoComplex R))

/-- The cellular first Betti number is exactly twice the genus recorded in
the rotation-system Euler certificate. -/
theorem cellularFirstBetti_eq_two_mul_genus
    (R : G.RotationSystem) :
    cellularFirstBetti R = 2 * (R.genus : ℤ) := by
  rw [cellularFirstBetti, finrank_range_coboundaryZero,
    finrank_range_boundaryTwoComplex]
  have heuler := RibbonCellComplex.cellular_euler R
  have hvertex :
      Fintype.card R.Component ≤ Fintype.card G.Vertex :=
    Fintype.card_le_of_surjective _ R.component_surjective
  have hcell :
      Fintype.card R.Component ≤ Fintype.card (TwoCell R) :=
    Fintype.card_le_of_surjective _ (twoCellComponent_surjective R)
  rw [Nat.cast_sub hvertex, Nat.cast_sub hcell]
  omega

/-- The genuine first cellular cohomology has complex dimension exactly
twice the total genus encoded by the rotation system. -/
theorem finrank_cellularHOne
    (R : G.RotationSystem) :
    Module.finrank ℂ (CellularHOne R) = 2 * R.genus := by
  have hquot :=
    Submodule.finrank_quotient_add_finrank
      (LinearMap.range (coboundaryZeroToCycles R))
  have hker := finrank_ker_coboundaryOne R
  rw [finrank_range_coboundaryZeroToCycles R] at hquot
  change
    Module.finrank ℂ (CellularHOne R) +
        Module.finrank ℂ
          (LinearMap.range (coboundaryZero R)) =
      Module.finrank ℂ
        (LinearMap.ker (coboundaryOne R)) at hquot
  have htotal :
      Module.finrank ℂ (CellularHOne R) +
          Module.finrank ℂ
            (LinearMap.range (coboundaryZero R)) +
          Module.finrank ℂ
            (LinearMap.range (boundaryTwoComplex R)) =
        Fintype.card G.Edge := by
    omega
  have hz :
      (Module.finrank ℂ (CellularHOne R) : ℤ) =
        cellularFirstBetti R := by
    unfold cellularFirstBetti
    have htotalZ :
        (Module.finrank ℂ (CellularHOne R) : ℤ) +
            Module.finrank ℂ
              (LinearMap.range (coboundaryZero R)) +
            Module.finrank ℂ
              (LinearMap.range (boundaryTwoComplex R)) =
          Fintype.card G.Edge := by
      exact_mod_cast htotal
    omega
  have hz' :=
    hz.trans (cellularFirstBetti_eq_two_mul_genus R)
  exact_mod_cast hz'

end RibbonCellularGenus
end SdpBounds
