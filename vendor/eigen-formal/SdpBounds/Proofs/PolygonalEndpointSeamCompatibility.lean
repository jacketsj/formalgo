import SdpBounds.Proofs.PolygonalSeamAffineCoordinates
import SdpBounds.Proofs.PolygonalSeamCentral

/-!
# Analytic compatibility of endpoint and seam charts

At nonzero seam depth compatibility is mediated by the adjacent strict
cell.  At depth zero the two adjacent powered-sector formulae agree on
the central real line.  The one-variable identity theorem then identifies
their analytic germs, giving a single analytic transition across the
glued side.
-/

open scoped ContDiff Manifold Topology

namespace SdpBounds
namespace PolygonalEndpointSeamCompatibility

open AnalyticOpenPartialHomeomorph
open AtlasLocalMediation
open PolygonalEndpointCellCompatibility
open PolygonalEndpointChart
open PolygonalEndpointCombinatorics
open PolygonalEndpointConeTransition
open PolygonalEndpointDevelopment
open PolygonalEndpointGeometry
open PolygonalEndpointLink
open PolygonalEndpointOrientedCycle
open PolygonalEndpointQuotientCoordinate
open PolygonalEndpointRawCoordinate
open PolygonalEndpointSectorSupport
open PolygonalEndpointSectorWedge
open PolygonalFlatChartTypes
open PolygonalCellSeamOverlap
open PolygonalSeamAffineCoordinates
open PolygonalSeamCellMembership
open PolygonalSeamCentral
open PolygonalSurfaceQuotient

variable {G : Multigraph}

noncomputable local instance seamDomainTopologicalSpace
    (B : RibbonBlueprint G) (s : SeamIndex B) :
    TopologicalSpace (SeamDomain B s) := by
  rcases s with d | fd | fdi | fd <;> infer_instance

/-- The endpoint-sector formula read in the positive affine coordinate
of a seam. -/
noncomputable def positiveEndpointFormula
    (B : RibbonBlueprint G) (s : SeamIndex B)
    (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℂ → ℂ :=
  endpointCellFormula B u i ∘ positiveCoord B s

/-- The endpoint-sector formula read in the negative affine coordinate
of a seam. -/
noncomputable def negativeEndpointFormula
    (B : RibbonBlueprint G) (s : SeamIndex B)
    (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℂ → ℂ :=
  endpointCellFormula B u i ∘ negativeCoord B s

/-- The real axis has a punctured accumulation at each of its points. -/
theorem frequently_real_of_im_eq_zero
    (z : ℂ) (hz : z.im = 0) :
    ∃ᶠ w in 𝓝[≠] z, w.im = 0 := by
  apply mem_closure_ne_iff_frequently_within.mp
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let w : ℂ := z + (ε / 2 : ℝ)
  refine ⟨w, ?_, ?_⟩
  · constructor
    · change w.im = 0
      simp [w, hz]
    · intro hw
      have hre := congrArg Complex.re hw
      simp [w] at hre
      linarith
  · rw [dist_comm]
    calc
      dist w z = ‖(ε / 2 : ℂ)‖ := by simp [w]
      _ = ε / 2 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hε]
        norm_num
      _ < ε := by linarith

theorem seamNegativeRaw_not_exceptional_of_depth_zero
    (B : RibbonBlueprint G)
    (s : SeamIndex B) (p : SeamDomain B s)
    (hp : seamDepth B s p = 0) :
    seamNegativeRaw B s p ∉
      PolygonalGlueBounded.glueExceptionalSet B := by
  intro hn
  apply seamPositiveRaw_not_exceptional B s p
  rw [PolygonalEndpointLink.glueExceptionalSet_eq_endpointSet B] at hn ⊢
  exact
    (PolygonalEndpointLink.eqvGen_preserves_endpointSet B
      (Quotient.exact
        (quotientMap_positive_eq_negative_of_depth_zero
          B s p hp))).mpr hn

theorem nonexceptional_ne_developed_rawPoint
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : RawCell B)
    (hx :
      x ∉ PolygonalGlueBounded.glueExceptionalSet B) :
    x ≠
      (developedOrientedRay B
        (actualRegularity B) u i).1.1.1 := by
  intro h
  apply hx
  rw [PolygonalEndpointLink.glueExceptionalSet_eq_endpointSet B,
    ← PolygonalEndpointCombinatorics.range_rawPoint B]
  refine
    ⟨(developedOrientedRay B
        (actualRegularity B) u i).1.2.1, ?_⟩
  exact (h.trans
    (developedOrientedRay B
      (actualRegularity B) u i).1.2.property.symm).symm

/-- A local analytic model with nonzero derivative certifies a
restriction of a partial homeomorphism. -/
theorem exists_restr_mem_of_eventuallyEq
    (e : OpenPartialHomeomorph ℂ ℂ)
    (F : ℂ → ℂ) (z : ℂ)
    (hEq : e =ᶠ[𝓝 z] F)
    (hAnalytic : AnalyticAt ℂ F z)
    (hDeriv : deriv F z ≠ 0) :
    ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧
      e.restr W ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  have hDerivEventually :
      ∀ᶠ w in 𝓝 z, deriv F w ≠ 0 :=
    hAnalytic.deriv.continuousAt.eventually_ne hDeriv
  have hGood :
      ∀ᶠ w in 𝓝 z,
        AnalyticAt ℂ F w ∧ deriv F w ≠ 0 ∧ e w = F w :=
    hAnalytic.eventually_analyticAt.and
      (hDerivEventually.and hEq)
  obtain ⟨W, hWsub, hWOpen, hzW⟩ :=
    mem_nhds_iff.mp hGood
  refine ⟨W, hWOpen, hzW, ?_⟩
  apply mem_of_analytic_deriv_ne_zero
  · intro w hw
    rw [e.restr_source' W hWOpen] at hw
    have hwGood := hWsub hw.2
    have heq :
        e.restr W =ᶠ[𝓝 w] F := by
      filter_upwards [hWOpen.mem_nhds hw.2] with y hy
      change e y = F y
      exact (hWsub hy).2.2
    exact hwGood.1.congr heq.symm
  · intro w hw
    rw [e.restr_source' W hWOpen] at hw
    have hwGood := hWsub hw.2
    have heq :
        e.restr W =ᶠ[𝓝 w] F := by
      filter_upwards [hWOpen.mem_nhds hw.2] with y hy
      change e y = F y
      exact (hWsub hy).2.2
    rw [heq.deriv_eq]
    exact hwGood.2.1

/-- Equality of the two explicit endpoint-sector formulae at a central
seam parameter. -/
theorem central_formula_eq
    (B : RibbonBlueprint G)
    (s : SeamIndex B) (u : EndpointVertex B)
    (p : SeamDomain B s)
    (hp : seamDepth B s p = 0)
    (hdom :
      quotientMap B (seamPositiveRaw B s p) ∈
        endpointChartDomain B u) :
    let Xp : RawEndpointStarPoint B u :=
      ⟨seamPositiveRaw B s p,
        endpointChartDomain_preimage_subset B u hdom⟩
    let hquot :=
      quotientMap_positive_eq_negative_of_depth_zero B s p hp
    let hnDom :
        quotientMap B (seamNegativeRaw B s p) ∈
          endpointChartDomain B u := hquot ▸ hdom
    let Xn : RawEndpointStarPoint B u :=
      ⟨seamNegativeRaw B s p,
        endpointChartDomain_preimage_subset B u hnDom⟩
    endpointCellFormula B u
        (sectorIndex B
          (sectorOfPoint B Xp))
        (positiveCoord B s (parameterCoord B s p)) =
      endpointCellFormula B u
        (sectorIndex B
          (sectorOfPoint B Xn))
        (negativeCoord B s (parameterCoord B s p)) := by
  dsimp only
  let hquot :=
    quotientMap_positive_eq_negative_of_depth_zero B s p hp
  have hnDom :
      quotientMap B (seamNegativeRaw B s p) ∈
        endpointChartDomain B u := by
    rw [← hquot]
    exact hdom
  let Xp : RawEndpointStarPoint B u :=
    ⟨seamPositiveRaw B s p,
      endpointChartDomain_preimage_subset B u hdom⟩
  let Xn : RawEndpointStarPoint B u :=
    ⟨seamNegativeRaw B s p,
      endpointChartDomain_preimage_subset B u hnDom⟩
  let ip :=
    sectorIndex B
      (sectorOfPoint B Xp)
  let ineg :=
    sectorIndex B
      (sectorOfPoint B Xn)
  have hpcoord :
      positiveCoord B s (parameterCoord B s p) =
        PolygonalEndpointGeometry.rawCoord B
          (seamPositiveRaw B s p) := by
    symm
    exact rawCoord_positive B s p hp.ge
  have hncoord :
      negativeCoord B s (parameterCoord B s p) =
        PolygonalEndpointGeometry.rawCoord B
          (seamNegativeRaw B s p) := by
    symm
    exact rawCoord_negative B s p hp.le
  rw [hpcoord, hncoord,
    endpointCellFormula_rawCoord,
    endpointCellFormula_rawCoord]
  have hpPiece :
      Xp.1 ∈
        PolygonalEndpointSideNeighborhood.sectorStarPiece B
          (sectorOfPoint B Xp) :=
    mem_sectorStarPiece_sectorOfPoint B Xp
  have hnPiece :
      Xn.1 ∈
        PolygonalEndpointSideNeighborhood.sectorStarPiece B
          (sectorOfPoint B Xn) :=
    mem_sectorStarPiece_sectorOfPoint B Xn
  rw [← rawEndpointCoord_eq_on_piece
      B (sectorOfPoint B Xp) Xp hpPiece,
    ← rawEndpointCoord_eq_on_piece
      B (sectorOfPoint B Xn) Xn hnPiece]
  apply PolygonalEndpointRawTransition.rawEndpointCoord_eq_of_eqvGen
  exact Quotient.exact hquot

/-- The positive and negative sector formulae determined at a central
seam point are the same analytic germ. -/
theorem central_formula_eventuallyEq
    (B : RibbonBlueprint G)
    (s : SeamIndex B) (u : EndpointVertex B)
    (p : SeamDomain B s)
    (hp : seamDepth B s p = 0)
    (hdom :
      quotientMap B (seamPositiveRaw B s p) ∈
        endpointChartDomain B u) :
    let Xp : RawEndpointStarPoint B u :=
      ⟨seamPositiveRaw B s p,
        endpointChartDomain_preimage_subset B u hdom⟩
    let hquot :=
      quotientMap_positive_eq_negative_of_depth_zero B s p hp
    let hnDom :
        quotientMap B (seamNegativeRaw B s p) ∈
          endpointChartDomain B u := hquot ▸ hdom
    let Xn : RawEndpointStarPoint B u :=
      ⟨seamNegativeRaw B s p,
        endpointChartDomain_preimage_subset B u hnDom⟩
    positiveEndpointFormula B s u
        (sectorIndex B (sectorOfPoint B Xp)) =ᶠ[
          𝓝 (parameterCoord B s p)]
      negativeEndpointFormula B s u
        (sectorIndex B (sectorOfPoint B Xn)) := by
  dsimp only
  let z := parameterCoord B s p
  let hquot :=
    quotientMap_positive_eq_negative_of_depth_zero B s p hp
  have hnDom :
      quotientMap B (seamNegativeRaw B s p) ∈
        endpointChartDomain B u := by
    rw [← hquot]
    exact hdom
  let Xp : RawEndpointStarPoint B u :=
    ⟨seamPositiveRaw B s p,
      endpointChartDomain_preimage_subset B u hdom⟩
  let Xn : RawEndpointStarPoint B u :=
    ⟨seamNegativeRaw B s p,
      endpointChartDomain_preimage_subset B u hnDom⟩
  let sp : Sector B u := sectorOfPoint B Xp
  let sn : Sector B u := sectorOfPoint B Xn
  let ip : Fin (Fintype.card (Sector B u)) := sectorIndex B sp
  let ineg : Fin (Fintype.card (Sector B u)) := sectorIndex B sn
  have hpPiece :
      seamPositiveRaw B s p ∈
        PolygonalEndpointSideNeighborhood.sectorStarPiece B sp :=
    mem_sectorStarPiece_sectorOfPoint B Xp
  have hnPiece :
      seamNegativeRaw B s p ∈
        PolygonalEndpointSideNeighborhood.sectorStarPiece B sn :=
    mem_sectorStarPiece_sectorOfPoint B Xn
  have hpCell :
      rawCellIndex B (seamPositiveRaw B s p) =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u ip).1.1.1 := by
    dsimp only [ip, sp]
    rw [developedOrientedRay_sectorIndex_rawPoint]
    exact hpPiece.1.1.2
  have hnCell :
      rawCellIndex B (seamNegativeRaw B s p) =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u ineg).1.1.1 := by
    dsimp only [ineg, sn]
    rw [developedOrientedRay_sectorIndex_rawPoint]
    exact hnPiece.1.1.2
  have hpNe :
      seamPositiveRaw B s p ≠
        (developedOrientedRay B
          (actualRegularity B) u ip).1.1.1 :=
    nonexceptional_ne_developed_rawPoint B u ip
      (seamPositiveRaw B s p)
      (seamPositiveRaw_not_exceptional B s p)
  have hnNe :
      seamNegativeRaw B s p ≠
        (developedOrientedRay B
          (actualRegularity B) u ineg).1.1.1 :=
    nonexceptional_ne_developed_rawPoint B u ineg
      (seamNegativeRaw B s p)
      (seamNegativeRaw_not_exceptional_of_depth_zero B s p hp)
  have hpSlitRaw :=
    developedRay_rotated_mem_slitPlane
      B u ip (seamPositiveRaw B s p) hpCell hpNe
  have hnSlitRaw :=
    developedRay_rotated_mem_slitPlane
      B u ineg (seamNegativeRaw B s p) hnCell hnNe
  have hpSlit :
      rayAngularAffine B
          (developedOrientedRay B
            (actualRegularity B) u ip).1.2.1
          (positiveCoord B s z) *
          Complex.exp
            (-Complex.I *
              (developedDirectedAngle B u ip / 2 : ℝ)) ∈
        Complex.slitPlane := by
    rw [← rawCoord_positive B s p hp.ge,
      ← rayAngularCoord_eq_affine_rawCoord]
    exact hpSlitRaw
  have hnSlit :
      rayAngularAffine B
          (developedOrientedRay B
            (actualRegularity B) u ineg).1.2.1
          (negativeCoord B s z) *
          Complex.exp
            (-Complex.I *
              (developedDirectedAngle B u ineg / 2 : ℝ)) ∈
        Complex.slitPlane := by
    rw [← rawCoord_negative B s p hp.le,
      ← rayAngularCoord_eq_affine_rawCoord]
    exact hnSlitRaw
  have hpAnalytic :
      AnalyticAt ℂ (positiveEndpointFormula B s u ip) z :=
    (analyticAt_endpointCellFormula B u ip hpSlit).comp
      (analyticAt_positiveCoord B s z)
  have hnAnalytic :
      AnalyticAt ℂ (negativeEndpointFormula B s u ineg) z :=
    (analyticAt_endpointCellFormula B u ineg hnSlit).comp
      (analyticAt_negativeCoord B s z)
  let U : Set (SeamDomain B s) :=
    (fun q =>
      quotientMap B (seamPositiveRaw B s q)) ⁻¹'
        endpointChartDomain B u ∩
      (seamPositiveRaw B s) ⁻¹'
        PolygonalEndpointSideNeighborhood.sectorStarPiece B sp ∩
      (seamNegativeRaw B s) ⁻¹'
        PolygonalEndpointSideNeighborhood.sectorStarPiece B sn
  have hUOpen : IsOpen U := by
    exact
      ((isOpen_endpointChartDomain B u).preimage
          (continuous_quotient_mk'.comp
            (continuous_seamPositiveRaw B s))).inter
        ((PolygonalEndpointSideNeighborhood.isOpen_sectorStarPiece B sp).preimage
          (continuous_seamPositiveRaw B s)) |>.inter
        ((PolygonalEndpointSideNeighborhood.isOpen_sectorStarPiece B sn).preimage
          (continuous_seamNegativeRaw B s))
  have hpU : p ∈ U := ⟨⟨hdom, hpPiece⟩, hnPiece⟩
  have hImageOpen :
      IsOpen (parameterCoord B s '' U) :=
    (parameterCoord_isOpenEmbedding B s).isOpen_iff_image_isOpen.mp
      hUOpen
  have hzImage : z ∈ parameterCoord B s '' U :=
    ⟨p, hpU, rfl⟩
  have hImageEventually :
      ∀ᶠ w in 𝓝[≠] z, w ∈ parameterCoord B s '' U :=
    Filter.Eventually.filter_mono
      nhdsWithin_le_nhds (hImageOpen.mem_nhds hzImage)
  have hzIm : z.im = 0 :=
    (seamDepth_eq_zero_iff_parameterCoord_im B s p).mp hp
  have hfrequent :
      ∃ᶠ w in 𝓝[≠] z,
        positiveEndpointFormula B s u ip w =
          negativeEndpointFormula B s u ineg w := by
    apply
      ((frequently_real_of_im_eq_zero z hzIm).and_eventually
        hImageEventually).mono
    intro w hw
    obtain ⟨hwIm, q, hqU, hqw⟩ := hw
    have hq0 : seamDepth B s q = 0 :=
      (seamDepth_eq_zero_iff_parameterCoord_im B s q).mpr
        (hqw ▸ hwIm)
    have hqDom :
      quotientMap B (seamPositiveRaw B s q) ∈
          endpointChartDomain B u :=
      hqU.1.1
    let hqQuot :=
      quotientMap_positive_eq_negative_of_depth_zero B s q hq0
    have hqnDom :
        quotientMap B (seamNegativeRaw B s q) ∈
          endpointChartDomain B u := by
      rw [← hqQuot]
      exact hqDom
    let Xqp : RawEndpointStarPoint B u :=
      ⟨seamPositiveRaw B s q,
        endpointChartDomain_preimage_subset B u hqDom⟩
    let Xqn : RawEndpointStarPoint B u :=
      ⟨seamNegativeRaw B s q,
        endpointChartDomain_preimage_subset B u hqnDom⟩
    have hsp :
      sectorOfPoint B Xqp = sp :=
      sectorOfPoint_eq_of_mem B Xqp sp hqU.1.2
    have hsn :
      sectorOfPoint B Xqn = sn :=
      sectorOfPoint_eq_of_mem B Xqn sn hqU.2
    rw [← hqw]
    change
      endpointCellFormula B u ip
          (positiveCoord B s (parameterCoord B s q)) =
        endpointCellFormula B u ineg
          (negativeCoord B s (parameterCoord B s q))
    have hc := central_formula_eq B s u q hq0 hqDom
    dsimp only at hc
    change
      endpointCellFormula B u (sectorIndex B (sectorOfPoint B Xqp))
          (positiveCoord B s (parameterCoord B s q)) =
        endpointCellFormula B u (sectorIndex B (sectorOfPoint B Xqn))
          (negativeCoord B s (parameterCoord B s q)) at hc
    rw [hsp, hsn] at hc
    exact hc
  exact
    (hpAnalytic.frequently_eq_iff_eventually_eq hnAnalytic).mp
      hfrequent

/-- The positive formula selected at a central seam point is analytic
there and has nonzero complex derivative. -/
theorem central_positiveFormula_regular
    (B : RibbonBlueprint G)
    (s : SeamIndex B) (u : EndpointVertex B)
    (p : SeamDomain B s)
    (hp : seamDepth B s p = 0)
    (hdom :
      quotientMap B (seamPositiveRaw B s p) ∈
        endpointChartDomain B u) :
    let Xp : RawEndpointStarPoint B u :=
      ⟨seamPositiveRaw B s p,
        endpointChartDomain_preimage_subset B u hdom⟩
    let ip := sectorIndex B (sectorOfPoint B Xp)
    AnalyticAt ℂ (positiveEndpointFormula B s u ip)
        (parameterCoord B s p) ∧
      deriv (positiveEndpointFormula B s u ip)
        (parameterCoord B s p) ≠ 0 := by
  dsimp only
  let z := parameterCoord B s p
  let Xp : RawEndpointStarPoint B u :=
    ⟨seamPositiveRaw B s p,
      endpointChartDomain_preimage_subset B u hdom⟩
  let sp : Sector B u := sectorOfPoint B Xp
  let ip : Fin (Fintype.card (Sector B u)) := sectorIndex B sp
  have hpPiece :
      seamPositiveRaw B s p ∈
        PolygonalEndpointSideNeighborhood.sectorStarPiece B sp :=
    mem_sectorStarPiece_sectorOfPoint B Xp
  have hpCell :
      rawCellIndex B (seamPositiveRaw B s p) =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u ip).1.1.1 := by
    dsimp only [ip, sp]
    rw [developedOrientedRay_sectorIndex_rawPoint]
    exact hpPiece.1.1.2
  have hpNe :
      seamPositiveRaw B s p ≠
        (developedOrientedRay B
          (actualRegularity B) u ip).1.1.1 :=
    nonexceptional_ne_developed_rawPoint B u ip
      (seamPositiveRaw B s p)
      (seamPositiveRaw_not_exceptional B s p)
  have hpSlitRaw :=
    developedRay_rotated_mem_slitPlane
      B u ip (seamPositiveRaw B s p) hpCell hpNe
  have hpSlit :
      rayAngularAffine B
          (developedOrientedRay B
            (actualRegularity B) u ip).1.2.1
          (positiveCoord B s z) *
          Complex.exp
            (-Complex.I *
              (developedDirectedAngle B u ip / 2 : ℝ)) ∈
        Complex.slitPlane := by
    rw [← rawCoord_positive B s p hp.ge,
      ← rayAngularCoord_eq_affine_rawCoord]
    exact hpSlitRaw
  have hOuter :
      AnalyticAt ℂ (endpointCellFormula B u ip)
        (positiveCoord B s z) :=
    analyticAt_endpointCellFormula B u ip hpSlit
  have hInner :
      AnalyticAt ℂ (positiveCoord B s) z :=
    analyticAt_positiveCoord B s z
  have hAnalytic :
      AnalyticAt ℂ (positiveEndpointFormula B s u ip) z :=
    hOuter.comp hInner
  have hDeriv :
      deriv (positiveEndpointFormula B s u ip) z ≠ 0 := by
    rw [show positiveEndpointFormula B s u ip =
        endpointCellFormula B u ip ∘ positiveCoord B s by rfl,
      deriv_comp z hOuter.differentiableAt hInner.differentiableAt]
    exact mul_ne_zero
      (deriv_endpointCellFormula_ne_zero B u ip hpSlit)
      (deriv_positiveCoord_ne_zero B s z)
  simpa only [ip, sp, Xp, z] using And.intro hAnalytic hDeriv

/-- At a central seam point the actual seam-to-endpoint transition has
the positive sector formula as a single analytic germ across both sides
of the glued edge. -/
theorem central_transition_eventuallyEq
    (B : RibbonBlueprint G)
    (s : SeamIndex B) (u : EndpointVertex B)
    (p : SeamDomain B s)
    (hp : seamDepth B s p = 0)
    (hsource :
      seamMap B s p ∈ endpointChartSource B u)
    (hdom :
      quotientMap B (seamPositiveRaw B s p) ∈
        endpointChartDomain B u) :
    let Xp : RawEndpointStarPoint B u :=
      ⟨seamPositiveRaw B s p,
        endpointChartDomain_preimage_subset B u hdom⟩
    let ip := sectorIndex B (sectorOfPoint B Xp)
    (seamChart B s).symm.trans (endpointChart B u) =ᶠ[
        𝓝 (parameterCoord B s p)]
      positiveEndpointFormula B s u ip := by
  dsimp only
  let z := parameterCoord B s p
  let e := (seamChart B s).symm.trans (endpointChart B u)
  let Xp : RawEndpointStarPoint B u :=
    ⟨seamPositiveRaw B s p,
      endpointChartDomain_preimage_subset B u hdom⟩
  let sp : Sector B u := sectorOfPoint B Xp
  let ip : Fin (Fintype.card (Sector B u)) := sectorIndex B sp
  let hquot :=
    quotientMap_positive_eq_negative_of_depth_zero B s p hp
  have hnDom :
      quotientMap B (seamNegativeRaw B s p) ∈
        endpointChartDomain B u := by
    rw [← hquot]
    exact hdom
  let Xn : RawEndpointStarPoint B u :=
    ⟨seamNegativeRaw B s p,
      endpointChartDomain_preimage_subset B u hnDom⟩
  let sn : Sector B u := sectorOfPoint B Xn
  let ineg : Fin (Fintype.card (Sector B u)) := sectorIndex B sn
  have hpPiece :
      seamPositiveRaw B s p ∈
        PolygonalEndpointSideNeighborhood.sectorStarPiece B sp :=
    mem_sectorStarPiece_sectorOfPoint B Xp
  have hnPiece :
      seamNegativeRaw B s p ∈
        PolygonalEndpointSideNeighborhood.sectorStarPiece B sn :=
    mem_sectorStarPiece_sectorOfPoint B Xn
  have hFormula :
      positiveEndpointFormula B s u ip =ᶠ[𝓝 z]
        negativeEndpointFormula B s u ineg := by
    simpa only [ip, ineg, sp, sn, Xp, Xn, z] using
      central_formula_eventuallyEq B s u p hp hdom
  let U : Set (SeamDomain B s) :=
    (seamPositiveRaw B s) ⁻¹'
        PolygonalEndpointSideNeighborhood.sectorStarPiece B sp ∩
      (seamNegativeRaw B s) ⁻¹'
        PolygonalEndpointSideNeighborhood.sectorStarPiece B sn
  have hUOpen : IsOpen U :=
    ((PolygonalEndpointSideNeighborhood.isOpen_sectorStarPiece B sp).preimage
        (continuous_seamPositiveRaw B s)).inter
      ((PolygonalEndpointSideNeighborhood.isOpen_sectorStarPiece B sn).preimage
        (continuous_seamNegativeRaw B s))
  have hpU : p ∈ U := ⟨hpPiece, hnPiece⟩
  have hImageOpen :
      IsOpen (parameterCoord B s '' U) :=
    (parameterCoord_isOpenEmbedding B s).isOpen_iff_image_isOpen.mp
      hUOpen
  have hzImage : z ∈ parameterCoord B s '' U :=
    ⟨p, hpU, rfl⟩
  have hzTarget : z ∈ (seamChart B s).target := by
    rw [seamChart_target]
    exact ⟨p, rfl⟩
  have hzSource : z ∈ e.source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hzTarget, ?_⟩
    change (seamChart B s).symm z ∈
      (endpointChart B u).source
    rw [show (seamChart B s).symm z = seamMap B s p by
      exact seamChart_symm_parameterCoord B s p]
    simpa only [endpointChart_source] using hsource
  have hImageEventually :
      ∀ᶠ w in 𝓝 z, w ∈ parameterCoord B s '' U :=
    hImageOpen.mem_nhds hzImage
  have hSourceEventually :
      ∀ᶠ w in 𝓝 z, w ∈ e.source :=
    e.open_source.mem_nhds hzSource
  have hResult :
      e =ᶠ[𝓝 z] positiveEndpointFormula B s u ip := by
    filter_upwards
      [hImageEventually, hSourceEventually, hFormula] with
        w hwImage hwTransition hwFormula
    obtain ⟨q, hqU, hqw⟩ := hwImage
    have hwTransition' :
        w ∈ (seamChart B s).target ∧
          (seamChart B s).symm w ∈
            (endpointChart B u).source := by
      simpa only [e, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source, Set.mem_inter_iff,
        Set.mem_preimage] using hwTransition
    have hwEndpoint :
        (seamChart B s).symm w ∈ endpointChartSource B u := by
      simpa only [endpointChart_source] using hwTransition'.2
    have hwSymm :
        (seamChart B s).symm w = seamMap B s q := by
      rw [← hqw]
      exact seamChart_symm_parameterCoord B s q
    by_cases hqPos : 0 ≤ seamDepth B s q
    · have hqMap :=
        seamMap_eq_positive B s q hqPos
      have hqDom :
          quotientMap B (seamPositiveRaw B s q) ∈
            endpointChartDomain B u := by
        rw [← hqMap, ← hwSymm]
        exact endpointCore_subset_domain B u hwEndpoint.1
      let Xq : RawEndpointStarPoint B u :=
        ⟨seamPositiveRaw B s q,
          endpointChartDomain_preimage_subset B u hqDom⟩
      have hqSector :
          sectorOfPoint B Xq = sp :=
        sectorOfPoint_eq_of_mem B Xq sp hqU.1
      calc
        e w =
            endpointChart B u ((seamChart B s).symm w) := by
              rfl
        _ = endpointCoord B u ((seamChart B s).symm w) :=
              endpointChart_apply_of_mem B u hwEndpoint
        _ = endpointCoord B u (seamMap B s q) := by
              rw [hwSymm]
        _ = endpointCoord B u
              (quotientMap B (seamPositiveRaw B s q)) := by
                rw [hqMap]
        _ = rawEndpointCoord B u Xq := by
              rw [endpointCoord_quotientMap_of_mem
                B u (seamPositiveRaw B s q) hqDom]
        _ = developedConeCoord B u ip
              (seamPositiveRaw B s q) := by
                dsimp only [ip]
                rw [← hqSector]
                exact rawEndpointCoord_eq_on_piece
                  B (sectorOfPoint B Xq) Xq
                    (mem_sectorStarPiece_sectorOfPoint B Xq)
        _ = endpointCellFormula B u ip
              (rawCoord B (seamPositiveRaw B s q)) :=
                (endpointCellFormula_rawCoord B u ip
                  (seamPositiveRaw B s q)).symm
        _ = endpointCellFormula B u ip
              (positiveCoord B s (parameterCoord B s q)) := by
                rw [rawCoord_positive B s q hqPos]
        _ = endpointCellFormula B u ip
              (positiveCoord B s w) := by rw [hqw]
        _ = positiveEndpointFormula B s u ip w := rfl
    · have hqNeg : seamDepth B s q ≤ 0 :=
        (lt_of_not_ge hqPos).le
      have hqMap :=
        seamMap_eq_negative B s q hqPos
      have hqDom :
          quotientMap B (seamNegativeRaw B s q) ∈
            endpointChartDomain B u := by
        rw [← hqMap, ← hwSymm]
        exact endpointCore_subset_domain B u hwEndpoint.1
      let Xq : RawEndpointStarPoint B u :=
        ⟨seamNegativeRaw B s q,
          endpointChartDomain_preimage_subset B u hqDom⟩
      have hqSector :
          sectorOfPoint B Xq = sn :=
        sectorOfPoint_eq_of_mem B Xq sn hqU.2
      calc
        e w =
            endpointChart B u ((seamChart B s).symm w) := by
              rfl
        _ = endpointCoord B u ((seamChart B s).symm w) :=
              endpointChart_apply_of_mem B u hwEndpoint
        _ = endpointCoord B u (seamMap B s q) := by
              rw [hwSymm]
        _ = endpointCoord B u
              (quotientMap B (seamNegativeRaw B s q)) := by
                rw [hqMap]
        _ = rawEndpointCoord B u Xq := by
              rw [endpointCoord_quotientMap_of_mem
                B u (seamNegativeRaw B s q) hqDom]
        _ = developedConeCoord B u ineg
              (seamNegativeRaw B s q) := by
                dsimp only [ineg]
                rw [← hqSector]
                exact rawEndpointCoord_eq_on_piece
                  B (sectorOfPoint B Xq) Xq
                    (mem_sectorStarPiece_sectorOfPoint B Xq)
        _ = endpointCellFormula B u ineg
              (rawCoord B (seamNegativeRaw B s q)) :=
                (endpointCellFormula_rawCoord B u ineg
                  (seamNegativeRaw B s q)).symm
        _ = endpointCellFormula B u ineg
              (negativeCoord B s (parameterCoord B s q)) := by
                rw [rawCoord_negative B s q hqNeg]
        _ = endpointCellFormula B u ineg
              (negativeCoord B s w) := by rw [hqw]
        _ = negativeEndpointFormula B s u ineg w := rfl
        _ = positiveEndpointFormula B s u ip w :=
              hwFormula.symm
  simpa only [e, ip, sp, Xp, z] using hResult

/-- Every seam-to-endpoint transition is complex analytic, including at
the central gluing line. -/
theorem seam_to_endpoint_mem
    (B : RibbonBlueprint G)
    (s : SeamIndex B) (u : EndpointVertex B) :
    (seamChart B s).symm.trans (endpointChart B u) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  let e := (seamChart B s).symm.trans (endpointChart B u)
  apply (contDiffGroupoid ω 𝓘(ℂ)).locality
  intro z hz
  have hz' :
      z ∈ (seamChart B s).target ∧
        (seamChart B s).symm z ∈
          (endpointChart B u).source := by
    simpa only [e, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, Set.mem_inter_iff,
      Set.mem_preimage] using hz
  rw [seamChart_target] at hz'
  obtain ⟨p, hpz⟩ := hz'.1
  have hxEq :
      (seamChart B s).symm z = seamMap B s p := by
    rw [← hpz]
    exact seamChart_symm_parameterCoord B s p
  have hxSource :
      seamMap B s p ∈ endpointChartSource B u := by
    rw [← hxEq]
    simpa only [endpointChart_source] using hz'.2
  by_cases hpPos : 0 < seamDepth B s p
  · let c := positiveCell B s
    have hxc :
        (seamChart B s).symm z ∈ (cellChart B c).source := by
      rw [hxEq]
      exact mem_positiveCell_of_pos B s p hpPos
    exact exists_restr_mem_via
      (seamChart B s) (endpointChart B u) (cellChart B c)
      hz hxc (seam_to_cell_mem B s c)
      (endpoint_to_cell_mem B u c)
  · by_cases hpNeg : seamDepth B s p < 0
    · let c := negativeCell B s
      have hxc :
          (seamChart B s).symm z ∈ (cellChart B c).source := by
        rw [hxEq]
        exact mem_negativeCell_of_neg B s p hpNeg
      exact exists_restr_mem_via
        (seamChart B s) (endpointChart B u) (cellChart B c)
        hz hxc (seam_to_cell_mem B s c)
        (endpoint_to_cell_mem B u c)
    · have hp0 : seamDepth B s p = 0 := by
        linarith
      have hpMap :=
        seamMap_eq_positive B s p hp0.ge
      have hdom :
          quotientMap B (seamPositiveRaw B s p) ∈
            endpointChartDomain B u := by
        rw [← hpMap]
        exact endpointCore_subset_domain B u hxSource.1
      let Xp : RawEndpointStarPoint B u :=
        ⟨seamPositiveRaw B s p,
          endpointChartDomain_preimage_subset B u hdom⟩
      let ip : Fin (Fintype.card (Sector B u)) :=
        sectorIndex B (sectorOfPoint B Xp)
      have hRegular :
          AnalyticAt ℂ (positiveEndpointFormula B s u ip) z ∧
            deriv (positiveEndpointFormula B s u ip) z ≠ 0 := by
        have h :=
          central_positiveFormula_regular B s u p hp0 hdom
        rw [hpz] at h
        simpa only [ip, Xp] using h
      have hTransition :
          e =ᶠ[𝓝 z] positiveEndpointFormula B s u ip := by
        have h :=
          central_transition_eventuallyEq
            B s u p hp0 hxSource hdom
        rw [hpz] at h
        simpa only [e, ip, Xp] using h
      exact
        exists_restr_mem_of_eventuallyEq e
          (positiveEndpointFormula B s u ip) z
          hTransition hRegular.1 hRegular.2

/-- Endpoint-to-seam transitions are analytic as well. -/
theorem endpoint_to_seam_mem
    (B : RibbonBlueprint G)
    (u : EndpointVertex B) (s : SeamIndex B) :
    (endpointChart B u).symm.trans (seamChart B s) ∈
      contDiffGroupoid ω 𝓘(ℂ) :=
  (contDiffGroupoid ω 𝓘(ℂ)).symm
    (seam_to_endpoint_mem B s u)

end PolygonalEndpointSeamCompatibility
end SdpBounds
