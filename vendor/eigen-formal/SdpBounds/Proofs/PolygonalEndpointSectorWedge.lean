import SdpBounds.Proofs.PolygonalEndpointSectorSupport

/-!
# Convex angular wedges at polygonal endpoints

The positive developed ray of a raw sector places the whole polygon on the
upper side of the initial ray.  The terminal ray supplies the other
supporting half-plane.  In particular, the directed angle of every raw
polygon sector is at most `π`, so the centered complex-power branch used by
the cone coordinate is valid throughout the sector.
-/

namespace SdpBounds
namespace PolygonalEndpointSectorWedge

open PolygonalEndpointAngles
open PolygonalEndpointCombinatorics
open PolygonalEndpointConeTransition
open PolygonalEndpointDevelopment
open PolygonalEndpointGeometry
open PolygonalEndpointLink
open PolygonalEndpointOrientation
open PolygonalEndpointOrientedCycle
open PolygonalEndpointSectorSupport
open PolygonalGlueClosed

variable {G : Multigraph}

/-- The whole raw polygon of a developed sector lies above its normalized
initial ray. -/
theorem developedRay_im_nonneg_of_sameCell
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : PolygonalSurfaceQuotient.RawCell B)
    (hx :
      rawCellIndex B x =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1) :
    0 ≤
      (rayAngularCoord B
        (developedOrientedRay B
          (actualRegularity B) u i).1.2.1 x).im := by
  let r :=
    developedOrientedRay B (actualRegularity B) u i
  have hraw :
      rawCellIndex B x =
        rawCellIndex B (rawPoint B r.1.2.1) := by
    exact hx.trans
      (congrArg (rawCellIndex B) r.1.2.property.symm)
  apply rayAngularCoord_im_nonneg_of_inward B r.1.2.1 x
  · exact r.property
  · exact inwardOfRay_of_sameCell B r.1.2.1 x hraw

/-- The whole raw polygon lies below its terminal ray when that ray is
viewed in its own positively radial coordinate. -/
theorem developedTurnRay_im_nonpos_of_sameCell
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : PolygonalSurfaceQuotient.RawCell B)
    (hx :
      rawCellIndex B x =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1) :
    (rayAngularCoord B
      (turnRay B (actualRegularity B)
        (developedOrientedRay B
          (actualRegularity B) u i).1).2.1 x).im ≤ 0 := by
  let r :=
    (developedOrientedRay B
      (actualRegularity B) u i).1
  let q := turnRay B (actualRegularity B) r
  have hraw :
      rawCellIndex B x =
        rawCellIndex B (rawPoint B q.2.1) := by
    exact hx.trans
      (congrArg (rawCellIndex B) q.2.property.symm)
  apply rayAngularCoord_im_nonpos_of_inward B q.2.1 x
  · have hr : vertexRayOrientation B r = true :=
      (developedOrientedRay B
        (actualRegularity B) u i).property
    change vertexRayOrientation B q = false
    dsimp only [q]
    rw [vertexRayOrientation_turnRay, hr]
    rfl
  · exact inwardOfRay_of_sameCell B q.2.1 x hraw

/-- Reading a point from the initial and terminal normalized ray frames
differs by the unit sector rotation. -/
theorem rayAngularCoord_eq_turn_mul_sectorUnitRatio
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u)
    (x : PolygonalSurfaceQuotient.RawCell B) :
    rayAngularCoord B r.2.1 x =
      rayAngularCoord B (turnRay B hregular r).2.1 x *
        sectorUnitRatio B hregular r := by
  have hp : rayDerivative B r.2.1 ≠ 0 :=
    rayDerivative_ne_zero B r.2.1
  have hq :
      rayDerivative B (turnRay B hregular r).2.1 ≠ 0 :=
    rayDerivative_ne_zero B (turnRay B hregular r).2.1
  have hnp : (‖rayDerivative B r.2.1‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp)
  have hnq :
      (‖rayDerivative B
        (turnRay B hregular r).2.1‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq)
  unfold rayAngularCoord sectorUnitRatio sectorRatio
    rayAlignedCoord
  rw [rawPoint_turn_eq B hregular r]
  field_simp [hp, hq, hnp, hnq]

/-- Exact value of the initial normalized coordinate at the midpoint of
the terminal ray. -/
theorem rayAngularCoord_raySample_turn
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    rayAngularCoord B r.2.1
        (raySample B (turnRay B hregular r).2.1) =
      ((((glueLength B (turnRay B hregular r).2.1.1 / 2) *
          ‖rayDerivative B r.2.1‖ : ℝ) : ℂ) *
        sectorRatio B hregular r) := by
  unfold rayAngularCoord raySample
  rw [rayAlignedCoord_glueSide_of_same_endpoint
    B r.2.1 (turnRay B hregular r).2.1
    (rawPoint_turn_eq B hregular r)]
  cases hterminal : (turnRay B hregular r).2.1.2.2 <;>
    simp [hterminal, glueMidpoint, sectorRatio] <;>
    ring

/-- A positively oriented sector ratio lies in the closed upper
half-plane. -/
theorem sectorRatio_im_nonneg_of_orientation_true
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u)
    (hr : vertexRayOrientation B r = true) :
    0 ≤ (sectorRatio B hregular r).im := by
  let q := turnRay B hregular r
  have hcell :
      rawCellIndex B (raySample B q.2.1) =
        rawCellIndex B (rawPoint B r.2.1) := by
    exact (rawCellIndex_raySample_eq_rawPoint B q.2.1).trans
      (congrArg (rawCellIndex B)
        (rawPoint_turn_eq B hregular r))
  have hinward :=
    inwardOfRay_of_sameCell B r.2.1
      (raySample B q.2.1) hcell
  have him :=
    rayAngularCoord_im_nonneg_of_inward
      B r.2.1 (raySample B q.2.1) hr hinward
  rw [rayAngularCoord_raySample_turn B hregular r] at him
  simp only [Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero] at him
  have hscale :
      0 <
        (glueLength B q.2.1.1 / 2) *
          ‖rayDerivative B r.2.1‖ :=
    mul_pos (by
      dsimp only [q]
      linarith [glueLength_pos B
        (turnRay B hregular r).2.1.1])
      (norm_pos_iff.mpr (rayDerivative_ne_zero B r.2.1))
  nlinarith

/-- Convex raw sectors have directed angle at most one half-turn. -/
theorem sectorAngle_le_pi_of_orientation_true
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u)
    (hr : vertexRayOrientation B r = true) :
    sectorAngle B hregular r ≤ Real.pi := by
  have him :
      0 ≤ (sectorRatio B hregular r).im :=
    sectorRatio_im_nonneg_of_orientation_true
      B hregular r hr
  have harg0 :
      0 ≤ Complex.arg (sectorRatio B hregular r) :=
    Complex.arg_nonneg_iff.mpr him
  have hargne :
      Complex.arg (sectorRatio B hregular r) ≠ 0 :=
    sectorRatio_arg_ne_zero B hregular r
  have hargpos :
      0 < Complex.arg (sectorRatio B hregular r) :=
    lt_of_le_of_ne harg0 (Ne.symm hargne)
  unfold sectorAngle positiveArg
  rw [if_pos hargpos]
  exact Complex.arg_le_pi _

theorem developedDirectedAngle_le_pi
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    developedDirectedAngle B u i ≤ Real.pi := by
  apply sectorAngle_le_pi_of_orientation_true
  exact
    (developedOrientedRay B
      (actualRegularity B) u i).property

/-- The affine normalized ray coordinate can vanish inside its labelled
raw polygon only at the selected endpoint. -/
theorem developedRayAngularCoord_ne_zero
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : PolygonalSurfaceQuotient.RawCell B)
    (hxcell :
      rawCellIndex B x =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1)
    (hxne :
      x ≠
        (developedOrientedRay B
          (actualRegularity B) u i).1.1.1) :
    rayAngularCoord B
      (developedOrientedRay B
        (actualRegularity B) u i).1.2.1 x ≠ 0 := by
  let r :=
    (developedOrientedRay B
      (actualRegularity B) u i).1
  change rawCellIndex B x = rawCellIndex B r.1.1 at hxcell
  change x ≠ r.1.1 at hxne
  intro hzero
  have hnorm :
      (‖rayDerivative B r.2.1‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr
        (rayDerivative_ne_zero B r.2.1))
  have hinv :
      (rayDerivative B r.2.1)⁻¹ ≠ 0 :=
    inv_ne_zero (rayDerivative_ne_zero B r.2.1)
  have hdiff :
      rawCoord B x - rawCoord B (rawPoint B r.2.1) = 0 := by
    unfold rayAngularCoord rayAlignedCoord at hzero
    exact
      (mul_eq_zero.mp
        ((mul_eq_zero.mp hzero).resolve_left hnorm))
        |>.resolve_left hinv
  have hxraw : x = rawPoint B r.2.1 := by
    apply rawCoord_injective_of_rawCellIndex_eq B
    · exact hxcell.trans
        (congrArg (rawCellIndex B) r.2.property.symm)
    · exact sub_eq_zero.mp hdiff
  exact hxne (hxraw.trans r.2.property)

/-- After centering the branch cut opposite the sector midpoint, every
nonvertex point of a developed raw sector lies in the complex slit plane.
This is the precise branch-safety fact consumed by the powered coordinate.
-/
theorem developedRay_rotated_mem_slitPlane
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : PolygonalSurfaceQuotient.RawCell B)
    (hxcell :
      rawCellIndex B x =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1)
    (hxne :
      x ≠
        (developedOrientedRay B
          (actualRegularity B) u i).1.1.1) :
    rayAngularCoord B
          (developedOrientedRay B
            (actualRegularity B) u i).1.2.1 x *
        Complex.exp
          (-Complex.I *
            (developedDirectedAngle B u i / 2 : ℝ)) ∈
      Complex.slitPlane := by
  let θ : ℝ := developedDirectedAngle B u i
  let z : ℂ :=
    rayAngularCoord B
      (developedOrientedRay B
        (actualRegularity B) u i).1.2.1 x
  let E : ℂ :=
    Complex.exp (-Complex.I * (θ / 2 : ℝ))
  let w : ℂ := z * E
  have hz : z ≠ 0 :=
    developedRayAngularCoord_ne_zero
      B u i x hxcell hxne
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hw : w ≠ 0 := mul_ne_zero hz hE
  have hzIm : 0 ≤ z.im := by
    exact developedRay_im_nonneg_of_sameCell
      B u i x hxcell
  have hθpos : 0 < θ :=
    developedDirectedAngle_pos B u i
  have hθpi : θ ≤ Real.pi :=
    developedDirectedAngle_le_pi B u i
  have hhalfpos : 0 < θ / 2 := by linarith
  have hhalflt : θ / 2 < Real.pi := by
    linarith [Real.pi_pos]
  have hsin : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hhalfpos hhalflt
  change w ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  by_contra hcut
  simp only [not_or, not_lt, not_ne_iff] at hcut
  have hwre : w.re < 0 := by
    have hwrene : w.re ≠ 0 := by
      intro hre
      apply hw
      apply Complex.ext
      · simpa using hre
      · simpa using hcut.2
    exact lt_of_le_of_ne hcut.1 hwrene
  have hEinv :
      E⁻¹ =
        Complex.exp
          (Complex.I * (θ / 2 : ℝ)) := by
    dsimp only [E]
    rw [← Complex.exp_neg]
    congr 1
    ring
  have hz_eq :
      z =
        w *
          Complex.exp
            (Complex.I * (θ / 2 : ℝ)) := by
    calc
      z = (z * E) * E⁻¹ := by
        field_simp [hE]
      _ = w *
          Complex.exp
            (Complex.I * (θ / 2 : ℝ)) := by
        rw [hEinv]
  have hzImEq := congrArg Complex.im hz_eq
  simp only [Complex.mul_im] at hzImEq
  have hexpIm :
      (Complex.exp
        (Complex.I * (θ / 2 : ℝ))).im =
          Real.sin (θ / 2) := by
    rw [mul_comm]
    exact Complex.exp_ofReal_mul_I_im _
  rw [hexpIm, hcut.2, zero_mul, add_zero] at hzImEq
  rw [hzImEq] at hzIm
  exact (not_lt_of_ge hzIm) (mul_neg_of_neg_of_pos hwre hsin)

/-- The principal argument of the initial normalized coordinate stays
between the two boundary rays of its convex raw sector. -/
theorem developedRay_arg_mem
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : PolygonalSurfaceQuotient.RawCell B)
    (hxcell :
      rawCellIndex B x =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1) :
    Complex.arg
        (rayAngularCoord B
          (developedOrientedRay B
            (actualRegularity B) u i).1.2.1 x) ∈
      Set.Icc 0 (developedDirectedAngle B u i) := by
  let r :=
    (developedOrientedRay B
      (actualRegularity B) u i).1
  let q := turnRay B (actualRegularity B) r
  let z : ℂ := rayAngularCoord B r.2.1 x
  let zq : ℂ := rayAngularCoord B q.2.1 x
  let θ : ℝ := developedDirectedAngle B u i
  have hzIm : 0 ≤ z.im := by
    exact developedRay_im_nonneg_of_sameCell
      B u i x hxcell
  have harg0 : 0 ≤ Complex.arg z :=
    Complex.arg_nonneg_iff.mpr hzIm
  refine ⟨harg0, ?_⟩
  change Complex.arg z ≤ θ
  by_cases hz : z = 0
  · rw [hz, Complex.arg_zero]
    exact (developedDirectedAngle_pos B u i).le
  have hqIm : zq.im ≤ 0 := by
    exact developedTurnRay_im_nonpos_of_sameCell
      B u i x hxcell
  have hrel : z = zq * Complex.exp (Complex.I * (θ : ℝ)) := by
    have h :=
      rayAngularCoord_eq_turn_mul_sectorUnitRatio
        B (actualRegularity B) r x
    rw [sectorUnitRatio_eq_exp] at h
    exact h
  have hqeq :
      zq = z * Complex.exp (-Complex.I * (θ : ℝ)) := by
    rw [hrel]
    rw [mul_assoc, ← Complex.exp_add]
    convert (mul_one zq).symm using 1 <;> simp <;> ring
  by_contra harg
  have harggt : θ < Complex.arg z := lt_of_not_ge harg
  let δ : ℝ := Complex.arg z - θ
  have hδpos : 0 < δ := by
    dsimp only [δ]
    linarith
  have hθpos : 0 < θ :=
    developedDirectedAngle_pos B u i
  have hδpi : δ < Real.pi := by
    dsimp only [δ]
    linarith [Complex.arg_le_pi z]
  have hsin : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδpos hδpi
  have hqpolar :
      zq =
        (‖z‖ : ℂ) *
          Complex.exp ((δ : ℂ) * Complex.I) := by
    calc
      zq = z *
          Complex.exp (-Complex.I * (θ : ℝ)) := hqeq
      _ = ((‖z‖ : ℂ) *
              Complex.exp ((Complex.arg z : ℂ) * Complex.I)) *
            Complex.exp (-Complex.I * (θ : ℝ)) := by
          exact congrArg
            (fun a : ℂ =>
              a * Complex.exp (-Complex.I * (θ : ℝ)))
            (Complex.norm_mul_exp_arg_mul_I z).symm
      _ =
        (‖z‖ : ℂ) *
          Complex.exp
            ((Complex.arg z : ℂ) * Complex.I +
              -Complex.I * (θ : ℝ)) := by
          rw [mul_assoc, ← Complex.exp_add]
      _ = (‖z‖ : ℂ) *
          Complex.exp ((δ : ℂ) * Complex.I) := by
        congr 2
        dsimp only [δ]
        push_cast
        ring
  rw [hqpolar] at hqIm
  simp only [Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im] at hqIm
  exact (not_lt_of_ge hqIm)
    (mul_pos (norm_pos_iff.mpr hz) hsin)

/-- Exact polar formula for the developed cone coordinate at every point
of its labelled raw sector. -/
theorem developedConeCoord_eq_polar
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : PolygonalSurfaceQuotient.RawCell B)
    (hxcell :
      rawCellIndex B x =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1) :
    developedConeCoord B u i x =
      conePolarValue
        (directedConeExponent B u)
        (directedAngleOffset B u i +
          Complex.arg
            (rayAngularCoord B
              (developedOrientedRay B
                (actualRegularity B) u i).1.2.1 x))
        ‖rayAngularCoord B
          (developedOrientedRay B
            (actualRegularity B) u i).1.2.1 x‖ := by
  let θ : ℝ := developedDirectedAngle B u i
  let z : ℂ :=
    rayAngularCoord B
      (developedOrientedRay B
        (actualRegularity B) u i).1.2.1 x
  have harg :=
    developedRay_arg_mem B u i x hxcell
  have hpolar :
      z =
        (‖z‖ : ℂ) *
          Complex.exp (Complex.I * (Complex.arg z : ℝ)) := by
    rw [mul_comm Complex.I]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  unfold developedConeCoord
  change
    ComplexConeCoordinates.centeredConePower
        (directedConeExponent B u)
        (directedAngleOffset B u i) θ z =
      conePolarValue
        (directedConeExponent B u)
        (directedAngleOffset B u i + Complex.arg z) ‖z‖
  have h :=
    ComplexConeCoordinates.centeredConePower_polar
      (directedConeExponent B u)
      (directedAngleOffset B u i)
      θ ‖z‖ (Complex.arg z)
      (developedDirectedAngle_pos B u i).le
      (developedDirectedAngle_lt_two_pi B u i)
      (norm_nonneg z) harg.1 harg.2
  calc
    ComplexConeCoordinates.centeredConePower
          (directedConeExponent B u)
          (directedAngleOffset B u i) θ z =
        ComplexConeCoordinates.centeredConePower
          (directedConeExponent B u)
          (directedAngleOffset B u i) θ
          ((‖z‖ : ℂ) *
            Complex.exp (Complex.I * (Complex.arg z : ℝ))) := by
      exact congrArg
        (ComplexConeCoordinates.centeredConePower
          (directedConeExponent B u)
          (directedAngleOffset B u i) θ) hpolar
    _ = conePolarValue
          (directedConeExponent B u)
          (directedAngleOffset B u i + Complex.arg z) ‖z‖ := by
      simpa [conePolarValue] using h

/-- Continuity of the branchwise developed coordinate throughout its
labelled raw polygon, including the cone point. -/
theorem continuousAt_developedConeCoord_of_sameCell
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : PolygonalSurfaceQuotient.RawCell B)
    (hxcell :
      rawCellIndex B x =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1) :
    ContinuousAt (developedConeCoord B u i) x := by
  let r :=
    (developedOrientedRay B
      (actualRegularity B) u i).1
  by_cases hx : x = r.1.1
  · have hr : rawPoint B r.2.1 = r.1.1 :=
      r.2.property
    subst x
    rw [← hr]
    exact continuousAt_developedConeCoord_rawPoint B u i
  · exact continuousAt_developedConeCoord_of_mem_slitPlane
      B u i
      (developedRay_rotated_mem_slitPlane
        B u i x hxcell hx)

end PolygonalEndpointSectorWedge
end SdpBounds
