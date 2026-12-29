import SdpBounds.Proofs.PolygonalEndpointGeometry

/-!
# Angular data of polygonal endpoint sectors

The two boundary rays of a raw polygon corner determine a nonzero complex
ratio after both have been normalized by inward arclength.  Its principal
argument, lifted to the interval `(0, 2π]`, is a canonical positive sector
angle.  Summing these positive lifts is the cone angle used by the endpoint
coordinate.
-/

namespace SdpBounds
namespace PolygonalEndpointAngles

open PolygonalEndpointCombinatorics
open PolygonalEndpointLink
open PolygonalEndpointGeometry
open PolygonalGlueClosed

variable {G : Multigraph}

/-- Ratio between the inward derivatives of the two boundary rays of one
oriented sector. -/
noncomputable def sectorRatio
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) : ℂ :=
  (rayDerivative B r.2.1)⁻¹ *
    rayDerivative B (turnRay B hregular r).2.1

theorem sectorRatio_ne_zero
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    sectorRatio B hregular r ≠ 0 := by
  exact mul_ne_zero
    (inv_ne_zero (rayDerivative_ne_zero B r.2.1))
    (rayDerivative_ne_zero B (turnRay B hregular r).2.1)

/-- Reversing the orientation of a sector inverts its derivative ratio. -/
theorem sectorRatio_turn
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    sectorRatio B hregular (turnRay B hregular r) =
      (sectorRatio B hregular r)⁻¹ := by
  unfold sectorRatio
  rw [turnRay_turnRay]
  field_simp [
    rayDerivative_ne_zero B r.2.1,
    rayDerivative_ne_zero B (turnRay B hregular r).2.1]

/-- Both flags in a sector have the same literal raw endpoint. -/
theorem rawPoint_turn_eq
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    rawPoint B (turnRay B hregular r).2.1 =
      rawPoint B r.2.1 := by
  exact
    (turnRay B hregular r).2.property.trans
      r.2.property.symm

/-- In the coordinate aligned with `r`, the other side of the sector is
the positive arclength ray multiplied by `sectorRatio`. -/
theorem rayAlignedCoord_turn_glueSide
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u)
    (t : GlueParam B (turnRay B hregular r).2.1.1) :
    rayAlignedCoord B r.2.1
        (glueSide B
          (turnRay B hregular r).2.1.1
          (turnRay B hregular r).2.1.2.1 t) =
      ((if (turnRay B hregular r).2.1.2.2 then
          glueLength B (turnRay B hregular r).2.1.1 -
            (t : ℝ)
        else
          (t : ℝ)) : ℂ) *
        sectorRatio B hregular r := by
  exact
    rayAlignedCoord_glueSide_of_same_endpoint
      B r.2.1 (turnRay B hregular r).2.1
      (rawPoint_turn_eq B hregular r) t

/-- The principal argument lifted by one full turn when necessary. -/
noncomputable def positiveArg (z : ℂ) : ℝ :=
  if 0 < Complex.arg z then
    Complex.arg z
  else
    Complex.arg z + 2 * Real.pi

theorem positiveArg_pos (z : ℂ) :
    0 < positiveArg z := by
  unfold positiveArg
  split_ifs with h
  · exact h
  · have harg := Complex.neg_pi_lt_arg z
    have hpi := Real.pi_pos
    linarith

theorem positiveArg_le_two_pi (z : ℂ) :
    positiveArg z ≤ 2 * Real.pi := by
  unfold positiveArg
  split_ifs with h
  · have harg := Complex.arg_le_pi z
    have hpi := Real.pi_pos
    linarith
  · have hnonpos : Complex.arg z ≤ 0 := le_of_not_gt h
    linarith

theorem positiveArg_lt_two_pi
    (z : ℂ) (harg : Complex.arg z ≠ 0) :
    positiveArg z < 2 * Real.pi := by
  unfold positiveArg
  split_ifs with hpos
  · have hle := Complex.arg_le_pi z
    linarith [Real.pi_pos]
  · have hneg : Complex.arg z < 0 :=
      lt_of_le_of_ne (le_of_not_gt hpos) harg
    linarith

/-- Away from the positive real ray, inversion reverses the directed
argument and the two positive lifts add to one full turn.  Stating the
hypothesis as `arg z ≠ 0` is exactly what is needed for endpoint sectors:
their two boundary rays are distinct, so their derivative ratio cannot
point along the positive real ray. -/
theorem positiveArg_inv_add
    (z : ℂ) (harg : Complex.arg z ≠ 0) :
    positiveArg z⁻¹ + positiveArg z = 2 * Real.pi := by
  unfold positiveArg
  rw [Complex.arg_inv]
  by_cases hπ : Complex.arg z = Real.pi
  · have hpi : 0 < Real.pi := Real.pi_pos
    simp [hπ, hpi]
    ring
  · by_cases hpos : 0 < Complex.arg z
    · have hneg : ¬ 0 < -Complex.arg z := by linarith
      simp only [hπ, if_false, hpos, hneg, if_true]
      ring
    · have hneg : Complex.arg z < 0 :=
        lt_of_le_of_ne (le_of_not_gt hpos) harg
      have hnegpos : 0 < -Complex.arg z := by linarith
      simp only [hπ, if_false, hpos, hnegpos, if_true]
      ring

/-- Adding a full turn in the definition of `positiveArg` does not change
the corresponding unit complex number. -/
theorem exp_I_positiveArg (z : ℂ) :
    Complex.exp (Complex.I * (positiveArg z : ℝ)) =
      Complex.exp (Complex.I * (Complex.arg z : ℝ)) := by
  unfold positiveArg
  split_ifs
  · rfl
  · rw [show
        Complex.I * ((Complex.arg z + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (Complex.arg z : ℝ) +
            2 * Real.pi * Complex.I by
          push_cast
          ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Exponentiating the positive argument recovers the unit direction of a
nonzero complex number. -/
theorem exp_I_positiveArg_eq_unit
    (z : ℂ) (hz : z ≠ 0) :
    Complex.exp (Complex.I * (positiveArg z : ℝ)) =
      (‖z‖ : ℂ)⁻¹ * z := by
  rw [exp_I_positiveArg]
  have hpolar := Complex.norm_mul_exp_arg_mul_I z
  rw [mul_comm Complex.I (Complex.arg z : ℂ)]
  apply mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  rw [← mul_assoc]
  field_simp [norm_ne_zero_iff.mpr hz]
  simpa using hpolar

/-- Positive angular width of an oriented raw polygon sector. -/
noncomputable def sectorAngle
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) : ℝ :=
  positiveArg (sectorRatio B hregular r)

theorem sectorAngle_pos
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    0 < sectorAngle B hregular r :=
  positiveArg_pos _

theorem sectorAngle_le_two_pi
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    sectorAngle B hregular r ≤ 2 * Real.pi :=
  positiveArg_le_two_pi _

theorem sectorAngle_lt_two_pi
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u)
    (harg : Complex.arg (sectorRatio B hregular r) ≠ 0) :
    sectorAngle B hregular r < 2 * Real.pi :=
  positiveArg_lt_two_pi _ harg

/-- If the two boundary derivatives are not positively collinear, the
two orientations of a raw sector have complementary positive angles. -/
theorem sectorAngle_turn_add
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u)
    (harg : Complex.arg (sectorRatio B hregular r) ≠ 0) :
    sectorAngle B hregular (turnRay B hregular r) +
        sectorAngle B hregular r =
      2 * Real.pi := by
  unfold sectorAngle
  rw [sectorRatio_turn]
  exact positiveArg_inv_add _ harg

/-- The actual incidence theorem specialized to the polygonal quotient. -/
noncomputable def actualSectorAngle
    (B : RibbonBlueprint G)
    {u : EndpointVertex B} (r : VertexRay B u) : ℝ :=
  sectorAngle B
    (PolygonalEndpointSquareRays.twoRaysPerSector B) r

theorem actualSectorAngle_pos
    (B : RibbonBlueprint G)
    {u : EndpointVertex B} (r : VertexRay B u) :
    0 < actualSectorAngle B r :=
  sectorAngle_pos B
    (PolygonalEndpointSquareRays.twoRaysPerSector B) r

/-! ## Orientation-independent cone angles -/

/-- A chosen ray based at a sector.  The subsequent minimum over the two
orientations makes the resulting sector angle independent of this choice. -/
noncomputable def baseSectorRay
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (x : Sector B u) : SectorRay B x :=
  Classical.choice (sectorRayNonempty B x)

/-- A sector with a specified first ray, as a vertex ray. -/
noncomputable def basedVertexRay
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (x : Sector B u) : VertexRay B u :=
  ⟨x, baseSectorRay B x⟩

/-- The smaller positive angular lift is unchanged when the sector
orientation is reversed. -/
noncomputable def unorientedSectorAngle
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (x : Sector B u) : ℝ :=
  min
    (sectorAngle B hregular (basedVertexRay B x))
    (sectorAngle B hregular
      (turnRay B hregular (basedVertexRay B x)))

/-- The minimum formula may be evaluated using either boundary ray of the
sector; no hidden dependence on `Classical.choice` remains. -/
theorem unorientedSectorAngle_eq_min
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    unorientedSectorAngle B hregular r.1 =
      min (sectorAngle B hregular r)
        (sectorAngle B hregular (turnRay B hregular r)) := by
  rcases
      same_sector_eq_or_turn B hregular
        (basedVertexRay B r.1) r rfl with h | h
  · rw [h]
    simp only [unorientedSectorAngle, basedVertexRay]
  · rw [h]
    simp only [unorientedSectorAngle, basedVertexRay, turnRay_turnRay]
    exact min_comm _ _

theorem unorientedSectorAngle_pos
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (x : Sector B u) :
    0 < unorientedSectorAngle B hregular x := by
  exact lt_min
    (sectorAngle_pos B hregular (basedVertexRay B x))
    (sectorAngle_pos B hregular
      (turnRay B hregular (basedVertexRay B x)))

/-- Total positive angle around an endpoint vertex. -/
noncomputable def coneAngle
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B) : ℝ :=
  ∑ x : Sector B u, unorientedSectorAngle B hregular x

theorem coneAngle_pos
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B) :
    0 < coneAngle B hregular u := by
  unfold coneAngle
  apply Finset.sum_pos
  · intro x _
    exact unorientedSectorAngle_pos B hregular x
  · exact Finset.univ_nonempty

/-- Radial exponent which changes the total cone angle to one full complex
turn. -/
noncomputable def coneExponent
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B) : ℝ :=
  2 * Real.pi / coneAngle B hregular u

theorem coneExponent_pos
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    (u : EndpointVertex B) :
    0 < coneExponent B hregular u := by
  exact div_pos (mul_pos (by norm_num) Real.pi_pos)
    (coneAngle_pos B hregular u)

/-- Total angle and exponent for the incidence-complete polygonal
endpoint link. -/
noncomputable def actualConeAngle
    (B : RibbonBlueprint G) (u : EndpointVertex B) : ℝ :=
  coneAngle B
    (PolygonalEndpointSquareRays.twoRaysPerSector B) u

noncomputable def actualConeExponent
    (B : RibbonBlueprint G) (u : EndpointVertex B) : ℝ :=
  coneExponent B
    (PolygonalEndpointSquareRays.twoRaysPerSector B) u

theorem actualConeAngle_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    0 < actualConeAngle B u :=
  coneAngle_pos B
    (PolygonalEndpointSquareRays.twoRaysPerSector B) u

theorem actualConeExponent_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    0 < actualConeExponent B u :=
  coneExponent_pos B
    (PolygonalEndpointSquareRays.twoRaysPerSector B) u

end PolygonalEndpointAngles
end SdpBounds
