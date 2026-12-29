import SdpBounds.Proofs.ComplexConeCoordinates
import SdpBounds.Proofs.PolygonalEndpointDevelopment

/-!
# Metric and angular transition identities at polygonal endpoints

The affine coordinate based on an endpoint ray is first normalized by the
Euclidean length of that ray's derivative.  With this normalization, the
coordinate change across a sector has unit norm, and crossing a glued side
does not change the radial coordinate.  These are the exact identities
needed to glue the finitely many powered sector coordinates into one cone
coordinate.
-/

namespace SdpBounds
namespace PolygonalEndpointConeTransition

open PolygonalEndpointAngles
open PolygonalEndpointCombinatorics
open PolygonalEndpointDevelopment
open PolygonalEndpointGeometry
open PolygonalEndpointLink
open PolygonalEndpointOrientedCycle
open PolygonalGlueClosed

variable {G : Multigraph}

/-- The ray-aligned coordinate normalized by the Euclidean speed of its
boundary parametrization. -/
noncomputable def rayAngularCoord
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (x : PolygonalSurfaceQuotient.RawCell B) : ℂ :=
  (‖rayDerivative B p‖ : ℂ) * rayAlignedCoord B p x

theorem continuous_rayAngularCoord
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    Continuous (rayAngularCoord B p) := by
  unfold rayAngularCoord
  exact continuous_const.mul (continuous_rayAlignedCoord B p)

@[simp] theorem rayAngularCoord_rawPoint
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    rayAngularCoord B p (rawPoint B p) = 0 := by
  simp [rayAngularCoord]

/-- On its initial boundary ray, the normalized coordinate is the inward
arclength multiplied by the derivative norm. -/
theorem rayAngularCoord_glueSide
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (t : GlueParam B p.1) :
    rayAngularCoord B p
        (glueSide B p.1 p.2.1 t) =
      (((if p.2.2 then
          glueLength B p.1 - (t : ℝ)
        else
          (t : ℝ)) * ‖rayDerivative B p‖ : ℝ) : ℂ) := by
  rw [rayAngularCoord, rayAlignedCoord_glueSide]
  cases p.2.2 <;> simp <;> ring

/-- The two occurrences of a glued ray have the same normalized
coordinate. -/
theorem rayAngularCoord_across_glueSide
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (t : GlueParam B p.1) :
    rayAngularCoord B p
        (glueSide B p.1 p.2.1 t) =
      rayAngularCoord B (across B p)
        (glueSide B p.1 (!p.2.1) t) := by
  unfold rayAngularCoord
  rw [norm_rayDerivative_across,
    rayAlignedCoord_across_glueSide]

/-- Norm of the raw derivative ratio across one oriented sector. -/
theorem norm_sectorRatio
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    ‖sectorRatio B hregular r‖ =
      ‖rayDerivative B (turnRay B hregular r).2.1‖ /
        ‖rayDerivative B r.2.1‖ := by
  unfold sectorRatio
  rw [norm_mul, norm_inv]
  exact
    (inv_mul_eq_div
      (‖rayDerivative B r.2.1‖)
      (‖rayDerivative B (turnRay B hregular r).2.1‖))

/-- The unit rotation taking the normalized initial ray of a sector to its
normalized terminal ray. -/
noncomputable def sectorUnitRatio
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) : ℂ :=
  (‖rayDerivative B r.2.1‖ : ℂ) *
    sectorRatio B hregular r *
    (‖rayDerivative B (turnRay B hregular r).2.1‖ : ℂ)⁻¹

/-- The normalized sector transition is literally the unit direction of
the unnormalized derivative ratio. -/
theorem sectorUnitRatio_eq_norm_inv_mul
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    sectorUnitRatio B hregular r =
      (‖sectorRatio B hregular r‖ : ℂ)⁻¹ *
        sectorRatio B hregular r := by
  have hs :
      ‖rayDerivative B r.2.1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (rayDerivative_ne_zero B r.2.1)
  have ht :
      ‖rayDerivative B (turnRay B hregular r).2.1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr
      (rayDerivative_ne_zero B (turnRay B hregular r).2.1)
  rw [norm_sectorRatio]
  unfold sectorUnitRatio
  push_cast
  field_simp

theorem norm_sectorUnitRatio
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    ‖sectorUnitRatio B hregular r‖ = 1 := by
  rw [sectorUnitRatio_eq_norm_inv_mul, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg (sectorRatio B hregular r))]
  field_simp [norm_ne_zero_iff.mpr
    (sectorRatio_ne_zero B hregular r)]

/-- The normalized sector transition is the exponential of the positive
directed sector angle. -/
theorem sectorUnitRatio_eq_exp
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u) :
    sectorUnitRatio B hregular r =
      Complex.exp (Complex.I * (sectorAngle B hregular r : ℝ)) := by
  rw [sectorUnitRatio_eq_norm_inv_mul]
  exact
    (exp_I_positiveArg_eq_unit
      (sectorRatio B hregular r)
      (sectorRatio_ne_zero B hregular r)).symm

/-- Along the terminal ray of a sector, the normalized coordinate is its
inward radius multiplied by the unit sector rotation. -/
theorem rayAngularCoord_turn_glueSide
    (B : RibbonBlueprint G) (hregular : TwoRaysPerSector B)
    {u : EndpointVertex B} (r : VertexRay B u)
    (t : GlueParam B (turnRay B hregular r).2.1.1) :
    rayAngularCoord B r.2.1
        (glueSide B
          (turnRay B hregular r).2.1.1
          (turnRay B hregular r).2.1.2.1 t) =
      ((((if (turnRay B hregular r).2.1.2.2 then
            glueLength B (turnRay B hregular r).2.1.1 -
              (t : ℝ)
          else
            (t : ℝ)) *
          ‖rayDerivative B (turnRay B hregular r).2.1‖ : ℝ) : ℂ) *
        sectorUnitRatio B hregular r) := by
  rw [rayAngularCoord, rayAlignedCoord_turn_glueSide]
  unfold sectorUnitRatio
  have ht :
      (‖rayDerivative B (turnRay B hregular r).2.1‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr
        (rayDerivative_ne_zero B (turnRay B hregular r).2.1))
  cases hterminal :
      (turnRay B hregular r).2.1.2.2 <;>
    simp only [hterminal, Bool.false_eq_true, if_false, if_true]
  all_goals push_cast
  all_goals field_simp [ht]
  all_goals ring

/-- Successive developed rays are the two occurrences of the terminal
boundary of the preceding sector. -/
theorem developedOrientedRay_succ_flag
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : ℕ)
    (hi : i + 1 < Fintype.card (Sector B u)) :
    (developedOrientedRay B (actualRegularity B) u
        ⟨i + 1, hi⟩).1.2.1 =
      across B
        (turnRay B (actualRegularity B)
          (developedOrientedRay B (actualRegularity B) u
            ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩).1).2.1 := by
  rw [developedOrientedRay_succ]
  rw [orientedNextPerm_inv_apply_val]
  rfl

/-- The initial ray is the other raw occurrence of the terminal boundary of
the final developed sector. -/
theorem developedOrientedRay_wrap_flag
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    (developedOrientedRay B (actualRegularity B) u
        ⟨0, Fintype.card_pos⟩).1.2.1 =
      across B
        (turnRay B (actualRegularity B)
          (developedOrientedRay B (actualRegularity B) u
            (lastDevelopedIndex B u)).1).2.1 := by
  have h :=
    previousRay_developedOrientedRay_last
      B (actualRegularity B) u
  have hflag := congrArg
    (fun r : VertexRay B u => r.2.1) h
  rw [previousRay] at hflag
  change
    (acrossRay B
      (turnRay B (actualRegularity B)
        (developedOrientedRay B (actualRegularity B) u
          ⟨Fintype.card (Sector B u) - 1,
            Nat.sub_lt Fintype.card_pos (by omega)⟩).1)).2.1 =
      (developedOrientedRay B (actualRegularity B) u
        ⟨0, Fintype.card_pos⟩).1.2.1 at hflag
  rw [acrossRay_flag] at hflag
  dsimp only [lastDevelopedIndex]
  exact hflag.symm

/-- Unit transition attached to a developed sector. -/
noncomputable def developedUnitRatio
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℂ :=
  sectorUnitRatio B (actualRegularity B)
    (developedOrientedRay B (actualRegularity B) u i).1

theorem developedUnitRatio_eq_exp
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    developedUnitRatio B u i =
      Complex.exp
        (Complex.I * (developedDirectedAngle B u i : ℝ)) := by
  exact sectorUnitRatio_eq_exp B (actualRegularity B) _

/-! ## Powered polar boundary values -/

/-- The value of the cone coordinate at radius `r` and unwrapped angle
`α`. -/
noncomputable def conePolarValue
    (κ α r : ℝ) : ℂ :=
  (r ^ κ : ℝ) *
    Complex.exp (Complex.I * (κ * α : ℝ))

/-- The terminal polar value of a developed sector is exactly the initial
polar value of the next sector. -/
theorem conePolarValue_succ
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : ℕ)
    (hi : i + 1 < Fintype.card (Sector B u))
    (r : ℝ) :
    conePolarValue (directedConeExponent B u)
        (directedAngleOffset B u
            ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩ +
          developedDirectedAngle B u
            ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩) r =
      conePolarValue (directedConeExponent B u)
        (directedAngleOffset B u ⟨i + 1, hi⟩) r := by
  rw [directedAngleOffset_succ B u i hi]

/-- After the last sector, the powered polar value closes exactly onto the
zero-angle boundary of the first sector. -/
theorem conePolarValue_wrap
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (r : ℝ) :
    conePolarValue (directedConeExponent B u)
        (directedAngleOffset B u (lastDevelopedIndex B u) +
          developedDirectedAngle B u (lastDevelopedIndex B u)) r =
      conePolarValue (directedConeExponent B u) 0 r := by
  rw [directedAngleOffset_last_add,
    conePolarValue, conePolarValue,
    directedConeExponent_mul_angle]
  have hexp :
      Complex.exp
          (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [mul_comm]
    convert Complex.exp_two_pi_mul_I using 1 <;> norm_num
  rw [hexp]
  simp

/-! ## The actual developed sector coordinate -/

/-- The centered powered coordinate on the `i`th sector in the positive
development of the endpoint link.  The centering moves the branch cut into
the complementary angular gap, so the entire closed convex sector is in one
branch. -/
noncomputable def developedConeCoord
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : PolygonalSurfaceQuotient.RawCell B) : ℂ :=
  ComplexConeCoordinates.centeredConePower
    (directedConeExponent B u)
    (directedAngleOffset B u i)
    (developedDirectedAngle B u i)
    (rayAngularCoord B
      (developedOrientedRay B (actualRegularity B) u i).1.2.1 x)

@[simp] theorem developedConeCoord_rawPoint
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    developedConeCoord B u i
        (rawPoint B
          (developedOrientedRay B (actualRegularity B) u i).1.2.1) =
      0 := by
  rw [developedConeCoord, rayAngularCoord_rawPoint]
  exact ComplexConeCoordinates.centeredConePower_zero
    (ne_of_gt (directedConeExponent_pos B u))

theorem continuousAt_developedConeCoord_rawPoint
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    ContinuousAt (developedConeCoord B u i)
      (rawPoint B
        (developedOrientedRay B (actualRegularity B) u i).1.2.1) := by
  unfold developedConeCoord
  exact
    (ComplexConeCoordinates.continuousAt_centeredConePower_zero
      (directedConeExponent_pos B u)).comp_of_eq
      ((continuous_rayAngularCoord B
        (developedOrientedRay B
          (actualRegularity B) u i).1.2.1).continuousAt)
      (rayAngularCoord_rawPoint B _)

theorem continuousAt_developedConeCoord_of_mem_slitPlane
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    {x : PolygonalSurfaceQuotient.RawCell B}
    (hx :
      rayAngularCoord B
          (developedOrientedRay B
            (actualRegularity B) u i).1.2.1 x *
          Complex.exp
            (-Complex.I *
              (developedDirectedAngle B u i / 2 : ℝ)) ∈
        Complex.slitPlane) :
    ContinuousAt (developedConeCoord B u i) x := by
  unfold developedConeCoord
  exact
    (ComplexConeCoordinates.analyticAt_centeredConePower
      (directedConeExponent B u)
      (directedAngleOffset B u i)
      (developedDirectedAngle B u i) hx).continuousAt.comp
      ((continuous_rayAngularCoord B
        (developedOrientedRay B
          (actualRegularity B) u i).1.2.1).continuousAt)

/-- Nonnegative normalized radius of a point on the selected endpoint
side. -/
noncomputable def normalizedSideRadius
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (t : GlueParam B p.1) : ℝ :=
  (if p.2.2 then
      glueLength B p.1 - (t : ℝ)
    else
      (t : ℝ)) * ‖rayDerivative B p‖

theorem normalizedSideRadius_nonneg
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (t : GlueParam B p.1) :
    0 ≤ normalizedSideRadius B p t := by
  unfold normalizedSideRadius
  apply mul_nonneg
  · cases hp : p.2.2
    · simpa [hp] using t.property.1
    · simpa [hp] using sub_nonneg.mpr t.property.2
  · exact norm_nonneg _

theorem normalizedSideRadius_across
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (t : GlueParam B p.1) :
    normalizedSideRadius B (across B p) t =
      normalizedSideRadius B p t := by
  rw [normalizedSideRadius, normalizedSideRadius,
    norm_rayDerivative_across]
  rfl

/-- On the initial ray of a developed sector, the actual coordinate is its
powered polar value at the sector's angular offset. -/
theorem developedConeCoord_glueSide
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (t : GlueParam B
      (developedOrientedRay B (actualRegularity B) u i).1.2.1.1) :
    developedConeCoord B u i
        (glueSide B
          (developedOrientedRay B (actualRegularity B) u i).1.2.1.1
          (developedOrientedRay B (actualRegularity B) u i).1.2.1.2.1 t) =
      conePolarValue
        (directedConeExponent B u)
        (directedAngleOffset B u i)
        (normalizedSideRadius B
          (developedOrientedRay B (actualRegularity B) u i).1.2.1 t) := by
  let p : EndpointFlag B :=
    (developedOrientedRay B (actualRegularity B) u i).1.2.1
  let r : ℝ := normalizedSideRadius B p t
  have hθ0 :
      0 ≤ developedDirectedAngle B u i :=
    (developedDirectedAngle_pos B u i).le
  have hθ2 :
      developedDirectedAngle B u i < 2 * Real.pi :=
    developedDirectedAngle_lt_two_pi B u i
  have hr : 0 ≤ r := normalizedSideRadius_nonneg B p t
  rw [developedConeCoord, rayAngularCoord_glueSide]
  change
    ComplexConeCoordinates.centeredConePower
        (directedConeExponent B u)
        (directedAngleOffset B u i)
        (developedDirectedAngle B u i) (r : ℂ) =
      conePolarValue
        (directedConeExponent B u)
        (directedAngleOffset B u i) r
  have hpolar :=
    ComplexConeCoordinates.centeredConePower_polar
      (directedConeExponent B u)
      (directedAngleOffset B u i)
      (developedDirectedAngle B u i) r 0
      hθ0 hθ2 hr le_rfl hθ0
  simpa [conePolarValue] using hpolar

/-- On the terminal ray of a developed sector, the actual coordinate is its
powered polar value at the sum of the sector offset and sector angle. -/
theorem developedConeCoord_turn_glueSide
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (t : GlueParam B
      (turnRay B (actualRegularity B)
        (developedOrientedRay B
          (actualRegularity B) u i).1).2.1.1) :
    developedConeCoord B u i
        (glueSide B
          (turnRay B (actualRegularity B)
            (developedOrientedRay B
              (actualRegularity B) u i).1).2.1.1
          (turnRay B (actualRegularity B)
            (developedOrientedRay B
              (actualRegularity B) u i).1).2.1.2.1 t) =
      conePolarValue
        (directedConeExponent B u)
        (directedAngleOffset B u i +
          developedDirectedAngle B u i)
        (normalizedSideRadius B
          (turnRay B (actualRegularity B)
            (developedOrientedRay B
              (actualRegularity B) u i).1).2.1 t) := by
  let rray : VertexRay B u :=
    (developedOrientedRay B (actualRegularity B) u i).1
  let q : EndpointFlag B :=
    (turnRay B (actualRegularity B) rray).2.1
  let r : ℝ := normalizedSideRadius B q t
  have hθ0 :
      0 ≤ developedDirectedAngle B u i :=
    (developedDirectedAngle_pos B u i).le
  have hθ2 :
      developedDirectedAngle B u i < 2 * Real.pi :=
    developedDirectedAngle_lt_two_pi B u i
  have hr : 0 ≤ r := normalizedSideRadius_nonneg B q t
  rw [developedConeCoord,
    rayAngularCoord_turn_glueSide,
    sectorUnitRatio_eq_exp]
  change
    ComplexConeCoordinates.centeredConePower
        (directedConeExponent B u)
        (directedAngleOffset B u i)
        (developedDirectedAngle B u i)
        ((r : ℂ) *
          Complex.exp
            (Complex.I * (developedDirectedAngle B u i : ℝ))) =
      conePolarValue
        (directedConeExponent B u)
        (directedAngleOffset B u i +
          developedDirectedAngle B u i) r
  have hpolar :=
    ComplexConeCoordinates.centeredConePower_polar
      (directedConeExponent B u)
      (directedAngleOffset B u i)
      (developedDirectedAngle B u i) r
      (developedDirectedAngle B u i)
      hθ0 hθ2 hr hθ0 le_rfl
  simpa [conePolarValue] using hpolar

/-- Before the cyclic wrap, the two raw occurrences of a glued boundary ray
receive exactly the same developed cone coordinate. -/
theorem developedConeCoord_succ_gluedRay
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : ℕ)
    (hi : i + 1 < Fintype.card (Sector B u))
    (t : GlueParam B
      (turnRay B (actualRegularity B)
        (developedOrientedRay B (actualRegularity B) u
          ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩).1).2.1.1) :
    developedConeCoord B u
        ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩
        (glueSide B
          (turnRay B (actualRegularity B)
            (developedOrientedRay B (actualRegularity B) u
              ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩).1).2.1.1
          (turnRay B (actualRegularity B)
            (developedOrientedRay B (actualRegularity B) u
              ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩).1).2.1.2.1 t) =
      developedConeCoord B u ⟨i + 1, hi⟩
        (glueSide B
          (turnRay B (actualRegularity B)
            (developedOrientedRay B (actualRegularity B) u
              ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩).1).2.1.1
          (!(turnRay B (actualRegularity B)
            (developedOrientedRay B (actualRegularity B) u
              ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩).1).2.1.2.1) t) := by
  let ii : Fin (Fintype.card (Sector B u)) :=
    ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩
  let is : Fin (Fintype.card (Sector B u)) := ⟨i + 1, hi⟩
  let q : EndpointFlag B :=
    (turnRay B (actualRegularity B)
      (developedOrientedRay B (actualRegularity B) u ii).1).2.1
  have hnext :
      (developedOrientedRay B (actualRegularity B) u is).1.2.1 =
        across B q := by
    exact developedOrientedRay_succ_flag B u i hi
  dsimp only [is, ii, q] at hnext
  rw [developedConeCoord_turn_glueSide]
  rw [conePolarValue_succ B u i hi]
  unfold developedConeCoord
  rw [hnext, ← rayAngularCoord_across_glueSide]
  rw [rayAngularCoord_glueSide]
  let r : ℝ :=
    normalizedSideRadius B
      (turnRay B (actualRegularity B)
        (developedOrientedRay B (actualRegularity B) u
          ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩).1).2.1 t
  have hr : 0 ≤ r :=
    normalizedSideRadius_nonneg B _ t
  have hθ0 :
      0 ≤ developedDirectedAngle B u ⟨i + 1, hi⟩ :=
    (developedDirectedAngle_pos B u ⟨i + 1, hi⟩).le
  have hθ2 :
      developedDirectedAngle B u ⟨i + 1, hi⟩ < 2 * Real.pi :=
    developedDirectedAngle_lt_two_pi B u ⟨i + 1, hi⟩
  change
    conePolarValue (directedConeExponent B u)
        (directedAngleOffset B u ⟨i + 1, hi⟩) r =
      ComplexConeCoordinates.centeredConePower
        (directedConeExponent B u)
        (directedAngleOffset B u ⟨i + 1, hi⟩)
        (developedDirectedAngle B u ⟨i + 1, hi⟩) (r : ℂ)
  have hpolar :=
    ComplexConeCoordinates.centeredConePower_polar
      (directedConeExponent B u)
      (directedAngleOffset B u ⟨i + 1, hi⟩)
      (developedDirectedAngle B u ⟨i + 1, hi⟩)
      r 0 hθ0 hθ2 hr le_rfl hθ0
  simpa [conePolarValue] using hpolar.symm

/-- The last and first developed sectors also agree on their glued boundary
ray, including the full `2π` powered wrap. -/
theorem developedConeCoord_wrap_gluedRay
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (t : GlueParam B
      (turnRay B (actualRegularity B)
        (developedOrientedRay B (actualRegularity B) u
          (lastDevelopedIndex B u)).1).2.1.1) :
    developedConeCoord B u (lastDevelopedIndex B u)
        (glueSide B
          (turnRay B (actualRegularity B)
            (developedOrientedRay B (actualRegularity B) u
              (lastDevelopedIndex B u)).1).2.1.1
          (turnRay B (actualRegularity B)
            (developedOrientedRay B (actualRegularity B) u
              (lastDevelopedIndex B u)).1).2.1.2.1 t) =
      developedConeCoord B u ⟨0, Fintype.card_pos⟩
        (glueSide B
          (turnRay B (actualRegularity B)
            (developedOrientedRay B (actualRegularity B) u
              (lastDevelopedIndex B u)).1).2.1.1
          (!(turnRay B (actualRegularity B)
            (developedOrientedRay B (actualRegularity B) u
              (lastDevelopedIndex B u)).1).2.1.2.1) t) := by
  let q : EndpointFlag B :=
    (turnRay B (actualRegularity B)
      (developedOrientedRay B (actualRegularity B) u
        (lastDevelopedIndex B u)).1).2.1
  have hfirst :
      (developedOrientedRay B (actualRegularity B) u
        ⟨0, Fintype.card_pos⟩).1.2.1 = across B q := by
    exact developedOrientedRay_wrap_flag B u
  dsimp only [q] at hfirst
  rw [developedConeCoord_turn_glueSide]
  rw [conePolarValue_wrap B u]
  unfold developedConeCoord
  rw [directedAngleOffset_zero B u]
  rw [hfirst, ← rayAngularCoord_across_glueSide]
  rw [rayAngularCoord_glueSide]
  let r : ℝ :=
    normalizedSideRadius B
      (turnRay B (actualRegularity B)
        (developedOrientedRay B (actualRegularity B) u
          (lastDevelopedIndex B u)).1).2.1 t
  have hr : 0 ≤ r :=
    normalizedSideRadius_nonneg B _ t
  have hθ0 :
      0 ≤ developedDirectedAngle B u ⟨0, Fintype.card_pos⟩ :=
    (developedDirectedAngle_pos B u ⟨0, Fintype.card_pos⟩).le
  have hθ2 :
      developedDirectedAngle B u ⟨0, Fintype.card_pos⟩ <
        2 * Real.pi :=
    developedDirectedAngle_lt_two_pi B u ⟨0, Fintype.card_pos⟩
  change
    conePolarValue (directedConeExponent B u) 0 r =
      ComplexConeCoordinates.centeredConePower
        (directedConeExponent B u) 0
        (developedDirectedAngle B u ⟨0, Fintype.card_pos⟩)
        (r : ℂ)
  have hpolar :=
    ComplexConeCoordinates.centeredConePower_polar
      (directedConeExponent B u) 0
      (developedDirectedAngle B u ⟨0, Fintype.card_pos⟩)
      r 0 hθ0 hθ2 hr le_rfl hθ0
  simpa [conePolarValue] using hpolar.symm

end PolygonalEndpointConeTransition
end SdpBounds
