import SdpBounds.Proofs.PolygonalEndpointBoundaryRecognition
import SdpBounds.Proofs.PolygonalEndpointChartSurjectivity

/-!
# Injectivity of the endpoint cone coordinate

The powered polar coordinate is injective on one half-open turn.  This file
connects that analytic fact to the literal polygon gluing.  Points in the
interior of a developed angular interval remain in one raw polygon; points
on a common endpoint of two intervals are precisely the paired side
occurrences and hence are already equal in the quotient.
-/

namespace SdpBounds
namespace PolygonalEndpointChartInjectivity

open PolygonalEndpointAngularSelection
open PolygonalEndpointAngles
open PolygonalEndpointBoundaryRecognition
open PolygonalEndpointCombinatorics
open PolygonalEndpointConeTransition
open PolygonalEndpointDevelopment
open PolygonalEndpointGeometry
open PolygonalEndpointLink
open PolygonalEndpointOrientedCycle
open PolygonalEndpointPolar
open PolygonalEndpointQuotientCoordinate
open PolygonalEndpointRawCoordinate
open PolygonalEndpointSectorSupport
open PolygonalEndpointSectorWedge
open PolygonalEndpointSideNeighborhood
open PolygonalGlueClosed
open PolygonalSurfaceQuotient

variable {G : Multigraph}

/-- The unwrapped angle assigned to a raw point in a developed sector. -/
noncomputable def pointGlobalAngle
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : RawCell B) : ℝ :=
  directedAngleOffset B u i +
    Complex.arg
      (rayAngularCoord B
        (developedOrientedRay B
          (actualRegularity B) u i).1.2.1 x)

/-- The radius assigned to a raw point in a developed sector. -/
noncomputable def pointRadius
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : RawCell B) : ℝ :=
  ‖rayAngularCoord B
    (developedOrientedRay B
      (actualRegularity B) u i).1.2.1 x‖

theorem pointGlobalAngle_nonneg
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : RawCell B)
    (hxcell :
      rawCellIndex B x =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1) :
    0 ≤ pointGlobalAngle B u i x := by
  have harg := (developedRay_arg_mem B u i x hxcell).1
  exact add_nonneg (directedAngleOffset_nonneg B u i) harg

theorem pointGlobalAngle_le_coneAngle
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : RawCell B)
    (hxcell :
      rawCellIndex B x =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1) :
    pointGlobalAngle B u i x ≤ directedConeAngle B u := by
  have harg := (developedRay_arg_mem B u i x hxcell).2
  by_cases hi :
      i = lastDevelopedIndex B u
  · subst i
    rw [pointGlobalAngle, ← directedAngleOffset_last_add B u]
    linarith
  · have hilt : i < lastDevelopedIndex B u := by
      change i.val <
        Fintype.card (Sector B u) - 1
      have hiBound := i.isLt
      have hlast :
          i.val ≠ Fintype.card (Sector B u) - 1 := by
        intro h
        apply hi
        exact Fin.ext h
      omega
    have hend :
        directedAngleOffset B u i +
            developedDirectedAngle B u i ≤
          directedAngleOffset B u (lastDevelopedIndex B u) :=
      directedAngleEnd_le_offset_of_lt B u hilt
    have hlast :=
      directedAngleOffset_last_add B u
    unfold pointGlobalAngle
    linarith [developedDirectedAngle_pos B u
      (lastDevelopedIndex B u)]

theorem developedConeCoord_eq_pointPolar
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : RawCell B)
    (hxcell :
      rawCellIndex B x =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1) :
    developedConeCoord B u i x =
      conePolarValue (directedConeExponent B u)
        (pointGlobalAngle B u i x)
        (pointRadius B u i x) := by
  simpa only [pointGlobalAngle, pointRadius] using
    developedConeCoord_eq_polar B u i x hxcell

/-- The affine normalized coordinate is injective inside one labelled raw
polygon. -/
theorem rayAngularCoord_injective_of_sameCell
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    {x y : RawCell B}
    (hx :
      rawCellIndex B x = rawCellIndex B (rawPoint B p))
    (hy :
      rawCellIndex B y = rawCellIndex B (rawPoint B p))
    (h :
      rayAngularCoord B p x = rayAngularCoord B p y) :
    x = y := by
  have hn :
      (‖rayDerivative B p‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (rayDerivative_ne_zero B p))
  have hd : (rayDerivative B p)⁻¹ ≠ 0 :=
    inv_ne_zero (rayDerivative_ne_zero B p)
  unfold rayAngularCoord rayAlignedCoord at h
  have hdiff :
      rawCoord B x - rawCoord B (rawPoint B p) =
        rawCoord B y - rawCoord B (rawPoint B p) := by
    apply mul_left_cancel₀ hd
    apply mul_left_cancel₀ hn
    exact h
  apply rawCoord_injective_of_rawCellIndex_eq B (hx.trans hy.symm)
  exact sub_left_injective hdiff

/-- Equal norm and equal principal argument reconstruct a nonzero complex
number. -/
theorem eq_of_norm_eq_of_arg_eq
    {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hnorm : ‖z‖ = ‖w‖)
    (harg : Complex.arg z = Complex.arg w) :
    z = w := by
  calc
    z = (‖z‖ : ℂ) *
        Complex.exp ((Complex.arg z : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    _ = (‖w‖ : ℂ) *
        Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
      rw [hnorm, harg]
    _ = w := Complex.norm_mul_exp_arg_mul_I w

/-- If two closed developed angular intervals contain the same angle, then
they are the same interval or two consecutive intervals meeting at their
single common boundary. -/
theorem sector_eq_or_adjacent_of_globalAngle_eq
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i j : Fin (Fintype.card (Sector B u)))
    (x y : RawCell B)
    (hxcell :
      rawCellIndex B x =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1)
    (hycell :
      rawCellIndex B y =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u j).1.1.1)
    (hangle :
      pointGlobalAngle B u i x =
        pointGlobalAngle B u j y) :
    i = j ∨
      (i < j ∧ j.val = i.val + 1 ∧
        Complex.arg
            (rayAngularCoord B
              (developedOrientedRay B
                (actualRegularity B) u i).1.2.1 x) =
          developedDirectedAngle B u i ∧
        Complex.arg
            (rayAngularCoord B
              (developedOrientedRay B
                (actualRegularity B) u j).1.2.1 y) = 0) ∨
      (j < i ∧ i.val = j.val + 1 ∧
        Complex.arg
            (rayAngularCoord B
              (developedOrientedRay B
                (actualRegularity B) u j).1.2.1 y) =
          developedDirectedAngle B u j ∧
        Complex.arg
            (rayAngularCoord B
              (developedOrientedRay B
                (actualRegularity B) u i).1.2.1 x) = 0) := by
  rcases lt_trichotomy i j with hij | hij | hij
  · right
    left
    obtain ⟨hxi0, hxiθ⟩ :=
      developedRay_arg_mem B u i x hxcell
    obtain ⟨hyj0, hyjθ⟩ :=
      developedRay_arg_mem B u j y hycell
    have hend :=
      directedAngleEnd_le_offset_of_lt B u hij
    have hEqEnd :
        directedAngleOffset B u i +
            developedDirectedAngle B u i =
          directedAngleOffset B u j := by
      unfold pointGlobalAngle at hangle
      apply le_antisymm hend
      linarith
    have hsucc : j.val = i.val + 1 := by
      have hiSucc :
          i.val + 1 < Fintype.card (Sector B u) := by
        omega
      let k : Fin (Fintype.card (Sector B u)) :=
        ⟨i.val + 1, hiSucc⟩
      have hk :
          directedAngleOffset B u k =
            directedAngleOffset B u i +
              developedDirectedAngle B u i := by
        have hs := directedAngleOffset_succ B u i.val hiSucc
        have hi :
            (⟨i.val,
                lt_trans (Nat.lt_succ_self i.val) hiSucc⟩ :
              Fin (Fintype.card (Sector B u))) = i :=
          Fin.ext rfl
        simpa only [k, hi] using hs
      by_contra hne
      have hkj : k < j := by
        change i.val + 1 < j.val
        omega
      have hstrict :=
        directedAngleOffset_strictMono B u hkj
      rw [hk, hEqEnd] at hstrict
      exact (lt_irrefl _ hstrict)
    refine ⟨hij, hsucc, ?_, ?_⟩
    · unfold pointGlobalAngle at hangle
      linarith
    · unfold pointGlobalAngle at hangle
      linarith
  · exact Or.inl hij
  · right
    right
    obtain ⟨hxi0, hxiθ⟩ :=
      developedRay_arg_mem B u i x hxcell
    obtain ⟨hyj0, hyjθ⟩ :=
      developedRay_arg_mem B u j y hycell
    have hend :=
      directedAngleEnd_le_offset_of_lt B u hij
    have hEqEnd :
        directedAngleOffset B u j +
            developedDirectedAngle B u j =
          directedAngleOffset B u i := by
      unfold pointGlobalAngle at hangle
      apply le_antisymm hend
      linarith
    have hsucc : i.val = j.val + 1 := by
      have hjSucc :
          j.val + 1 < Fintype.card (Sector B u) := by
        omega
      let k : Fin (Fintype.card (Sector B u)) :=
        ⟨j.val + 1, hjSucc⟩
      have hk :
          directedAngleOffset B u k =
            directedAngleOffset B u j +
              developedDirectedAngle B u j := by
        have hs := directedAngleOffset_succ B u j.val hjSucc
        have hj :
            (⟨j.val,
                lt_trans (Nat.lt_succ_self j.val) hjSucc⟩ :
              Fin (Fintype.card (Sector B u))) = j :=
          Fin.ext rfl
        simpa only [k, hj] using hs
      by_contra hne
      have hki : k < i := by
        change j.val + 1 < i.val
        omega
      have hstrict :=
        directedAngleOffset_strictMono B u hki
      rw [hk, hEqEnd] at hstrict
      exact (lt_irrefl _ hstrict)
    refine ⟨hij, hsucc, ?_, ?_⟩
    · unfold pointGlobalAngle at hangle
      linarith
    · unfold pointGlobalAngle at hangle
      linarith

/-- The only representation of the zero global angle is the initial
boundary of the first developed sector. -/
theorem globalAngle_eq_zero
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : RawCell B)
    (hxcell :
      rawCellIndex B x =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1)
    (hzero : pointGlobalAngle B u i x = 0) :
    i = ⟨0, Fintype.card_pos⟩ ∧
      Complex.arg
          (rayAngularCoord B
            (developedOrientedRay B
              (actualRegularity B) u i).1.2.1 x) = 0 := by
  obtain ⟨harg0, hargθ⟩ :=
    developedRay_arg_mem B u i x hxcell
  have hoff := directedAngleOffset_nonneg B u i
  have hargzero :
      Complex.arg
          (rayAngularCoord B
            (developedOrientedRay B
              (actualRegularity B) u i).1.2.1 x) = 0 := by
    unfold pointGlobalAngle at hzero
    linarith
  refine ⟨?_, hargzero⟩
  apply Fin.ext
  have hiVal : i.val = 0 := by
    by_contra hi
    have hiPos :
        (⟨0, Fintype.card_pos⟩ :
          Fin (Fintype.card (Sector B u))) < i := by
      change 0 < i.val
      omega
    have hstrict :=
      directedAngleOffset_strictMono B u hiPos
    rw [directedAngleOffset_zero B u] at hstrict
    unfold pointGlobalAngle at hzero
    linarith
  exact hiVal

/-- The total cone angle occurs only on the terminal boundary of the last
developed sector. -/
theorem globalAngle_eq_coneAngle
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : RawCell B)
    (hxcell :
      rawCellIndex B x =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1)
    (htotal :
      pointGlobalAngle B u i x =
        directedConeAngle B u) :
    i = lastDevelopedIndex B u ∧
      Complex.arg
          (rayAngularCoord B
            (developedOrientedRay B
              (actualRegularity B) u i).1.2.1 x) =
        developedDirectedAngle B u i := by
  obtain ⟨harg0, hargθ⟩ :=
    developedRay_arg_mem B u i x hxcell
  have hi : i = lastDevelopedIndex B u := by
    by_contra hne
    have hilt : i < lastDevelopedIndex B u := by
      change i.val <
        Fintype.card (Sector B u) - 1
      have hiBound := i.isLt
      have hval :
          i.val ≠ Fintype.card (Sector B u) - 1 := by
        intro h
        exact hne (Fin.ext h)
      omega
    have hend :=
      directedAngleEnd_le_offset_of_lt B u hilt
    have hlast :=
      directedAngleOffset_last_add B u
    unfold pointGlobalAngle at htotal
    nlinarith [developedDirectedAngle_pos B u
      (lastDevelopedIndex B u)]
  refine ⟨hi, ?_⟩
  subst i
  rw [pointGlobalAngle, ← directedAngleOffset_last_add B u] at htotal
  linarith

/-- A nonzero point with local argument zero lies on the literal initial
side of its developed sector. -/
theorem exists_initialSide_of_arg_eq_zero
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : RawCell B)
    (hxPiece :
      x ∈ sectorStarPiece B
        (developedOrientedRay B
          (actualRegularity B) u i).1.1)
    (hradius : 0 < pointRadius B u i x)
    (harg :
      Complex.arg
          (rayAngularCoord B
            (developedOrientedRay B
              (actualRegularity B) u i).1.2.1 x) = 0) :
    ∃ t : GlueParam B
        (developedOrientedRay B
          (actualRegularity B) u i).1.2.1.1,
      x =
        glueSide B
          (developedOrientedRay B
            (actualRegularity B) u i).1.2.1.1
          (developedOrientedRay B
            (actualRegularity B) u i).1.2.1.2.1 t := by
  let r : VertexRay B u :=
    (developedOrientedRay B
      (actualRegularity B) u i).1
  have him :
      (rayAngularCoord B r.2.1 x).im = 0 :=
    (Complex.arg_eq_zero_iff.mp harg).2
  obtain ⟨j, right, t, hx⟩ :=
    exists_glueSide_of_rayAngularCoord_im_eq_zero
      B r.1 r.2.1 r.2.property x hxPiece him
  obtain ⟨terminal, hendpoint, hnear⟩ :=
    exists_endpoint_of_glueSide_mem_sectorStarPiece
      B r.1 j right t (hx ▸ hxPiece)
  let q : VertexRay B u :=
    ⟨r.1,
      ⟨(j, right, terminal), hendpoint.symm⟩⟩
  rcases same_sector_eq_or_turn B (actualRegularity B)
      r q rfl with hqr | hqr
  · have hflag :
        (j, right, terminal) = r.2.1 :=
      congrArg (fun z : VertexRay B u => z.2.1) hqr
    have hj : j = r.2.1.1 :=
      congrArg (fun p : EndpointFlag B => p.1) hflag
    subst j
    have hright : right = r.2.1.2.1 :=
      congrArg (fun p : EndpointFlag B => p.2.1) hflag
    subst right
    exact ⟨t, hx⟩
  · exfalso
    have hflag :
        (j, right, terminal) =
          (turnRay B (actualRegularity B) r).2.1 :=
      congrArg (fun z : VertexRay B u => z.2.1) hqr
    have hj : j =
        (turnRay B (actualRegularity B) r).2.1.1 :=
      congrArg (fun p : EndpointFlag B => p.1) hflag
    subst j
    have hright : right =
        (turnRay B (actualRegularity B) r).2.1.2.1 :=
      congrArg (fun p : EndpointFlag B => p.2.1) hflag
    subst right
    have hxq :
        x =
          glueSide B
            (turnRay B (actualRegularity B) r).2.1.1
            (turnRay B (actualRegularity B) r).2.1.2.1 t :=
      hx
    have hzformula :=
      rayAngularCoord_turn_glueSide
        B (actualRegularity B) r t
    rw [← hxq, sectorUnitRatio_eq_exp] at hzformula
    let ρ : ℝ :=
      normalizedSideRadius B
        (turnRay B (actualRegularity B) r).2.1 t
    change
      rayAngularCoord B r.2.1 x =
        (ρ : ℂ) *
          Complex.exp
            (Complex.I *
              (developedDirectedAngle B u i : ℝ))
      at hzformula
    have hρnonneg : 0 ≤ ρ :=
      normalizedSideRadius_nonneg B _ t
    have hz :
        rayAngularCoord B r.2.1 x ≠ 0 := by
      exact norm_pos_iff.mp hradius
    have hρne : ρ ≠ 0 := by
      intro hρ
      rw [hρ] at hzformula
      norm_num at hzformula
      exact hz hzformula
    have hρpos : 0 < ρ :=
      lt_of_le_of_ne hρnonneg (Ne.symm hρne)
    have hθpos :
        0 < developedDirectedAngle B u i :=
      developedDirectedAngle_pos B u i
    have hθle :
        developedDirectedAngle B u i ≤ Real.pi :=
      developedDirectedAngle_le_pi B u i
    have hpolarArg :=
      ComplexConeCoordinates.arg_pos_mul_exp_I hρpos
        (show
          developedDirectedAngle B u i ∈
            Set.Ioc (-Real.pi) Real.pi by
          exact ⟨by linarith [Real.pi_pos], hθle⟩)
    have hzarg := congrArg Complex.arg hzformula
    rw [hpolarArg] at hzarg
    linarith

/-- A nonzero point with local argument equal to the sector angle lies on
the literal terminal side of its developed sector. -/
theorem exists_terminalSide_of_arg_eq_angle
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : RawCell B)
    (hxPiece :
      x ∈ sectorStarPiece B
        (developedOrientedRay B
          (actualRegularity B) u i).1.1)
    (hradius : 0 < pointRadius B u i x)
    (harg :
      Complex.arg
          (rayAngularCoord B
            (developedOrientedRay B
              (actualRegularity B) u i).1.2.1 x) =
        developedDirectedAngle B u i) :
    ∃ t : GlueParam B
        (turnRay B (actualRegularity B)
          (developedOrientedRay B
            (actualRegularity B) u i).1).2.1.1,
      x =
        glueSide B
          (turnRay B (actualRegularity B)
            (developedOrientedRay B
              (actualRegularity B) u i).1).2.1.1
          (turnRay B (actualRegularity B)
            (developedOrientedRay B
              (actualRegularity B) u i).1).2.1.2.1 t := by
  let r : VertexRay B u :=
    (developedOrientedRay B
      (actualRegularity B) u i).1
  let q₀ : VertexRay B u :=
    turnRay B (actualRegularity B) r
  have hrelation :=
    rayAngularCoord_eq_turn_mul_sectorUnitRatio
      B (actualRegularity B) r x
  rw [sectorUnitRatio_eq_exp] at hrelation
  change
    rayAngularCoord B r.2.1 x =
      rayAngularCoord B q₀.2.1 x *
        Complex.exp
          (Complex.I *
            (developedDirectedAngle B u i : ℝ))
    at hrelation
  have hz :
      rayAngularCoord B r.2.1 x ≠ 0 :=
    norm_pos_iff.mp hradius
  have hθpos :
      0 < developedDirectedAngle B u i :=
    developedDirectedAngle_pos B u i
  have hθle :
      developedDirectedAngle B u i ≤ Real.pi :=
    developedDirectedAngle_le_pi B u i
  have hzpolar :
      rayAngularCoord B r.2.1 x =
        (pointRadius B u i x : ℂ) *
          Complex.exp
            (Complex.I *
              (developedDirectedAngle B u i : ℝ)) := by
    calc
      rayAngularCoord B r.2.1 x =
          (‖rayAngularCoord B r.2.1 x‖ : ℂ) *
            Complex.exp
              ((Complex.arg
                (rayAngularCoord B r.2.1 x) : ℂ) *
                Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I _).symm
      _ = (pointRadius B u i x : ℂ) *
            Complex.exp
              (Complex.I *
                (developedDirectedAngle B u i : ℝ)) := by
        rw [harg]
        unfold pointRadius
        congr 2
        ring
  have hqcoord :
      rayAngularCoord B q₀.2.1 x =
        (pointRadius B u i x : ℂ) := by
    apply mul_right_cancel₀
      (Complex.exp_ne_zero
        (Complex.I *
          (developedDirectedAngle B u i : ℝ)))
    rw [← hrelation, hzpolar]
  have hqim :
      (rayAngularCoord B q₀.2.1 x).im = 0 := by
    rw [hqcoord]
    simp
  obtain ⟨j, right, t, hx⟩ :=
    exists_glueSide_of_rayAngularCoord_im_eq_zero
      B r.1 q₀.2.1
      (by
        dsimp only [q₀]
        exact
          (PolygonalEndpointAngles.rawPoint_turn_eq B
            (actualRegularity B) r).trans r.2.property)
      x hxPiece hqim
  obtain ⟨terminal, hendpoint, hnear⟩ :=
    exists_endpoint_of_glueSide_mem_sectorStarPiece
      B r.1 j right t (hx ▸ hxPiece)
  let q : VertexRay B u :=
    ⟨r.1,
      ⟨(j, right, terminal), hendpoint.symm⟩⟩
  rcases same_sector_eq_or_turn B (actualRegularity B)
      r q rfl with hqr | hqr
  · exfalso
    have hflag :
        (j, right, terminal) = r.2.1 :=
      congrArg (fun z : VertexRay B u => z.2.1) hqr
    have hj : j = r.2.1.1 :=
      congrArg (fun p : EndpointFlag B => p.1) hflag
    subst j
    have hright : right = r.2.1.2.1 :=
      congrArg (fun p : EndpointFlag B => p.2.1) hflag
    subst right
    have hxr :
        x = glueSide B r.2.1.1 r.2.1.2.1 t :=
      hx
    have hzformula := rayAngularCoord_glueSide B r.2.1 t
    rw [← hxr] at hzformula
    let ρ : ℝ := normalizedSideRadius B r.2.1 t
    change
      rayAngularCoord B r.2.1 x = (ρ : ℂ)
      at hzformula
    have hρnonneg : 0 ≤ ρ :=
      normalizedSideRadius_nonneg B _ t
    have hρne : ρ ≠ 0 := by
      intro hρ
      rw [hρ] at hzformula
      exact hz hzformula
    have hρpos : 0 < ρ :=
      lt_of_le_of_ne hρnonneg (Ne.symm hρne)
    have hzeroarg :
        Complex.arg
            (rayAngularCoord B r.2.1 x) = 0 := by
      rw [hzformula,
        Complex.arg_ofReal_of_nonneg hρnonneg]
    linarith
  · have hflag :
        (j, right, terminal) =
          (turnRay B (actualRegularity B) r).2.1 :=
      congrArg (fun z : VertexRay B u => z.2.1) hqr
    have hj : j =
        (turnRay B (actualRegularity B) r).2.1.1 :=
      congrArg (fun p : EndpointFlag B => p.1) hflag
    subst j
    have hright : right =
        (turnRay B (actualRegularity B) r).2.1.2.1 :=
      congrArg (fun p : EndpointFlag B => p.2.1) hflag
    subst right
    exact ⟨t, hx⟩

/-- Normalized distance from a fixed endpoint is injective along its side. -/
theorem normalizedSideRadius_injective
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    Function.Injective (normalizedSideRadius B p) := by
  intro t s h
  apply Subtype.ext
  have hn :
      ‖rayDerivative B p‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (rayDerivative_ne_zero B p)
  unfold normalizedSideRadius at h
  cases hp : p.2.2
  · simp only [hp, Bool.false_eq_true, if_false] at h
    exact mul_right_cancel₀ hn h
  · simp only [hp, if_true] at h
    have hs :
        glueLength B p.1 - (t : ℝ) =
          glueLength B p.1 - (s : ℝ) :=
      mul_right_cancel₀ hn h
    linarith

theorem pointRadius_initialSide
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (t : GlueParam B
      (developedOrientedRay B
        (actualRegularity B) u i).1.2.1.1) :
    pointRadius B u i
        (glueSide B
          (developedOrientedRay B
            (actualRegularity B) u i).1.2.1.1
          (developedOrientedRay B
            (actualRegularity B) u i).1.2.1.2.1 t) =
      normalizedSideRadius B
        (developedOrientedRay B
          (actualRegularity B) u i).1.2.1 t := by
  unfold pointRadius
  rw [rayAngularCoord_glueSide]
  change
    ‖(normalizedSideRadius B
      (developedOrientedRay B
        (actualRegularity B) u i).1.2.1 t : ℂ)‖ =
      normalizedSideRadius B
        (developedOrientedRay B
          (actualRegularity B) u i).1.2.1 t
  rw [Complex.norm_real, Real.norm_of_nonneg
    (normalizedSideRadius_nonneg B _ t)]

theorem pointRadius_terminalSide
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (t : GlueParam B
      (turnRay B (actualRegularity B)
        (developedOrientedRay B
          (actualRegularity B) u i).1).2.1.1) :
    pointRadius B u i
        (glueSide B
          (turnRay B (actualRegularity B)
            (developedOrientedRay B
              (actualRegularity B) u i).1).2.1.1
          (turnRay B (actualRegularity B)
            (developedOrientedRay B
              (actualRegularity B) u i).1).2.1.2.1 t) =
      normalizedSideRadius B
        (turnRay B (actualRegularity B)
          (developedOrientedRay B
            (actualRegularity B) u i).1).2.1 t := by
  unfold pointRadius
  rw [rayAngularCoord_turn_glueSide]
  rw [norm_mul, norm_sectorUnitRatio, mul_one,
    Complex.norm_real]
  rw [Real.norm_of_nonneg]
  · rfl
  · exact normalizedSideRadius_nonneg B _ t

/-- Equal normalized radii on the two occurrences of a paired side give
the same point of the polygonal quotient. -/
theorem quotientMap_terminal_initial
    (B : RibbonBlueprint G) (q : EndpointFlag B)
    (t s : GlueParam B q.1)
    (hr :
      normalizedSideRadius B q t =
        normalizedSideRadius B (across B q) s) :
    quotientMap B (glueSide B q.1 q.2.1 t) =
      quotientMap B
        (glueSide B q.1 (!q.2.1) s) := by
  rw [normalizedSideRadius_across B q s] at hr
  have hts :
      t = s :=
    normalizedSideRadius_injective B q hr
  subst s
  exact quotientMap_glueSide_eq B q.1 t q.2.1 (!q.2.1)

/-- Dependent-typed form of `quotientMap_terminal_initial`, allowing the
initial occurrence to be named by an endpoint flag proved equal to the
opposite occurrence. -/
theorem quotientMap_terminal_initial_of_eq
    (B : RibbonBlueprint G) (q p : EndpointFlag B)
    (hp : p = across B q)
    (t : GlueParam B q.1) (s : GlueParam B p.1)
    (hr :
      normalizedSideRadius B q t =
        normalizedSideRadius B p s) :
    quotientMap B (glueSide B q.1 q.2.1 t) =
      quotientMap B (glueSide B p.1 p.2.1 s) := by
  subst p
  simpa only [across] using
    quotientMap_terminal_initial B q t s hr

/-- The common angular boundary of consecutive developed sectors is
exactly one paired polygon side in the quotient. -/
theorem quotientMap_eq_of_consecutive
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i j : Fin (Fintype.card (Sector B u)))
    (x y : RawCell B)
    (hsucc : j.val = i.val + 1)
    (hxPiece :
      x ∈ sectorStarPiece B
        (developedOrientedRay B
          (actualRegularity B) u i).1.1)
    (hyPiece :
      y ∈ sectorStarPiece B
        (developedOrientedRay B
          (actualRegularity B) u j).1.1)
    (hrx : 0 < pointRadius B u i x)
    (hry : 0 < pointRadius B u j y)
    (hr :
      pointRadius B u i x =
        pointRadius B u j y)
    (hargi :
      Complex.arg
          (rayAngularCoord B
            (developedOrientedRay B
              (actualRegularity B) u i).1.2.1 x) =
        developedDirectedAngle B u i)
    (hargj :
      Complex.arg
          (rayAngularCoord B
            (developedOrientedRay B
              (actualRegularity B) u j).1.2.1 y) = 0) :
    quotientMap B x = quotientMap B y := by
  have hi :
      i.val + 1 < Fintype.card (Sector B u) := by
    rw [← hsucc]
    exact j.isLt
  have hj :
      j =
        (⟨i.val + 1, hi⟩ :
          Fin (Fintype.card (Sector B u))) :=
    Fin.ext hsucc
  subst j
  obtain ⟨t, hx⟩ :=
    exists_terminalSide_of_arg_eq_angle
      B u i x hxPiece hrx hargi
  obtain ⟨s, hy⟩ :=
    exists_initialSide_of_arg_eq_zero
      B u ⟨i.val + 1, hi⟩ y hyPiece hry hargj
  let q : EndpointFlag B :=
    (turnRay B (actualRegularity B)
      (developedOrientedRay B
        (actualRegularity B) u i).1).2.1
  let p : EndpointFlag B :=
    (developedOrientedRay B (actualRegularity B) u
      ⟨i.val + 1, hi⟩).1.2.1
  have hnext :
      p = across B q := by
    exact developedOrientedRay_succ_flag B u i.val hi
  have hnormalized :
      normalizedSideRadius B q t =
        normalizedSideRadius B p s := by
    have hr' := hr
    rw [hx, pointRadius_terminalSide,
      hy, pointRadius_initialSide] at hr'
    exact hr'
  calc
    quotientMap B x =
        quotientMap B
          (glueSide B q.1 q.2.1 t) := by
      rw [hx]
    _ =
        quotientMap B
          (glueSide B p.1 p.2.1 s) :=
      quotientMap_terminal_initial_of_eq
        B q p hnext t s hnormalized
    _ = quotientMap B y := by
      rw [hy]

/-- The terminal boundary of the last developed sector and the initial
boundary of the first are the same paired side after the full cone wrap. -/
theorem quotientMap_eq_of_wrap
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (x y : RawCell B)
    (hxPiece :
      x ∈ sectorStarPiece B
        (developedOrientedRay B
          (actualRegularity B) u
          (lastDevelopedIndex B u)).1.1)
    (hyPiece :
      y ∈ sectorStarPiece B
        (developedOrientedRay B
          (actualRegularity B) u
          ⟨0, Fintype.card_pos⟩).1.1)
    (hrx :
      0 < pointRadius B u
        (lastDevelopedIndex B u) x)
    (hry :
      0 < pointRadius B u
        ⟨0, Fintype.card_pos⟩ y)
    (hr :
      pointRadius B u
          (lastDevelopedIndex B u) x =
        pointRadius B u
          ⟨0, Fintype.card_pos⟩ y)
    (hargx :
      Complex.arg
          (rayAngularCoord B
            (developedOrientedRay B
              (actualRegularity B) u
              (lastDevelopedIndex B u)).1.2.1 x) =
        developedDirectedAngle B u
          (lastDevelopedIndex B u))
    (hargy :
      Complex.arg
          (rayAngularCoord B
            (developedOrientedRay B
              (actualRegularity B) u
              ⟨0, Fintype.card_pos⟩).1.2.1 y) = 0) :
    quotientMap B x = quotientMap B y := by
  obtain ⟨t, hx⟩ :=
    exists_terminalSide_of_arg_eq_angle
      B u (lastDevelopedIndex B u) x
        hxPiece hrx hargx
  obtain ⟨s, hy⟩ :=
    exists_initialSide_of_arg_eq_zero
      B u ⟨0, Fintype.card_pos⟩ y
        hyPiece hry hargy
  let q : EndpointFlag B :=
    (turnRay B (actualRegularity B)
      (developedOrientedRay B
        (actualRegularity B) u
        (lastDevelopedIndex B u)).1).2.1
  let p : EndpointFlag B :=
    (developedOrientedRay B (actualRegularity B) u
      ⟨0, Fintype.card_pos⟩).1.2.1
  have hfirst :
      p = across B q :=
    developedOrientedRay_wrap_flag B u
  have hnormalized :
      normalizedSideRadius B q t =
        normalizedSideRadius B p s := by
    have hr' := hr
    rw [hx, pointRadius_terminalSide,
      hy, pointRadius_initialSide] at hr'
    exact hr'
  calc
    quotientMap B x =
        quotientMap B
          (glueSide B q.1 q.2.1 t) := by
      rw [hx]
    _ =
        quotientMap B
          (glueSide B p.1 p.2.1 s) :=
      quotientMap_terminal_initial_of_eq
        B q p hfirst t s hnormalized
    _ = quotientMap B y := by
      rw [hy]

/-- Equal unwrapped angles and radii represent the same point of the
polygonal quotient, including the shared boundaries of adjacent sectors. -/
theorem quotientMap_eq_of_globalAngle_eq
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i j : Fin (Fintype.card (Sector B u)))
    (x y : RawCell B)
    (hxPiece :
      x ∈ sectorStarPiece B
        (developedOrientedRay B
          (actualRegularity B) u i).1.1)
    (hyPiece :
      y ∈ sectorStarPiece B
        (developedOrientedRay B
          (actualRegularity B) u j).1.1)
    (hrx : 0 < pointRadius B u i x)
    (hry : 0 < pointRadius B u j y)
    (hr :
      pointRadius B u i x =
        pointRadius B u j y)
    (hangle :
      pointGlobalAngle B u i x =
        pointGlobalAngle B u j y) :
    quotientMap B x = quotientMap B y := by
  have hxcell :
      rawCellIndex B x =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1 :=
    hxPiece.1.1.2
  have hycell :
      rawCellIndex B y =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u j).1.1.1 :=
    hyPiece.1.1.2
  rcases sector_eq_or_adjacent_of_globalAngle_eq
      B u i j x y hxcell hycell hangle with
    hij | ⟨hij, hsucc, hargi, hargj⟩ |
      ⟨hji, hsucc, hargj, hargi⟩
  · subst j
    have hargEq :
        Complex.arg
            (rayAngularCoord B
              (developedOrientedRay B
                (actualRegularity B) u i).1.2.1 x) =
          Complex.arg
            (rayAngularCoord B
              (developedOrientedRay B
                (actualRegularity B) u i).1.2.1 y) := by
      unfold pointGlobalAngle at hangle
      linarith
    have hcoord :
        rayAngularCoord B
            (developedOrientedRay B
              (actualRegularity B) u i).1.2.1 x =
          rayAngularCoord B
            (developedOrientedRay B
              (actualRegularity B) u i).1.2.1 y := by
      apply eq_of_norm_eq_of_arg_eq
      · exact norm_pos_iff.mp hrx
      · exact norm_pos_iff.mp hry
      · exact hr
      · exact hargEq
    have hxy : x = y := by
      apply rayAngularCoord_injective_of_sameCell B
        (developedOrientedRay B
          (actualRegularity B) u i).1.2.1
      · rw [(developedOrientedRay B
          (actualRegularity B) u i).1.2.property]
        exact hxcell
      · rw [(developedOrientedRay B
          (actualRegularity B) u i).1.2.property]
        exact hycell
      · exact hcoord
    rw [hxy]
  · exact quotientMap_eq_of_consecutive
      B u i j x y hsucc hxPiece hyPiece
        hrx hry hr hargi hargj
  · exact (quotientMap_eq_of_consecutive
      B u j i y x hsucc hyPiece hxPiece
        hry hrx hr.symm hargj hargi).symm

/-- Injectivity of the powered developed coordinate modulo precisely the
literal side pairings of the polygonal quotient. -/
theorem quotientMap_eq_of_developedConeCoord_eq
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i j : Fin (Fintype.card (Sector B u)))
    (x y : RawCell B)
    (hxPiece :
      x ∈ sectorStarPiece B
        (developedOrientedRay B
          (actualRegularity B) u i).1.1)
    (hyPiece :
      y ∈ sectorStarPiece B
        (developedOrientedRay B
          (actualRegularity B) u j).1.1)
    (hxnonzero : developedConeCoord B u i x ≠ 0)
    (hcoord :
      developedConeCoord B u i x =
        developedConeCoord B u j y) :
    quotientMap B x = quotientMap B y := by
  have hynonzero : developedConeCoord B u j y ≠ 0 := by
    rwa [← hcoord]
  have hxcell :
      rawCellIndex B x =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1 :=
    hxPiece.1.1.2
  have hycell :
      rawCellIndex B y =
        rawCellIndex B
          (developedOrientedRay B
            (actualRegularity B) u j).1.1.1 :=
    hyPiece.1.1.2
  have hrx : 0 < pointRadius B u i x := by
    apply norm_pos_iff.mpr
    intro hz
    apply hxnonzero
    unfold developedConeCoord
    rw [hz]
    exact ComplexConeCoordinates.centeredConePower_zero
      (ne_of_gt (directedConeExponent_pos B u))
  have hry : 0 < pointRadius B u j y := by
    apply norm_pos_iff.mpr
    intro hz
    apply hynonzero
    unfold developedConeCoord
    rw [hz]
    exact ComplexConeCoordinates.centeredConePower_zero
      (ne_of_gt (directedConeExponent_pos B u))
  have hpolar :
      conePolarValue (directedConeExponent B u)
          (pointGlobalAngle B u i x)
          (pointRadius B u i x) =
        conePolarValue (directedConeExponent B u)
          (pointGlobalAngle B u j y)
          (pointRadius B u j y) := by
    rw [← developedConeCoord_eq_pointPolar
        B u i x hxcell,
      ← developedConeCoord_eq_pointPolar
        B u j y hycell]
    exact hcoord
  have hr :
      pointRadius B u i x =
        pointRadius B u j y := by
    have hn := congrArg norm hpolar
    rw [norm_conePolarValue _ _ _ hrx.le,
      norm_conePolarValue _ _ _ hry.le] at hn
    exact rpow_injective_of_pos_exponent
      (directedConeExponent_pos B u) hrx.le hry.le hn
  have hAx0 :
      0 ≤ pointGlobalAngle B u i x :=
    pointGlobalAngle_nonneg B u i x hxcell
  have hAy0 :
      0 ≤ pointGlobalAngle B u j y :=
    pointGlobalAngle_nonneg B u j y hycell
  have hAxle :
      pointGlobalAngle B u i x ≤
        directedConeAngle B u :=
    pointGlobalAngle_le_coneAngle B u i x hxcell
  have hAyle :
      pointGlobalAngle B u j y ≤
        directedConeAngle B u :=
    pointGlobalAngle_le_coneAngle B u j y hycell
  by_cases hAxtotal :
      pointGlobalAngle B u i x =
        directedConeAngle B u
  · by_cases hAytotal :
        pointGlobalAngle B u j y =
          directedConeAngle B u
    · exact quotientMap_eq_of_globalAngle_eq
        B u i j x y hxPiece hyPiece hrx hry hr
          (hAxtotal.trans hAytotal.symm)
    · have hAylt :
          pointGlobalAngle B u j y <
            directedConeAngle B u :=
        lt_of_le_of_ne hAyle hAytotal
      have hwrap :
          conePolarValue (directedConeExponent B u)
              (directedConeAngle B u)
              (pointRadius B u i x) =
            conePolarValue (directedConeExponent B u) 0
              (pointRadius B u i x) := by
        rw [← directedAngleOffset_last_add B u]
        exact conePolarValue_wrap B u _
      have hzeroPolar :
          conePolarValue (directedConeExponent B u) 0
              (pointRadius B u i x) =
            conePolarValue (directedConeExponent B u)
              (pointGlobalAngle B u j y)
              (pointRadius B u j y) := by
        rw [← hwrap, ← hAxtotal]
        exact hpolar
      have hinj :=
        conePolarValue_injective
          (directedConeExponent_pos B u)
          (directedConeExponent_mul_angle B u)
          (show
            (0 : ℝ) ∈ Set.Ico 0
              (directedConeAngle B u) by
            exact ⟨le_rfl, directedConeAngle_pos B u⟩)
          ⟨hAy0, hAylt⟩ hrx hry hzeroPolar
      have hxlast :=
        globalAngle_eq_coneAngle B u i x
          hxcell hAxtotal
      have hyfirst :=
        globalAngle_eq_zero B u j y
          hycell hinj.1.symm
      rcases hxlast with ⟨rfl, hxarg⟩
      rcases hyfirst with ⟨rfl, hyarg⟩
      exact quotientMap_eq_of_wrap B u x y
        hxPiece hyPiece hrx hry hr
        hxarg hyarg
  · have hAxlt :
        pointGlobalAngle B u i x <
          directedConeAngle B u :=
      lt_of_le_of_ne hAxle hAxtotal
    by_cases hAytotal :
        pointGlobalAngle B u j y =
          directedConeAngle B u
    · have hwrap :
          conePolarValue (directedConeExponent B u)
              (directedConeAngle B u)
              (pointRadius B u j y) =
            conePolarValue (directedConeExponent B u) 0
              (pointRadius B u j y) := by
        rw [← directedAngleOffset_last_add B u]
        exact conePolarValue_wrap B u _
      have hzeroPolar :
          conePolarValue (directedConeExponent B u) 0
              (pointRadius B u j y) =
            conePolarValue (directedConeExponent B u)
              (pointGlobalAngle B u i x)
              (pointRadius B u i x) := by
        rw [← hwrap, ← hAytotal]
        exact hpolar.symm
      have hinj :=
        conePolarValue_injective
          (directedConeExponent_pos B u)
          (directedConeExponent_mul_angle B u)
          (show
            (0 : ℝ) ∈ Set.Ico 0
              (directedConeAngle B u) by
            exact ⟨le_rfl, directedConeAngle_pos B u⟩)
          ⟨hAx0, hAxlt⟩ hry hrx hzeroPolar
      have hylast :=
        globalAngle_eq_coneAngle B u j y
          hycell hAytotal
      have hxfirst :=
        globalAngle_eq_zero B u i x
          hxcell hinj.1.symm
      rcases hylast with ⟨rfl, hyarg⟩
      rcases hxfirst with ⟨rfl, hxarg⟩
      exact (quotientMap_eq_of_wrap B u y x
        hyPiece hxPiece hry hrx hr.symm
        hyarg hxarg).symm
    · have hAylt :
          pointGlobalAngle B u j y <
            directedConeAngle B u :=
        lt_of_le_of_ne hAyle hAytotal
      have hinj :=
        conePolarValue_injective
          (directedConeExponent_pos B u)
          (directedConeExponent_mul_angle B u)
          ⟨hAx0, hAxlt⟩ ⟨hAy0, hAylt⟩
          hrx hry hpolar
      exact quotientMap_eq_of_globalAngle_eq
        B u i j x y hxPiece hyPiece hrx hry
          hinj.2 hinj.1

/-- The descended endpoint coordinate is injective on its selected open
quotient neighborhood. -/
theorem endpointCoord_injective
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Function.Injective
      (fun z : endpointChartDomain B u =>
        endpointCoord B u z.1) := by
  intro z w hzw
  change endpointCoord B u z.1 =
    endpointCoord B u w.1 at hzw
  by_cases hz0 : endpointCoord B u z.1 = 0
  · have hw0 : endpointCoord B u w.1 = 0 := by
      rw [← hzw]
      exact hz0
    apply Subtype.ext
    exact
      (endpointCoord_eq_zero_iff B u z).mp hz0 |>.trans
        ((endpointCoord_eq_zero_iff B u w).mp hw0).symm
  · obtain ⟨x, hxquot⟩ :=
      quotientMap_surjective B z.1
    obtain ⟨y, hyquot⟩ :=
      quotientMap_surjective B w.1
    have hxDomain :
        quotientMap B x ∈ endpointChartDomain B u := by
      rw [hxquot]
      exact z.property
    have hyDomain :
        quotientMap B y ∈ endpointChartDomain B u := by
      rw [hyquot]
      exact w.property
    let X : RawEndpointStarPoint B u :=
      ⟨x, endpointChartDomain_preimage_subset B u hxDomain⟩
    let Y : RawEndpointStarPoint B u :=
      ⟨y, endpointChartDomain_preimage_subset B u hyDomain⟩
    let s : Sector B u := sectorOfPoint B X
    let t : Sector B u := sectorOfPoint B Y
    let i : Fin (Fintype.card (Sector B u)) :=
      sectorIndex B s
    let j : Fin (Fintype.card (Sector B u)) :=
      sectorIndex B t
    have hxPiece : x ∈ sectorStarPiece B s :=
      mem_sectorStarPiece_sectorOfPoint B X
    have hyPiece : y ∈ sectorStarPiece B t :=
      mem_sectorStarPiece_sectorOfPoint B Y
    have hiSector :
        (developedOrientedRay B
          (actualRegularity B) u i).1.1 = s := by
      apply Subtype.ext
      dsimp only [i]
      exact developedOrientedRay_sectorIndex_rawPoint B s
    have hjSector :
        (developedOrientedRay B
          (actualRegularity B) u j).1.1 = t := by
      apply Subtype.ext
      dsimp only [j]
      exact developedOrientedRay_sectorIndex_rawPoint B t
    have hxPiece' :
        x ∈ sectorStarPiece B
          (developedOrientedRay B
            (actualRegularity B) u i).1.1 := by
      rwa [hiSector]
    have hyPiece' :
        y ∈ sectorStarPiece B
          (developedOrientedRay B
            (actualRegularity B) u j).1.1 := by
      rwa [hjSector]
    have hraw :
        rawEndpointCoord B u X =
          rawEndpointCoord B u Y := by
      calc
        rawEndpointCoord B u X =
            endpointCoord B u (quotientMap B x) := by
          exact (endpointCoord_quotientMap_of_mem
            B u x hxDomain).symm
        _ = endpointCoord B u (quotientMap B y) := by
          rw [hxquot, hyquot]
          exact hzw
        _ = rawEndpointCoord B u Y :=
          endpointCoord_quotientMap_of_mem
            B u y hyDomain
    have hdev :
        developedConeCoord B u i x =
          developedConeCoord B u j y := by
      rw [← rawEndpointCoord_eq_on_piece
          B s X hxPiece,
        ← rawEndpointCoord_eq_on_piece
          B t Y hyPiece]
      exact hraw
    have hxdevnonzero :
        developedConeCoord B u i x ≠ 0 := by
      rw [← rawEndpointCoord_eq_on_piece
          B s X hxPiece]
      intro hzero
      apply hz0
      rw [← hxquot,
        endpointCoord_quotientMap_of_mem B u x hxDomain]
      exact hzero
    have hquotxy :
        quotientMap B x = quotientMap B y :=
      quotientMap_eq_of_developedConeCoord_eq
        B u i j x y hxPiece' hyPiece'
          hxdevnonzero hdev
    apply Subtype.ext
    exact hxquot.symm.trans (hquotxy.trans hyquot)

end PolygonalEndpointChartInjectivity
end SdpBounds
