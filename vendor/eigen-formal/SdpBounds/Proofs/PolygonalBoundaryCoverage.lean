import SdpBounds.Proofs.PolygonalGlueClosed
import SdpBounds.Proofs.PolygonalStrictCharts

/-!
# Boundary coverage by the polygonal gluing sides

The quotient construction lists its paired sides parametrically.  This file
proves the converse geometric fact: a point of a closed polygonal cell which
is not in the strict interior is represented by one of those parameters.
Thus the side charts and the strict cell charts really do cover every point
away from the finite set of side endpoints.

All assertions in this file are about the literal coordinates used in
`PolygonalSurfaceQuotient`; there is no appeal to a picture of the ribbon.
-/

namespace SdpBounds
namespace PolygonalBoundaryCoverage

open Multigraph
open PolygonalGlueClosed
open PolygonalSurfaceInteriors
open PolygonalSurfaceQuotient
open RibbonBoundarySegments
open RibbonCellComplex

variable {G : Multigraph}

/-- The six consecutive cap-base intervals cover the entire base.  The
extra disjunction records that every selected square-side interval is
positive, exactly as required by `GlueIndex`. -/
theorem exists_segmentParam_of_mem_faceStep
    (B : RibbonBlueprint G) (d : G.Dart) (u : ℝ)
    (hu0 : 0 ≤ u)
    (huS : u ≤ RibbonBoundaryGeometry.faceStepLength B d) :
    ∃ (i : Fin 6) (t : SegmentParam B d i),
      segmentOffset B d i + (t : ℝ) = u ∧
        (i = 0 ∨ 0 < segmentLength B d i) := by
  have hsum := sum_segmentLength B d
  simp [Fin.sum_univ_succ] at hsum
  by_cases h0 : u ≤ segmentLength B d 0
  · let i : Fin 6 := 0
    let t : SegmentParam B d i := ⟨u, hu0, h0⟩
    refine ⟨i, t, ?_, Or.inl rfl⟩
    simp [segmentOffset, i, t]
  · by_cases h1 :
      u ≤ segmentLength B d 0 + segmentLength B d 1
    · let i : Fin 6 := 1
      let t : SegmentParam B d i :=
        ⟨u - segmentLength B d 0, by linarith, by linarith⟩
      refine ⟨i, t, ?_, Or.inr (by linarith)⟩
      simp [segmentOffset, i, t]
    · by_cases h2 :
        u ≤ segmentLength B d 0 + segmentLength B d 1 +
          segmentLength B d 2
      · let i : Fin 6 := 2
        let t : SegmentParam B d i :=
          ⟨u - (segmentLength B d 0 + segmentLength B d 1),
            by linarith, by linarith⟩
        refine ⟨i, t, ?_, Or.inr (by linarith)⟩
        simp [segmentOffset, i, t]
      · by_cases h3 :
          u ≤ segmentLength B d 0 + segmentLength B d 1 +
            segmentLength B d 2 + segmentLength B d 3
        · let i : Fin 6 := 3
          let t : SegmentParam B d i :=
            ⟨u - (segmentLength B d 0 + segmentLength B d 1 +
                segmentLength B d 2), by linarith, by linarith⟩
          refine ⟨i, t, ?_, Or.inr (by linarith)⟩
          simp [segmentOffset, i, t]
        · by_cases h4 :
            u ≤ segmentLength B d 0 + segmentLength B d 1 +
              segmentLength B d 2 + segmentLength B d 3 +
                segmentLength B d 4
          · let i : Fin 6 := 4
            let t : SegmentParam B d i :=
              ⟨u - (segmentLength B d 0 + segmentLength B d 1 +
                    segmentLength B d 2 + segmentLength B d 3),
                by linarith, by linarith⟩
            refine ⟨i, t, ?_, Or.inr (by linarith)⟩
            simp [segmentOffset, i, t]
          · let i : Fin 6 := 5
            have h5 :
                u - (segmentLength B d 0 + segmentLength B d 1 +
                    segmentLength B d 2 + segmentLength B d 3 +
                      segmentLength B d 4) ≤
                  segmentLength B d 5 := by
              linarith
            let t : SegmentParam B d i :=
              ⟨u - (segmentLength B d 0 + segmentLength B d 1 +
                    segmentLength B d 2 + segmentLength B d 3 +
                      segmentLength B d 4),
                by linarith, h5⟩
            refine ⟨i, t, ?_, Or.inr (by linarith)⟩
            simp [segmentOffset, i, t]

/-- Every point of a closed cap triangle is either in its strict interior
or on one of the parametrized gluing sides. -/
theorem rawCapTriangle_open_or_glueSide
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : CapMetricGluing.FaceTriangle B f d) :
    InOpenFaceTriangle B f d p ∨
      ∃ (j : GlueIndex B) (right : Bool) (t : GlueParam B j),
        rawCapTriangle B f d p = glueSide B j right t := by
  let s := RibbonBoundaryGeometry.faceStepLength B d
  let R := RibbonBoundaryGeometry.capRadius B f
  let H := IsoscelesCapTriangle.height R s
  have hs : 0 < s :=
    RibbonBoundaryGeometry.faceStepLength_pos B d
  have hR : 0 < R :=
    RibbonBoundaryGeometry.capRadius_pos B f
  have htri : s < 2 * R :=
    RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d
  have hH : 0 < H :=
    IsoscelesCapTriangle.height_pos hR hs.le htri
  have hclosed :=
    PolygonalPlanarCoordinates.faceTriangle_inClosedFacePlane B f d p
  change
    0 ≤ p.1 1 ∧
      0 ≤ H * (p.1 0 + s / 2) - (s / 2) * p.1 1 ∧
      0 ≤ H * (s / 2 - p.1 0) - (s / 2) * p.1 1
      at hclosed
  by_cases hy : 0 < p.1 1
  · by_cases hleft :
      0 < H * (p.1 0 + s / 2) - (s / 2) * p.1 1
    · by_cases hright :
        0 < H * (s / 2 - p.1 0) - (s / 2) * p.1 1
      · exact Or.inl ⟨hy, hleft, hright⟩
      · have hright0 :
            H * (s / 2 - p.1 0) - (s / 2) * p.1 1 = 0 := by
          linarith [hclosed.2.2]
        have hyH : p.1 1 ≤ H := by
          nlinarith [hclosed.2.1]
        let t : CapMetricGluing.LegParam R :=
          ⟨R * (1 - p.1 1 / H), by
            exact mul_nonneg hR.le
              (sub_nonneg.mpr ((div_le_one hH).mpr hyH)), by
            have hdiv : 0 ≤ p.1 1 / H :=
              div_nonneg hclosed.1 hH.le
            nlinarith⟩
        have htR : (t : ℝ) / R = 1 - p.1 1 / H := by
          dsimp only [t]
          field_simp [ne_of_gt hR]
        have hpLeg :
            p = CapMetricGluing.faceRightLeg B f d t := by
          apply Subtype.ext
          ext k
          fin_cases k
          · change p.1 0 = ((t : ℝ) / R) * (s / 2 - 0) + 0
            rw [htR]
            field_simp [ne_of_gt hH] at hright0 ⊢
            nlinarith
          · change p.1 1 = ((t : ℝ) / R) * (0 - H) + H
            rw [htR]
            field_simp [ne_of_gt hH]
            ring
        let j : GlueIndex B :=
          Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩)))
        refine Or.inr ⟨j, false, t, ?_⟩
        simpa only [j, glueSide, glueLeft] using
          congrArg (rawCapTriangle B f d) hpLeg
    · have hleft0 :
          H * (p.1 0 + s / 2) - (s / 2) * p.1 1 = 0 := by
        linarith [hclosed.2.1]
      have hyH : p.1 1 ≤ H := by
        nlinarith [hclosed.2.2]
      let t : CapMetricGluing.LegParam R :=
        ⟨R * (1 - p.1 1 / H), by
          exact mul_nonneg hR.le
            (sub_nonneg.mpr ((div_le_one hH).mpr hyH)), by
          have hdiv : 0 ≤ p.1 1 / H :=
            div_nonneg hclosed.1 hH.le
          nlinarith⟩
      have htR : (t : ℝ) / R = 1 - p.1 1 / H := by
        dsimp only [t]
        field_simp [ne_of_gt hR]
      have hpLeg :
          p = CapMetricGluing.faceLeftLeg B f d t := by
        apply Subtype.ext
        ext k
        fin_cases k
        · change p.1 0 = ((t : ℝ) / R) * (-s / 2 - 0) + 0
          rw [htR]
          field_simp [ne_of_gt hH] at hleft0 ⊢
          nlinarith
        · change p.1 1 = ((t : ℝ) / R) * (0 - H) + H
          rw [htR]
          field_simp [ne_of_gt hH]
          ring
      let pred : FaceDart B.rotationSystem f :=
        (CapCombinatorics.successor B.rotationSystem f).symm d
      let j : GlueIndex B :=
        Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, pred⟩)))
      refine Or.inr ⟨j, true, t, ?_⟩
      rw [hpLeg]
      change
        rawCapTriangle B f d
            (CapMetricGluing.faceLeftLeg B f d t) =
          rawCapTriangle B f
            (CapCombinatorics.successor B.rotationSystem f pred)
            (CapMetricGluing.faceLeftLeg B f
              (CapCombinatorics.successor B.rotationSystem f pred) t)
      rw [show
        CapCombinatorics.successor B.rotationSystem f pred = d by
          exact (CapCombinatorics.successor
            B.rotationSystem f).apply_symm_apply d]
  · have hy0 : p.1 1 = 0 := by linarith [hclosed.1]
    let u : ℝ := p.1 0 + s / 2
    have hu0 : 0 ≤ u := by
      dsimp only [u]
      nlinarith [hclosed.2.1]
    have huS : u ≤ s := by
      dsimp only [u]
      nlinarith [hclosed.2.2]
    obtain ⟨i, t, hut, hi⟩ :=
      exists_segmentParam_of_mem_faceStep B (d : G.Dart) u
        hu0 huS
    have hpBase :
        p = capBaseSegment B f d i t := by
      apply Subtype.ext
      ext k
      fin_cases k
      · simp only [capBaseSegment,
          AffineMap.lineMap_apply_module',
          IsoscelesCapTriangle.toEuclidean_apply_zero,
          IsoscelesCapTriangle.leftBase,
          IsoscelesCapTriangle.rightBase,
          PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          Fin.isValue, smul_eq_mul]
        change p.1 0 =
          ((segmentOffset B d i + (t : ℝ)) / s) *
              (s / 2 - -s / 2) + -s / 2
        rw [hut]
        dsimp only [u]
        field_simp [ne_of_gt hs]
        ring
      · simp only [capBaseSegment,
          AffineMap.lineMap_apply_module',
          IsoscelesCapTriangle.toEuclidean_apply_one,
          IsoscelesCapTriangle.leftBase,
          IsoscelesCapTriangle.rightBase,
          PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          Fin.isValue, smul_eq_mul]
        simpa using hy0
    by_cases hi0 : i = 0
    · subst i
      let j : GlueIndex B := Sum.inr (Sum.inl ⟨f, d⟩)
      refine Or.inr ⟨j, true, t, ?_⟩
      simpa only [j, glueSide, glueRight] using
        congrArg (rawCapTriangle B f d) hpBase
    · have hipos : 0 < segmentLength B d i :=
        hi.resolve_left hi0
      let si : PositiveSquareSegment B f d := ⟨i, hi0, hipos⟩
      let j : GlueIndex B :=
        Sum.inr (Sum.inr (Sum.inl ⟨f, d, si⟩))
      refine Or.inr ⟨j, true, t, ?_⟩
      simpa only [j, si, glueSide, glueRight] using
        congrArg (rawCapTriangle B f d) hpBase

/-- Coordinate boundary decomposition of the closed unit square. -/
theorem unitSquare_open_or_squareSide
    (p : RibbonBandGluing.UnitSquareCell) :
    InOpenUnitSquare p ∨
      ∃ (i : Fin 4) (t : Set.Icc (0 : ℝ) 1),
        p = squareSide i t := by
  rcases p.property with ⟨hx0, hx1, hy0, hy1⟩
  by_cases hx0' : 0 < p.1.1
  · by_cases hx1' : p.1.1 < 1
    · by_cases hy0' : 0 < p.1.2
      · by_cases hy1' : p.1.2 < 1
        · exact Or.inl ⟨hx0', hx1', hy0', hy1'⟩
        · have hy : p.1.2 = 1 := by linarith
          let i : Fin 4 := 2
          let t : Set.Icc (0 : ℝ) 1 :=
            ⟨1 - p.1.1, sub_nonneg.mpr hx1,
              sub_le_self (1 : ℝ) hx0⟩
          refine Or.inr ⟨i, t, ?_⟩
          apply Subtype.ext
          apply Prod.ext
          · simp [squareSide, squareSidePoint, i, t]
          · simpa [squareSide, squareSidePoint, i, t] using hy
      · have hy : p.1.2 = 0 := by linarith
        let i : Fin 4 := 0
        let t : Set.Icc (0 : ℝ) 1 := ⟨p.1.1, hx0, hx1⟩
        refine Or.inr ⟨i, t, ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · simp [squareSide, squareSidePoint, i, t]
        · simpa [squareSide, squareSidePoint, i, t] using hy
    · have hx : p.1.1 = 1 := by linarith
      let i : Fin 4 := 1
      let t : Set.Icc (0 : ℝ) 1 := ⟨p.1.2, hy0, hy1⟩
      refine Or.inr ⟨i, t, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · simpa [squareSide, squareSidePoint, i, t] using hx
      · simp [squareSide, squareSidePoint, i, t]
  · have hx : p.1.1 = 0 := by linarith
    let i : Fin 4 := 3
    let t : Set.Icc (0 : ℝ) 1 :=
      ⟨1 - p.1.2, sub_nonneg.mpr hy1,
        sub_le_self (1 : ℝ) hy0⟩
    refine Or.inr ⟨i, t, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · simpa [squareSide, squareSidePoint, i, t] using hx
    · simp [squareSide, squareSidePoint, i, t]

/-- If a bottom-side coordinate lies no later than the end of some dart
interval, it lies in one of the (consecutive) dart intervals. -/
private theorem exists_squareAttachment_of_le
    (B : RibbonBlueprint G) (v : G.Vertex)
    (q : G.Dart) (hqv : G.dartVertex q = v)
    (x : ℝ) (hx0 : 0 ≤ x)
    (hxq : x ≤ RibbonPlacement.intervalStart B q + B.dartWidth q) :
    ∃ (d : G.Dart) (hdv : G.dartVertex d = v)
      (t : RibbonBandGluing.AttachmentParam B d),
      RibbonBandGluing.squarePoint B d t = (x, 0) := by
  classical
  let l := RotationCycles.cyclicDarts B.rotationSystem v
  have hqmem : q ∈ l :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v q).mpr hqv
  have hqidx : l.idxOf q < l.length :=
    List.idxOf_lt_length_of_mem hqmem
  let P : ℕ → Prop := fun n =>
    ∃ hn : n < l.length,
      x ≤ RibbonPlacement.intervalStart B l[n] +
        B.dartWidth l[n]
  have hP : ∃ n, P n := by
    refine ⟨l.idxOf q, ⟨hqidx, ?_⟩⟩
    simpa [List.getElem_idxOf hqidx] using hxq
  let n := Nat.find hP
  have hnP : P n := Nat.find_spec hP
  obtain ⟨hnlt, hxend⟩ := hnP
  let d : G.Dart := l[n]
  have hdmem : d ∈ l := List.getElem_mem hnlt
  have hdv : G.dartVertex d = v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v d).mp hdmem
  have hdidx : l.idxOf d = n := by
    exact (RotationCycles.cyclicDarts_nodup
      B.rotationSystem v).idxOf_getElem n hnlt
  have hxstart : RibbonPlacement.intervalStart B d ≤ x := by
    by_cases hn0 : n = 0
    · apply (RibbonPlacement.intervalStart_eq_zero_of_idxOf_eq_zero
        B hdv (hdidx.trans hn0)).le.trans
      exact hx0
    · let m := n - 1
      have hm_lt_n : m < n := by
        dsimp only [m]
        omega
      have hm_lt : m < l.length := hm_lt_n.trans hnlt
      let r : G.Dart := l[m]
      have hrmem : r ∈ l := List.getElem_mem hm_lt
      have hrv : G.dartVertex r = v :=
        (RotationCycles.mem_cyclicDarts_iff
          B.rotationSystem v r).mp hrmem
      have hridx : l.idxOf r = m :=
        (RotationCycles.cyclicDarts_nodup
          B.rotationSystem v).idxOf_getElem m hm_lt
      have hmn : n = m + 1 := by
        dsimp only [m]
        omega
      have hadj :
          RibbonPlacement.intervalStart B r + B.dartWidth r =
            RibbonPlacement.intervalStart B d := by
        apply RibbonPlacement.interval_end_eq_start_of_idxOf_succ
          B hrv hdv
        rw [hridx, hdidx, hmn]
      have hnot : ¬ P m :=
        Nat.find_min hP hm_lt_n
      have hnotEnd :
          ¬ x ≤ RibbonPlacement.intervalStart B r +
            B.dartWidth r := by
        intro hxr
        exact hnot ⟨hm_lt, by simpa only [r] using hxr⟩
      rw [← hadj]
      exact le_of_lt (lt_of_not_ge hnotEnd)
  let t : RibbonBandGluing.AttachmentParam B d :=
    ⟨x - RibbonPlacement.intervalStart B d,
      sub_nonneg.mpr hxstart, by linarith⟩
  refine ⟨d, hdv, t, ?_⟩
  apply Prod.ext
  · simp [RibbonBandGluing.squarePoint, t]
  · simp [RibbonBandGluing.squarePoint]

/-- At an isolated vertex the first square, just like the second square,
is covered by its strict interior and the four isolated-cap gluing sides. -/
theorem rawIsolatedSquare_open_or_glueSide
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (p : RibbonBandGluing.UnitSquareCell) :
    InOpenUnitSquare p ∨
      ∃ (j : GlueIndex B) (t : GlueParam B j),
        rawSquare B v p = glueLeft B j t := by
  rcases unitSquare_open_or_squareSide p with hp | hp
  · exact Or.inl hp
  · obtain ⟨i, t, rfl⟩ := hp
    let j : GlueIndex B :=
      Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩)))
    exact Or.inr ⟨j, t, rfl⟩

/-- Every point of every vertex square is either in its strict interior or
is a point of one of the polygonal gluing sides.  For a nonisolated vertex,
the consecutive dart intervals cover the initial part of the bottom side;
the single wrapping face step covers the rest of the square perimeter. -/
theorem rawSquare_open_or_glueSide
    (B : RibbonBlueprint G) (v : G.Vertex)
    (p : RibbonBandGluing.UnitSquareCell) :
    InOpenUnitSquare p ∨
      ∃ (j : GlueIndex B) (right : Bool) (t : GlueParam B j),
        rawSquare B v p = glueSide B j right t := by
  classical
  by_cases hviso : G.IsIsolated v
  · let iv : IsolatedVertex G := ⟨v, hviso⟩
    rcases rawIsolatedSquare_open_or_glueSide B iv p with hp | hp
    · exact Or.inl hp
    · obtain ⟨j, t, ht⟩ := hp
      exact Or.inr ⟨j, false, t, ht⟩
  · have hincident : ∃ b : G.Dart, G.dartVertex b = v := by
      simpa only [Multigraph.IsIsolated, not_forall, not_ne_iff] using
        hviso
    obtain ⟨b, hbv⟩ := hincident
    let l := RotationCycles.cyclicDarts B.rotationSystem v
    have hbmem : b ∈ l :=
      (RotationCycles.mem_cyclicDarts_iff
        B.rotationSystem v b).mpr hbv
    have hlen : 0 < l.length := List.length_pos_of_mem hbmem
    let q : G.Dart := l[0]
    have hqmem : q ∈ l := List.getElem_mem (by omega)
    have hqv : G.dartVertex q = v :=
      (RotationCycles.mem_cyclicDarts_iff
        B.rotationSystem v q).mp hqmem
    have hnodup : l.Nodup :=
      RotationCycles.cyclicDarts_nodup B.rotationSystem v
    have hqidx : l.idxOf q = 0 :=
      hnodup.idxOf_getElem _ (by omega)
    have hqstart :
        RibbonPlacement.intervalStart B q = 0 :=
      RibbonPlacement.intervalStart_eq_zero_of_idxOf_eq_zero
        B hqv hqidx
    let r : G.Dart := l[l.length - 1]
    have hrmem : r ∈ l := List.getElem_mem (by omega)
    have hrv : G.dartVertex r = v :=
      (RotationCycles.mem_cyclicDarts_iff
        B.rotationSystem v r).mp hrmem
    have hridx : l.idxOf r = l.length - 1 :=
      hnodup.idxOf_getElem _ (by omega)
    have hpredmem :
        B.rotationSystem.rotation.symm q ∈ l := by
      apply (RotationCycles.mem_cyclicDarts_iff
        B.rotationSystem v _).mpr
      have hvertex :=
        B.rotationSystem.rotation_vertex
          (B.rotationSystem.rotation.symm q)
      rw [B.rotationSystem.rotation.apply_symm_apply] at hvertex
      exact hvertex.symm.trans hqv
    have hpredidx :
        l.idxOf (B.rotationSystem.rotation.symm q) =
          l.length - 1 := by
      rcases RotationCycles.inverseRotation_index_cases
          B.rotationSystem v q hqmem with hnext | hwrap
      · change
          l.idxOf q =
              l.idxOf (B.rotationSystem.rotation.symm q) + 1 ∧
            l.idxOf (B.rotationSystem.rotation.symm q) + 1 <
              l.length at hnext
        rw [hqidx] at hnext
        omega
      · change
          l.idxOf q = 0 ∧
            l.idxOf (B.rotationSystem.rotation.symm q) + 1 =
              l.length at hwrap
        omega
    have hpred :
        B.rotationSystem.rotation.symm q = r :=
      (List.idxOf_inj hpredmem).mp (hpredidx.trans hridx.symm)
    let dart : G.Dart := G.reverseDart q
    let f : B.rotationSystem.Face :=
      B.rotationSystem.faceOf dart
    let fd : FaceDart B.rotationSystem f := ⟨dart, rfl⟩
    have hfacePerm :
        FaceCycles.facePerm B.rotationSystem dart =
          r := by
      change
        B.rotationSystem.rotation.symm (G.reverseDart dart) = r
      rw [show G.reverseDart dart = q by
        exact G.reverseDart.left_inv q]
      exact hpred
    have hfacev :
        G.dartVertex
            (FaceCycles.facePerm B.rotationSystem dart) = v := by
      rw [hfacePerm]
      exact hrv
    have hincoming :
        RibbonBoundaryGeometry.incomingStart B dart = 0 := by
      unfold RibbonBoundaryGeometry.incomingStart
      rw [show G.reverseDart dart = q by
        exact G.reverseDart.left_inv q]
      exact hqstart
    have hsuccessor :
        RibbonBoundaryGeometry.successorEnd B dart =
          RibbonPlacement.intervalStart B r + B.dartWidth r := by
      unfold RibbonBoundaryGeometry.successorEnd
      rw [hfacePerm]
    have hwrap :
        ¬ RibbonBoundaryGeometry.successorEnd B dart ≤
          RibbonBoundaryGeometry.incomingStart B dart := by
      rw [hincoming, hsuccessor]
      have hstart := RibbonPlacement.intervalStart_nonneg B r
      have hw := B.width_pos r.1
      unfold RibbonBlueprint.dartWidth
      linarith
    rcases unitSquare_open_or_squareSide p with hp | hp
    · exact Or.inl hp
    · obtain ⟨side, u, rfl⟩ := hp
      fin_cases side
      · let x : ℝ := u
        by_cases hx :
            x ≤ RibbonPlacement.intervalStart B r + B.dartWidth r
        · obtain ⟨a, hav, t, ht⟩ :=
            exists_squareAttachment_of_le B v r hrv x
              u.property.1 hx
          let j : GlueIndex B := Sum.inl a
          refine Or.inr ⟨j, false, t, ?_⟩
          have hpAttach :
              squareSide (0 : Fin 4) u =
                RibbonBandGluing.squareAttach B a t := by
            apply Subtype.ext
            simpa [squareSide, squareSidePoint,
              RibbonBandGluing.squareAttach] using ht.symm
          change
            rawSquare B v (squareSide (0 : Fin 4) u) =
              glueSide B j false t
          rw [hpAttach]
          simpa only [j, glueSide, glueLeft, hav]
        · have hxin :
              RibbonBoundaryGeometry.successorEnd B dart < x := by
            rw [hsuccessor]
            exact lt_of_not_ge hx
          have hx1 : x ≤ 1 := u.property.2
          let i : Fin 6 := 5
          have hi0 : i ≠ 0 := by decide
          have hilength :
              segmentLength B dart i =
                1 - RibbonBoundaryGeometry.successorEnd B dart := by
            simp [segmentLength, i, hwrap]
          have hipos : 0 < segmentLength B dart i := by
            rw [hilength]
            linarith
          let t : SegmentParam B dart i :=
            ⟨1 - x,
              by linarith, by rw [hilength]; linarith⟩
          let si : PositiveSquareSegment B f fd :=
            ⟨i, hi0, hipos⟩
          let j : GlueIndex B :=
            Sum.inr (Sum.inr (Sum.inl ⟨f, fd, si⟩))
          refine Or.inr ⟨j, false, t, ?_⟩
          have hpBoundary :
              squareSide (0 : Fin 4) u =
                squareBoundary B dart i t := by
            apply Subtype.ext
            apply Prod.ext
            · simp [squareSide, squareSidePoint,
                squareBoundary, squareBoundaryPoint, i, t, x]
            · simp [squareSide, squareSidePoint,
                squareBoundary, squareBoundaryPoint, i, t]
          change
            rawSquare B v (squareSide (0 : Fin 4) u) =
              glueSide B j false t
          rw [hpBoundary]
          change
            rawSquare B v (squareBoundary B dart i t) =
              rawSquare B
                (G.dartVertex
                  (FaceCycles.facePerm B.rotationSystem dart))
                (squareBoundary B dart i t)
          rw [hfacev]
      · let i : Fin 6 := 4
        have hi0 : i ≠ 0 := by decide
        have hipos : 0 < segmentLength B dart i := by
          simp [segmentLength, i, hwrap]
        let t : SegmentParam B dart i :=
          ⟨1 - (u : ℝ), ⟨by linarith [u.property.2], by
            simpa [segmentLength, i, hwrap] using
              (sub_le_self (1 : ℝ) u.property.1)⟩⟩
        let si : PositiveSquareSegment B f fd :=
          ⟨i, hi0, hipos⟩
        let j : GlueIndex B :=
          Sum.inr (Sum.inr (Sum.inl ⟨f, fd, si⟩))
        refine Or.inr ⟨j, false, t, ?_⟩
        have hpBoundary :
            squareSide (1 : Fin 4) u =
              squareBoundary B dart i t := by
          apply Subtype.ext
          simp [squareSide, squareSidePoint,
            squareBoundary, squareBoundaryPoint, i, t]
        change
          rawSquare B v (squareSide (1 : Fin 4) u) =
            glueSide B j false t
        rw [hpBoundary]
        change
          rawSquare B v (squareBoundary B dart i t) =
            rawSquare B
              (G.dartVertex
                (FaceCycles.facePerm B.rotationSystem dart))
              (squareBoundary B dart i t)
        rw [hfacev]
      · let i : Fin 6 := 3
        have hi0 : i ≠ 0 := by decide
        have hipos : 0 < segmentLength B dart i := by
          simp [segmentLength, i, hwrap]
        let t : SegmentParam B dart i :=
          ⟨1 - (u : ℝ), ⟨by linarith [u.property.2], by
            simpa [segmentLength, i, hwrap] using
              (sub_le_self (1 : ℝ) u.property.1)⟩⟩
        let si : PositiveSquareSegment B f fd :=
          ⟨i, hi0, hipos⟩
        let j : GlueIndex B :=
          Sum.inr (Sum.inr (Sum.inl ⟨f, fd, si⟩))
        refine Or.inr ⟨j, false, t, ?_⟩
        have hpBoundary :
            squareSide (2 : Fin 4) u =
              squareBoundary B dart i t := by
          apply Subtype.ext
          simp [squareSide, squareSidePoint,
            squareBoundary, squareBoundaryPoint, i, t]
        change
          rawSquare B v (squareSide (2 : Fin 4) u) =
            glueSide B j false t
        rw [hpBoundary]
        change
          rawSquare B v (squareBoundary B dart i t) =
            rawSquare B
              (G.dartVertex
                (FaceCycles.facePerm B.rotationSystem dart))
              (squareBoundary B dart i t)
        rw [hfacev]
      · let i : Fin 6 := 2
        have hi0 : i ≠ 0 := by decide
        have hipos : 0 < segmentLength B dart i := by
          simp [segmentLength, i, hwrap]
        let t : SegmentParam B dart i :=
          ⟨1 - (u : ℝ), ⟨by linarith [u.property.2], by
            simpa [segmentLength, i, hwrap] using
              (sub_le_self (1 : ℝ) u.property.1)⟩⟩
        let si : PositiveSquareSegment B f fd :=
          ⟨i, hi0, hipos⟩
        let j : GlueIndex B :=
          Sum.inr (Sum.inr (Sum.inl ⟨f, fd, si⟩))
        refine Or.inr ⟨j, false, t, ?_⟩
        have hpBoundary :
            squareSide (3 : Fin 4) u =
              squareBoundary B dart i t := by
          apply Subtype.ext
          simp [squareSide, squareSidePoint,
            squareBoundary, squareBoundaryPoint, i, t]
        change
          rawSquare B v (squareSide (3 : Fin 4) u) =
            glueSide B j false t
        rw [hpBoundary]
        change
          rawSquare B v (squareBoundary B dart i t) =
            rawSquare B
              (G.dartVertex
                (FaceCycles.facePerm B.rotationSystem dart))
              (squareBoundary B dart i t)
        rw [hfacev]

/-- Every point of a closed edge band is either in its strict interior or
is a point of one of the four gluing sides. -/
theorem rawBand_open_or_glueSide
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : RibbonBandGluing.BandRectangleCell B e) :
    InOpenBandRectangle B e p ∨
      ∃ (j : GlueIndex B) (right : Bool) (t : GlueParam B j),
        rawBand B e p = glueSide B j right t := by
  rcases p.property with ⟨hx0, hx1, hy0, hyw⟩
  by_cases hx0' : 0 < p.1.1
  · by_cases hx1' : p.1.1 < 1
    · by_cases hy0' : 0 < p.1.2
      · by_cases hyw' : p.1.2 < B.width e
        · exact Or.inl ⟨hx0', hx1', hy0', hyw'⟩
        · have hy : p.1.2 = B.width e := by linarith
          let d : G.Dart := (e, false)
          let f : B.rotationSystem.Face :=
            B.rotationSystem.faceOf d
          let fd : FaceDart B.rotationSystem f := ⟨d, rfl⟩
          let j : GlueIndex B := Sum.inr (Sum.inl ⟨f, fd⟩)
          let t : GlueParam B j :=
            ⟨p.1.1, hx0, by
              change p.1.1 ≤ 1
              exact hx1⟩
          refine Or.inr ⟨j, false, t, ?_⟩
          apply congrArg (rawBand B e)
          apply Subtype.ext
          apply Prod.ext
          · change p.1.1 = (t : ℝ)
            rfl
          · change p.1.2 = B.width e
            exact hy
      · have hy : p.1.2 = 0 := by linarith
        let d : G.Dart := (e, true)
        let f : B.rotationSystem.Face :=
          B.rotationSystem.faceOf d
        let fd : FaceDart B.rotationSystem f := ⟨d, rfl⟩
        let j : GlueIndex B := Sum.inr (Sum.inl ⟨f, fd⟩)
        let t : GlueParam B j :=
          ⟨1 - p.1.1, by linarith, by
            change 1 - p.1.1 ≤ 1
            linarith⟩
        refine Or.inr ⟨j, false, t, ?_⟩
        apply congrArg (rawBand B e)
        apply Subtype.ext
        apply Prod.ext
        · change p.1.1 = 1 - (t : ℝ)
          dsimp only [t]
          ring
        · change p.1.2 = 0
          exact hy
    · have hx : p.1.1 = 1 := by linarith
      let d : G.Dart := (e, true)
      let j : GlueIndex B := Sum.inl d
      let t : GlueParam B j :=
        ⟨B.width e - p.1.2, by linarith, by
          change B.width e - p.1.2 ≤ B.width e
          linarith⟩
      refine Or.inr ⟨j, true, t, ?_⟩
      apply congrArg (rawBand B e)
      apply Subtype.ext
      apply Prod.ext
      · change p.1.1 = 1
        exact hx
      · change p.1.2 = B.width e - (t : ℝ)
        dsimp only [t]
        ring
  · have hx : p.1.1 = 0 := by linarith
    let d : G.Dart := (e, false)
    let j : GlueIndex B := Sum.inl d
    let t : GlueParam B j :=
      ⟨p.1.2, hy0, by
        change p.1.2 ≤ B.width e
        exact hyw⟩
    refine Or.inr ⟨j, true, t, ?_⟩
    apply congrArg (rawBand B e)
    apply Subtype.ext
    apply Prod.ext
    · change p.1.1 = 0
      exact hx
    · change p.1.2 = (t : ℝ)
      rfl

/-- Every point of an isolated cap square is either in its strict interior
or on one of its four gluing sides. -/
theorem rawIsolatedCap_open_or_glueSide
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (p : RibbonBandGluing.UnitSquareCell) :
    InOpenUnitSquare p ∨
      ∃ (j : GlueIndex B) (t : GlueParam B j),
        rawIsolatedCap B v p = glueRight B j t := by
  rcases p.property with ⟨hx0, hx1, hy0, hy1⟩
  by_cases hx0' : 0 < p.1.1
  · by_cases hx1' : p.1.1 < 1
    · by_cases hy0' : 0 < p.1.2
      · by_cases hy1' : p.1.2 < 1
        · exact Or.inl ⟨hx0', hx1', hy0', hy1'⟩
        · have hy : p.1.2 = 1 := by linarith
          let i : Fin 4 := 1
          let j : GlueIndex B :=
            Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩)))
          let t : GlueParam B j :=
            ⟨p.1.1, by
              simpa only [j, glueLength] using hx0, by
              simpa only [j, glueLength] using hx1⟩
          refine Or.inr ⟨j, t, ?_⟩
          apply congrArg (rawIsolatedCap B v)
          apply Subtype.ext
          apply Prod.ext
          · simp [oppositeSquareSide, squareSide, squareSidePoint,
              i, t]
          · simpa [oppositeSquareSide, squareSide, squareSidePoint,
              i, t] using hy
      · have hy : p.1.2 = 0 := by linarith
        let i : Fin 4 := 3
        let j : GlueIndex B :=
          Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩)))
        let t : GlueParam B j :=
          ⟨1 - p.1.1, by
            simpa only [j, glueLength] using
              (sub_nonneg.mpr hx1), by
            simpa only [j, glueLength] using
              (sub_le_self (1 : ℝ) hx0)⟩
        refine Or.inr ⟨j, t, ?_⟩
        apply congrArg (rawIsolatedCap B v)
        apply Subtype.ext
        apply Prod.ext
        · simp [oppositeSquareSide, squareSide, squareSidePoint,
            i, t]
        · simpa [oppositeSquareSide, squareSide, squareSidePoint,
            i, t] using hy
    · have hx : p.1.1 = 1 := by linarith
      let i : Fin 4 := 2
      let j : GlueIndex B :=
        Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩)))
      let t : GlueParam B j :=
        ⟨1 - p.1.2, by
          simpa only [j, glueLength] using
            (sub_nonneg.mpr hy1), by
          simpa only [j, glueLength] using
            (sub_le_self (1 : ℝ) hy0)⟩
      refine Or.inr ⟨j, t, ?_⟩
      apply congrArg (rawIsolatedCap B v)
      apply Subtype.ext
      apply Prod.ext
      · simpa [oppositeSquareSide, squareSide, squareSidePoint,
          i, t] using hx
      · simp [oppositeSquareSide, squareSide, squareSidePoint,
          i, t]
  · have hx : p.1.1 = 0 := by linarith
    let i : Fin 4 := 0
    let j : GlueIndex B :=
      Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩)))
    let t : GlueParam B j :=
      ⟨p.1.2, by
        simpa only [j, glueLength] using hy0, by
        simpa only [j, glueLength] using hy1⟩
    refine Or.inr ⟨j, t, ?_⟩
    apply congrArg (rawIsolatedCap B v)
    apply Subtype.ext
    apply Prod.ext
    · simpa [oppositeSquareSide, squareSide, squareSidePoint,
        i, t] using hx
    · simp [oppositeSquareSide, squareSide, squareSidePoint,
        i, t]

/-- A raw point lies in the strict interior of one of the four kinds of
closed polygonal cells. -/
def IsStrictRawPoint (B : RibbonBlueprint G) (x : RawCell B) : Prop :=
  (∃ (v : G.Vertex) (p : RibbonBandGluing.UnitSquareCell),
      InOpenUnitSquare p ∧ x = rawSquare B v p) ∨
  (∃ (e : G.Edge) (p : RibbonBandGluing.BandRectangleCell B e),
      InOpenBandRectangle B e p ∧ x = rawBand B e p) ∨
  (∃ (f : B.rotationSystem.Face)
      (d : FaceDart B.rotationSystem f)
      (p : CapMetricGluing.FaceTriangle B f d),
      InOpenFaceTriangle B f d p ∧ x = rawCapTriangle B f d p) ∨
  ∃ (v : IsolatedVertex G)
      (p : RibbonBandGluing.UnitSquareCell),
      InOpenUnitSquare p ∧ x = rawIsolatedCap B v p

/-- The strict cell interiors and all closed side occurrences cover the
entire raw disjoint union. -/
theorem strictRawPoint_or_glueSide
    (B : RibbonBlueprint G) (x : RawCell B) :
    IsStrictRawPoint B x ∨
      ∃ (j : GlueIndex B) (right : Bool) (t : GlueParam B j),
        x = glueSide B j right t := by
  rcases x with x | x
  · rcases x with ⟨v, p⟩
    rcases rawSquare_open_or_glueSide B v p with hp | hp
    · exact Or.inl (Or.inl ⟨v, p, hp, rfl⟩)
    · exact Or.inr hp
  · rcases x with x | x
    · rcases x with ⟨e, p⟩
      rcases rawBand_open_or_glueSide B e p with hp | hp
      · exact Or.inl (Or.inr (Or.inl ⟨e, p, hp, rfl⟩))
      · exact Or.inr hp
    · rcases x with x | x
      · rcases x with ⟨f, d, p⟩
        rcases rawCapTriangle_open_or_glueSide B f d p with hp | hp
        · exact Or.inl
            (Or.inr (Or.inr (Or.inl ⟨f, d, p, hp, rfl⟩)))
        · exact Or.inr hp
      · rcases x with ⟨v, p⟩
        rcases rawIsolatedCap_open_or_glueSide B v p with hp | hp
        · exact Or.inl
            (Or.inr (Or.inr (Or.inr ⟨v, p, hp, rfl⟩)))
        · obtain ⟨j, t, ht⟩ := hp
          exact Or.inr ⟨j, true, t, ht⟩

/-- Away from the finite endpoint set, a non-strict point has a parameter
in the strict interior of a paired side. -/
theorem strictRawPoint_or_interiorGlueSide_of_not_endpoint
    (B : RibbonBlueprint G) (x : RawCell B)
    (hx : x ∉ glueEndpointSet B) :
    IsStrictRawPoint B x ∨
      ∃ (j : GlueIndex B) (right : Bool) (t : GlueParam B j),
        IsInteriorParam t ∧ x = glueSide B j right t := by
  rcases strictRawPoint_or_glueSide B x with hstrict | hside
  · exact Or.inl hstrict
  · obtain ⟨j, right, t, rfl⟩ := hside
    refine Or.inr ⟨j, right, t, ?_, rfl⟩
    by_contra ht
    obtain ⟨terminal, rfl⟩ :=
      eq_endpointParam_of_not_interior B j t ht
    exact hx (glueSide_endpoint_mem B j right terminal)

/-- Membership in one of the explicit flat charts: a strict cell chart or
one of the four non-cone seam charts. -/
def FlatChartCover (B : RibbonBlueprint G) (z : PolygonalSurface B) : Prop :=
  (∃ v : G.Vertex, z ∈ (PolygonalStrictCharts.squareChart B v).source) ∨
  (∃ e : G.Edge, z ∈ (PolygonalStrictCharts.bandChart B e).source) ∨
  (∃ (f : B.rotationSystem.Face)
      (d : FaceDart B.rotationSystem f),
      z ∈ (PolygonalStrictCharts.capTriangleChart B f d).source) ∨
  (∃ v : IsolatedVertex G,
      z ∈ (PolygonalStrictCharts.isolatedCapChart B v).source) ∨
  (∃ d : G.Dart,
      z ∈ (PolygonalStrictCharts.squareBandSeamChart B d).source) ∨
  (∃ (f : B.rotationSystem.Face)
      (d : FaceDart B.rotationSystem f),
      z ∈ (PolygonalStrictCharts.bandCapSeamChart B f d).source) ∨
  (∃ (f : B.rotationSystem.Face)
      (d : FaceDart B.rotationSystem f)
      (i : PositiveSquareSegment B f d),
      z ∈ (PolygonalStrictCharts.squareCapSeamChart B f d i).source) ∨
  ∃ (f : B.rotationSystem.Face)
      (d : FaceDart B.rotationSystem f),
      z ∈ (PolygonalStrictCharts.capSeamChart B f d).source

/-- Every raw point outside the exceptional set is covered by an explicit
flat chart, except possibly a point on an isolated-vertex equator.  The
latter case is separated because it never occurs in a graph component
containing an edge (and hence never in the dominant component used by the
SDP proof). -/
theorem flatChartCover_or_isolatedSide_of_not_exceptional
    (B : RibbonBlueprint G) (x : RawCell B)
    (hx : x ∉ PolygonalGlueBounded.glueExceptionalSet B) :
    FlatChartCover B (quotientMap B x) ∨
      ∃ (v : IsolatedVertex G) (i : Fin 4)
        (t : GlueParam B
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩))))),
        IsInteriorParam t ∧ (
          x = glueSide B
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩))))
            false t ∨
          x = glueSide B
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩))))
            true t) := by
  have hxEndpoint : x ∉ glueEndpointSet B := by
    intro h
    exact hx (Or.inl h)
  rcases
      strictRawPoint_or_interiorGlueSide_of_not_endpoint
        B x hxEndpoint with hstrict | hside
  · rcases hstrict with h | h | h | h
    · obtain ⟨v, p, hp, rfl⟩ := h
      apply Or.inl
      exact Or.inl ⟨v, by
        rw [PolygonalStrictCharts.squareChart_source]
        exact ⟨⟨p, hp⟩, rfl⟩⟩
    · obtain ⟨e, p, hp, rfl⟩ := h
      apply Or.inl
      exact Or.inr (Or.inl ⟨e, by
        rw [PolygonalStrictCharts.bandChart_source]
        exact ⟨⟨p, hp⟩, rfl⟩⟩)
    · obtain ⟨f, d, p, hp, rfl⟩ := h
      apply Or.inl
      exact Or.inr (Or.inr (Or.inl ⟨f, d, by
        rw [PolygonalStrictCharts.capTriangleChart_source]
        exact ⟨⟨p, hp⟩, rfl⟩⟩))
    · obtain ⟨v, p, hp, rfl⟩ := h
      apply Or.inl
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, by
        rw [PolygonalStrictCharts.isolatedCapChart_source]
        exact ⟨⟨p, hp⟩, rfl⟩⟩)))
  · obtain ⟨j, right, t, ht, rfl⟩ := hside
    rcases j with d | ⟨f, d⟩ | ⟨f, d, i⟩ | ⟨f, d⟩ | ⟨v, i⟩
    · have hfalse :
          glueSide B (Sum.inl d) false t ∉
            PolygonalGlueBounded.glueExceptionalSet B := by
        cases right
        · exact hx
        · intro h
          exact hx
            ((PolygonalGlueBounded.glueExceptional_partner_iff
              B (Sum.inl d) t false).mp h)
      apply Or.inl
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, ?_⟩))))
      rw [PolygonalStrictCharts.squareBandSeamChart_source,
        quotientMap_glueSide_eq B (Sum.inl d) t right false]
      exact
        PolygonalSquareBandSeam.quotient_glueSide_mem_range_offExceptionalMap
          B d t ht hfalse
    · have htrue :
          glueSide B (Sum.inr (Sum.inl ⟨f, d⟩)) true t ∉
            PolygonalGlueBounded.glueExceptionalSet B := by
        cases right
        · intro h
          exact hx
            ((PolygonalGlueBounded.glueExceptional_partner_iff
              B (Sum.inr (Sum.inl ⟨f, d⟩)) t false).mpr h)
        · exact hx
      apply Or.inl
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨f, d, ?_⟩)))))
      rw [PolygonalStrictCharts.bandCapSeamChart_source,
        quotientMap_glueSide_eq B
          (Sum.inr (Sum.inl ⟨f, d⟩)) t right true]
      exact
        PolygonalBandCapSeam.quotient_glueSide_mem_range_offExceptionalMap
          B f d t ht htrue
    · have htrue :
          glueSide B
              (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩))) true t ∉
            PolygonalGlueBounded.glueExceptionalSet B := by
        cases right
        · intro h
          exact hx
            ((PolygonalGlueBounded.glueExceptional_partner_iff
              B (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)))
              t false).mpr h)
        · exact hx
      apply Or.inl
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨f, d, i, ?_⟩))))))
      rw [PolygonalStrictCharts.squareCapSeamChart_source,
        quotientMap_glueSide_eq B
          (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)))
          t right true]
      exact
        PolygonalSquareCapSeam.quotient_glueSide_mem_range_offExceptionalMap
          B f d i t ht htrue
    · have hfalse :
          glueSide B
              (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))))
              false t ∉
            PolygonalGlueBounded.glueExceptionalSet B := by
        cases right
        · exact hx
        · intro h
          exact hx
            ((PolygonalGlueBounded.glueExceptional_partner_iff
              B (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))))
              t false).mp h)
      apply Or.inl
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr ⟨f, d, ?_⟩))))))
      rw [PolygonalStrictCharts.capSeamChart_source,
        quotientMap_glueSide_eq B
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))))
          t right false]
      exact
        PolygonalCapSeam.quotient_glueSide_mem_range_offExceptionalMap
          B f d t ht hfalse
    · exact Or.inr ⟨v, i, t, ht, by
        cases right <;> simp⟩

end PolygonalBoundaryCoverage
end SdpBounds
