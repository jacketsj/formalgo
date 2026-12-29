import SdpBounds.Proofs.PolygonalEnergyCells
import SdpBounds.Proofs.PolygonalRibbonStrip
import SdpBounds.Proofs.RibbonPlacement

/-!
# Disjoint physical coordinates for collar--band--collar strips

The edge estimate uses a rectangle of physical length `3 / 2`: a collar of
depth `1 / 4` in the source square, the unit band, and a collar of depth
`1 / 4` in the target square.  This file splits each open strip into its
three literal Euclidean pieces.  The pieces are tagged, and the resulting
family is injective in a fixed component.  It is deliberately separate from
`PolygonalEnergyCells`: strips overlap vertex squares, so the two families
must be charged to the global degree--energy bound separately.
-/

namespace SdpBounds
namespace PolygonalStripEnergyCells

open Multigraph
open PolygonalEnergyCells
open PolygonalInteriorCharts
open PolygonalSurfaceComponents
open PolygonalSurfaceQuotient

variable {G : Multigraph}

/-- The source collar, middle band, and target collar. -/
inductive Piece
  | source
  | middle
  | target
  deriving DecidableEq, Fintype

/-- A component edge together with one of its three physical strip pieces. -/
abbrev StripCell
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :=
  ComponentEdge B c × Piece

noncomputable instance stripCellFintype
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    Fintype (StripCell B c) :=
  inferInstance

noncomputable instance stripCellDecidableEq
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    DecidableEq (StripCell B c) :=
  Classical.decEq _

/-- Physical open coordinate domain.  The real coordinate is longitudinal
and the imaginary coordinate is transverse arclength. -/
noncomputable def domain
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (i : StripCell B c) : Set ℂ :=
  match i.2 with
  | .source =>
      {z | (-1 / 4 : ℝ) < z.re ∧ z.re < 0 ∧
        0 < z.im ∧ z.im < B.width i.1.1}
  | .middle =>
      {z | (0 : ℝ) < z.re ∧ z.re < 1 ∧
        0 < z.im ∧ z.im < B.width i.1.1}
  | .target =>
      {z | (1 : ℝ) < z.re ∧ z.re < 5 / 4 ∧
        0 < z.im ∧ z.im < B.width i.1.1}

theorem isOpen_domain
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (i : StripCell B c) :
    IsOpen (domain B c i) := by
  rcases i with ⟨e, k⟩
  cases k <;>
    simp only [domain] <;>
    exact
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const)))

theorem sourceSquare_mem
    (B : RibbonBlueprint G) (e : G.Edge) {z : ℂ}
    (hz : (-1 / 4 : ℝ) < z.re ∧ z.re < 0 ∧
      0 < z.im ∧ z.im < B.width e) :
    RibbonBandGluing.InUnitSquare
      (RibbonPlacement.intervalStart B (e, false) + z.im, -z.re) := by
  have hs := RibbonPlacement.intervalStart_nonneg B (e, false)
  have he := RibbonPlacement.interval_end_le_one B (e, false)
  change
    0 ≤ RibbonPlacement.intervalStart B (e, false) + z.im ∧
    RibbonPlacement.intervalStart B (e, false) + z.im ≤ 1 ∧
    0 ≤ -z.re ∧ -z.re ≤ 1
  constructor
  · linarith
  constructor
  · change
      RibbonPlacement.intervalStart B (e, false) + B.width e ≤ 1 at he
    linarith
  constructor <;> linarith

theorem middleBand_mem
    (B : RibbonBlueprint G) (e : G.Edge) {z : ℂ}
    (hz : (0 : ℝ) < z.re ∧ z.re < 1 ∧
      0 < z.im ∧ z.im < B.width e) :
    RibbonBandGluing.InBandRectangle B e (z.re, z.im) :=
  ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩

theorem targetSquare_mem
    (B : RibbonBlueprint G) (e : G.Edge) {z : ℂ}
    (hz : (1 : ℝ) < z.re ∧ z.re < 5 / 4 ∧
      0 < z.im ∧ z.im < B.width e) :
    RibbonBandGluing.InUnitSquare
      (RibbonPlacement.intervalStart B (e, true) +
        (B.width e - z.im), z.re - 1) := by
  have hs := RibbonPlacement.intervalStart_nonneg B (e, true)
  have he := RibbonPlacement.interval_end_le_one B (e, true)
  have hw := B.width_pos e
  change
    0 ≤ RibbonPlacement.intervalStart B (e, true) +
        (B.width e - z.im) ∧
    RibbonPlacement.intervalStart B (e, true) +
        (B.width e - z.im) ≤ 1 ∧
    0 ≤ z.re - 1 ∧ z.re - 1 ≤ 1
  constructor
  · linarith
  constructor
  · change
      RibbonPlacement.intervalStart B (e, true) + B.width e ≤ 1 at he
    linarith
  constructor <;> linarith

/-- Physical strip parameterization, totalized by a harmless component
base point outside its displayed open domain. -/
noncomputable def parameterization
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (i : StripCell B c) (z : ℂ) :
    ComponentSurface B c := by
  classical
  rcases i with ⟨e, k⟩
  cases k with
  | source =>
      by_cases hz : z ∈ domain B c (e, .source)
      · let p : RibbonBandGluing.UnitSquareCell :=
          ⟨(RibbonPlacement.intervalStart B (e.1, false) + z.im,
            -z.re), sourceSquare_mem B e.1 hz⟩
        exact ⟨squareMap B (G.source e.1) p, by
          simpa using e.property⟩
      · exact PolygonalEnergyCells.basePoint B c
  | middle =>
      by_cases hz : z ∈ domain B c (e, .middle)
      · let p : RibbonBandGluing.BandRectangleCell B e.1 :=
          ⟨(z.re, z.im), middleBand_mem B e.1 hz⟩
        exact ⟨bandMap B e.1 p, by simpa using e.property⟩
      · exact PolygonalEnergyCells.basePoint B c
  | target =>
      by_cases hz : z ∈ domain B c (e, .target)
      · let p : RibbonBandGluing.UnitSquareCell :=
          ⟨(RibbonPlacement.intervalStart B (e.1, true) +
              (B.width e.1 - z.im), z.re - 1),
            targetSquare_mem B e.1 hz⟩
        exact ⟨squareMap B (G.target e.1) p, by
          rw [PolygonalSurfaceComponents.componentMap_squareMap,
            ← B.rotationSystem.component_sound e.1]
          exact e.property⟩
      · exact PolygonalEnergyCells.basePoint B c

@[simp] theorem parameterization_source_val
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : ComponentEdge B c) (z : ℂ)
    (hz : z ∈ domain B c (e, .source)) :
    (parameterization B c (e, .source) z).1 =
      squareMap B (G.source e.1)
        ⟨(RibbonPlacement.intervalStart B (e.1, false) + z.im,
          -z.re), sourceSquare_mem B e.1 hz⟩ := by
  simp [parameterization, hz]

@[simp] theorem parameterization_middle_val
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : ComponentEdge B c) (z : ℂ)
    (hz : z ∈ domain B c (e, .middle)) :
    (parameterization B c (e, .middle) z).1 =
      bandMap B e.1
        ⟨(z.re, z.im), middleBand_mem B e.1 hz⟩ := by
  simp [parameterization, hz]

@[simp] theorem parameterization_target_val
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : ComponentEdge B c) (z : ℂ)
    (hz : z ∈ domain B c (e, .target)) :
    (parameterization B c (e, .target) z).1 =
      squareMap B (G.target e.1)
        ⟨(RibbonPlacement.intervalStart B (e.1, true) +
            (B.width e.1 - z.im), z.re - 1),
          targetSquare_mem B e.1 hz⟩ := by
  simp [parameterization, hz]

theorem sourcePoint_open
    (B : RibbonBlueprint G) (e : G.Edge) {z : ℂ}
    (hz : (-1 / 4 : ℝ) < z.re ∧ z.re < 0 ∧
      0 < z.im ∧ z.im < B.width e) :
    PolygonalSurfaceInteriors.InOpenUnitSquare
      ⟨(RibbonPlacement.intervalStart B (e, false) + z.im, -z.re),
        sourceSquare_mem B e hz⟩ := by
  have hs := RibbonPlacement.intervalStart_nonneg B (e, false)
  have he := RibbonPlacement.interval_end_le_one B (e, false)
  have hw := B.width_pos e
  change
    0 < RibbonPlacement.intervalStart B (e, false) + z.im ∧
    RibbonPlacement.intervalStart B (e, false) + z.im < 1 ∧
    0 < -z.re ∧ -z.re < 1
  constructor
  · linarith
  constructor
  · change
      RibbonPlacement.intervalStart B (e, false) + B.width e ≤ 1 at he
    linarith
  constructor <;> linarith

theorem middlePoint_open
    (B : RibbonBlueprint G) (e : G.Edge) {z : ℂ}
    (hz : (0 : ℝ) < z.re ∧ z.re < 1 ∧
      0 < z.im ∧ z.im < B.width e) :
    PolygonalSurfaceInteriors.InOpenBandRectangle B e
      ⟨(z.re, z.im), middleBand_mem B e hz⟩ :=
  hz

theorem targetPoint_open
    (B : RibbonBlueprint G) (e : G.Edge) {z : ℂ}
    (hz : (1 : ℝ) < z.re ∧ z.re < 5 / 4 ∧
      0 < z.im ∧ z.im < B.width e) :
    PolygonalSurfaceInteriors.InOpenUnitSquare
      ⟨(RibbonPlacement.intervalStart B (e, true) +
          (B.width e - z.im), z.re - 1),
        targetSquare_mem B e hz⟩ := by
  have hs := RibbonPlacement.intervalStart_nonneg B (e, true)
  have he := RibbonPlacement.interval_end_le_one B (e, true)
  have hw := B.width_pos e
  change
    0 < RibbonPlacement.intervalStart B (e, true) +
        (B.width e - z.im) ∧
    RibbonPlacement.intervalStart B (e, true) +
        (B.width e - z.im) < 1 ∧
    0 < z.re - 1 ∧ z.re - 1 < 1
  constructor
  · linarith
  constructor
  · change
      RibbonPlacement.intervalStart B (e, true) + B.width e ≤ 1 at he
    linarith
  constructor <;> linarith

/-- Two strict square points lying in reserved collar intervals determine
the same dart and the same offset and depth. -/
private theorem squareDart_eq
    (B : RibbonBlueprint G)
    {d k : G.Dart} {x y r s : ℝ}
    (hx : 0 < x ∧ x < B.dartWidth d)
    (hy : 0 < y ∧ y < B.dartWidth k)
    (hr : 0 < r ∧ r < 1)
    (hs : 0 < s ∧ s < 1)
    (h :
      squareMap B (G.dartVertex d)
          ⟨(RibbonPlacement.intervalStart B d + x, r), by
            have hstart := RibbonPlacement.intervalStart_nonneg B d
            have hend := RibbonPlacement.interval_end_le_one B d
            exact ⟨by linarith, by linarith, hr.1.le, hr.2.le⟩⟩ =
        squareMap B (G.dartVertex k)
          ⟨(RibbonPlacement.intervalStart B k + y, s), by
            have hstart := RibbonPlacement.intervalStart_nonneg B k
            have hend := RibbonPlacement.interval_end_le_one B k
            exact ⟨by linarith, by linarith, hs.1.le, hs.2.le⟩⟩) :
    d = k ∧ x = y ∧ r = s := by
  let p : OpenUnitSquareCell :=
    ⟨⟨(RibbonPlacement.intervalStart B d + x, r), by
      have hstart := RibbonPlacement.intervalStart_nonneg B d
      have hend := RibbonPlacement.interval_end_le_one B d
      exact ⟨by linarith, by linarith, hr.1.le, hr.2.le⟩⟩, by
        have hstart := RibbonPlacement.intervalStart_nonneg B d
        have hend := RibbonPlacement.interval_end_le_one B d
        exact ⟨by linarith, by linarith, hr.1, hr.2⟩⟩
  let q : OpenUnitSquareCell :=
    ⟨⟨(RibbonPlacement.intervalStart B k + y, s), by
      have hstart := RibbonPlacement.intervalStart_nonneg B k
      have hend := RibbonPlacement.interval_end_le_one B k
      exact ⟨by linarith, by linarith, hs.1.le, hs.2.le⟩⟩, by
        have hstart := RibbonPlacement.intervalStart_nonneg B k
        have hend := RibbonPlacement.interval_end_le_one B k
        exact ⟨by linarith, by linarith, hs.1, hs.2⟩⟩
  obtain ⟨hv, hpq⟩ :=
    PolygonalEnergyCells.openSquareMap_eq B
      (show openSquareMap B (G.dartVertex d) p =
          openSquareMap B (G.dartVertex k) q from h)
  have hcoord : p.1.1 = q.1.1 :=
    congrArg (fun t : OpenUnitSquareCell => t.1.1) (eq_of_heq hpq)
  have hfirst :
      RibbonPlacement.intervalStart B d + x =
        RibbonPlacement.intervalStart B k + y :=
    congrArg Prod.fst hcoord
  have hdmem :
      RibbonPlacement.intervalStart B d + x ∈
        RibbonPlacement.dartInterval B d :=
    ⟨by linarith, by linarith⟩
  have hkmem :
      RibbonPlacement.intervalStart B k + y ∈
        RibbonPlacement.dartInterval B k :=
    ⟨by linarith, by linarith⟩
  have hdk : d = k := by
    by_contra hne
    have hdisj :=
      RibbonPlacement.disjoint_dartInterval B rfl hv.symm hne
    exact Set.disjoint_left.mp hdisj hdmem
      (by rw [hfirst]; exact hkmem)
  subst k
  refine ⟨rfl, ?_, congrArg Prod.snd hcoord⟩
  linarith

private theorem middle_eq
    (B : RibbonBlueprint G)
    {e k : G.Edge} {z w : ℂ}
    (hz : (0 : ℝ) < z.re ∧ z.re < 1 ∧
      0 < z.im ∧ z.im < B.width e)
    (hw : (0 : ℝ) < w.re ∧ w.re < 1 ∧
      0 < w.im ∧ w.im < B.width k)
    (h :
      bandMap B e ⟨(z.re, z.im), middleBand_mem B e hz⟩ =
        bandMap B k ⟨(w.re, w.im), middleBand_mem B k hw⟩) :
    e = k ∧ z = w := by
  obtain ⟨hek, hpq⟩ :=
    PolygonalEnergyCells.openBandMap_eq B
      (show openBandMap B e
          ⟨⟨(z.re, z.im), middleBand_mem B e hz⟩,
            middlePoint_open B e hz⟩ =
        openBandMap B k
          ⟨⟨(w.re, w.im), middleBand_mem B k hw⟩,
            middlePoint_open B k hw⟩ from h)
  subst k
  have hcoord :
      (z.re, z.im) = (w.re, w.im) :=
    congrArg
      (fun p : OpenBandRectangleCell B e => p.1.1)
      (eq_of_heq hpq)
  exact ⟨rfl, Complex.ext
    (congrArg Prod.fst hcoord) (congrArg Prod.snd hcoord)⟩

/-- The tagged union of all strict physical strip pieces embeds in the
chosen component surface. -/
theorem parameterization_injOn
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    Set.InjOn
      (fun p : StripCell B c × ℂ =>
        parameterization B c p.1 p.2)
      {p | p.2 ∈ domain B c p.1} := by
  classical
  intro p hp q hq hpq
  rcases p with ⟨⟨e, i⟩, z⟩
  rcases q with ⟨⟨k, j⟩, w⟩
  cases i <;> cases j
  · simp only [domain, Set.mem_setOf_eq] at hp hq
    have hval := congrArg Subtype.val hpq
    rw [parameterization_source_val B c e z hp,
      parameterization_source_val B c k w hq] at hval
    obtain ⟨hdk, him, hre⟩ :=
      squareDart_eq B
        (d := (e.1, false)) (k := (k.1, false))
        (x := z.im) (y := w.im) (r := -z.re) (s := -w.re)
        hp.2.2 hq.2.2
        ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩
        hval
    have hek : e = k := Subtype.ext (Prod.mk.inj hdk).1
    subst k
    have hzw : z = w := Complex.ext (by linarith) him
    subst w
    rfl
  · simp only [domain, Set.mem_setOf_eq] at hp hq
    have hval := congrArg Subtype.val hpq
    rw [parameterization_source_val B c e z hp,
      parameterization_middle_val B c k w hq] at hval
    exact False.elim
      (PolygonalEnergyCells.openSquareMap_ne_openBandMap B
        (G.source e.1) k.1
        ⟨⟨_, sourceSquare_mem B e.1 hp⟩,
          sourcePoint_open B e.1 hp⟩
        ⟨⟨_, middleBand_mem B k.1 hq⟩,
          middlePoint_open B k.1 hq⟩
        hval)
  · simp only [domain, Set.mem_setOf_eq] at hp hq
    have hval := congrArg Subtype.val hpq
    rw [parameterization_source_val B c e z hp,
      parameterization_target_val B c k w hq] at hval
    have hdk :=
      (squareDart_eq B
        (d := (e.1, false)) (k := (k.1, true))
        (x := z.im) (y := B.width k.1 - w.im)
        (r := -z.re) (s := w.re - 1)
        hp.2.2
        ⟨sub_pos.mpr hq.2.2.2, by
          simpa only [RibbonBlueprint.dartWidth]
            using (show B.width k.1 - w.im < B.width k.1 by linarith)⟩
        ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩
        hval).1
    simp at hdk
  · simp only [domain, Set.mem_setOf_eq] at hp hq
    have hval := congrArg Subtype.val hpq
    rw [parameterization_middle_val B c e z hp,
      parameterization_source_val B c k w hq] at hval
    exact False.elim
      (PolygonalEnergyCells.openSquareMap_ne_openBandMap B
        (G.source k.1) e.1
        ⟨⟨_, sourceSquare_mem B k.1 hq⟩,
          sourcePoint_open B k.1 hq⟩
        ⟨⟨_, middleBand_mem B e.1 hp⟩,
          middlePoint_open B e.1 hp⟩
        hval.symm)
  · simp only [domain, Set.mem_setOf_eq] at hp hq
    have hval := congrArg Subtype.val hpq
    rw [parameterization_middle_val B c e z hp,
      parameterization_middle_val B c k w hq] at hval
    obtain ⟨hek, hzw⟩ :=
      middle_eq B hp hq hval
    have hek' : e = k := Subtype.ext hek
    subst k
    subst w
    rfl
  · simp only [domain, Set.mem_setOf_eq] at hp hq
    have hval := congrArg Subtype.val hpq
    rw [parameterization_middle_val B c e z hp,
      parameterization_target_val B c k w hq] at hval
    exact False.elim
      (PolygonalEnergyCells.openSquareMap_ne_openBandMap B
        (G.target k.1) e.1
        ⟨⟨_, targetSquare_mem B k.1 hq⟩,
          targetPoint_open B k.1 hq⟩
        ⟨⟨_, middleBand_mem B e.1 hp⟩,
          middlePoint_open B e.1 hp⟩
        hval.symm)
  · simp only [domain, Set.mem_setOf_eq] at hp hq
    have hval := congrArg Subtype.val hpq
    rw [parameterization_target_val B c e z hp,
      parameterization_source_val B c k w hq] at hval
    have hdk :=
      (squareDart_eq B
        (d := (e.1, true)) (k := (k.1, false))
        (x := B.width e.1 - z.im) (y := w.im)
        (r := z.re - 1) (s := -w.re)
        ⟨sub_pos.mpr hp.2.2.2, by
          simpa only [RibbonBlueprint.dartWidth]
            using (show B.width e.1 - z.im < B.width e.1 by linarith)⟩
        hq.2.2
        ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩
        hval).1
    simp at hdk
  · simp only [domain, Set.mem_setOf_eq] at hp hq
    have hval := congrArg Subtype.val hpq
    rw [parameterization_target_val B c e z hp,
      parameterization_middle_val B c k w hq] at hval
    exact False.elim
      (PolygonalEnergyCells.openSquareMap_ne_openBandMap B
        (G.target e.1) k.1
        ⟨⟨_, targetSquare_mem B e.1 hp⟩,
          targetPoint_open B e.1 hp⟩
        ⟨⟨_, middleBand_mem B k.1 hq⟩,
          middlePoint_open B k.1 hq⟩
        hval)
  · simp only [domain, Set.mem_setOf_eq] at hp hq
    have hval := congrArg Subtype.val hpq
    rw [parameterization_target_val B c e z hp,
      parameterization_target_val B c k w hq] at hval
    obtain ⟨hdk, him, hre⟩ :=
      squareDart_eq B
        (d := (e.1, true)) (k := (k.1, true))
        (x := B.width e.1 - z.im) (y := B.width k.1 - w.im)
        (r := z.re - 1) (s := w.re - 1)
        ⟨sub_pos.mpr hp.2.2.2, by
          simpa only [RibbonBlueprint.dartWidth]
            using (show B.width e.1 - z.im < B.width e.1 by linarith)⟩
        ⟨sub_pos.mpr hq.2.2.2, by
          simpa only [RibbonBlueprint.dartWidth]
            using (show B.width k.1 - w.im < B.width k.1 by linarith)⟩
        ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩
        hval
    have hek : e = k := Subtype.ext (Prod.mk.inj hdk).1
    subst k
    have hzw : z = w := Complex.ext (by linarith) (by linarith)
    subst w
    rfl

end PolygonalStripEnergyCells
end SdpBounds
