import SdpBounds.Proofs.RibbonPlacement
import SdpBounds.Proofs.SquareEstimate

/-!
# Ribbon collars in the probability unit square

`SquareEstimate` works on `unitInterval × unitInterval`, whose volume is a
probability measure.  This file transports the concrete ribbon intervals
into that same domain.  Thus the square Poincaré estimate, the normalized
square average, and the collar averages all use one literal measure space.
-/

open scoped unitInterval

namespace SdpBounds
namespace UnitRibbonCollars

open Multigraph
open RibbonPlacement
open Function
open MeasureTheory

variable {G : Multigraph}

/-- Left endpoint of a dart interval, as a point of `[0,1]`. -/
noncomputable def unitIntervalStart
    (B : RibbonBlueprint G) (d : G.Dart) : unitInterval :=
  ⟨intervalStart B d,
    intervalStart_nonneg B d,
    (le_add_of_nonneg_right (B.width_pos d.1).le).trans
      (interval_end_le_one B d)⟩

/-- Right endpoint of a dart interval, as a point of `[0,1]`. -/
noncomputable def unitIntervalEnd
    (B : RibbonBlueprint G) (d : G.Dart) : unitInterval :=
  ⟨intervalStart B d + B.dartWidth d,
    add_nonneg (intervalStart_nonneg B d) (B.width_pos d.1).le,
    interval_end_le_one B d⟩

/-- The point `1/4` in the unit interval. -/
noncomputable def quarter : unitInterval :=
  ⟨1 / 4, by norm_num, by norm_num⟩

/-- The interval reserved for a dart, now inside `unitInterval`. -/
noncomputable def unitDartInterval
    (B : RibbonBlueprint G) (d : G.Dart) : Set unitInterval :=
  Set.Ico (unitIntervalStart B d) (unitIntervalEnd B d)

/-- The physical width-by-`1/4` collar inside the probability unit square. -/
noncomputable def unitCollarRegion
    (B : RibbonBlueprint G) (d : G.Dart) :
    Set (unitInterval × unitInterval) :=
  unitDartInterval B d ×ˢ Set.Ico 0 quarter

theorem measurableSet_unitDartInterval
    (B : RibbonBlueprint G) (d : G.Dart) :
    MeasurableSet (unitDartInterval B d) :=
  measurableSet_Ico

theorem measurableSet_unitCollarRegion
    (B : RibbonBlueprint G) (d : G.Dart) :
    MeasurableSet (unitCollarRegion B d) :=
  measurableSet_Ico.prod measurableSet_Ico

/-- Coercing the unit-interval version recovers the real interval from
`RibbonPlacement`. -/
theorem unitDartInterval_eq_preimage
    (B : RibbonBlueprint G) (d : G.Dart) :
    unitDartInterval B d =
      ((↑) : unitInterval → ℝ) ⁻¹' dartInterval B d := by
  ext x
  simp only [unitDartInterval, Set.mem_Ico, Set.mem_preimage,
    dartInterval, unitIntervalStart, unitIntervalEnd]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, h₂⟩

/-- Unit collars at a vertex remain pairwise disjoint. -/
theorem pairwise_disjoint_unitCollarRegion
    (B : RibbonBlueprint G) (v : G.Vertex) :
    Pairwise
      (Disjoint on
        fun d : {d : G.Dart // G.dartVertex d = v} =>
          unitCollarRegion B d) := by
  intro d e hde
  have hcoe : (d : G.Dart) ≠ (e : G.Dart) := by
    intro h
    exact hde (Subtype.ext h)
  have hreal :
      Disjoint (dartInterval B d) (dartInterval B e) :=
    disjoint_dartInterval B d.property e.property hcoe
  have hunit := hreal.preimage ((↑) : unitInterval → ℝ)
  rw [← unitDartInterval_eq_preimage B d,
    ← unitDartInterval_eq_preimage B e] at hunit
  exact Set.disjoint_prod.mpr (Or.inl hunit)

/-- Exact collar area in the probability unit square. -/
theorem squareMeasure_real_unitCollarRegion
    (B : RibbonBlueprint G) (d : G.Dart) :
    SquareEstimate.squareMeasure.real (unitCollarRegion B d) =
      B.width d.1 / 4 := by
  have hstart :
      (unitIntervalStart B d : ℝ) ≤
        (unitIntervalEnd B d : ℝ) :=
    le_add_of_nonneg_right (B.width_pos d.1).le
  have hdiff :
      0 ≤ (unitIntervalEnd B d : ℝ) -
        (unitIntervalStart B d : ℝ) :=
    sub_nonneg.mpr hstart
  have hquarter :
      0 ≤ (quarter : ℝ) - ((0 : unitInterval) : ℝ) := by
    norm_num [quarter]
  unfold SquareEstimate.squareMeasure unitCollarRegion
  rw [MeasureTheory.measureReal_prod_prod]
  unfold unitDartInterval
  simp only [measureReal_def, unitInterval.volume_Ico]
  rw [ENNReal.toReal_ofReal hdiff,
    ENNReal.toReal_ofReal hquarter]
  change
    ((intervalStart B d + B.dartWidth d - intervalStart B d) *
      (1 / 4 - 0)) = B.width d.1 / 4
  simp only [RibbonBlueprint.dartWidth]
  ring

end UnitRibbonCollars
end SdpBounds
