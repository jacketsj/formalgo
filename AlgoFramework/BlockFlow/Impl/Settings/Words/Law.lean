import BlockFlow.Impl.Settings.Words.Plan

/-! Exact full executable settings source correspondence. -/
namespace BlockFlow.Impl.Settings.Words
open Engine Engine.Library MachineKit.Control

-- Sketch: The source parameter formula is the same named
-- fixed charged computation used by output_source.
theorem sourceParam_eq (x : Input) (hp : 2^exponent x ≤ C x) :
    output x=(encodeParam (sourceParam x),(qualityPlan (a x) (ell x)).value.2) := by
  unfold sourceParam
  exact output_source x hp

-- Sketch: Substitution is on the abstract retained pair,
-- before any particular fixed source expression is inserted.
theorem rawGeometry_eq (x : Input) (p : ParameterData) (o : ℕ)
    (hp : output x=(encodeParam p,o)) :
    geometryInput x=(C x,encodeParam p,encodeGeom (geometryPlan (m x) (count x) o p).value) := by
  unfold geometryInput
  rw [hp]
  dsimp only
  rw [geometry_source]

theorem sourceGeometry_eq (x : Input) (hp : 2^exponent x ≤ C x) :
    geometryInput x=(C x,encodeParam (sourceParam x),encodeGeom (sourceGeometry x)) := by
  unfold sourceGeometry
  exact rawGeometry_eq x _ _ (sourceParam_eq x hp)

theorem encode_record (p : ParameterData) (g : TrialGeometry) (k : TrialCounts) :
    encode ⟨p,g,k⟩=(encodeParam p,encodeGeom g,encodeCounts k) := rfl

attribute [local irreducible] sourceParam sourceGeometry encode

/-- Complete raw settings and their exact source record,
conditional only on the three public power caps. -/
-- Sketch: Use the checked prepared continuation and the
-- original source record assembly equality.
theorem settings_source (x : Input) (hx : Adequate x) :
    settings x=encode (settingsPlan (a x) (sourceShape x)).value := by
  have hdata := sourceData_eq x
  obtain ⟨hp,hu,hd⟩ := hx
  unfold sourceRange at hu hd
  have hg := sourceGeometry_eq x hp
  have hh := settings_prepared x (sourceParam x) (sourceGeometry x) hg hu hd
  have he := (congrArg encode hdata).trans (encode_record (sourceParam x) (sourceGeometry x)
    (trialPlan (sourceGeometry x) (sourceParam x)).value)
  exact hh.trans he.symm

end BlockFlow.Impl.Settings.Words
