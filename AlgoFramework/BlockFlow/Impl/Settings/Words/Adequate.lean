import BlockFlow.Impl.Settings.Words.Law
import BlockFlow.Impl.Settings.PlanWidth

/-! The three capped powers in the physical settings plan are
bounded by the common width of the retained exact source records
and the public countdown. -/
namespace BlockFlow.Impl.Settings.Words

attribute [local irreducible] sourceParam sourceGeometry

/-- The verified range planner controls its two endpoint powers.
The initial parameter power has its own explicit countdown bound. -/
theorem adequate_of_width (x : Input) (W : Nat) (hW : 20≤W)
    (hw : (settingsPlan (a x) (sourceShape x)).value.Fits W)
    (he : exponent x ≤ 40*W) (hcap : 2^(40*W) ≤ C x) : Adequate x := by
  rw [sourceData_eq] at hw
  have hp : (sourceParam x).Fits W := hw.param
  have hg : (sourceGeometry x).Fits W := hw.geom
  have hr : (sourceRange x).Fits (20*W) := rangePlan_width _ _ _ hW hg hp
  exact ⟨(Nat.pow_le_pow_right (by decide) he).trans hcap,
    (Nat.pow_le_pow_right (by decide) (show (sourceRange x).up ≤ 40*W from hr.up.trans (by omega))).trans hcap,
    (Nat.pow_le_pow_right (by decide) (show 2*(sourceRange x).down ≤ 40*W from by have h := hr.down; omega)).trans hcap⟩

end BlockFlow.Impl.Settings.Words
