import BlockFlow.Impl.Settings.TrialCountsWork

/-!
# Measured public settings preparation

The exact public integer plan is evaluated once before loading its
opaque scalar fields. Only the clipped countdown difference occurs
in the plan; its cost bound is therefore uniform even if a caller
supplies a larger countdown. Positive dimensions guarantee a
nonzero bit length on every scalar reply path.
-/

namespace BlockFlow.Impl.Settings

open Engine BlockFlow.Spec BlockFlow.Impl.Sampling BlockFlow.Approx.Level

/-- Retain the actual charged plan and its constant scalar-load
record allowance. -/
def settingsMeasuredM {V : Type} (a : ℕ) (s : Shape) :
    Method (OpRet V) (Settings V × ℕ) := do
  let p := settingsPlan a s
  let d ← dataM p.value
  pure (d, p.cost + 16)

-- Sketch: Removing the plan meter leaves the original scalar
-- loads from the same integer plan.
theorem settingsMeasuredM_value {V : Type} (a : ℕ) (s : Shape) :
    Prod.fst <$> settingsMeasuredM (V := V) a s = settingsM a s := by
  unfold settingsMeasuredM settingsM
  rw [← bind_pure_comp, bind_assoc]
  simp only [pure_bind, bind_pure]

/-- Clip the supplied countdown for the purpose of applying the
public shape-width certificate. -/
def clippedShape (s : Shape) : Shape := {s with left := min s.left (169 * s.ell)}

-- Sketch: Saturating subtraction of either countdown gives the
-- same exponent, so the complete actual integer plans coincide.
theorem settingsPlan_clipped_eq (a : ℕ) (s : Shape) :
    settingsPlan a s = settingsPlan a (clippedShape s) := by
  have h : 169 * s.ell - s.left = 169 * s.ell - min s.left (169 * s.ell) := by omega
  unfold settingsPlan
  simp only [clippedShape]
  rw [← h]

/-- Uniform width for a legal graph-request shape. -/
def measuredSettingsWidth (a ell : ℕ) : ℕ := 112 * ell + Nat.clog 2 (a + 1)

-- Sketch: Apply the public hierarchy width theorem to the clipped
-- shape, whose three unaffected fields satisfy the graph envelope.
theorem settingsMeasuredM_work {V : Type} (a : ℕ) (s : Shape)
    (he : 1 ≤ s.ell) (hm : 0 < s.m) (hmB : s.m ≤ BlockFlow.Impl.Online.bound s.ell)
    (hc : s.count ≤ levelCountBound (BlockFlow.Impl.Online.bound s.ell) *
      BlockFlow.Impl.Online.bound s.ell) :
    (settingsMeasuredM (V := V) a s).Ensures (fun out =>
      out.2 ≤ 1000000000000 * measuredSettingsWidth a s.ell + 16 ∧
      0 < out.1.bits ∧ out.1.bits ≤ settingsWidthCoeff * measuredSettingsWidth a s.ell) := by
  let p := settingsPlan a s
  let s' := clippedShape s
  let W := measuredSettingsWidth a s.ell
  have hclip : s'.left ≤ 169 * s'.ell := min_le_right _ _
  have hcost := hierarchy_settings_cost a s' he hmB hclip hc
  have hwidth := (hierarchy_settings_width a s' he hmB hclip hc).trial.bits
  have hp : p = settingsPlan a s' := settingsPlan_clipped_eq a s
  have hb : p.value.trial.bits ≤ settingsWidthCoeff * W := by
    rw [hp]; exact hwidth
  have hwork : p.cost ≤ 1000000000000 * W := by
    rw [hp]; exact hcost
  have hpos : 0 < p.value.trial.bits := by
    change 0 < (settingsPlan a s).value.trial.bits
    rw [settingsPlan_bits_eq]
    exact shapePlan_bits_pos a s hm
  unfold settingsMeasuredM
  rw [Method.ensures_bind]
  refine (dataM_counts (V := V) p.value).weaken ?_
  intro d hd
  apply (Method.ensures_pure _ _).mpr
  change p.cost + 16 ≤ _ ∧ 0 < d.bits ∧ d.bits ≤ _
  exact ⟨Nat.add_le_add_right hwork _, by rw [hd.1]; exact hpos, by rw [hd.1]; exact hb⟩

end BlockFlow.Impl.Settings
