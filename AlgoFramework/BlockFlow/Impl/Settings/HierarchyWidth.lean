import BlockFlow.Impl.Settings.PlanWidth

/-!
# Uniform width on hierarchy replies

The represented hierarchy returns at most one cut per vertex per
level, including on unsuccessful scalar and random replies. At
each request the public size bound and refinement countdown
therefore suffice to bound every shape word used by the settings.
-/

namespace BlockFlow.Impl.Settings

open BlockFlow.Impl.Sampling BlockFlow.Impl.Online BlockFlow.Approx.Level

/-- The public level count fits a power-of-two envelope linear in
the scale-bit parameter. -/
-- Sketch: The exact level-count formula is 105ell+7. Bound it by
-- 112ell, then by 2^7 * 2^ell ≤ 2^(8ell).
theorem levelCountBound_width (e : ℕ) (he : 1 ≤ e) :
    levelCountBound (Online.bound e) ≤ 2 ^ (8 * e) := by
  rw [levelCountBound, bound_logCount]
  calc
    _ ≤ 112 * e := by omega
    _ ≤ 2 ^ 7 * 2 ^ e := Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le
    _ = 2 ^ (7 + e) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The all-reply hierarchy count envelope, edge population envelope,
and refinement countdown bound give a common logarithmic shape width. -/
-- Sketch: Bound the edge count's binary length by 36ell, the cut
-- count's length by 44ell, and the countdown's length by 9ell.
theorem hierarchy_inputWidth_le (a : ℕ) (s : Shape)
    (he : 1 ≤ s.ell) (hm : s.m ≤ Online.bound s.ell)
    (hleft : s.left ≤ 169 * s.ell)
    (hc : s.count ≤ levelCountBound (Online.bound s.ell) * Online.bound s.ell) :
    inputWidth a s ≤ 112 * s.ell + Nat.clog 2 (a + 1) := by
  let e := s.ell
  have hm' : Nat.clog 2 (s.m + 1) ≤ 36 * e := by
    apply Nat.clog_le_of_le_pow
    have hm₁ : s.m + 1 ≤ 2 ^ (35 * e + 1) := by
      change s.m ≤ 2 ^ (35 * e) at hm
      rw [pow_succ]
      have hp : 0 < (2 : ℕ) ^ (35 * e) := pow_pos (by decide) _
      omega
    exact hm₁.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hc' : Nat.clog 2 (s.count + 1) ≤ 44 * e := by
    apply Nat.clog_le_of_le_pow
    have h := hc.trans (Nat.mul_le_mul_right (Online.bound e) (levelCountBound_width e he))
    change s.count ≤ 2 ^ (8 * e) * 2 ^ (35 * e) at h
    rw [← pow_add, show 8 * e + 35 * e = 43 * e by omega] at h
    have h₁ : s.count + 1 ≤ 2 ^ (43 * e + 1) := by
      rw [pow_succ]
      have hp : 0 < (2 : ℕ) ^ (43 * e) := pow_pos (by decide) _
      omega
    exact h₁.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hleft' : Nat.clog 2 (s.left + 1) ≤ 9 * e := by
    apply Nat.clog_le_of_le_pow
    calc
      _ ≤ 170 * e := by omega
      _ ≤ 2 ^ 8 * 2 ^ e := Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le
      _ = 2 ^ (8 + e) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  unfold inputWidth
  change 20 + e + Nat.clog 2 (s.m + 1) + Nat.clog 2 (s.count + 1) +
    Nat.clog 2 (s.left + 1) + Nat.clog 2 (a + 1) ≤ _
  omega

/-- Every actual hierarchy-shaped settings preparation has a uniform
structural operation allowance before its scalar questions. -/
-- Sketch: Substitute the all-reply shape-width bound in the actual
-- charged settings-plan theorem.
theorem hierarchy_settings_cost (a : ℕ) (s : Shape)
    (he : 1 ≤ s.ell) (hm : s.m ≤ Online.bound s.ell)
    (hleft : s.left ≤ 169 * s.ell)
    (hc : s.count ≤ levelCountBound (Online.bound s.ell) * Online.bound s.ell) :
    (settingsPlan a s).cost ≤ 1000000000000 * (112 * s.ell + Nat.clog 2 (a + 1)) :=
  (settingsPlan_uniform_cost a s).trans (Nat.mul_le_mul_left _
    (hierarchy_inputWidth_le a s he hm hleft hc))

/-- Every retained natural and fraction is bounded by a common
word width determined solely by the scale bits and risk exponent. -/
theorem hierarchy_settings_width (a : ℕ) (s : Shape)
    (he : 1 ≤ s.ell) (hm : s.m ≤ Online.bound s.ell)
    (hleft : s.left ≤ 169 * s.ell)
    (hc : s.count ≤ levelCountBound (Online.bound s.ell) * Online.bound s.ell) :
    (settingsPlan a s).value.Fits (settingsWidthCoeff * (112 * s.ell + Nat.clog 2 (a + 1))) := by
  have h := settingsPlan_width a s
  have hw := Nat.mul_le_mul_left settingsWidthCoeff (hierarchy_inputWidth_le a s he hm hleft hc)
  exact ⟨h.param.mono hw, h.geom.mono hw, h.trial.mono hw⟩

end BlockFlow.Impl.Settings
