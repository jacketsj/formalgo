import BlockFlow.Impl.Settings.Service
import BlockFlow.Impl.Settings.HierarchyWidth

/-!
# All-reply integer counts of the settings service

Only the six opaque scalar fields depend on numerical replies.
The five integer counts are retained from the deterministic public
plan. In a nonempty edge population the bit length is positive; the
actual trial draw guard thus bounds the number of allocated pair
records as well as the number of individual bits.
-/

namespace BlockFlow.Impl.Settings

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Algo BlockFlow.Rbcd
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Sampling

-- Sketch: The positive tolerance is capped by one. The sampling
-- numerator at positive dimension and U ≥ 1 is at least two, so its
-- allowance ratio requires at least one binary digit.
theorem drawBits_pos {U ζ : ℝ} (hU : 1 ≤ U) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (p q L K : ℕ) (hpq : 0 < p + q) :
    0 < drawBits U ζ p q L K := by
  apply scaleBits_pos
  unfold numerator allowance
  have ha : (0 : ℝ) < ζ / (64 * (K + 1)) := by positivity
  rw [le_div_iff₀ ha]
  have ha1 : ζ / (64 * (K + 1)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) K]
  have hpq1 : (1 : ℝ) ≤ (p : ℝ) + q := by exact_mod_cast hpq
  have hl : (2 : ℝ) ≤ (L : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hsq : (1 : ℝ) ≤ (2048 * U) ^ 2 := by
    apply one_le_pow₀
    linarith
  calc
    _ ≤ 2 := by linarith
    _ ≤ 4 * ((L : ℝ) + 2) * (p + q : ℝ) * (2048 * U) ^ 2 := by
      calc
        2 ≤ 4 * (2 : ℝ) * 1 * 1 := by norm_num
        _ ≤ _ := by gcongr

-- Sketch: The scalar plan's response bound and barrier margin
-- have the signs required by accuracy_pos. Apply drawBits_pos
-- to its positive gap target, which is capped at one.
theorem publicSettings_bits_pos (d : PublicPlan) (U : ℝ) (L : ℕ) (η lo hi : ℝ)
    (hU : 1 ≤ U) (hh : 0 < d.h) (hη : 0 < η) (hlo : 0 < lo)
    (hhi : 0 < hi) (hpq : 0 < d.p + d.q) :
    0 < (d.settings U L η lo hi).bits := by
  let Y := 2 * (1 + d.bound (cutoff U))
  let mag := ScalarData.margin U L lo hi
  let ζ := accuracy Y (mag / (2 * d.h)) η (hi * d.h / (mag / 2) ^ 2) L
  have hcut : 0 ≤ cutoff U := by unfold cutoff; positivity
  have hB : 0 ≤ d.bound (cutoff U) := hcut.trans (le_max_left _ _)
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hm : 0 < mag := by unfold mag ScalarData.margin; positivity
  have hz : 0 < ζ := accuracy_pos hY (by positivity) hη (by positivity) (by positivity)
  have hz1 : ζ ≤ 1 := min_le_left _ _
  exact drawBits_pos hU hz hz1 _ _ L _ hpq

-- Sketch: The shape has positive mass and dimension. Its dyadic
-- parameters satisfy their validity contract, giving positive
-- step, tolerance and barrier endpoints.
theorem shapePlan_bits_pos (a : ℕ) (s : Shape) (hm : 0 < s.m) :
    0 < (shapePlan a s).bits := by
  let p := shapeParams a s
  let L := BlockFlow.Approx.Level.levelCountBound (BlockFlow.Impl.Online.bound s.ell)
  let x : RefineShape := ⟨s.m, s.m, s.m, s.count⟩
  have hp := params_valid s.m (169 * s.ell - s.left) s.count (shapeQuality a s) hm
  change p.Valid _ _ _ _ _ _ at hp
  have hh : 0 < p.h := by
    change 0 < step _
    unfold step
    positivity
  have ha : 0 < p.alpha := by change 0 < 4 + 4 * (shapeQuality a s : ℝ); positivity
  have he : 0 < p.ell := by linarith [hp.ell_lo]
  let U := x.dim + 1200 * s.m * p.ell + 9 * s.m * (2 * (L : ℝ) + 1) + 12 * s.m
  let d : PublicPlan := ⟨s.m + (s.m + s.m), s.count + s.m,
    s.m + (s.m + s.m), p.h, p.mu⟩
  have hm1 : (1 : ℝ) ≤ s.m := by exact_mod_cast hm
  have hdim : 0 ≤ x.dim := by unfold RefineShape.dim; positivity
  have hU : 1 ≤ U := by
    unfold U
    have h1 : 0 ≤ 1200 * (s.m : ℝ) * p.ell := by positivity
    have h2 : 0 ≤ 9 * (s.m : ℝ) * (2 * (L : ℝ) + 1) := by positivity
    linarith
  exact publicSettings_bits_pos d U (2 * L + 1) p.eta
    (1 / (p.alpha * p.h)) ((s.m + 1) / (p.alpha * p.h))
    hU hh hp.eta_pos (by positivity) (by positivity) (by change 0 < (s.count + s.m) + (s.m + (s.m + s.m)); omega)

-- Sketch: Replacing opaque scalar answers does not change any
-- of the integer fields retained from the public plan.
theorem dataM_counts {V : Type} (x : SettingsData) :
    (dataM (V := V) x).Ensures (fun d =>
      d.bits = x.trial.bits ∧ d.up = x.trial.up ∧ d.down = x.trial.down ∧
      d.bis = x.trial.bis ∧ d.it = x.trial.K) := by
  unfold dataM
  simp only [Method.ensures_bind, Method.ensures_pure]
  repeat' (apply Method.any_reply; intro _)
  simp

-- Sketch: Each modeled settings record copies the represented
-- trial bit length directly.
theorem model_bits (x : SettingsData) : x.model.bits = x.trial.bits := rfl

-- Sketch: The public model copies the bit length of its public plan.
theorem options_bits (a : ℕ) (s : Shape) : (modelOptions a s).bits = (shapePlan a s).bits := rfl

-- Sketch: Project the deterministic bit field from the plan model.
theorem settingsPlan_bits_eq (a : ℕ) (s : Shape) :
    (settingsPlan a s).value.trial.bits = (shapePlan a s).bits := by
  rw [← model_bits, settingsPlan_model, options_bits]

-- Sketch: The stored counts equal the semantic plan, and its draw
-- bit length is positive at a nonempty population.
theorem settingsM_bits_pos {V : Type} (a : ℕ) (s : Shape) (hm : 0 < s.m) :
    (settingsM (V := V) a s).Ensures (fun d => 0 < d.bits) := by
  unfold settingsM
  let x := (settingsPlan a s).value
  have h : 0 < x.trial.bits := by
    change 0 < (settingsPlan a s).value.trial.bits
    rw [settingsPlan_bits_eq]
    exact shapePlan_bits_pos a s hm
  change (dataM (V := V) x).Ensures _
  exact (dataM_counts (V := V) x).weaken (fun d hd => by rw [hd.1]; exact h)

-- Sketch: The width theorem bounds the actual logarithmic bit length;
-- the same integer field occurs on every reply path.
theorem settingsM_bits_le {V : Type} (a : ℕ) (s : Shape) :
    (settingsM (V := V) a s).Ensures (fun d => d.bits ≤ settingsWidthCoeff * inputWidth a s) := by
  unfold settingsM
  let x := (settingsPlan a s).value
  have h : x.trial.bits ≤ settingsWidthCoeff * inputWidth a s := (settingsPlan_width a s).trial.bits
  change (dataM (V := V) x).Ensures _
  exact (dataM_counts (V := V) x).weaken (fun d hd => by rw [hd.1]; exact h)

end BlockFlow.Impl.Settings
