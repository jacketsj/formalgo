import BlockFlow.Impl.Settings.PrecisionWidth
import BlockFlow.Impl.Settings.Plan

/-!
# Uniform width and structural work of exact settings

Compose the integer-width proofs for each actual parameter and
trial-plan stage. The coefficient is deliberately conservative,
and independent of the cutoff size and solver iteration count.
The word width and the number of exact integer/indexed operations
are both linear in the public shape's binary lengths.
-/

namespace BlockFlow.Impl.Settings
open Engine BlockFlow.Impl.Sampling

set_option maxHeartbeats 1200000 in
-- Retained plan values have nested integer expressions.
/-- The actual trial planner has a common word-width and logarithmic
count envelope in its represented input widths. -/
-- Sketch: Each stage enlarges the common width by a fixed factor.
-- Widen the retained earlier fields when passing to subsequent stages.
theorem trialPlan_width (g : TrialGeometry) (p : ParameterData) (W : ℕ)
    (hW : 20 ≤ W) (hg : g.Fits W) (hp : p.Fits W) :
    (trialPlan g p).value.Fits (655360 * W) := by
  let r := (rangePlan g p).value
  let ζ := (gapPlan g p r).value
  let a := (iterationPlan g p r ζ).value
  have hr : r.Fits (20 * W) := rangePlan_width g p W hW hg hp
  have hz : ζ.Fits (1280 * W) :=
    (gapPlan_width g p r (20 * W) (by omega)
      (hg.mono (by omega)) (hp.mono (by omega)) hr).mono (by omega)
  have ha : a.Fits (40960 * W) :=
    (iterationPlan_width g p r ζ (1280 * W) (by omega)
      (hg.mono (by omega)) (hp.mono (by omega)) (hr.mono (by omega)) hz).mono (by omega)
  have ht := finishTrialPlan_width g p r a (40960 * W) (by omega)
    (hg.mono (by omega)) (hp.mono (by omega)) (hr.mono (by omega)) ha
  have hfinal : (finishTrialPlan g p r a).value.Fits (655360 * W) := ht.mono (by omega)
  simpa only [trialPlan, r, ζ, a] using hfinal

/-- Common magnitude envelope for all retained settings fields,
including the integral stopping count and the logarithmic caps. -/
structure SettingsData.Fits (x : SettingsData) (W : ℕ) : Prop where
  param : x.param.Fits W
  geom : x.geom.Fits W
  trial : x.trial.Fits W

/-- Completely uniform output width coefficient. -/
def settingsWidthCoeff : ℕ := 42000000000

/-- Enlarge the three stored component widths to the common envelope. -/
private theorem settingsFits_of_components (p : ParameterData) (g : TrialGeometry)
    (t : TrialCounts) (W : ℕ) (hp : p.Fits (4000 * W)) (hg : g.Fits (64000 * W))
    (ht : t.Fits (655360 * (64000 * W))) :
    (SettingsData.mk p g t).Fits (settingsWidthCoeff * W) := by
  unfold settingsWidthCoeff
  exact ⟨hp.mono (by omega), hg.mono (by omega), ht.mono (by omega)⟩

set_option maxHeartbeats 1200000 in
-- The proof substitutes the retained exact parameter and geometry values.
/-- On arbitrary shape inputs the actual settings plan's stored
fractions, integers and log counts fit a common linear width. -/
-- Sketch: The quality and dyadic parameter stage has width 4000W,
-- the singleton geometry has width 64000W, and the subsequent
-- trial planner increases it by only the fixed trial coefficient.
theorem settingsPlan_width (a : ℕ) (s : Shape) :
    (settingsPlan a s).value.Fits (settingsWidthCoeff * inputWidth a s) := by
  let W := inputWidth a s
  obtain ⟨hW, he, ha, hm, hc⟩ := inputWidth_bounds a s
  have hEll : NatFits s.ell W := (NatFits.self s.ell).mono he
  let q := (qualityPlan a s.ell).value
  let p := (parameterPlan s.m (169 * s.ell - s.left) s.count q.1).value
  let g := (geometryPlan s.m s.count q.2 p).value
  have hq := qualityPlan_width a s.ell W hW ha hEll
  have hp : p.Fits (4000 * W) := parameterPlan_width s.m (169 * s.ell - s.left)
    s.count q.1 W hW hm hc hq.1 (by omega)
  have hg : g.Fits (64000 * W) :=
    (geometryPlan_width s.m s.count q.2 (4000 * W) p (by omega)
      (hm.mono (by omega)) (hc.mono (by omega)) (hq.2.mono (by omega)) hp).mono (by omega)
  let t := (trialPlan g p).value
  have ht : t.Fits (655360 * (64000 * W)) :=
    trialPlan_width g p (64000 * W) (by omega) hg (hp.mono (by omega))
  have hfinal := settingsFits_of_components p g t W hp hg ht
  simpa only [settingsPlan, p, g, q, W, t] using hfinal

/-- Sum the fixed coefficients of the five logarithmic allowances. -/
private theorem bound_work (t : TrialCounts) (cost ell log W : ℕ)
    (hW : 20 ≤ W) (he : ell ≤ W) (hl : log ≤ 4 * W)
    (ht : t.Fits (settingsWidthCoeff * W))
    (hc : cost ≤ 543 + 169 * ell + 2 * log + 4 * t.up + 6 * t.down +
      2 * t.halves + 2 * t.bits + 2 * t.bis) :
    cost ≤ 1000000000000 * W := by
  have hu := ht.up
  have hd := ht.down
  have hh := ht.halves
  have hb := ht.bits
  have hbis := ht.bis
  unfold settingsWidthCoeff at hu hd hh hb hbis
  omega

set_option maxHeartbeats 1000000 in
-- The work theorem refers to the retained settings structure.
/-- The structural integer computation of the complete settings
is linear in the common public word width, on every shape. -/
-- Sketch: Apply the five count bounds to the actual charged
-- traversal allowance. The conditioning logarithm argument fits
-- four input widths.
theorem settingsPlan_uniform_cost (a : ℕ) (s : Shape) :
    (settingsPlan a s).cost ≤ 1000000000000 * inputWidth a s := by
  let W := inputWidth a s
  let t := (settingsPlan a s).value.trial
  have hs : (settingsPlan a s).value.Fits (settingsWidthCoeff * W) := settingsPlan_width a s
  have ht : t.Fits (settingsWidthCoeff * W) := hs.trial
  obtain ⟨hW, he, _, hm, hc⟩ := inputWidth_bounds a s
  have hlog := (refineLog_arg_width hW hm hc).clog_le
  exact bound_work t (settingsPlan a s).cost s.ell
    (Nat.clog 2 (1 + 1300 * s.m + dim s.m s.count)) W hW he hlog ht (settingsPlan_cost a s)

end BlockFlow.Impl.Settings
