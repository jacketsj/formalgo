import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EllipsoidCuts

open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In the old normalized coordinates, shift the center and scale the two
orthogonal components by their respective semiaxis factors. -/
def cutMap (m : ℕ) (e u : E) : E :=
  let n : ℝ := m
  let t := ⟪u, e⟫_ℝ
  (-(1 / (n + 1)) + n / (n + 1) * t) • e +
    (n / Real.sqrt (n^2 - 1)) • (u - t • e)

theorem central_cut (m : ℕ) (hm : 2 ≤ m) {e u : E}
    (he : ‖e‖ = 1) (hu : ‖u‖ ≤ 1) (hcut : ⟪u, e⟫_ℝ ≤ 0) :
    ∃ v : E, ‖v‖ ≤ 1 ∧ cutMap m e v = u := by
  let n : ℝ := m
  have hn : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hm
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n + 1 := by linarith
  have hd : 0 < n^2 - 1 := by nlinarith
  let s := Real.sqrt (n^2 - 1)
  have hs : 0 < s := Real.sqrt_pos.2 hd
  have hs2 : s^2 = n^2 - 1 := Real.sq_sqrt hd.le
  let t := ⟪u, e⟫_ℝ
  let w := u - t • e
  have hwe : ⟪w, e⟫_ℝ = 0 := by
    simp [w, t, inner_sub_left, real_inner_smul_left, he]
  have hdecomp : t • e + w = u := by
    dsimp [w]
    abel
  have hnorm (a b : ℝ) : ‖a • e + b • w‖ ^ 2 = a^2 + b^2 * ‖w‖^2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm w e, hwe]
    simp [norm_smul, he, mul_pow, sq_abs]
  have hu2 : ‖u‖^2 ≤ 1 := by nlinarith [norm_nonneg u]
  have htw : t^2 + ‖w‖^2 ≤ 1 := by
    have h := hnorm t 1
    simp only [one_smul, hdecomp, one_pow, one_mul] at h
    linarith
  have ht0 : t ≤ 0 := hcut
  have ht1 : -1 ≤ t := by nlinarith [sq_nonneg ‖w‖]
  let a := ((n+1)*t+1)/n
  let b := s/n
  let v := a • e + b • w
  have ha : n*a = (n+1)*t+1 := by
    dsimp [a]
    field_simp
  have hb : n*b = s := by
    dsimp [b]
    field_simp
  have hv2 : n^2 * ‖v‖^2 ≤ n^2 := calc
    n^2 * ‖v‖^2 = (n*a)^2 + (n*b)^2 * ‖w‖^2 := by rw [hnorm]; ring
    _ = ((n+1)*t+1)^2 + (n^2 - 1)*‖w‖^2 := by rw [ha, hb, hs2]
    _ ≤ ((n+1)*t+1)^2 + (n^2 - 1)*(1-t^2) := by
      gcongr
      linarith
    _ = n^2 + 2*(n+1)*(t*(t+1)) := by ring
    _ ≤ n^2 := by
      have hprod : t*(t+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht0 (by linarith)
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*(n+1)) hprod
      linarith
  have hvnorm : ‖v‖ ≤ 1 := by
    have hpos : 0 < n^2 := by positivity
    have hv : ‖v‖^2 ≤ 1 := le_of_mul_le_mul_left (by simpa using hv2) hpos
    nlinarith [norm_nonneg v]
  have hve : ⟪v, e⟫_ℝ = a := by
    simp [v, inner_add_left, real_inner_smul_left, he, hwe]
  have hvperp : v - a • e = b • w := by
    dsimp [v]
    abel
  have halong : -(1/(n+1)) + n/(n+1)*a = t := by
    dsimp [a]
    field_simp
    ring
  have hacross : n/s*b = 1 := by
    dsimp [b]
    field_simp
  refine ⟨v, hvnorm, ?_⟩
  change (-(1/(n+1)) + n/(n+1)*⟪v, e⟫_ℝ) • e +
    (n/s) • (v - ⟪v, e⟫_ℝ • e) = u
  rw [hve, halong, hvperp, smul_smul, hacross, one_smul, hdecomp]

/-- The ellipsoid represented by a chart, such as `u ↦ c + B u`. -/
def region (chart : E → E) : Set E := {x | ∃ u : E, ‖u‖ ≤ 1 ∧ chart u = x}

/-- The part of the old ellipsoid on the retained side of the central cut. -/
def retained (chart : E → E) (e : E) : Set E :=
  {x | ∃ u : E, ‖u‖ ≤ 1 ∧ ⟪u, e⟫_ℝ ≤ 0 ∧ chart u = x}

theorem cut_contains (m : ℕ) (hm : 2 ≤ m) (chart : E → E) {e : E}
    (he : ‖e‖ = 1) :
    retained chart e ⊆ region (chart ∘ cutMap m e) := by
  rintro x ⟨u, hu, hcut, rfl⟩
  obtain ⟨v, hv, heq⟩ := central_cut m hm he hu hcut
  exact ⟨v, hv, congrArg chart heq⟩

/-- For an affine chart the new center and semiaxis map are explicit. -/
theorem affine_cutMap (m : ℕ) (c e u : E) (B : E →ₗ[ℝ] E) :
    c + B (cutMap m e u) =
      (c - (1 / ((m : ℝ) + 1)) • B e) +
      (((m : ℝ) / ((m : ℝ) + 1) * ⟪u, e⟫_ℝ) • B e +
        ((m : ℝ) / Real.sqrt ((m : ℝ)^2 - 1)) • B (u - ⟪u, e⟫_ℝ • e)) := by
  simp only [cutMap, map_add, map_smul, add_smul, neg_smul, map_neg]
  abel

theorem cut_contains_finrank
    (hm : 2 ≤ Module.finrank ℝ E) (chart : E → E) {e : E} (he : ‖e‖ = 1) :
    retained chart e ⊆ region (chart ∘ cutMap (Module.finrank ℝ E) e) :=
  cut_contains _ hm chart he

def iterateCuts (m : ℕ) (chart : E → E) : List E → E → E
  | [] => chart
  | e :: es => iterateCuts m (chart ∘ cutMap m e) es

/-- Each cut must retain the feasible set in the current coordinates. -/
def cutsKeep (m : ℕ) (K : Set E) (chart : E → E) : List E → Prop
  | [] => True
  | e :: es => ‖e‖ = 1 ∧
      (∀ u : E, ‖u‖ ≤ 1 → chart u ∈ K → ⟪u, e⟫_ℝ ≤ 0) ∧
      cutsKeep m K (chart ∘ cutMap m e) es

theorem iterate_contains (m : ℕ) (hm : 2 ≤ m) (K : Set E) (chart : E → E)
    (es : List E) (hinit : K ⊆ region chart) (hkeep : cutsKeep m K chart es) :
    K ⊆ region (iterateCuts m chart es) := by
  induction es generalizing chart with
  | nil => exact hinit
  | cons e es ih =>
    obtain ⟨he, hside, hrest⟩ := hkeep
    apply ih _ _ hrest
    intro x hx
    obtain ⟨u, hu, rfl⟩ := hinit hx
    exact cut_contains m hm chart he ⟨u, hu, hside u hu hx, rfl⟩

end

end EllipsoidCuts
