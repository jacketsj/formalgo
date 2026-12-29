import BlockFlow.Gen.ForestRouting

/-!
# Restoring exact balance (paper §6 "Exact balance", §8 "Output"), task P9 (mathematics)

Generic digraph form. From flows `f` and slacks `s` that are relatively close to a balanced
center `(f*, s*)` with `f* + s* = u`:
1. `blend_close`: `f̃ = u f/(f + s)` is within `6ξ min(f, s)` of `f*`;
2. `grid_round`: rounding to the grid `2^{-b}` moves a value by at most `2^{-b}`;
3. `route_eq_subtree`: the forest routing of a demand on a forest edge is minus the demand of
   its fundamental cut (hence dyadic for dyadic demands);
4. `exact_balance`: routing the imbalance on a maximum spanning forest with weights `w`
   gives an exactly balanced flow within `(1 + m) ρ w_e` of `f*` on every edge, if the
   pre-balance error is `≤ ρ w_e`.
The algorithms (forest construction, routing) are task G7b.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.Balance

open BlockFlow BlockFlow.Gen.ForestRouting Finset

-- Sketch: `u f/(f+s) − fs = (f (ss − s) − s (fs − f))/(f + s)` using `u = fs + ss`
-- (field_simp; ring). Then |·| ≤ (f·3ξ s + s·3ξ f)/(f + s) = 6ξ f s/(f + s) ≤ 6ξ min f s
-- (`f s/(f+s) ≤ min f s`: divide; both cases).
/-- The blending step of paper §6. -/
theorem blend_close {u f s fs ss ξ : ℝ} (hf : 0 < f) (hs : 0 < s) (hξ : 0 ≤ ξ)
    (hu : fs + ss = u) (hfc : |f - fs| ≤ 3 * ξ * f) (hsc : |s - ss| ≤ 3 * ξ * s) :
    |u * f / (f + s) - fs| ≤ 6 * ξ * min f s := by
  have hsum : 0 < f + s := by positivity
  have h1 : |ss - s| ≤ 3 * ξ * s := by
    rwa [abs_sub_comm]
  have h2 : |fs - f| ≤ 3 * ξ * f := by
    rwa [abs_sub_comm]
  have hnum : |f * ss - s * fs| ≤ 6 * ξ * f * s := by
    have heq : f * ss - s * fs = f * (ss - s) - s * (fs - f) := by ring
    rw [heq]
    calc
      |f * (ss - s) - s * (fs - f)|
          ≤ |f * (ss - s)| + |s * (fs - f)| := abs_sub _ _
      _ = f * |ss - s| + s * |fs - f| := by
            rw [abs_mul, abs_mul, abs_of_pos hf, abs_of_pos hs]
      _ ≤ f * (3 * ξ * s) + s * (3 * ξ * f) := by
            gcongr
      _ = 6 * ξ * f * s := by ring
  have hx : u * f / (f + s) - fs = (f * ss - s * fs) / (f + s) := by
    rw [← hu]
    field_simp [ne_of_gt hsum]
    ring
  rw [hx, abs_div, abs_of_pos hsum]
  have hdiv : |f * ss - s * fs| / (f + s) ≤ (6 * ξ * f * s) / (f + s) := by
    exact div_le_div_of_nonneg_right hnum (le_of_lt hsum)
  refine hdiv.trans ?_
  have hfs_le : f * s / (f + s) ≤ f := by
    rw [div_le_iff₀ hsum]
    nlinarith [mul_pos hf hs]
  have hss_le : f * s / (f + s) ≤ s := by
    rw [div_le_iff₀ hsum]
    nlinarith [mul_pos hf hs]
  have hmin : f * s / (f + s) ≤ min f s := le_min hfs_le hss_le
  have hcoef : 0 ≤ 6 * ξ := by nlinarith
  calc
    (6 * ξ * f * s) / (f + s) = 6 * ξ * (f * s / (f + s)) := by ring
    _ ≤ 6 * ξ * min f s := mul_le_mul_of_nonneg_left hmin hcoef

-- Sketch: `Int.floor_le`, `Int.lt_floor_add_one` on x·2^b, divide by 2^b > 0.
/-- Rounding down to the dyadic grid `2^{-b}`. -/
theorem grid_round (x : ℝ) (b : ℕ) :
    |(⌊x * 2 ^ b⌋ : ℝ) / 2 ^ b - x| ≤ 1 / 2 ^ b := by
  have hb : (0 : ℝ) < 2 ^ b := by positivity
  have hfl : (⌊x * 2 ^ b⌋ : ℝ) ≤ x * 2 ^ b := Int.floor_le (x * 2 ^ b)
  have hfr : x * 2 ^ b < (⌊x * 2 ^ b⌋ : ℝ) + 1 := Int.lt_floor_add_one (x * 2 ^ b)
  have habs : |(⌊x * 2 ^ b⌋ : ℝ) - x * 2 ^ b| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hx : (⌊x * 2 ^ b⌋ : ℝ) / 2 ^ b - x =
      ((⌊x * 2 ^ b⌋ : ℝ) - x * 2 ^ b) / 2 ^ b := by
    field_simp [ne_of_gt hb]
  rw [hx, abs_div, abs_of_pos hb]
  exact div_le_div_of_nonneg_right habs (le_of_lt hb)

variable {n m : ℕ}

-- Sketch: S := fundamentalCut. Σ_{v∈S} inflow x v = Σ_{v∈S} d v (Routes), and the left side
-- is `cutFlow G S x` (`sum_inflow_eq_cutFlow`) = −x f, since x vanishes off F and the only
-- forest edge crossing S is f (tail f ∈ S, head f ∉ S; other forest edges with an endpoint in
-- S have both endpoints in S). This is the computation inside `route_eq_fundamentalCut`
-- (take h := x there and simplify) — reuse it.
/-- Tree sums: the routed value on a forest edge is minus the demand of its fundamental cut. -/
theorem route_eq_subtree {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (G : Digraph n m) {F : Finset (Fin m)} {d : Fin n → 𝕜} {x : Fin m → 𝕜} {f : Fin m}
    (hforest : IsForest G F) (hf : f ∈ F) (hx : Routes G F d x) :
    x f = -∑ v ∈ fundamentalCut G F f, d v := by
  rw [route_eq_fundamentalCut G hforest hf hx hx.2]
  have hcut : cutFlow G (fundamentalCut G F f) x =
      ∑ v ∈ fundamentalCut G F f, d v := by
    rw [← sum_inflow_eq_cutFlow G (fundamentalCut G F f) x, hx.2]
  rw [hcut]

-- Sketch: h := fs − fbar has inflow h = b − inflow fbar = d (inflow linear:
-- `Digraph.inflow_add`, `inflow_smul`), so `G.inflow (fbar + x) = inflow fbar + d = b`.
-- Off the forest x e = 0, so |fbar e + x e − fs e| = |h e| ≤ ρ w e. On a forest edge,
-- |x e| ≤ m ρ w e by `abs_route_le_card` (with w e ≥ 0), so the total is ≤ (1 + m) ρ w e.
-- For edges off the forest the bound ρ w e ≤ (1 + m) ρ w e holds trivially.
/-- **Exact balance** (paper §6): route the imbalance of `fbar` on a maximum spanning forest. -/
theorem exact_balance {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (G : Digraph n m) {w : Fin m → 𝕜} {F : Finset (Fin m)} (hmax : MaxSpanningForest G w F)
    (hw : ∀ e, 0 ≤ w e) {b : Fin n → 𝕜} {fs fbar x : Fin m → 𝕜} {ρ : 𝕜} (hρ : 0 ≤ ρ)
    (hfs : G.inflow fs = b) (hclose : ∀ e, |fs e - fbar e| ≤ ρ * w e)
    (hx : Routes G F (fun v => b v - G.inflow fbar v) x) :
    G.inflow (fun e => fbar e + x e) = b ∧
      ∀ e, |fbar e + x e - fs e| ≤ (1 + m) * ρ * w e := by
  let h : Fin m → 𝕜 := fun e => fs e - fbar e
  have hh : G.inflow h = fun v => b v - G.inflow fbar v := by
    funext v
    have hdecomp : h = fs + (-1 : 𝕜) • fbar := by
      funext e
      simp [h]
      ring
    rw [hdecomp, G.inflow_add, G.inflow_smul, hfs]
    ring
  have hbound : ∀ e, |h e| ≤ ρ * w e := by
    intro e
    exact hclose e
  constructor
  · funext v
    change G.inflow (fbar + x) v = b v
    rw [G.inflow_add]
    have hv := congr_fun hx.2 v
    rw [hv]
    ring
  · intro e
    by_cases heF : e ∈ F
    · have hxle : |x e| ≤ (m : 𝕜) * ρ * w e :=
        abs_route_le_card G hmax heF hρ (hw e) hbound hx hh
      have htri : |fbar e + x e - fs e| = |x e - h e| := by
        congr 1
        dsimp [h]
        ring
      rw [htri]
      have hle := abs_sub (x e) (h e)
      refine hle.trans ?_
      have hsumle : |x e| + |h e| ≤ (m : 𝕜) * ρ * w e + ρ * w e :=
        add_le_add hxle (hbound e)
      refine hsumle.trans (le_of_eq ?_)
      ring
    · have hx0 : x e = 0 := hx.1 e heF
      rw [hx0, add_zero]
      have habs : |fbar e - fs e| ≤ ρ * w e := by
        simpa [abs_sub_comm] using hclose e
      refine habs.trans ?_
      have hm : (0 : 𝕜) ≤ (m : 𝕜) := Nat.cast_nonneg m
      have hc : 0 ≤ ρ * w e := mul_nonneg hρ (hw e)
      have hfac : (1 : 𝕜) ≤ 1 + (m : 𝕜) := by linarith
      calc
        ρ * w e = 1 * (ρ * w e) := by ring
        _ ≤ (1 + (m : 𝕜)) * (ρ * w e) :=
            mul_le_mul_of_nonneg_right hfac hc
        _ = (1 + (m : 𝕜)) * ρ * w e := by ring

end BlockFlow.Ipm.Balance
