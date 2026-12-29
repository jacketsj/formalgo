import Mathlib

/-!
# Piecewise-linear regularization `H`, its primitive `Φ` and the Bregman divergence `D`

This module formalizes the scalar regularizer of paper §4 and the estimates of
§5.1 (Lemma 5.1, Eq. (7)) together with the scalar facts used in the proof of
Lemma 5.2. Everything here is coordinatewise: vectors are `Fin d → ℝ` with the
ℓ₁/ℓ₂ norms written out as sums, so no `EuclideanSpace` coercion is involved.

The function `H : ℝ → ℝ` is the odd, continuous, strictly increasing function
determined by `H(2^j − 1) = j` for `j : ℕ` and linear between consecutive
breakpoints, so its slope on `[2^j−1, 2^{j+1}−1]` is `2⁻ʲ`. We also give its
explicit inverse `Hinv`, the scalar primitive `Φ₁(s) = ∫₀ˢ H`, the vector
primitive `Φ(x) = Σᵢ ∫₀^{xᵢ} H`, and the Bregman divergence
`D(x,y) = Φ(x) − Φ(y) − ⟨H(y), x−y⟩`.

Stage `statement`: definitions and theorem statements with `sorry` proofs.
-/

namespace BlockFlow

open scoped BigOperators Topology
open Finset Filter MeasureTheory

noncomputable section

/-- The dyadic level of a nonnegative real: `level t = j` iff `2^j ≤ t + 1 < 2^{j+1}`. -/
private def level (t : ℝ) : ℕ := Nat.floor (Real.logb 2 (t + 1))

/-- `H` on nonnegative reals: `(t + 1)/2^j + j − 1` where `j = level t`. -/
private def Hpos (t : ℝ) : ℝ :=
  (t + 1) / (2 : ℝ) ^ level t + ((level t : ℝ) - 1)

/-- The paper §4 regularizer: odd, piecewise linear, `H(2^j − 1) = j`. -/
def H (t : ℝ) : ℝ := if 0 ≤ t then Hpos t else -Hpos (-t)

/-- `Hinv` on nonnegative reals: `2^j (y + 1 − j) − 1` where `j = ⌊y⌋₊`. -/
private def HinvPos (y : ℝ) : ℝ :=
  (2 : ℝ) ^ Nat.floor y * (y + 1 - (Nat.floor y : ℝ)) - 1

/-- The inverse of `H`. -/
def Hinv (y : ℝ) : ℝ := if 0 ≤ y then HinvPos y else -HinvPos (-y)

/-- The scalar primitive `Φ₁(s) = ∫₀ˢ H`. -/
def Phi1 (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, H t

/-- The ℓ₁ norm on `Fin d → ℝ`, written as a sum. -/
def l1Norm {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, |x i|

/-- The ℓ₂ norm on `Fin d → ℝ`, written as a sum. -/
def l2Norm {d : ℕ} (x : Fin d → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- The dot product on `Fin d → ℝ`, written as a sum. -/
def dot {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ i, x i * y i

/-- The continuous linear functional `v ↦ ⟨y, v⟩` on `Fin d → ℝ`. -/
def dotCLM {d : ℕ} (y : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i, y i • ContinuousLinearMap.proj i

/-- Entrywise `H`. -/
def HVec {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := fun i => H (x i)

/-- Entrywise `Hinv`. -/
def HinvVec {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := fun i => Hinv (x i)

/-- The vector primitive `Φ(x) = Σᵢ ∫₀^{xᵢ} H`. -/
def Phi {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, Phi1 (x i)

/-- The scalar Bregman divergence `D₁(x,y) = Φ₁(x) − Φ₁(y) − H(y)(x−y)`. -/
def D1 (x y : ℝ) : ℝ := Phi1 x - Phi1 y - H y * (x - y)

/-- The vector Bregman divergence `D(x,y) = Φ(x) − Φ(y) − ⟨H(y), x−y⟩`. -/
def D {d : ℕ} (x y : Fin d → ℝ) : ℝ := Phi x - Phi y - dot (HVec y) (x - y)


/-! ## Helper lemmas for the piecewise-linear structure of `H` -/

private lemma level_eq (j : ℕ) {t : ℝ} (hlo : (2 : ℝ) ^ j - 1 ≤ t)
    (hhi : t < (2 : ℝ) ^ (j + 1) - 1) : level t = j := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have ht0 : 0 ≤ t := by linarith
  have hpos : 0 < t + 1 := by linarith
  have hlo' : (2 : ℝ) ^ j ≤ t + 1 := by linarith
  have hhi' : t + 1 < (2 : ℝ) ^ (j + 1) := by linarith
  unfold level
  have hnonneg : 0 ≤ Real.logb 2 (t + 1) :=
    Real.logb_nonneg h2 (by linarith)
  rw [Nat.floor_eq_iff hnonneg]
  constructor
  · have h := (Real.le_logb_iff_rpow_le h2 hpos).mpr (by
      rw [Real.rpow_natCast]
      exact hlo')
    simpa using h
  · have hlog : Real.logb 2 ((2 : ℝ) ^ (j + 1)) = ((j + 1 : ℕ) : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one h2]
      ring
    have hlt := Real.logb_lt_logb h2 hpos hhi'
    rw [hlog] at hlt
    push_cast at hlt
    linarith

private lemma Hpos_zero : Hpos 0 = 0 := by
  unfold Hpos
  have hlevel : level 0 = 0 := by
    unfold level
    norm_num
  rw [hlevel]
  norm_num

private lemma H_eq_affine (j : ℕ) {t : ℝ} (hlo : (2 : ℝ) ^ j - 1 ≤ t)
    (hhi : t ≤ (2 : ℝ) ^ (j + 1) - 1) :
    H t = (t + 1) / (2 : ℝ) ^ j + ((j : ℝ) - 1) := by
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have ht0 : 0 ≤ t := by linarith
  unfold H
  rw [if_pos ht0]
  unfold Hpos
  by_cases heq : t = (2 : ℝ) ^ (j + 1) - 1
  · subst t
    have hpowpos : 0 < (2 : ℝ) ^ (j + 1) := pow_pos (by norm_num) _
    have hlevel : level ((2 : ℝ) ^ (j + 1) - 1) = j + 1 := by
      apply level_eq (j + 1)
      · linarith
      · have h2 : (2 : ℝ) ^ (j + 2) = 2 * (2 : ℝ) ^ (j + 1) := by
          rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
          ring
        linarith
    rw [hlevel]
    have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
    have h2ne' : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    rw [pow_succ]
    push_cast
    field_simp
    ring
  · have ht_lt : t < (2 : ℝ) ^ (j + 1) - 1 := lt_of_le_of_ne hhi heq
    have hlevel : level t = j := level_eq j hlo ht_lt
    rw [hlevel]

private lemma level_bounds {t : ℝ} (ht : 0 ≤ t) :
    (2 : ℝ) ^ level t - 1 ≤ t ∧ t < (2 : ℝ) ^ (level t + 1) - 1 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hpos : 0 < t + 1 := by linarith
  have hnonneg : 0 ≤ Real.logb 2 (t + 1) := Real.logb_nonneg h2 (by linarith)
  have hlo_floor : ((level t : ℕ) : ℝ) ≤ Real.logb 2 (t + 1) := by
    unfold level
    exact Nat.floor_le hnonneg
  have hhi_floor : Real.logb 2 (t + 1) < ((level t : ℕ) : ℝ) + 1 := by
    unfold level
    exact Nat.lt_floor_add_one _
  constructor
  · have := (Real.le_logb_iff_rpow_le h2 hpos).mp hlo_floor
    rw [Real.rpow_natCast] at this
    linarith
  · have := (Real.logb_lt_iff_lt_rpow h2 hpos).mp hhi_floor
    have hcast : ((level t : ℕ) : ℝ) + 1 = ((level t + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Real.rpow_natCast] at this
    linarith

private lemma hasDerivWithinAt_H_right (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt H (((2 : ℝ) ^ level t)⁻¹) (Set.Ici t) t := by
  let j := level t
  have hbounds := level_bounds ht
  have hlo : (2 : ℝ) ^ j - 1 ≤ t := hbounds.1
  have hhi : t < (2 : ℝ) ^ (j + 1) - 1 := hbounds.2
  let g : ℝ → ℝ := fun s => (s + 1) / (2 : ℝ) ^ j + ((j : ℝ) - 1)
  have hg : HasDerivAt g (((2 : ℝ) ^ j)⁻¹) t := by
    have h1 : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have h2 : HasDerivAt (fun s : ℝ => (s + 1) / (2 : ℝ) ^ j) (1 / (2 : ℝ) ^ j) t :=
      h1.div_const _
    have h3 : HasDerivAt (fun s : ℝ => (s + 1) / (2 : ℝ) ^ j + ((j : ℝ) - 1))
        (1 / (2 : ℝ) ^ j) t := h2.add_const _
    convert h3 using 1
    rw [one_div]
  have hr : 0 < ((2 : ℝ) ^ (j + 1) - 1 - t) / 2 := by linarith
  have heq : H =ᶠ[𝓝[Set.Ici t] t] g := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith :
        t < t + ((2 : ℝ) ^ (j + 1) - 1 - t) / 2)), self_mem_nhdsWithin]
      with s hs hst
    have hsu : s ≤ (2 : ℝ) ^ (j + 1) - 1 := by
      have : s < t + ((2 : ℝ) ^ (j + 1) - 1 - t) / 2 := hs
      linarith
    have hsl : (2 : ℝ) ^ j - 1 ≤ s := le_trans hlo hst
    exact H_eq_affine j hsl hsu
  have htg : H t = g t := H_eq_affine j hlo (le_of_lt hhi)
  exact (hg.hasDerivWithinAt).congr_of_eventuallyEq heq htg

/-! ## Basic properties of `H` -/

/-- `H` is odd. -/
theorem H_neg (t : ℝ) : H (-t) = -H t := by
  by_cases ht : t = 0
  · subst t
    have h0 : H 0 = 0 := by
      unfold H
      rw [if_pos (le_refl (0:ℝ))]
      exact Hpos_zero
    rw [neg_zero, h0]
    ring
  · rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hnt : 0 ≤ -t := by linarith
      have ht' : ¬ (0 ≤ t) := by linarith
      unfold H
      rw [if_pos hnt, if_neg ht']
      ring
    · have hnt : ¬ (0 ≤ -t) := by linarith
      have ht' : 0 ≤ t := by linarith
      unfold H
      rw [if_neg hnt, if_pos ht']
      ring

/-- `H 0 = 0`. -/
theorem H_zero : H 0 = 0 := by
  unfold H
  rw [if_pos (le_refl (0:ℝ))]
  exact Hpos_zero

private lemma H_continuousAt_nonneg (x : ℝ) (hx : 0 ≤ x) : ContinuousAt H x := by
  let j := level x
  obtain ⟨hlo, hhi⟩ := level_bounds hx
  change (2 : ℝ) ^ j - 1 ≤ x at hlo
  change x < (2 : ℝ) ^ (j + 1) - 1 at hhi
  let u := (2 : ℝ) ^ j - 1
  let v := (2 : ℝ) ^ (j + 1) - 1
  let g : ℝ → ℝ := fun s => (s + 1) / (2 : ℝ) ^ j + ((j : ℝ) - 1)
  have hg : Continuous g := by
    fun_prop
  have hcont_g : ContinuousAt g x := hg.continuousAt
  have hright : ContinuousWithinAt H (Set.Ici x) x := by
    have heq : H =ᶠ[𝓝[Set.Ici x] x] g := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : x < v)),
        self_mem_nhdsWithin] with s hs hxs
      have hxs' : x ≤ s := hxs
      exact H_eq_affine j (le_trans hlo hxs') (le_of_lt hs)
    have hval : H x = g x := H_eq_affine j hlo (le_of_lt hhi)
    exact hcont_g.continuousWithinAt.congr_of_eventuallyEq heq hval
  have hleft : ContinuousWithinAt H (Set.Iic x) x := by
    by_cases hux : u < x
    · have heq : H =ᶠ[𝓝[Set.Iic x] x] g := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hux),
          self_mem_nhdsWithin] with s hs hxs
        have hxs' : s ≤ x := hxs
        have hs' : u < s := hs
        exact H_eq_affine j (le_of_lt hs')
          (le_trans hxs' (le_of_lt hhi))
      have hval : H x = g x := H_eq_affine j hlo (le_of_lt hhi)
      exact hcont_g.continuousWithinAt.congr_of_eventuallyEq heq hval
    · have hxu : x = u := le_antisymm (not_lt.mp hux) hlo
      by_cases hj : j = 0
      · -- near zero on the left, H is the identity
        have hx0 : x = 0 := by
          rw [hxu]; dsimp [u]; rw [hj]; norm_num
        have heq : H =ᶠ[𝓝[Set.Iic x] x] (fun s : ℝ => s) := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : (-1:ℝ) < x)),
            self_mem_nhdsWithin] with s hs hxs
          have hs_gt : (-1 : ℝ) < s := hs
          have hxs' : s ≤ x := hxs
          have hs0 : s ≤ 0 := by linarith
          have hs' : 0 ≤ -s := by linarith
          have hlt1 : -s < 1 := by linarith
          have h1 : H (-s) = -s := by
            have hh := H_eq_affine 0 (t := -s) (by norm_num; linarith) (by norm_num; linarith)
            simpa using hh
          have h2 := H_neg s
          linarith
        have hval : H x = x := by
          have hh := H_eq_affine 0 (t := x) (by rw [hx0]; norm_num) (by rw [hx0]; norm_num)
          simpa using hh
        exact (continuous_id.continuousAt.continuousWithinAt).congr_of_eventuallyEq heq hval
      · -- previous affine piece
        have hjpos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
        let j' := j - 1
        have hj' : j = j' + 1 := by omega
        let gp : ℝ → ℝ := fun s => (s + 1) / (2 : ℝ) ^ j' + ((j' : ℝ) - 1)
        have hgp : Continuous gp := by fun_prop
        have heq : H =ᶠ[𝓝[Set.Iic x] x] gp := by
          have hprev_lt : (2 : ℝ) ^ j' - 1 < x := by
            rw [hxu]
            dsimp [u, j']
            have hpow : (2 : ℝ) ^ (j - 1) < (2 : ℝ) ^ j := by
              apply pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2)
              omega
            linarith
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hprev_lt),
            self_mem_nhdsWithin] with s hs hxs
          have hs' : (2 : ℝ) ^ j' - 1 < s := hs
          have hxs' : s ≤ x := hxs
          have hsu : s ≤ (2 : ℝ) ^ j - 1 := by
            rw [hxu] at hxs'
            dsimp [u] at hxs'
            exact hxs'
          have hup : (2 : ℝ) ^ (j' + 1) - 1 = (2 : ℝ) ^ j - 1 := by rw [← hj']
          have hsu' : s ≤ (2 : ℝ) ^ (j' + 1) - 1 := by rw [hup]; exact hsu
          exact H_eq_affine j' (le_of_lt hs') hsu'
        have hval : H x = gp x := by
          have hprev_lt : (2 : ℝ) ^ j' - 1 < x := by
            rw [hxu]
            dsimp [u, j']
            have hpow : (2 : ℝ) ^ (j - 1) < (2 : ℝ) ^ j := by
              apply pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2)
              omega
            linarith
          have hup : (2 : ℝ) ^ (j' + 1) - 1 = (2 : ℝ) ^ j - 1 := by rw [← hj']
          have hxle : x ≤ (2 : ℝ) ^ (j' + 1) - 1 := by
            rw [hup, hxu]
          exact H_eq_affine j' (le_of_lt hprev_lt) hxle
        exact (hgp.continuousAt.continuousWithinAt).congr_of_eventuallyEq heq hval
  exact continuousAt_iff_continuous_left_right.2 ⟨hleft, hright⟩

/-- `H` is continuous. -/
theorem H_continuous : Continuous H := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : 0 ≤ x
  · exact H_continuousAt_nonneg x hx
  · have hpos : 0 ≤ -x := by linarith
    have h1 : ContinuousAt (fun s : ℝ => H (-s)) x :=
      ContinuousAt.comp' (H_continuousAt_nonneg (-x) hpos) (continuous_neg.continuousAt)
    have h2 : ContinuousAt (fun s : ℝ => -H (-s)) x := h1.neg
    have hfun : (fun s : ℝ => -H (-s)) = H := by
      funext s
      have := H_neg s
      linarith
    rwa [hfun] at h2

private lemma H_pos_slope_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    H b - H a ≤ b - a := by
  have hcont : ContinuousOn H (Set.Icc a b) := H_continuous.continuousOn
  have hderiv : ∀ x ∈ Set.Ico a b,
      HasDerivWithinAt H (((2 : ℝ) ^ level x)⁻¹) (Set.Ici x) x := by
    intro x hx
    exact hasDerivWithinAt_H_right x (le_trans ha hx.1)
  let B : ℝ → ℝ := fun s => H a + (s - a)
  let B' : ℝ → ℝ := fun _ => (1 : ℝ)
  have hBcont : ContinuousOn B (Set.Icc a b) := by
    dsimp [B]
    exact (continuous_const.add (continuous_id.sub continuous_const)).continuousOn
  have hB' : ∀ x ∈ Set.Ico a b, HasDerivWithinAt B (B' x) (Set.Ici x) x := by
    intro x _
    have hb : HasDerivAt B 1 x := by
      have h1 : HasDerivAt (fun s : ℝ => s + (H a - a)) 1 x :=
        (hasDerivAt_id x).add_const (H a - a)
      have hfun : B = fun s : ℝ => s + (H a - a) := by
        funext s; dsimp [B]; ring
      rw [hfun]
      exact h1
    simpa [B'] using hb.hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico a b, ((2 : ℝ) ^ level x)⁻¹ ≤ B' x := by
    intro x _
    dsimp [B']
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ level x := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    have hpos : 0 < (2 : ℝ) ^ level x := by positivity
    rw [inv_eq_one_div]
    exact (div_le_one hpos).mpr hpow1
  have hres := image_le_of_deriv_right_le_deriv_boundary hcont hderiv
    (B := B) (B' := B') (ha := by dsimp [B]; linarith) hBcont hB' hbound
  have h := hres ⟨hab, le_rfl⟩
  dsimp [B] at h
  linarith

private lemma H_pos_slope_ge (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) / (1 + b) ≤ H b - H a := by
  have hb0 : 0 ≤ b := le_trans ha hab
  have hbpos : 0 < 1 + b := by linarith
  let c : ℝ := (1 + b)⁻¹
  let F : ℝ → ℝ := fun s => c * s - H s
  let B : ℝ → ℝ := fun _ => c * a - H a
  let B' : ℝ → ℝ := fun _ => (0 : ℝ)
  have hcont : ContinuousOn F (Set.Icc a b) := by
    dsimp [F]
    exact ((continuous_const.mul continuous_id).sub H_continuous).continuousOn
  have hderiv : ∀ x ∈ Set.Ico a b, HasDerivWithinAt F (c - ((2 : ℝ) ^ level x)⁻¹)
      (Set.Ici x) x := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans ha hx.1
    have hcx : HasDerivWithinAt (fun s : ℝ => c * s) c (Set.Ici x) x := by
      simpa using ((hasDerivAt_id x).const_mul c).hasDerivWithinAt
    have hH := hasDerivWithinAt_H_right x hx0
    exact hcx.sub hH
  have hBcont : ContinuousOn B (Set.Icc a b) := continuousOn_const
  have hB' : ∀ x ∈ Set.Ico a b, HasDerivWithinAt B (B' x) (Set.Ici x) x := by
    intro x _
    have hb : HasDerivAt B 0 x := by
      dsimp [B]
      exact hasDerivAt_const (x := x) (c * a - H a)
    simpa [B'] using hb.hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico a b, c - ((2 : ℝ) ^ level x)⁻¹ ≤ B' x := by
    intro x hx
    dsimp [B']
    have hx0 : 0 ≤ x := le_trans ha hx.1
    have hxb : x ≤ b := le_of_lt hx.2
    have hbounds := level_bounds hx0
    have hpow_le : (2 : ℝ) ^ level x ≤ 1 + b := by
      have : (2 : ℝ) ^ level x - 1 ≤ x := hbounds.1
      linarith
    have hpow_pos : 0 < (2 : ℝ) ^ level x := by positivity
    have hc_le : c ≤ ((2 : ℝ) ^ level x)⁻¹ := by
      dsimp [c]
      exact (inv_le_inv₀ hbpos hpow_pos).mpr hpow_le
    linarith
  have hres := image_le_of_deriv_right_le_deriv_boundary hcont hderiv
    (B := B) (B' := B') (ha := by dsimp [B, F]; exact le_rfl) hBcont hB' hbound
  have h := hres ⟨hab, le_rfl⟩
  dsimp [B, F, c] at h
  have : H b - H a ≥ (1 + b)⁻¹ * (b - a) := by linarith
  calc
    (b - a) / (1 + b) = (1 + b)⁻¹ * (b - a) := by
      rw [div_eq_inv_mul, mul_comm]
    _ ≤ H b - H a := this

/-- `H` is strictly increasing. -/
theorem H_strictMono : StrictMono H := by
  intro x y hxy
  have h0 : H 0 = 0 := by
    unfold H; rw [if_pos (le_refl (0:ℝ))]; exact Hpos_zero
  by_cases hxn : x < 0
  · by_cases hyn : y < 0
    · have hpos := H_pos_slope_ge (-y) (-x) (by linarith) (by linarith)
      have hdiff : 0 < ((-x) - (-y)) / (1 + (-x)) := by
        apply div_pos (by linarith); linarith
      have hltH : H (-y) < H (-x) := by linarith
      have hx' := H_neg x
      have hy' := H_neg y
      linarith
    · have hy0 : 0 ≤ y := le_of_not_gt hyn
      have hposx := H_pos_slope_ge 0 (-x) (le_refl 0) (by linarith)
      have hdiffx : 0 < ((-x) - 0) / (1 + (-x)) := by
        apply div_pos (by linarith); linarith
      have hxneg : H x < 0 := by
        have hHx : 0 < H (-x) := by linarith
        have hx' := H_neg x
        linarith
      have hynonneg : 0 ≤ H y := by
        rcases eq_or_lt_of_le hy0 with hy_eq | hy_gt
        · rw [← hy_eq, h0]
        · have hp := H_pos_slope_ge 0 y (le_refl 0) (le_of_lt hy_gt)
          have hdiff : 0 < (y - 0) / (1 + y) := by
            apply div_pos (by linarith); linarith
          linarith
      linarith
  · have hx0 : 0 ≤ x := le_of_not_gt hxn
    have hpos := H_pos_slope_ge x y hx0 (le_of_lt hxy)
    have hdiff : 0 < (y - x) / (1 + y) := by
      apply div_pos (by linarith) (by linarith)
    linarith

private lemma H_HinvPos (y : ℝ) (hy : 0 ≤ y) : H (HinvPos y) = y := by
  let j : ℕ := Nat.floor y
  have hjlo : (j : ℝ) ≤ y := by
    dsimp [j]
    exact Nat.floor_le hy
  have hjhi : y < (j : ℝ) + 1 := by
    dsimp [j]
    exact Nat.lt_floor_add_one y
  have h2pow : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) _
  let r : ℝ := y - j
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hx_eq : HinvPos y = (2 : ℝ) ^ j * (r + 1) - 1 := by
    dsimp [HinvPos, r]
    ring
  have hlo : (2 : ℝ) ^ j - 1 ≤ HinvPos y := by
    rw [hx_eq]
    nlinarith
  have hhi : HinvPos y < (2 : ℝ) ^ (j + 1) - 1 := by
    rw [hx_eq]
    have hpow : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
      rw [pow_succ]; ring
    rw [hpow]
    nlinarith
  have h := H_eq_affine j hlo (le_of_lt hhi)
  rw [h, hx_eq]
  have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp
  dsimp [r]
  ring

/-- `H` is surjective, so `Hinv` is a genuine two-sided inverse. -/
theorem H_surjective : Function.Surjective H := by
  intro y
  by_cases hy : 0 ≤ y
  · refine ⟨HinvPos y, ?_⟩
    exact H_HinvPos y hy
  · have hy' : 0 ≤ -y := by linarith
    refine ⟨-HinvPos (-y), ?_⟩
    have hpos := H_HinvPos (-y) hy'
    have hneg := H_neg (HinvPos (-y))
    rw [hneg, hpos]
    ring

/-- `H(2^j − 1) = j` for `j : ℕ` (paper §4). -/
theorem H_on_powers (j : ℕ) : H ((2 : ℝ) ^ j - 1) = (j : ℝ) := by
  have hpowpos : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) _
  have h2 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
    rw [pow_succ]; ring
  have h := H_eq_affine j (le_refl ((2 : ℝ) ^ j - 1)) (by linarith)
  rw [h]
  have hne : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp
  ring

/-- `|H t| ≤ |t|` (paper Lemma 5.2: "Since |H(t)| ≤ |t|"). -/
theorem abs_H_le_abs (t : ℝ) : |H t| ≤ |t| := by
  have h0 : H 0 = 0 := by
    unfold H; rw [if_pos (le_refl (0:ℝ))]; exact Hpos_zero
  by_cases ht : 0 ≤ t
  · have hle := H_pos_slope_le 0 t (le_refl 0) ht
    have hnonneg : 0 ≤ H t := by
      rcases eq_or_lt_of_le ht with rfl | htpos
      · rw [h0]
      · have hp := H_pos_slope_ge 0 t (le_refl 0) (le_of_lt htpos)
        have hdiff : 0 < (t - 0) / (1 + t) := by
          apply div_pos; linarith; linarith
        linarith
    rw [abs_of_nonneg ht, abs_of_nonneg hnonneg]
    linarith
  · have ht' : 0 ≤ -t := by linarith
    have hle := H_pos_slope_le 0 (-t) (le_refl 0) ht'
    have hnonneg : 0 ≤ H (-t) := by
      rcases eq_or_lt_of_le ht' with hneg0 | htpos
      · rw [← hneg0, h0]
      · have hp := H_pos_slope_ge 0 (-t) (le_refl 0) (le_of_lt htpos)
        have hdiff : 0 < ((-t) - 0) / (1 + (-t)) := by
          apply div_pos; linarith; linarith
        linarith
    have hneg := H_neg t
    rw [abs_of_nonpos (le_of_not_ge ht), abs_of_nonpos (by linarith : H t ≤ 0)]
    linarith

/-- `H` is nonnegative on nonnegative inputs. -/
theorem H_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ H t := by
  have hb := level_bounds ht
  have h := H_eq_affine (level t) hb.1 (le_of_lt hb.2)
  rw [h]
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ level t := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hpowpos : 0 < (2 : ℝ) ^ level t := by positivity
  have hq : (1 : ℝ) ≤ (t + 1) / (2 : ℝ) ^ level t := by
    rw [le_div_iff₀ hpowpos]
    linarith
  have hj : (0 : ℝ) ≤ ((level t : ℕ) : ℝ) - 1 ∨ level t = 0 := by
    by_cases h0 : level t = 0
    · right; exact h0
    · left
      have : 1 ≤ level t := Nat.one_le_iff_ne_zero.mpr h0
      have : (1 : ℝ) ≤ level t := by exact_mod_cast this
      linarith
  rcases hj with hj | hj
  · linarith
  · rw [hj]; norm_num; linarith

/-- `H` is nonpositive on nonpositive inputs. -/
theorem H_nonpos_of_nonpos {t : ℝ} (ht : t ≤ 0) : H t ≤ 0 := by
  have h := H_neg t
  have h1 : 0 ≤ H (-t) := H_nonneg_of_nonneg (by linarith)
  linarith

/-- The slope of `H` is `2⁻ʲ` on the interior of `[2^j − 1, 2^{j+1} − 1]` (paper §4). -/
theorem hasDerivAt_H (j : ℕ) {t : ℝ} (htl : (2 : ℝ) ^ j - 1 < t)
    (htu : t < (2 : ℝ) ^ (j + 1) - 1) :
    HasDerivAt H (((2 : ℝ) ^ j)⁻¹) t := by
  let g : ℝ → ℝ := fun s => (s + 1) / (2 : ℝ) ^ j + ((j : ℝ) - 1)
  have hg : HasDerivAt g (((2 : ℝ) ^ j)⁻¹) t := by
    have h1 : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have h2 : HasDerivAt (fun s : ℝ => (s + 1) / (2 : ℝ) ^ j) (1 / (2 : ℝ) ^ j) t :=
      h1.div_const _
    have h3 : HasDerivAt (fun s : ℝ => (s + 1) / (2 : ℝ) ^ j + ((j : ℝ) - 1))
        (1 / (2 : ℝ) ^ j) t := h2.add_const _
    convert h3 using 1
    rw [one_div]
  have heq : H =ᶠ[𝓝 t] g := by
    have hmem : Set.Ioo ((2 : ℝ) ^ j - 1) ((2 : ℝ) ^ (j + 1) - 1) ∈ 𝓝 t :=
      Ioo_mem_nhds htl htu
    filter_upwards [hmem] with s hs
    exact H_eq_affine j (le_of_lt hs.1) (le_of_lt hs.2)
  exact hg.congr_of_eventuallyEq heq

/-! ## The inverse `Hinv` -/

/-- `Hinv` is a left inverse of `H`. -/
theorem H_Hinv (y : ℝ) : H (Hinv y) = y := by
  by_cases hy : 0 ≤ y
  · unfold Hinv
    rw [if_pos hy]
    exact H_HinvPos y hy
  · have hy' : 0 ≤ -y := by linarith
    unfold Hinv
    rw [if_neg hy]
    have hpos := H_HinvPos (-y) hy'
    have hneg := H_neg (HinvPos (-y))
    rw [hneg, hpos]
    ring

/-- `Hinv` is a right inverse of `H`. -/
theorem Hinv_H (x : ℝ) : Hinv (H x) = x := by
  apply H_strictMono.injective
  rw [H_Hinv]

/-- `Hinv` is strictly increasing. -/
theorem Hinv_strictMono : StrictMono Hinv := by
  intro a b hab
  have h : H (Hinv a) < H (Hinv b) := by
    rw [H_Hinv, H_Hinv]
    exact hab
  exact (H_strictMono.lt_iff_lt).mp h

/-- `Hinv` is continuous. -/
theorem Hinv_continuous : Continuous Hinv := by
  have hsurj : Function.Surjective Hinv := fun x => ⟨H x, Hinv_H x⟩
  have himg : Hinv '' (Set.univ : Set ℝ) = Set.univ := by
    ext z
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨x, hx⟩ := hsurj z
      exact ⟨x, trivial, hx⟩
  rw [continuous_iff_continuousAt]
  intro y
  exact (Hinv_strictMono.strictMonoOn Set.univ).continuousAt_of_image_mem_nhds
    (by simp) (by rw [himg]; exact univ_mem)

/-! ## `Φ`, its convexity and gradient -/

/-- `Φ₁' = H` (fundamental theorem of calculus). -/
theorem Phi1_deriv (s : ℝ) : HasDerivAt Phi1 (H s) s := by
  unfold Phi1
  exact intervalIntegral.integral_hasDerivAt_right
    (H_continuous.intervalIntegrable 0 s)
    H_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    H_continuous.continuousAt

/-- `Φ₁` is convex. -/
theorem Phi1_convex : ConvexOn ℝ (Set.univ : Set ℝ) Phi1 := by
  have hdiff : Differentiable ℝ Phi1 := fun s => (Phi1_deriv s).differentiableAt
  apply Monotone.convexOn_univ_of_deriv hdiff
  intro x y hxy
  rw [(Phi1_deriv x).deriv, (Phi1_deriv y).deriv]
  exact H_strictMono.monotone hxy

/-- `Φ` is convex. -/
theorem Phi_convex {d : ℕ} : ConvexOn ℝ (Set.univ : Set (Fin d → ℝ)) Phi := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [Phi]
  have hcoord : ∀ i : Fin d,
      Phi1 ((a • x + b • y) i) ≤ a * Phi1 (x i) + b * Phi1 (y i) := by
    intro i
    have h := Phi1_convex.2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
  calc
    ∑ i, Phi1 ((a • x + b • y) i) ≤ ∑ i, (a * Phi1 (x i) + b * Phi1 (y i)) :=
      Finset.sum_le_sum fun i _ => hcoord i
    _ = a * (∑ i, Phi1 (x i)) + b * (∑ i, Phi1 (y i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- The gradient of `Φ` is `H` entrywise: the Fréchet derivative of `Φ` at `x` is the
linear functional `v ↦ ⟨H(x), v⟩`. -/
theorem HasGradientAt_Phi {d : ℕ} (x : Fin d → ℝ) :
    HasFDerivAt (Phi : (Fin d → ℝ) → ℝ) (dotCLM (HVec x)) x := by
  have hterm : ∀ i : Fin d, HasFDerivAt (fun y : Fin d → ℝ => Phi1 (y i))
      (H (x i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)) x := by
    intro i
    have hproj : HasFDerivAt (fun y : Fin d → ℝ => y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt
    have hcomp := (Phi1_deriv (x i)).comp_hasFDerivAt x hproj
    simpa [Function.comp_def] using hcomp
  have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin d)))
    (A := fun i y => Phi1 (y i))
    (A' := fun i => H (x i) • (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin d => ℝ) i)) (x := x) (fun i _ => hterm i)
  have hsum_eq : (∑ i, (fun y : Fin d → ℝ => Phi1 (y i))) = Phi := by
    funext y
    simp [Phi, Finset.sum_apply]
  rw [hsum_eq] at hsum
  simpa [dotCLM, HVec] using hsum

/-- Coordinatewise derivative form of `∇Φ = H`: differentiating `Φ` in coordinate `i` gives
`H(x i)`. -/
theorem deriv_Phi_coord {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun s : ℝ => Phi (Function.update x i s)) (H (x i)) (x i) := by
  have hfun : (fun s : ℝ => Phi (Function.update x i s)) =
      (fun s : ℝ => Phi1 s + ∑ j ∈ Finset.univ.erase i, Phi1 (x j)) := by
    funext s
    unfold Phi
    rw [← Finset.add_sum_erase Finset.univ
      (fun j => Phi1 (Function.update x i s j)) (Finset.mem_univ i)]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [Function.update_of_ne hji]
  rw [hfun]
  simpa using (Phi1_deriv (x i)).add_const (∑ j ∈ Finset.univ.erase i, Phi1 (x j))

private lemma H_sub_le {a b : ℝ} (hab : a ≤ b) : H b - H a ≤ b - a := by
  have h0 : H 0 = 0 := by
    unfold H; rw [if_pos (le_refl (0:ℝ))]; exact Hpos_zero
  by_cases ha : 0 ≤ a
  · exact H_pos_slope_le a b ha hab
  · have haneg : a < 0 := lt_of_not_ge ha
    by_cases hb : 0 ≤ b
    · have h1 : H b ≤ b := by
        have h := H_pos_slope_le 0 b (le_refl 0) hb
        linarith
      have h2 : H (-a) ≤ -a := by
        have h := H_pos_slope_le 0 (-a) (le_refl 0) (by linarith)
        linarith
      have hneg := H_neg a
      linarith
    · have hbneg : b < 0 := lt_of_not_ge hb
      have h := H_pos_slope_le (-b) (-a) (by linarith) (by linarith)
      have h1 := H_neg a
      have h2 := H_neg b
      linarith

private lemma H_sub_ge_div {a b M : ℝ} (hab : a ≤ b) (haM : |a| ≤ M) (hbM : |b| ≤ M) :
    (b - a) / (1 + M) ≤ H b - H a := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg a) haM
  have h0 : H 0 = 0 := by
    unfold H; rw [if_pos (le_refl (0:ℝ))]; exact Hpos_zero
  by_cases ha : 0 ≤ a
  · have hb0 : 0 ≤ b := le_trans ha hab
    have hbM' : b ≤ M := by
      have := hbM
      rwa [abs_of_nonneg hb0] at this
    have h1 := H_pos_slope_ge a b ha hab
    have hden1 : 0 < 1 + b := by linarith
    have hden2 : 0 < 1 + M := by linarith
    have hnum : 0 ≤ b - a := by linarith
    have hdiv : (b - a) / (1 + M) ≤ (b - a) / (1 + b) := by
      rw [div_le_div_iff₀ hden2 hden1]
      nlinarith
    linarith
  · have haneg : a < 0 := lt_of_not_ge ha
    by_cases hb : 0 ≤ b
    · have hbM' : b ≤ M := by
        have := hbM
        rwa [abs_of_nonneg hb] at this
      have hmaM : -a ≤ M := by
        have := haM
        rwa [abs_of_neg haneg] at this
      have hb_lb := H_pos_slope_ge 0 b (le_refl 0) hb
      have ha_lb := H_pos_slope_ge 0 (-a) (le_refl 0) (by linarith)
      rw [h0] at hb_lb ha_lb
      have hb_lb' : b / (1 + b) ≤ H b := by simpa using hb_lb
      have ha_lb' : (-a) / (1 + (-a)) ≤ H (-a) := by simpa using ha_lb
      have hden1 : 0 < 1 + b := by linarith
      have hden2 : 0 < 1 + (-a) := by linarith
      have hdenM : 0 < 1 + M := by linarith
      have hHb : b / (1 + M) ≤ H b := by
        have hdiv : b / (1 + M) ≤ b / (1 + b) := by
          rw [div_le_div_iff₀ hdenM hden1]
          nlinarith
        linarith
      have hHa : (-a) / (1 + M) ≤ H (-a) := by
        have hdiv : (-a) / (1 + M) ≤ (-a) / (1 + (-a)) := by
          rw [div_le_div_iff₀ hdenM hden2]
          nlinarith
        linarith
      have hneg := H_neg a
      have hsum : (b - a) / (1 + M) = b / (1 + M) + (-a) / (1 + M) := by
        field_simp
        ring
      linarith
    · have hbneg : b < 0 := lt_of_not_ge hb
      have h1 := H_pos_slope_ge (-b) (-a) (by linarith) (by linarith)
      have hmaM' : -a ≤ M := by
        have := haM
        rwa [abs_of_neg haneg] at this
      have hden1 : 0 < 1 + (-a) := by linarith
      have hdenM : 0 < 1 + M := by linarith
      have hnum : 0 ≤ b - a := by linarith
      have hdiv : (b - a) / (1 + M) ≤ (b - a) / (1 + (-a)) := by
        rw [div_le_div_iff₀ hdenM hden1]
        nlinarith
      have h1' : ((-a) - (-b)) / (1 + (-a)) = (b - a) / (1 + (-a)) := by ring
      rw [h1'] at h1
      have hneg1 := H_neg a
      have hneg2 := H_neg b
      linarith

private lemma D1_eq_sum_zero {d : ℕ} (x y : Fin d → ℝ) :
    D x y = ∑ i, D1 (x i) (y i) := by
  unfold D Phi dot HVec D1
  calc
    (∑ i, Phi1 (x i)) - (∑ i, Phi1 (y i)) - (∑ i, H (y i) * (x i - y i))
        = ∑ i, (Phi1 (x i) - Phi1 (y i) - H (y i) * (x i - y i)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]

private lemma abs_le_l2Norm {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    |x i| ≤ l2Norm x := by
  have hsq_le : (|x i|) ^ 2 ≤ ∑ j, x j ^ 2 := by
    rw [sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  unfold l2Norm
  exact Real.le_sqrt_of_sq_le hsq_le

/-! ## Bregman divergence -/

private lemma Phi1_even_aux (s : ℝ) : Phi1 (-s) = Phi1 s := by
  unfold Phi1
  have h1 : (∫ x in (0 : ℝ)..s, H (-x)) = ∫ x in -s..0, H x := by
    simpa using intervalIntegral.integral_comp_neg (f := H) (a := (0 : ℝ)) (b := s)
  have h2 : (∫ x in (0 : ℝ)..s, H (-x)) = -∫ x in (0 : ℝ)..s, H x := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [H_neg]
  have h3 : (∫ x in -s..0, H x) = -∫ x in (0 : ℝ)..-s, H x := by
    rw [intervalIntegral.integral_symm]
  linarith

private lemma integral_linear (a b c d : ℝ) :
    ∫ t in a..b, (c * t + d) = (b - a) * (c * (a + b) / 2 + d) := by
  let F : ℝ → ℝ := fun t => c * t ^ 2 / 2 + d * t
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (c * x + d) x := by
    intro x _
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      have h := hasDerivAt_pow (𝕜 := ℝ) 2 x
      norm_num at h
      exact h
    have hlin : HasDerivAt (fun t : ℝ => c * t ^ 2 / 2 + d * t)
        (c * (2 * x) / 2 + d * 1) x :=
      (((hsq.const_mul c).div_const 2).add ((hasDerivAt_id x).const_mul d))
    have hval : c * (2 * x) / 2 + d * 1 = c * x + d := by ring
    rw [hval] at hlin
    exact hlin
  have hint : IntervalIntegrable (fun t : ℝ => c * t + d) volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF : F b - F a = (b - a) * (c * (a + b) / 2 + d) := by
    dsimp [F]
    ring
  rw [hF] at h
  simpa using h

/-- Helper: the Bregman divergence as an interval integral. -/
-- Sketch: Phi1 x - Phi1 y = ∫ t in y..x, H t (`intervalIntegral.integral_interval_sub_left`
-- with integrability from H_continuous); H y * (x - y) = ∫ t in y..x, H y
-- (`intervalIntegral.integral_const`); combine with `intervalIntegral.integral_sub`.
theorem D1_eq_integral (x y : ℝ) : D1 x y = ∫ t in y..x, (H t - H y) := by
  unfold D1 Phi1
  have hintx : IntervalIntegrable H volume 0 x := H_continuous.intervalIntegrable 0 x
  have hinty : IntervalIntegrable H volume 0 y := H_continuous.intervalIntegrable 0 y
  rw [intervalIntegral.integral_interval_sub_left hintx hinty]
  rw [show H y * (x - y) = ∫ _ in y..x, H y by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring]
  rw [← intervalIntegral.integral_sub (H_continuous.intervalIntegrable y x)
    intervalIntegrable_const]

/-- The scalar Bregman divergence is nonnegative. -/
-- Sketch: D1_eq_integral. If y ≤ x: integrand ≥ 0 on [y,x] by monotonicity (H_strictMono.monotone), `intervalIntegral.integral_nonneg`. If x < y: `intervalIntegral.integral_symm` and integrand ≤ 0 on [x,y].
theorem D1_nonneg (x y : ℝ) : 0 ≤ D1 x y := by
  rw [D1_eq_integral]
  by_cases hxy : y ≤ x
  · apply intervalIntegral.integral_nonneg hxy
    intro t ht
    have hle : H y ≤ H t := H_strictMono.monotone ht.1
    linarith
  · have hxy' : x ≤ y := le_of_not_ge hxy
    rw [intervalIntegral.integral_symm]
    have hnn : 0 ≤ ∫ t in x..y, (H y - H t) := by
      apply intervalIntegral.integral_nonneg hxy'
      intro t ht
      have hle : H t ≤ H y := H_strictMono.monotone ht.2
      linarith
    have hneg : (∫ t in x..y, (H y - H t)) = -∫ t in x..y, (H t - H y) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _
      ring
    linarith

/-- The vector Bregman divergence is nonnegative. -/
-- Sketch: D x y = Σ i, D1 (x i) (y i) (unfold D Phi dot HVec; `Finset.sum_sub_distrib`, `Finset.mul_sum`), then `Finset.sum_nonneg` with D1_nonneg.
theorem D_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ D x y := by
  rw [D1_eq_sum_zero]
  exact Finset.sum_nonneg fun i _ => D1_nonneg (x i) (y i)

/-- Eq. (7), scalar lower bound: `D₁(x,y) ≥ (x−y)²/(2(1+max|x||y|))`. -/
-- Sketch: D1_eq_integral; for t between y and x, |t| ≤ M := max |x| |y| and H_sub_ge_div gives |H t - H y| ≥ |t - y|/(1+M) with the right sign; integrate: ∫ y..x (t - y)/(1+M) = (x-y)^2/(2(1+M)) (`integral_sub`, `integral_id`, `integral_const`). Treat x < y by symmetry (`integral_symm`).
theorem D1_lower (x y : ℝ) :
    (x - y) ^ 2 / (2 * (1 + max |x| |y|)) ≤ D1 x y := by
  rw [D1_eq_integral]
  set M : ℝ := max |x| |y|
  have hM0 : 0 ≤ M := le_trans (abs_nonneg x) (le_max_left _ _)
  have hden : 0 < 2 * (1 + M) := by linarith
  have habs : ∀ {u : ℝ}, |u| ≤ M → |x| ≤ M := fun _ => le_max_left _ _
  have htM_of : ∀ {t : ℝ}, (y ≤ t ∧ t ≤ x) ∨ (x ≤ t ∧ t ≤ y) → |t| ≤ M := by
    intro t ht
    rw [abs_le]
    constructor
    · have hx := (abs_le.mp (le_max_left |x| |y|)).1
      have hy := (abs_le.mp (le_max_right |x| |y|)).1
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    · have hx := (abs_le.mp (le_max_left |x| |y|)).2
      have hy := (abs_le.mp (le_max_right |x| |y|)).2
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  by_cases hxy : y ≤ x
  · have hbound : ∀ t ∈ Set.Icc y x, (t - y) / (1 + M) ≤ H t - H y := by
      intro t ht
      have htM : |t| ≤ M := htM_of (Or.inl ht)
      have hyM : |y| ≤ M := le_max_right _ _
      have := H_sub_ge_div ht.1 hyM htM
      linarith
    have hint1 : IntervalIntegrable (fun t => (t - y) / (1 + M)) volume y x := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hint2 : IntervalIntegrable (fun t => H t - H y) volume y x :=
      (H_continuous.sub continuous_const).intervalIntegrable y x
    have hle := intervalIntegral.integral_mono_on hxy hint1 hint2 hbound
    have hcalc : ∫ t in y..x, (t - y) / (1 + M) = (x - y) ^ 2 / (2 * (1 + M)) := by
      have hrew : (fun t : ℝ => (t - y) / (1 + M)) =
          fun t => (1 + M)⁻¹ * ((1 : ℝ) * t + (-y)) := by
        funext t; field_simp; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_linear]
      field_simp
      ring
    linarith
  · have hxy' : x ≤ y := le_of_not_ge hxy
    rw [intervalIntegral.integral_symm]
    have hbound : ∀ t ∈ Set.Icc x y, (y - t) / (1 + M) ≤ H y - H t := by
      intro t ht
      have htM : |t| ≤ M := htM_of (Or.inr ht)
      have hyM : |y| ≤ M := le_max_right _ _
      have := H_sub_ge_div ht.2 htM hyM
      linarith
    have hint1 : IntervalIntegrable (fun t => (y - t) / (1 + M)) volume x y := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hint2 : IntervalIntegrable (fun t => H y - H t) volume x y :=
      (continuous_const.sub H_continuous).intervalIntegrable x y
    have hle := intervalIntegral.integral_mono_on hxy' hint1 hint2 hbound
    have hcalc : ∫ t in x..y, (y - t) / (1 + M) = (x - y) ^ 2 / (2 * (1 + M)) := by
      have hrew : (fun t : ℝ => (y - t) / (1 + M)) =
          fun t => (1 + M)⁻¹ * ((-1) * t + y) := by
        funext t; field_simp; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_linear]
      field_simp
      ring
    have hneg : (∫ t in x..y, (H y - H t)) = -∫ t in x..y, (H t - H y) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _
      ring
    linarith

/-- `D₁(x,y) ≤ (x−y)²/2` (paper Lemma 5.1: "D(x,y) ≤ ‖x−y‖₂²/2"). -/
-- Sketch: D1_eq_integral + H_sub_le: 0 ≤ H t - H y ≤ t - y for y ≤ t ≤ x; integrate to (x-y)^2/2. Symmetric case similarly.
theorem D1_upper (x y : ℝ) : D1 x y ≤ (x - y) ^ 2 / 2 := by
  rw [D1_eq_integral]
  by_cases hxy : y ≤ x
  · have hbound : ∀ t ∈ Set.Icc y x, H t - H y ≤ t - y := by
      intro t ht
      have := H_sub_le ht.1
      linarith
    have hint : IntervalIntegrable (fun t => H t - H y) volume y x :=
      (H_continuous.sub continuous_const).intervalIntegrable y x
    have hconst : IntervalIntegrable (fun t : ℝ => t - y) volume y x :=
      (continuous_id.sub continuous_const).intervalIntegrable y x
    have hle : ∫ t in y..x, (H t - H y) ≤ ∫ t in y..x, (t - y) :=
      intervalIntegral.integral_mono_on hxy hint hconst hbound
    have hcalc : ∫ t in y..x, (t - y) = (x - y) ^ 2 / 2 := by
      rw [show (fun t : ℝ => t - y) = fun t => (1 : ℝ) * t + (-y) by funext t; ring]
      rw [integral_linear]
      ring
    linarith
  · have hxy' : x ≤ y := le_of_not_ge hxy
    rw [intervalIntegral.integral_symm]
    have hbound : ∀ t ∈ Set.Icc x y, H y - H t ≤ y - t := by
      intro t ht
      have := H_sub_le ht.2
      linarith
    have hint : IntervalIntegrable (fun t => H y - H t) volume x y :=
      (continuous_const.sub H_continuous).intervalIntegrable x y
    have hconst : IntervalIntegrable (fun t : ℝ => y - t) volume x y :=
      (continuous_const.sub continuous_id).intervalIntegrable x y
    have hle : ∫ t in x..y, (H y - H t) ≤ ∫ t in x..y, (y - t) :=
      intervalIntegral.integral_mono_on hxy' hint hconst hbound
    have hcalc : ∫ t in x..y, (y - t) = (x - y) ^ 2 / 2 := by
      rw [show (fun t : ℝ => y - t) = fun t => (-1) * t + y by funext t; ring]
      rw [integral_linear]
      ring
    have hneg : (∫ t in x..y, (H y - H t)) = -∫ t in x..y, (H t - H y) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _
      ring
    linarith

/-- Eq. (7), vector lower bound: `D(x,y) ≥ ‖x−y‖₂²/(2(1+max‖x‖₂‖y‖₂))`. -/
-- Sketch: Write D as Σ D1 (see D_nonneg). Per coordinate D1_lower with 1 + max|x i||y i| ≤ 1 + max ‖x‖₂ ‖y‖₂ (|x i| ≤ l2Norm x: `Real.le_sqrt` with `Finset.single_le_sum`), so each term ≥ (x i - y i)^2/(2(1+max‖x‖‖y‖)). Sum; Σ (x i - y i)^2 = l2Norm (x - y)^2 (`Real.sq_sqrt`, sum_nonneg).
theorem D_lower {d : ℕ} (x y : Fin d → ℝ) :
    l2Norm (x - y) ^ 2 / (2 * (1 + max (l2Norm x) (l2Norm y))) ≤ D x y := by
  set M := max (l2Norm x) (l2Norm y)
  have hM0 : 0 ≤ M := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hcoordx : ∀ i, |x i| ≤ l2Norm x := by
    intro i
    unfold l2Norm
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i) |> fun h => by simpa [sq_abs] using h
  have hcoordy : ∀ i, |y i| ≤ l2Norm y := by
    intro i
    unfold l2Norm
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun j => y j ^ 2)
      (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i) |> fun h => by simpa [sq_abs] using h
  have hcoordM : ∀ i, max |x i| |y i| ≤ M := by
    intro i
    apply max_le
    · exact le_trans (hcoordx i) (le_max_left _ _)
    · exact le_trans (hcoordy i) (le_max_right _ _)
  have hdenpos : 0 < 1 + M := by linarith [Real.sqrt_nonneg (∑ i, x i ^ 2)]
  rw [D1_eq_sum_zero]
  have hterm : ∀ i ∈ Finset.univ,
      (x i - y i) ^ 2 / (2 * (1 + M)) ≤ D1 (x i) (y i) := by
    intro i _
    have h1 := D1_lower (x i) (y i)
    have hd : 0 < 2 * (1 + max |x i| |y i|) := by
      have := abs_nonneg (x i)
      have := le_max_left |x i| |y i|
      linarith
    have hle : 2 * (1 + max |x i| |y i|) ≤ 2 * (1 + M) := by
      linarith [hcoordM i]
    have hpos : 0 < 2 * (1 + M) := by linarith
    have hsq : 0 ≤ (x i - y i) ^ 2 := sq_nonneg _
    have hdiv : (x i - y i) ^ 2 / (2 * (1 + M)) ≤
        (x i - y i) ^ 2 / (2 * (1 + max |x i| |y i|)) := by
      rw [div_le_div_iff₀ hpos hd]
      nlinarith
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hsq : l2Norm (x - y) ^ 2 = ∑ i, (x i - y i) ^ 2 := by
    unfold l2Norm
    simp only [Pi.sub_apply]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i - y i))]
  have hsumdiv : ∑ i, (x i - y i) ^ 2 / (2 * (1 + M)) =
      (∑ i, (x i - y i) ^ 2) / (2 * (1 + M)) := by
    rw [Finset.sum_div]
  rw [hsq, ← hsumdiv]
  exact hsum

/-- Vector upper bound: `D(x,y) ≤ ‖x−y‖₂²/2`. -/
-- Sketch: Σ D1 ≤ Σ (x i - y i)^2/2 = l2Norm(x-y)^2/2.
theorem D_upper {d : ℕ} (x y : Fin d → ℝ) : D x y ≤ l2Norm (x - y) ^ 2 / 2 := by
  rw [D1_eq_sum_zero]
  have hsum : ∑ i, D1 (x i) (y i) ≤ ∑ i, (x i - y i) ^ 2 / 2 :=
    Finset.sum_le_sum fun i _ => D1_upper (x i) (y i)
  have hsq : l2Norm (x - y) ^ 2 = ∑ i, (x i - y i) ^ 2 := by
    unfold l2Norm
    simp only [Pi.sub_apply]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i - y i))]
  rw [hsq, Finset.sum_div]
  linarith

/-- Scalar sandwich, lower: `|x|/2 − 1 ≤ D₁(0,x)` (paper Lemma 5.2). -/
-- Sketch: Since H 0 = 0: D1 0 x = -Phi1 x + H x * x... use D1_eq_integral 0 x = ∫ t in x..0 (H t - H x). WLOG x ≥ 0 (Phi1_even, H_neg give D1 0 (-x) = D1 0 x). Then D1 0 x = ∫ 0..x (H x - H t) ≥ ∫ 0..x (x - t)/(1 + x) = x^2/(2(1+x)) by H_sub_ge_div, and x^2/(2(1+x)) ≥ x/2 - 1 (nlinarith).
theorem D1_zero_lower (x : ℝ) : |x| / 2 - 1 ≤ D1 0 x := by
  have hlow := D1_lower (x := 0) (y := x)
  have hmax : max |(0 : ℝ)| |x| = |x| := by simp
  rw [hmax] at hlow
  have hlow' : x ^ 2 / (2 * (1 + |x|)) ≤ D1 0 x := by
    convert hlow using 1
    ring
  have hquad : |x| / 2 - 1 ≤ x ^ 2 / (2 * (1 + |x|)) := by
    have hden : 0 < 2 * (1 + |x|) := by linarith [abs_nonneg x]
    rw [le_div_iff₀ hden]
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  linarith

/-- Scalar sandwich, upper: `D₁(0,x) ≤ 2|x|` (paper Lemma 5.2). -/
-- Sketch: WLOG x ≥ 0 (evenness as in D1_zero_lower). D1 0 x = x H x - Phi1 x. Show g(s) := 2 s - (s H s - Phi1 s) is monotone on [0,∞) with g 0 = 0: on each open piece (2^j-1, 2^(j+1)-1) its derivative is 2 - s·2^-j > 0 (hasDerivAt_H, Phi1_deriv: (s H s - Phi1 s)' = H s + s H'(s) - H s = s H'(s)), and g is continuous; use `monotoneOn_of_deriv_nonneg` on each closed piece and chain pieces by induction on j, or use `Convex.monotoneOn_of_deriv_nonneg` on [0,∞) with the countably-many-exceptions version `monotoneOn_of_hasDerivWithinAt_nonneg` (exceptions at breakpoints are allowed in `Convex.image_sub_le_mul_sub_of_deriv_le`-type lemmas with countable sets: search `of_deriv_nonneg` + `countable`).
theorem D1_zero_upper (x : ℝ) : D1 0 x ≤ 2 * |x| := by
  have hPhi0 : Phi1 0 = 0 := by
    unfold Phi1
    rw [intervalIntegral.integral_same]
  have hsym : D1 0 (-x) = D1 0 x := by
    unfold D1
    rw [Phi1_even_aux x, H_neg x, hPhi0]
    ring
  have hmain : ∀ x : ℝ, 0 ≤ x → D1 0 x ≤ 2 * |x| := by
    intro x hx0
    have hD : D1 0 x = x * H x - Phi1 x := by
      unfold D1
      rw [hPhi0]
      ring
    rw [hD, abs_of_nonneg hx0]
    set g : ℝ → ℝ := fun s => 2 * s - (s * H s - Phi1 s)
    have hg0 : g 0 = 0 := by
      dsimp [g]
      rw [hPhi0]
      norm_num
    have hPhidiff : Differentiable ℝ Phi1 := fun s => (Phi1_deriv s).differentiableAt
    have hPhicont : Continuous Phi1 := hPhidiff.continuous
    have hgcont : Continuous g := by
      dsimp [g]
      exact (continuous_const.mul continuous_id).sub
        ((continuous_id.mul H_continuous).sub hPhicont)
    have hdiff : ∀ t ∈ Set.Ico (0 : ℝ) x,
        HasDerivWithinAt (fun s => -g s)
          (-(2 - t * ((2 : ℝ) ^ level t)⁻¹)) (Set.Ici t) t := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have hH := hasDerivWithinAt_H_right t ht0
      have hmul : HasDerivWithinAt (fun s => s * H s)
          (1 * H t + t * ((2 : ℝ) ^ level t)⁻¹) (Set.Ici t) t := by
        have hraw := (hasDerivAt_id t).hasDerivWithinAt.mul hH
        have hfun : (fun s : ℝ => s * H s) = id * H := by
          funext s
          simp [Pi.mul_apply]
        have hder : 1 * H t + id t * ((2 : ℝ) ^ level t)⁻¹ =
            1 * H t + t * ((2 : ℝ) ^ level t)⁻¹ := by simp
        rw [← hfun, hder] at hraw
        exact hraw
      have hsub : HasDerivWithinAt (fun s => s * H s - Phi1 s)
          ((1 * H t + t * ((2 : ℝ) ^ level t)⁻¹) - H t) (Set.Ici t) t :=
        hmul.sub (Phi1_deriv t).hasDerivWithinAt
      have hg : HasDerivWithinAt g
          (2 * 1 - ((1 * H t + t * ((2 : ℝ) ^ level t)⁻¹) - H t)) (Set.Ici t) t := by
        have h2 : HasDerivWithinAt (fun s : ℝ => 2 * s) (2 * 1) (Set.Ici t) t :=
          ((hasDerivAt_id t).const_mul 2).hasDerivWithinAt
        exact h2.sub hsub
      have hderiv_eq : (2 * 1 - ((1 * H t + t * ((2 : ℝ) ^ level t)⁻¹) - H t)) =
          (2 - t * ((2 : ℝ) ^ level t)⁻¹) := by ring
      rw [hderiv_eq] at hg
      exact hg.neg
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) x,
        (-(2 - t * ((2 : ℝ) ^ level t)⁻¹)) ≤ (0 : ℝ) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      obtain ⟨hlo, hhi⟩ := level_bounds ht0
      have hpowpos : 0 < (2 : ℝ) ^ level t := by positivity
      have hpow2 : (2 : ℝ) ^ (level t + 1) = 2 * (2 : ℝ) ^ level t := by
        rw [pow_succ]; ring
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt hhi) (inv_nonneg.mpr hpowpos.le)
      rw [hpow2] at hmul
      have hrew : (2 * (2 : ℝ) ^ level t - 1) * ((2 : ℝ) ^ level t)⁻¹ =
          2 - ((2 : ℝ) ^ level t)⁻¹ := by
        field_simp
      have hinvpos : 0 < ((2 : ℝ) ^ level t)⁻¹ := inv_pos.mpr hpowpos
      have hlt2 : t * ((2 : ℝ) ^ level t)⁻¹ ≤ 2 := by
        rw [hrew] at hmul
        linarith
      linarith
    have hres := image_le_of_deriv_right_le_deriv_boundary
      (f := fun s => -g s) (f' := fun t => -(2 - t * ((2 : ℝ) ^ level t)⁻¹))
      (a := 0) (b := x)
      (hf := (hgcont.neg).continuousOn) (hf' := hdiff)
      (B := fun _ => (0 : ℝ)) (B' := fun _ => (0 : ℝ))
      (ha := by
        show -g 0 ≤ 0
        rw [hg0]
        norm_num)
      (hB := continuousOn_const)
      (hB' := fun t _ => by
        simpa using (hasDerivAt_const (x := t) (c := (0 : ℝ))).hasDerivWithinAt)
      (bound := hbound)
    have hxmem : x ∈ Set.Icc (0 : ℝ) x := ⟨hx0, le_rfl⟩
    have hle := hres hxmem
    dsimp [g] at hle
    linarith
  by_cases hx0 : 0 ≤ x
  · exact hmain x hx0
  · have hx' : 0 ≤ -x := by linarith [not_le.mp hx0]
    have h := hmain (-x) hx'
    rw [hsym, abs_neg] at h
    exact h

private lemma Hinv_neg (y : ℝ) : Hinv (-y) = -Hinv y := by
  by_cases hy : y = 0
  · subst y
    simp [Hinv, HinvPos]
  · rcases lt_or_gt_of_ne hy with hlt | hgt
    · have hypos : 0 ≤ -y := by linarith
      have hyneg : ¬ 0 ≤ y := by linarith
      unfold Hinv
      rw [if_pos hypos, if_neg hyneg]
      ring
    · have hyneg : ¬ 0 ≤ -y := by linarith
      have hypos : 0 ≤ y := by linarith
      unfold Hinv
      rw [if_neg hyneg, if_pos hypos]
      ring

private lemma Hinv_self_of_abs_lt_one {u : ℝ} (hu : |u| < 1) : Hinv u = u := by
  by_cases h0 : 0 ≤ u
  · have hfloor : Nat.floor u = 0 := by
      apply (Nat.floor_eq_iff h0).mpr
      constructor
      · simpa using h0
      · have := abs_of_nonneg h0
        linarith
    unfold Hinv
    rw [if_pos h0]
    unfold HinvPos
    rw [hfloor]
    norm_num
  · have hneg : u < 0 := lt_of_not_ge h0
    have hpos : 0 ≤ -u := by linarith
    have hfloor : Nat.floor (-u) = 0 := by
      apply (Nat.floor_eq_iff hpos).mpr
      constructor
      · simpa using hpos
      · have := abs_of_neg hneg
        rw [abs_of_neg hneg] at hu
        linarith
    unfold Hinv
    rw [if_neg h0]
    unfold HinvPos
    rw [hfloor]
    norm_num

private lemma hasDerivWithinAt_HinvPos (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt HinvPos ((2 : ℝ) ^ Nat.floor t) (Set.Ici t) t := by
  let j := Nat.floor t
  have hlo : (j : ℝ) ≤ t := by
    dsimp [j]
    exact Nat.floor_le ht
  have hhi : t < (j : ℝ) + 1 := by
    dsimp [j]
    exact Nat.lt_floor_add_one t
  let g : ℝ → ℝ := fun s => (2 : ℝ) ^ j * (s + 1 - (j : ℝ)) - 1
  have hg : HasDerivWithinAt g ((2 : ℝ) ^ j) (Set.Ici t) t := by
    have hmean : HasDerivAt (fun s : ℝ => s + 1 - (j : ℝ)) 1 t := by
      have h1 := ((hasDerivAt_id t).add_const (1 : ℝ)).sub_const (j : ℝ)
      simpa using h1
    have h1 : HasDerivAt (fun s : ℝ => (2 : ℝ) ^ j * (s + 1 - (j : ℝ)) - 1)
        ((2 : ℝ) ^ j) t := by
      have hm := hmean.const_mul ((2 : ℝ) ^ j)
      have h2 := hm.sub_const 1
      simpa using h2
    exact h1.hasDerivWithinAt
  have heq : HinvPos =ᶠ[𝓝[Set.Ici t] t] g := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : t < (j : ℝ) + 1)),
      self_mem_nhdsWithin] with s hs hst
    have hs0 : 0 ≤ s := le_trans ht hst
    have hsfloor : Nat.floor s = j := by
      apply (Nat.floor_eq_iff hs0).mpr
      constructor
      · have hst' : t ≤ s := hst
        linarith [hlo, hst']
      · exact hs
    unfold HinvPos
    rw [hsfloor]
  have htg : HinvPos t = g t := by
    dsimp [g, j]
    unfold HinvPos
    rfl
  exact hg.congr_of_eventuallyEq heq htg

private lemma HinvPos_lipschitz_window (a u v : ℝ) (ha : 0 ≤ a) (hu0 : 0 ≤ u)
    (hu : a - (1 / 4 : ℝ) ≤ u) (hv : v ≤ a + (1 / 4 : ℝ)) (huv : u ≤ v) :
    HinvPos v - HinvPos u ≤ (2 : ℝ) ^ (Nat.floor a + 1) * (v - u) := by
  let C : ℝ := (2 : ℝ) ^ (Nat.floor a + 1)
  let f : ℝ → ℝ := fun t => HinvPos t - C * t
  let B : ℝ → ℝ := fun _ => HinvPos u - C * u
  have hcontEq : Set.EqOn f (fun t => Hinv t - C * t) (Set.Icc u v) := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hu0 ht.1
    have hHinv : Hinv t = HinvPos t := by
      unfold Hinv
      rw [if_pos ht0]
    dsimp [f]
    rw [hHinv]
  have hcont : ContinuousOn f (Set.Icc u v) := by
    have hbase : ContinuousOn (fun t => Hinv t - C * t) (Set.Icc u v) :=
      (Hinv_continuous.sub (continuous_const.mul continuous_id)).continuousOn
    exact hbase.congr hcontEq
  have hderiv : ∀ t ∈ Set.Ico u v, HasDerivWithinAt f ((2 : ℝ) ^ Nat.floor t - C)
      (Set.Ici t) t := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hu0 ht.1
    have h1 := hasDerivWithinAt_HinvPos t ht0
    have h2 : HasDerivWithinAt (fun s : ℝ => C * s) C (Set.Ici t) t := by
      simpa using ((hasDerivAt_id t).const_mul C).hasDerivWithinAt
    have h3 : HasDerivWithinAt (fun s : ℝ => HinvPos s - C * s)
        ((2 : ℝ) ^ Nat.floor t - C) (Set.Ici t) t :=
      (h1.sub h2).congr (fun s _ => by simp [Pi.sub_apply]) rfl
    exact h3
  have hBcont : ContinuousOn B (Set.Icc u v) := continuousOn_const
  have hB' : ∀ t ∈ Set.Ico u v, HasDerivWithinAt B (0 : ℝ) (Set.Ici t) t := by
    intro t _
    have hc : HasDerivWithinAt (fun _ : ℝ => HinvPos u - C * u) (0 : ℝ) (Set.Ici t) t := by
      simpa using (hasDerivAt_const (x := t) (c := HinvPos u - C * u)).hasDerivWithinAt
    exact hc
  have hbound : ∀ t ∈ Set.Ico u v, ((2 : ℝ) ^ Nat.floor t - C) ≤ (0 : ℝ) := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hu0 ht.1
    have h1 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : t < (Nat.floor a : ℝ) + 2 := by
      have := Nat.lt_floor_add_one a
      linarith [ht.2, hv]
    have h3 : Nat.floor t < Nat.floor a + 2 := by
      exact_mod_cast lt_of_le_of_lt h1 h2
    have hfloor_le : Nat.floor t ≤ Nat.floor a + 1 := by omega
    have hpow : (2 : ℝ) ^ Nat.floor t ≤ C := by
      dsimp [C]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hfloor_le
    linarith
  have hres := image_le_of_deriv_right_le_deriv_boundary
    (f := f) (f' := fun t => (2 : ℝ) ^ Nat.floor t - C)
    (a := u) (b := v) hcont hderiv
    (B := B) (B' := fun _ => (0 : ℝ))
    (ha := by dsimp [f, B]; exact le_rfl)
    hBcont hB' hbound
  have hmem : v ∈ Set.Icc u v := ⟨huv, le_rfl⟩
  have hle := hres hmem
  dsimp [f, B] at hle
  linarith

/-- Eq. (7), scalar inverse perturbation:
`|H⁻¹(H y + l) − y| ≤ 2(1+|y|)|l|` for `|l| ≤ 1/4`. -/
-- Sketch: Let k = ⌊|H y|⌋₊. Lipschitz bound for Hinv on [H y - 1/4, H y + 1/4]: the interval meets only pieces k-1, k, k+1 (|·| shifts by ≤ 1/4 < 1); slopes there are ≤ 2^(k+1). Then |Hinv(Hy + l) - y| = |Hinv(Hy+l) - Hinv(Hy)| ≤ 2^(k+1) |l|, and 2^k ≤ 1 + |y| because |y| = |Hinv(H y)| ≥ 2^k - 1 (HinvPos on [k,∞) is ≥ 2^k - 1). Prove the Lipschitz bound as `Hinv v - Hinv u ≤ 2^(k+1) (v - u)` for u ≤ v in that window via monotonicity of `y ↦ 2^(k+1) y - Hinv y` (as in H_sub_ge).
theorem Hinv_perturb (y l : ℝ) (hl : |l| ≤ (1 / 4 : ℝ)) :
    |Hinv (H y + l) - y| ≤ 2 * (1 + |y|) * |l| := by
  have hnonneg : ∀ (y l : ℝ), 0 ≤ y → |l| ≤ (1 / 4 : ℝ) →
      |Hinv (H y + l) - y| ≤ 2 * (1 + |y|) * |l| := by
    intro y l hy hl
    have ha : 0 ≤ H y := H_nonneg_of_nonneg hy
    by_cases hsmall : H y < (1 / 4 : ℝ)
    · have hfloor0 : Nat.floor (H y) = 0 := by
        apply (Nat.floor_eq_iff ha).mpr
        constructor
        · simpa using ha
        · linarith
      have hy_eq : y = H y := by
        have h1 : Hinv (H y) = y := Hinv_H y
        have h2 : Hinv (H y) = HinvPos (H y) := by
          unfold Hinv
          rw [if_pos ha]
        have h3 : HinvPos (H y) = H y := by
          unfold HinvPos
          rw [hfloor0]
          norm_num
        rw [h2, h3] at h1
        exact h1.symm
      have hlab := abs_le.mp hl
      have huabs : |H y + l| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [hlab.1, hlab.2, ha, hsmall]
      have hHinv : Hinv (H y + l) = H y + l := Hinv_self_of_abs_lt_one huabs
      have hdiff : Hinv (H y + l) - y = l := by
        rw [hHinv, ← hy_eq]
        ring
      rw [hdiff]
      have hcoef : 1 ≤ 2 * (1 + |y|) := by
        have := abs_nonneg y
        linarith
      calc
        |l| = 1 * |l| := by ring
        _ ≤ (2 * (1 + |y|)) * |l| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg l)
        _ = 2 * (1 + |y|) * |l| := by ring
    · have ha4 : (1 / 4 : ℝ) ≤ H y := le_of_not_gt hsmall
      let k : ℕ := Nat.floor (H y)
      have hkpow : (2 : ℝ) ^ k ≤ 1 + |y| := by
        have h1 : Hinv (H y) = HinvPos (H y) := by
          unfold Hinv
          rw [if_pos ha]
        have hy_eq : y = HinvPos (H y) := by
          rw [← h1]
          exact (Hinv_H y).symm
        have hfloor_le : (k : ℝ) ≤ H y := Nat.floor_le ha
        have hpowpos : 0 < (2 : ℝ) ^ k := by positivity
        have hHinv_ge : (2 : ℝ) ^ k - 1 ≤ HinvPos (H y) := by
          unfold HinvPos
          have hmul : (2 : ℝ) ^ Nat.floor (H y) * 1 ≤
              (2 : ℝ) ^ Nat.floor (H y) * (H y + 1 - (Nat.floor (H y) : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ hpowpos.le
            have := Nat.floor_le ha
            linarith
          linarith
        have hy0 : 0 ≤ y := hy
        have hyabs : |y| = y := abs_of_nonneg hy0
        have hyge : (2 : ℝ) ^ k - 1 ≤ y := by
          calc
            (2 : ℝ) ^ k - 1 ≤ HinvPos (H y) := hHinv_ge
            _ = y := hy_eq.symm
        linarith
      have hC_le : (2 : ℝ) ^ (k + 1) ≤ 2 * (1 + |y|) := by
        rw [pow_succ]
        have := hkpow
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      have hmain : |Hinv (H y + l) - y| ≤ (2 : ℝ) ^ (k + 1) * |l| := by
        by_cases hsign : 0 ≤ l
        · have hl_le : l ≤ (1 / 4 : ℝ) := (abs_le.mp hl).2
          have hlip := HinvPos_lipschitz_window (H y) (H y) (H y + l) ha ha
            (by linarith) (by linarith) (by linarith)
          have hH_y : Hinv (H y) = y := Hinv_H y
          have hH_ypos : Hinv (H y) = HinvPos (H y) := by
            unfold Hinv; rw [if_pos ha]
          have hH_yl : Hinv (H y + l) = HinvPos (H y + l) := by
            unfold Hinv; rw [if_pos (by linarith)]
          have hypos : y = HinvPos (H y) := by
            rw [← hH_ypos]
            exact (Hinv_H y).symm
          have hdiff_eq : Hinv (H y + l) - y = HinvPos (H y + l) - HinvPos (H y) := by
            calc
              Hinv (H y + l) - y = HinvPos (H y + l) - y := by rw [hH_yl]
              _ = HinvPos (H y + l) - HinvPos (H y) :=
                congrArg (fun z => HinvPos (H y + l) - z) hypos
          have hnonneg_diff : 0 ≤ HinvPos (H y + l) - HinvPos (H y) := by
            have hle' : Hinv (H y) ≤ Hinv (H y + l) :=
              Hinv_strictMono.monotone (show H y ≤ H y + l by linarith)
            rw [hH_ypos, hH_yl] at hle'
            exact sub_nonneg.mpr hle'
          rw [hdiff_eq, abs_of_nonneg hnonneg_diff]
          have hlabs : |l| = l := abs_of_nonneg hsign
          rw [hlabs]
          simpa [k, show H y + l - H y = l by ring] using hlip
        · have hsign' : l < 0 := lt_of_not_ge hsign
          have hl_abs : |l| = -l := abs_of_neg hsign'
          have hl_low : -(1 / 4 : ℝ) ≤ l := (abs_le.mp hl).1
          have hlip := HinvPos_lipschitz_window (H y) (H y + l) (H y) ha
            (by linarith) (by linarith) (by linarith) (by linarith)
          have hH_ypos : Hinv (H y) = HinvPos (H y) := by
            unfold Hinv; rw [if_pos ha]
          have hH_yl : Hinv (H y + l) = HinvPos (H y + l) := by
            unfold Hinv; rw [if_pos (by linarith)]
          have hypos : y = HinvPos (H y) := by
            rw [← hH_ypos]
            exact (Hinv_H y).symm
          have hdiff_eq : Hinv (H y + l) - y = HinvPos (H y + l) - HinvPos (H y) := by
            calc
              Hinv (H y + l) - y = HinvPos (H y + l) - y := by rw [hH_yl]
              _ = HinvPos (H y + l) - HinvPos (H y) :=
                congrArg (fun z => HinvPos (H y + l) - z) hypos
          have hnonpos_diff : HinvPos (H y + l) - HinvPos (H y) ≤ 0 := by
            have hle' : Hinv (H y + l) ≤ Hinv (H y) :=
              Hinv_strictMono.monotone (show H y + l ≤ H y by linarith)
            rw [hH_ypos, hH_yl] at hle'
            exact sub_nonpos.mpr hle'
          rw [hdiff_eq, abs_of_nonpos hnonpos_diff]
          have hcalc : -(HinvPos (H y + l) - HinvPos (H y)) =
              HinvPos (H y) - HinvPos (H y + l) := by ring
          rw [hcalc]
          calc
            HinvPos (H y) - HinvPos (H y + l) ≤
                (2 : ℝ) ^ (k + 1) * (H y - (H y + l)) := by
              simpa [k] using hlip
            _ = (2 : ℝ) ^ (k + 1) * |l| := by rw [hl_abs]; ring
      calc
        |Hinv (H y + l) - y| ≤ (2 : ℝ) ^ (k + 1) * |l| := hmain
        _ ≤ (2 * (1 + |y|)) * |l| :=
          mul_le_mul_of_nonneg_right hC_le (abs_nonneg l)
        _ = 2 * (1 + |y|) * |l| := by ring
  by_cases hy : 0 ≤ y
  · exact hnonneg y l hy hl
  · have hy' : 0 ≤ -y := by linarith [not_le.mp hy]
    have hl' : |-l| ≤ (1 / 4 : ℝ) := by simpa [abs_neg] using hl
    have hrec := hnonneg (-y) (-l) hy' hl'
    have harg : H (-y) + -l = -(H y + l) := by
      rw [H_neg]
      ring
    have hdiff : Hinv (H (-y) + -l) - -y = -(Hinv (H y + l) - y) := by
      rw [harg, Hinv_neg]
      ring
    rw [hdiff, abs_neg] at hrec
    simpa [abs_neg] using hrec

/-- Eq. (7), vector inverse perturbation:
`‖H⁻¹(H y + l) − y‖₂ ≤ 2(1+‖y‖₂)‖l‖₂` for `‖l‖₂ ≤ 1/4`. -/
-- Sketch: Coordinatewise Hinv_perturb (|l i| ≤ l2Norm l ≤ 1/4) gives |Δ i| ≤ 2(1+|y i|)|l i| ≤ 2(1+l2Norm y)|l i|; square and sum: Σ Δ i^2 ≤ (2(1+‖y‖))^2 Σ l i^2; take sqrt (`Real.sqrt_le_sqrt`, `Real.sqrt_mul_self`, `Real.sqrt_mul'`).
theorem Hinv_perturb_vec {d : ℕ} (y l : Fin d → ℝ) (hl : l2Norm l ≤ (1 / 4 : ℝ)) :
    l2Norm (HinvVec (HVec y + l) - y) ≤ 2 * (1 + l2Norm y) * l2Norm l := by
  have hlcoord : ∀ i, |l i| ≤ (1 / 4 : ℝ) := fun i =>
    le_trans (abs_le_l2Norm l i) hl
  have hΔ : ∀ i, |(HinvVec (HVec y + l) - y) i| ≤
      2 * (1 + l2Norm y) * |l i| := by
    intro i
    have h1 := Hinv_perturb (y i) (l i) (hlcoord i)
    have hys : |y i| ≤ l2Norm y := abs_le_l2Norm y i
    have hcoef : 2 * (1 + |y i|) ≤ 2 * (1 + l2Norm y) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (abs_nonneg (l i))
    have hsimp : (HinvVec (HVec y + l) - y) i = Hinv (H (y i) + l i) - y i := by
      simp [HinvVec, HVec, Pi.sub_apply, Pi.add_apply]
    rw [hsimp]
    linarith
  have hsum_sq : ∑ i, ((HinvVec (HVec y + l) - y) i) ^ 2 ≤
      (2 * (1 + l2Norm y)) ^ 2 * ∑ i, (l i) ^ 2 := by
    calc
      ∑ i, ((HinvVec (HVec y + l) - y) i) ^ 2
          ≤ ∑ i, (2 * (1 + l2Norm y) * |l i|) ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            let a : ℝ := (HinvVec (HVec y + l) - y) i
            let b : ℝ := 2 * (1 + l2Norm y) * |l i|
            have hnn : 0 ≤ b := by
              dsimp [b]
              have hly : 0 ≤ l2Norm y := Real.sqrt_nonneg _
              positivity
            have hle_abs : |a| ≤ |b| := by
              rw [abs_of_nonneg hnn]
              exact hΔ i
            exact sq_le_sq.2 hle_abs
      _ = (2 * (1 + l2Norm y)) ^ 2 * ∑ i, (l i) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [mul_pow, sq_abs]
  have hsq_l : l2Norm l ^ 2 = ∑ i, (l i) ^ 2 := by
    unfold l2Norm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (l i))]
  have hA : 0 ≤ 2 * (1 + l2Norm y) * l2Norm l := by
    have hy : 0 ≤ l2Norm y := Real.sqrt_nonneg _
    have hl0 : 0 ≤ l2Norm l := Real.sqrt_nonneg _
    positivity
  change Real.sqrt (∑ i, ((HinvVec (HVec y + l) - y) i) ^ 2) ≤
    2 * (1 + l2Norm y) * l2Norm l
  rw [Real.sqrt_le_left hA]
  calc
    ∑ i, ((HinvVec (HVec y + l) - y) i) ^ 2
        ≤ (2 * (1 + l2Norm y)) ^ 2 * ∑ i, (l i) ^ 2 := hsum_sq
    _ = (2 * (1 + l2Norm y) * l2Norm l) ^ 2 := by
          rw [← hsq_l]
          ring

/-! ## Three-point and update identities (paper Lemma 5.2) -/

/-- The Bregman three-point identity:
`D₁(x,z) = D₁(x,y) + D₁(y,z) + (H y − H z)(x − y)`. -/
-- Sketch: unfold D1; ring.
theorem D1_three_point (x y z : ℝ) :
    D1 x z = D1 x y + D1 y z + (H y - H z) * (x - y) := by
  unfold D1
  ring

/-- The update identity of paper Lemma 5.2. If `H z' = (1−θ)H z + θ H z* + l`, then
`D₁(z*,z') = (1−θ)D₁(z*,z) − D₁(z',z) + l(z'−z*) − θD₁(z',z*) + θD₁(z',z)`.
The nonpositive term `−θD₁(z',z*)` is the one omitted in the paper's displayed
inequality. -/
-- Sketch: unfold D1; rw [hH]; ring.
theorem D1_update (z zstar z' θ l : ℝ) (hH : H z' = (1 - θ) * H z + θ * H zstar + l) :
    D1 zstar z' = (1 - θ) * D1 zstar z - D1 z' z + l * (z' - zstar)
      - θ * D1 z' zstar + θ * D1 z' z := by
  unfold D1
  rw [hH]
  ring

/-- Dropping the nonpositive term `−θD₁(z',z*)` from `D1_update` gives the paper's
displayed inequality (Lemma 5.2), valid for `0 ≤ θ`. -/
-- Sketch: linarith [D1_update z zstar z' θ l hH, mul_nonneg hθ (D1_nonneg z' zstar)].
theorem D1_update_le (z zstar z' θ l : ℝ) (hH : H z' = (1 - θ) * H z + θ * H zstar + l)
    (hθ : 0 ≤ θ) :
    D1 zstar z' ≤ (1 - θ) * D1 zstar z - D1 z' z + l * (z' - zstar) + θ * D1 z' z := by
  have h := D1_update z zstar z' θ l hH
  have hnn : 0 ≤ θ * D1 z' zstar := mul_nonneg hθ (D1_nonneg z' zstar)
  linarith

/-! ## Growth of `Φ` (paper §4 "Progress") -/

/-- `Φ₁` is even. -/
-- Sketch: unfold Phi1; `intervalIntegral.integral_comp_neg` turns ∫ 0..-s H into ∫ 0..s H(-u)·(-1)… and H_neg; or show both sides have derivative H and agree at 0 (Phi1_deriv, H_neg).
theorem Phi1_even (s : ℝ) : Phi1 (-s) = Phi1 s := Phi1_even_aux s

/-- `Φ₁` is nonnegative. -/
-- Sketch: Phi1 s = D1 s 0 (unfold D1: Phi1 0 = 0 by `intervalIntegral.integral_same`, H_zero) and D1_nonneg.
theorem Phi1_nonneg (s : ℝ) : 0 ≤ Phi1 s := by
  have hPhi0 : Phi1 0 = 0 := by
    unfold Phi1
    rw [intervalIntegral.integral_same]
  have hD : D1 s 0 = Phi1 s := by
    unfold D1
    rw [hPhi0, H_zero]
    ring
  rw [← hD]
  exact D1_nonneg s 0

/-- §4 "Progress": `|s| ≤ 1 + ∫₀ˢ H` = `1 + Φ₁(s)`. -/
-- Sketch: WLOG s ≥ 0 (Phi1_even). If s ≤ 1: |s| ≤ 1 ≤ 1 + Phi1 s. If s > 1: Phi1 s = Phi1 1 + ∫ 1..s H ≥ 0 + ∫ 1..s 1 = s - 1 since H t ≥ H 1 = 1 for t ≥ 1 (H_on_powers 1, monotone).
theorem abs_le_one_add_Phi1 (s : ℝ) : |s| ≤ 1 + Phi1 s := by
  have hnonneg : ∀ s : ℝ, 0 ≤ s → |s| ≤ 1 + Phi1 s := by
    intro s hs
    by_cases hs1 : s ≤ 1
    · rw [abs_of_nonneg hs]
      have := Phi1_nonneg s
      linarith
    · have hs1' : 1 < s := lt_of_not_ge hs1
      rw [abs_of_nonneg hs]
      have hint0 : IntervalIntegrable H volume 0 1 := H_continuous.intervalIntegrable 0 1
      have hint1 : IntervalIntegrable H volume 1 s := H_continuous.intervalIntegrable 1 s
      have hsplit : Phi1 s = Phi1 1 + ∫ t in (1 : ℝ)..s, H t := by
        unfold Phi1
        rw [intervalIntegral.integral_add_adjacent_intervals hint0 hint1]
      have hH1 : H 1 = 1 := by
        have h := H_on_powers 1
        norm_num at h
        exact h
      have hbound : ∀ t ∈ Set.Icc (1 : ℝ) s, (1 : ℝ) ≤ H t := by
        intro t ht
        have hle : H 1 ≤ H t := H_strictMono.monotone ht.1
        rwa [hH1] at hle
      have hintc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 1 s :=
        intervalIntegrable_const
      have hle : ∫ t in (1 : ℝ)..s, (1 : ℝ) ≤ ∫ t in (1 : ℝ)..s, H t :=
        intervalIntegral.integral_mono_on (by linarith) hintc hint1 hbound
      have hconst : ∫ t in (1 : ℝ)..s, (1 : ℝ) = s - 1 := by
        rw [intervalIntegral.integral_const]
        simp
      have hPhi1 := Phi1_nonneg 1
      linarith
  by_cases hs : 0 ≤ s
  · exact hnonneg s hs
  · have hs' : 0 ≤ -s := by linarith [not_le.mp hs]
    have h := hnonneg (-s) hs'
    have he := Phi1_even s
    rw [abs_neg, he] at h
    exact h

/-- `Φ₁` grows faster than linearly: `Φ₁(s)/s → +∞` as `s → +∞`
(paper §4 "the second grows faster than linearly"; §5.2 "Φ grows faster than
linearly"). Together with `Phi1_even` this yields coercivity on both sides. -/
-- Sketch: `Filter.tendsto_atTop_atTop.2`: given b, take j : ℕ with j ≥ 2b + 2 and s₀ = 2^(j+1). For s ≥ s₀: Phi1 s ≥ ∫ (2^j-1)..s H ≥ j (s - 2^j + 1) ≥ j s/2, so Phi1 s / s ≥ j/2 ≥ b.
theorem Phi1_superlinear : Tendsto (fun s : ℝ => Phi1 s / s) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨j, hj⟩ := exists_nat_ge (max (2 * b + 2) 2)
  have hj2 : (2 : ℝ) ≤ (j : ℝ) := le_trans (le_max_right _ _) hj
  have hjb : 2 * b + 2 ≤ (j : ℝ) := le_trans (le_max_left _ _) hj
  let a : ℝ := (2 : ℝ) ^ j - 1
  have hja : H a = (j : ℝ) := by
    dsimp [a]
    exact H_on_powers j
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    linarith
  let N : ℝ := (2 : ℝ) ^ (j + 1)
  have hNpos : 0 < N := by positivity
  refine ⟨N, ?_⟩
  intro s hsN
  have hs_pos : 0 < s := lt_of_lt_of_le hNpos hsN
  have ha_le_s : a ≤ s := by
    have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := by
      apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      omega
    dsimp [a, N] at *
    linarith
  have hHge : ∀ t ∈ Set.Icc a s, (j : ℝ) ≤ H t := by
    intro t ht
    have hle : H a ≤ H t := H_strictMono.monotone ht.1
    rwa [hja] at hle
  have hintc : IntervalIntegrable (fun _ : ℝ => (j : ℝ)) volume a s :=
    intervalIntegrable_const
  have hintH : IntervalIntegrable H volume a s := H_continuous.intervalIntegrable a s
  have hle := intervalIntegral.integral_mono_on ha_le_s hintc hintH hHge
  have hconst : ∫ t in a..s, (j : ℝ) = (j : ℝ) * (s - a) := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul]
    ring
  have hsplit : Phi1 s = Phi1 a + ∫ t in a..s, H t := by
    unfold Phi1
    rw [intervalIntegral.integral_add_adjacent_intervals
      (H_continuous.intervalIntegrable 0 a) hintH]
  have hPhi_a := Phi1_nonneg a
  have ha_half : a ≤ s / 2 := by
    have hpow2 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
      rw [pow_succ]
      ring
    dsimp [a, N] at *
    linarith
  have hjmul : (j : ℝ) * (s / 2) ≤ (j : ℝ) * (s - a) := by
    have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hdiff : s / 2 ≤ s - a := by linarith
    exact mul_le_mul_of_nonneg_left hdiff hj0
  have hPhi_ge : (j : ℝ) * s / 2 ≤ Phi1 s := by
    have : (j : ℝ) * (s / 2) = (j : ℝ) * s / 2 := by ring
    linarith
  have hdiv_ge : (j : ℝ) / 2 ≤ Phi1 s / s := by
    rw [le_div_iff₀ hs_pos]
    have : (j : ℝ) / 2 * s = (j : ℝ) * s / 2 := by ring
    rw [this]
    exact hPhi_ge
  have hb_le : b ≤ (j : ℝ) / 2 := by linarith
  linarith

end

end BlockFlow
