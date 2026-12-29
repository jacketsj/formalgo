import BlockFlow.Applications.Scaling.Clip

/-! # Quadratic clipping of a natural power

The quadratic Taylor continuation at one matches the first two
derivatives and grows polynomially in its argument and exponent.
On nonnegative inputs it lies between the linear clipped power
and the original power.
-/
namespace BlockFlow.Applications.Scaling.SmoothClip

noncomputable def coef (p : ℕ) : ℝ := (p : ℝ) * ((p-1 : ℕ) : ℝ)

noncomputable def top (p : ℕ) (t : ℝ) : ℝ :=
  1 + (p : ℝ) * (t-1) + coef p / 2 * (t-1)^2

noncomputable def splice (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 1 then f t else g t

noncomputable def clip (p : ℕ) : ℝ → ℝ := splice (fun t => t^p) (top p)

theorem coef_nonneg (p : ℕ) : 0 ≤ coef p := by unfold coef; positivity

theorem coef_eq (p : ℕ) : coef p = (p : ℝ) * ((p : ℝ)-1) := by
  cases p <;> simp [coef,Nat.cast_succ]

-- Sketch: At each multiplication by (1+s), the Taylor
-- quadratic for the next exponent differs only by the
-- extra nonnegative cubic term.
theorem top_add_le_pow (p : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    1 + (p : ℝ)*s + coef p/2*s^2 ≤ (1+s)^p := by
  induction p with
  | zero => simp [coef]
  | succ p ih =>
    have hm := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1+s)
    have hc := mul_nonneg (coef_nonneg p) (pow_nonneg hs 3)
    rw [pow_succ' (1+s) p]
    simp only [coef_eq,Nat.cast_succ] at hm hc ⊢
    nlinarith only [hm,hc]

theorem top_le_pow (p : ℕ) {t : ℝ} (ht : 1 ≤ t) : top p t ≤ t^p := by
  have h := top_add_le_pow p (s := t-1) (sub_nonneg.mpr ht)
  have he : 1+(t-1) = t := by ring
  rw [he] at h
  exact h

theorem linear_le (p : ℕ) (t : ℝ) : clipped p t ≤ clip p t := by
  unfold clipped clip splice
  split_ifs
  · rfl
  · unfold top
    exact le_add_of_nonneg_right (mul_nonneg (by positivity [coef_nonneg p]) (sq_nonneg _))

theorem nonneg (p : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ clip p t :=
  (clipped_nonneg p ht).trans (linear_le p t)

theorem le_pow (p : ℕ) {t : ℝ} : clip p t ≤ t^p := by
  unfold clip splice
  split
  · exact le_rfl
  · exact top_le_pow p (le_of_not_ge ‹¬t ≤ 1›)

theorem growth (p : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    clip p t ≤ 1+(p : ℝ)*t+coef p/2*t^2 := by
  unfold clip splice
  split
  · have hp := pow_le_one₀ ht ‹t ≤ 1› (n := p)
    exact hp.trans (le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity [coef_nonneg p])))
  · have hge : 1 ≤ t := le_of_not_ge ‹¬t ≤ 1›
    have hs : (t-1)^2 ≤ t^2 := pow_le_pow_left₀ (sub_nonneg.mpr hge) (by linarith) 2
    have hc := mul_le_mul_of_nonneg_left hs (by positivity [coef_nonneg p] : 0 ≤ coef p/2)
    have hp : 0 ≤ (p : ℝ) := by positivity
    unfold top
    linarith

theorem clip_one (t : ℝ) : clip 1 t = t := by
  simp only [clip,splice,top,coef,Nat.cast_one,Nat.sub_self,Nat.cast_zero,mul_zero,
    zero_div,zero_mul,add_zero,one_mul,pow_one]
  split <;> ring

variable {ι : Type*} [Fintype ι]

noncomputable def total (p : ℕ) (r : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, clip p (x i / r)

theorem trial_le_total (p : ℕ) (r : ℝ) (x : ι → ℝ) :
    trial p r x ≤ total p r x :=
  Finset.sum_le_sum fun _ _ => linear_le p _

theorem total_le_energy (p : ℕ) (r : ℝ) (x : ι → ℝ) :
    total p r x ≤ energy p x / r^p := by
  unfold total energy
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← div_pow]
  exact le_pow p

end BlockFlow.Applications.Scaling.SmoothClip
