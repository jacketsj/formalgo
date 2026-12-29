import Mathlib

/-!
# Random sign projections (decision D18) — task X4g2

LRW/KRV project onto a random unit vector (continuous law). We use uniform sign vectors
`σ ∈ {±1}^ι` instead (finite law, matching the framework's `Law.uniform`); expectations are
averages over all `2^|ι|` sign vectors. `proj x σ = Σ_i x_i σ_i`.

Frozen (manager-written).
-/

namespace BlockFlow.Approx

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `±1` from a bit. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The projection `⟨x, σ⟩`. -/
def proj (x : ι → ℝ) (σ : ι → Bool) : ℝ := ∑ i, x i * sgn (σ i)

/-- Average over all sign vectors. -/
noncomputable def avgSign (F : (ι → Bool) → ℝ) : ℝ :=
  (∑ σ : ι → Bool, F σ) / (Fintype.card (ι → Bool) : ℝ)

private lemma x4g2_sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> norm_num [sgn]

private lemma x4g2_sgn_neg (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> norm_num [sgn]

private def x4g2_toggle (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun σ := Function.update σ i (!σ i)
  invFun σ := Function.update σ i (!σ i)
  left_inv σ := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update, h]
  right_inv σ := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update, h]

private lemma x4g2_sum_sgn_mul_sgn (i j : ι) :
    (∑ σ : ι → Bool, sgn (σ i) * sgn (σ j)) =
      if i = j then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  by_cases hij : i = j
  · subst hij
    have h1 : ∀ σ : ι → Bool, sgn (σ i) * sgn (σ i) = 1 := by
      intro σ
      rw [← sq, x4g2_sgn_sq]
    rw [Finset.sum_congr rfl (fun σ _ => h1 σ)]
    simp
  · rw [if_neg hij]
    let f : (ι → Bool) → ℝ := fun σ => sgn (σ i) * sgn (σ j)
    have hcomp : (∑ σ : ι → Bool, f (x4g2_toggle i σ)) = ∑ σ : ι → Bool, f σ :=
      (Equiv.sum_comp (x4g2_toggle i) f)
    have hneg : ∀ σ : ι → Bool, f (x4g2_toggle i σ) = -f σ := by
      intro σ
      have hti : (x4g2_toggle i σ) i = !σ i := by
        simp [x4g2_toggle]
      have htj : (x4g2_toggle i σ) j = σ j := by
        have hji : j ≠ i := Ne.symm hij
        simp [x4g2_toggle, Function.update, hji]
      simp only [f, hti, htj, x4g2_sgn_neg]
      ring
    have : (∑ σ : ι → Bool, f (x4g2_toggle i σ)) = -∑ σ : ι → Bool, f σ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun σ _ => hneg σ)
    rw [this] at hcomp
    linarith

-- Sketch: expand the square; for i ≠ j the average of sgn σ_i · sgn σ_j is 0 (pair σ with the
-- vector flipped at i); sgn² = 1.
/-- Second moment (replaces KRV Lemma 3.4's first part, exactly). -/
theorem avg_proj_sq (x : ι → ℝ) : avgSign (fun σ => proj x σ ^ 2) = ∑ i, x i ^ 2 := by
  unfold avgSign proj
  have hsum : (∑ σ : ι → Bool, (∑ i, x i * sgn (σ i)) ^ 2)
      = (∑ i, x i ^ 2) * (Fintype.card (ι → Bool) : ℝ) := by
    calc
      (∑ σ : ι → Bool, (∑ i, x i * sgn (σ i)) ^ 2)
          = ∑ σ : ι → Bool, ∑ i, ∑ j, (x i * sgn (σ i)) * (x j * sgn (σ j)) := by
              simp_rw [sq, Finset.sum_mul_sum]
      _ = ∑ i, ∑ j, ∑ σ : ι → Bool, (x i * sgn (σ i)) * (x j * sgn (σ j)) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, x i * x j * ∑ σ : ι → Bool, sgn (σ i) * sgn (σ j) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro σ hσ
              ring
      _ = ∑ i, x i ^ 2 * (Fintype.card (ι → Bool) : ℝ) := by
              apply Finset.sum_congr rfl
              intro i hi
              have hdiag : (∑ j, x i * x j *
                  (if i = j then (Fintype.card (ι → Bool) : ℝ) else 0)) =
                  x i ^ 2 * (Fintype.card (ι → Bool) : ℝ) := by
                rw [Finset.sum_eq_single i]
                · simp [sq]
                · intro j hj hji
                  rw [if_neg (Ne.symm hji)]
                  simp
                · intro hi'; exact (hi' (Finset.mem_univ i)).elim
              calc
                (∑ j, x i * x j * ∑ σ : ι → Bool, sgn (σ i) * sgn (σ j))
                    = ∑ j, x i * x j *
                        (if i = j then (Fintype.card (ι → Bool) : ℝ) else 0) := by
                        apply Finset.sum_congr rfl
                        intro j hj
                        rw [x4g2_sum_sgn_mul_sgn]
                _ = _ := hdiag
      _ = (∑ i, x i ^ 2) * (Fintype.card (ι → Bool) : ℝ) := by
              rw [Finset.sum_mul]
  rw [hsum]
  have hcard : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := by
    haveI : Nonempty (ι → Bool) := ⟨fun _ => false⟩
    exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_cancel_right₀ _ hcard]

private lemma x4g2_card_pos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by
  haveI : Nonempty (ι → Bool) := ⟨fun _ => false⟩
  exact_mod_cast Fintype.card_pos

private lemma x4g2_sum_exp_proj (x : ι → ℝ) (t : ℝ) :
    (∑ σ : ι → Bool, Real.exp (t * proj x σ)) =
      ∏ i, (Real.exp (t * x i) + Real.exp (-(t * x i))) := by
  calc
    (∑ σ : ι → Bool, Real.exp (t * proj x σ))
        = ∑ σ : ι → Bool, Real.exp (∑ i, t * (x i * sgn (σ i))) := by
            simp_rw [proj, Finset.mul_sum]
    _ = ∑ σ : ι → Bool, ∏ i, Real.exp (t * (x i * sgn (σ i))) := by
            simp_rw [Real.exp_sum]
    _ = ∏ i, ∑ b : Bool, Real.exp (t * (x i * sgn b)) := by
            exact (Fintype.prod_sum (fun i b => Real.exp (t * (x i * sgn b)))).symm
    _ = ∏ i, (Real.exp (t * x i) + Real.exp (-(t * x i))) := by
            apply Fintype.prod_congr
            intro i
            rw [Fintype.sum_bool]
            simp [sgn]

private lemma x4g2_avg_exp_bound (x : ι → ℝ) (t : ℝ) :
    avgSign (fun σ : ι → Bool => Real.exp (t * proj x σ)) ≤
      Real.exp (t ^ 2 * (∑ i, x i ^ 2) / 2) := by
  unfold avgSign
  rw [x4g2_sum_exp_proj]
  have hcard : (Fintype.card (ι → Bool) : ℝ) = ∏ _i : ι, (2 : ℝ) := by
    simp [Fintype.card_pi]
  have hcosh : (∏ i, (Real.exp (t * x i) + Real.exp (-(t * x i)))) /
      (Fintype.card (ι → Bool) : ℝ) =
      ∏ i, Real.cosh (t * x i) := by
    rw [hcard]
    simp_rw [Real.cosh_eq]
    rw [Finset.prod_div_distrib]
  rw [hcosh]
  calc
    (∏ i, Real.cosh (t * x i))
        ≤ ∏ i, Real.exp ((t * x i) ^ 2 / 2) := by
          apply Finset.prod_le_prod
          · intro i hi
            exact (Real.cosh_pos (t * x i)).le
          · intro i hi
            exact Real.cosh_le_exp_half_sq (t * x i)
    _ = Real.exp (t ^ 2 * (∑ i, x i ^ 2) / 2) := by
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i hi
          ring

private lemma x4g2_markov_upper (x : ι → ℝ) {t a : ℝ} (ht : 0 < t) :
    ((univ.filter fun σ : ι → Bool => a ≤ proj x σ).card : ℝ) /
        (Fintype.card (ι → Bool) : ℝ) ≤
      Real.exp (-t * a + t ^ 2 * (∑ i, x i ^ 2) / 2) := by
  have hNpos := x4g2_card_pos (ι := ι)
  have hstep : ((univ.filter fun σ : ι → Bool => a ≤ proj x σ).card : ℝ) ≤
      Real.exp (-t * a) * ∑ σ : ι → Bool, Real.exp (t * proj x σ) := by
    calc
      ((univ.filter fun σ : ι → Bool => a ≤ proj x σ).card : ℝ)
          = ∑ σ : ι → Bool, (if a ≤ proj x σ then (1 : ℝ) else 0) := by
              rw [Finset.natCast_card_filter]
      _ ≤ ∑ σ : ι → Bool, Real.exp (t * (proj x σ - a)) := by
              apply Finset.sum_le_sum
              intro σ hσ
              by_cases hp : a ≤ proj x σ
              · rw [if_pos hp]
                have hnn : 0 ≤ t * (proj x σ - a) :=
                  mul_nonneg ht.le (sub_nonneg.mpr hp)
                have h1 := Real.add_one_le_exp (t * (proj x σ - a))
                linarith
              · rw [if_neg hp]
                exact (Real.exp_pos _).le
      _ = Real.exp (-t * a) * ∑ σ : ι → Bool, Real.exp (t * proj x σ) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro σ hσ
              rw [← Real.exp_add]
              congr 1
              ring
  have havg := x4g2_avg_exp_bound x t
  unfold avgSign at havg
  have hsum_bound : (∑ σ : ι → Bool, Real.exp (t * proj x σ)) ≤
      (Fintype.card (ι → Bool) : ℝ) *
        Real.exp (t ^ 2 * (∑ i, x i ^ 2) / 2) := by
    rw [mul_comm]
    exact (div_le_iff₀ hNpos).mp havg
  have hfinal : ((univ.filter fun σ : ι → Bool => a ≤ proj x σ).card : ℝ) ≤
      (Real.exp (-t * a + t ^ 2 * (∑ i, x i ^ 2) / 2)) *
        (Fintype.card (ι → Bool) : ℝ) := by
    calc
      ((univ.filter fun σ : ι → Bool => a ≤ proj x σ).card : ℝ)
          ≤ Real.exp (-t * a) * ∑ σ : ι → Bool, Real.exp (t * proj x σ) := hstep
      _ ≤ Real.exp (-t * a) *
            ((Fintype.card (ι → Bool) : ℝ) *
              Real.exp (t ^ 2 * (∑ i, x i ^ 2) / 2)) := by
              exact mul_le_mul_of_nonneg_left hsum_bound (Real.exp_pos _).le
      _ = (Real.exp (-t * a + t ^ 2 * (∑ i, x i ^ 2) / 2)) *
            (Fintype.card (ι → Bool) : ℝ) := by
              rw [Real.exp_add]
              ring
  rw [div_le_iff₀ hNpos]
  exact hfinal

private lemma x4g2_proj_sq_le (x : ι → ℝ) (σ : ι → Bool) :
    proj x σ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, x i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => x i) (fun i => sgn (σ i))
  rw [Finset.sum_congr rfl (fun i _ => x4g2_sgn_sq (σ i))] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  simpa [proj, mul_comm] using h

-- Sketch (Hoeffding/Chernoff on a finite cube): for t > 0, avg exp(t·proj) = Π_i cosh(t x_i)
-- ≤ exp(t² ‖x‖²/2) (`Real.cosh_le_exp_half_sq`); Markov with t = a/‖x‖² gives
-- #{proj ≥ a}/2^|ι| ≤ exp(−a²/(2‖x‖²)); the same for −proj.
/-- Tail bound: `P(⟨x,σ⟩² > λ‖x‖²) ≤ 2 exp(−λ/2)`. -/
theorem sign_tail (x : ι → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ((univ.filter fun σ : ι → Bool => lam * ∑ i, x i ^ 2 < proj x σ ^ 2).card : ℝ) /
        (Fintype.card (ι → Bool) : ℝ) ≤ 2 * Real.exp (-lam / 2) := by
  have hNpos := x4g2_card_pos (ι := ι)
  set S := ∑ i, x i ^ 2 with hSdef
  have hSnonneg : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  by_cases hS0 : S = 0
  · have hempty : (univ.filter fun σ : ι → Bool => lam * S < proj x σ ^ 2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ hσ
      have hle := x4g2_proj_sq_le x σ
      rw [← hSdef] at hle
      have hsq0 : proj x σ ^ 2 = 0 := by
        have : (Fintype.card ι : ℝ) * S = 0 := by rw [hS0, mul_zero]
        nlinarith [sq_nonneg (proj x σ)]
      have : ¬ (lam * S < proj x σ ^ 2) := by
        rw [hS0, hsq0]
        nlinarith
      exact this
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · have hSpos : 0 < S := lt_of_le_of_ne hSnonneg (Ne.symm hS0)
    by_cases hlam0 : lam = 0
    · have hprob : ((univ.filter fun σ : ι → Bool => lam * S < proj x σ ^ 2).card : ℝ) /
          (Fintype.card (ι → Bool) : ℝ) ≤ 1 := by
        rw [div_le_one₀ hNpos]
        have hle : (univ.filter fun σ : ι → Bool => lam * S < proj x σ ^ 2).card ≤
            Fintype.card (ι → Bool) := by
          simpa using Finset.card_filter_le (Finset.univ : Finset (ι → Bool))
            (fun σ => lam * S < proj x σ ^ 2)
        exact_mod_cast hle
      have hrhs : 1 ≤ 2 * Real.exp (-lam / 2) := by
        rw [hlam0]
        norm_num
      linarith
    · have hlampos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
      have hprodpos : 0 < lam * S := mul_pos hlampos hSpos
      set a := Real.sqrt (lam * S) with hadef
      set t := a / S with htdef
      have hapos : 0 < a := Real.sqrt_pos.mpr hprodpos
      have ha2 : a ^ 2 = lam * S := Real.sq_sqrt hprodpos.le
      have htpos : 0 < t := div_pos hapos hSpos
      have hta : t * a = lam := by
        rw [htdef, div_mul_eq_mul_div, ← sq, ha2, mul_div_cancel_right₀ lam hS0]
      have ht2S : t ^ 2 * S = lam := by
        rw [htdef, div_pow, ha2]
        field_simp [hS0]
      have hexp_eq : -t * a + t ^ 2 * S / 2 = -lam / 2 := by
        have h1 : -t * a = -lam := by
          rw [neg_mul, hta]
        rw [h1, ht2S]
        ring
      have hupper := x4g2_markov_upper x htpos (a := a)
      have hlower := x4g2_markov_upper (fun i => -x i) htpos (a := a)
      have hlower' : ((univ.filter fun σ : ι → Bool => proj x σ ≤ -a).card : ℝ) /
          (Fintype.card (ι → Bool) : ℝ) ≤ Real.exp (-lam / 2) := by
        have hprojneg : ∀ σ : ι → Bool, proj (fun i => -x i) σ = -proj x σ := by
          intro σ
          simp only [proj]
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
        have hsame : (∑ i, (fun i => -x i) i ^ 2) = S := by
          rw [hSdef]
          apply Finset.sum_congr rfl
          intro i hi
          ring
        have hfilt : (univ.filter fun σ : ι → Bool => a ≤ proj (fun i => -x i) σ) =
            (univ.filter fun σ : ι → Bool => proj x σ ≤ -a) := by
          apply Finset.filter_congr
          intro σ hσ
          rw [hprojneg]
          constructor <;> intro h <;> linarith
        rw [← hfilt]
        have h := hlower
        rw [hsame, hexp_eq] at h
        exact h
      have hupper' : ((univ.filter fun σ : ι → Bool => a ≤ proj x σ).card : ℝ) /
          (Fintype.card (ι → Bool) : ℝ) ≤ Real.exp (-lam / 2) := by
        have h := hupper
        rw [hexp_eq] at h
        exact h
      have hsubset : (univ.filter fun σ : ι → Bool => lam * S < proj x σ ^ 2) ⊆
          (univ.filter fun σ : ι → Bool => a ≤ proj x σ) ∪
          (univ.filter fun σ : ι → Bool => proj x σ ≤ -a) := by
        intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hσ ⊢
        have hsq : a ^ 2 < proj x σ ^ 2 := by rwa [ha2]
        have hlt : a < |proj x σ| := by
          have h := (sq_lt_sq.mp hsq)
          rwa [abs_of_nonneg hapos.le] at h
        rcases (lt_abs.mp hlt) with h | h
        · left; linarith
        · right; linarith
      have hcardle : ((univ.filter fun σ : ι → Bool => lam * S < proj x σ ^ 2).card : ℝ) ≤
          ((univ.filter fun σ : ι → Bool => a ≤ proj x σ).card : ℝ) +
          ((univ.filter fun σ : ι → Bool => proj x σ ≤ -a).card : ℝ) := by
        have h1 := Finset.card_le_card hsubset
        have h2 := Finset.card_union_le
          (univ.filter fun σ : ι → Bool => a ≤ proj x σ)
          (univ.filter fun σ : ι → Bool => proj x σ ≤ -a)
        exact_mod_cast le_trans h1 h2
      calc
        ((univ.filter fun σ : ι → Bool => lam * S < proj x σ ^ 2).card : ℝ) /
            (Fintype.card (ι → Bool) : ℝ)
            ≤ (((univ.filter fun σ : ι → Bool => a ≤ proj x σ).card : ℝ) +
                ((univ.filter fun σ : ι → Bool => proj x σ ≤ -a).card : ℝ)) /
                (Fintype.card (ι → Bool) : ℝ) := by
                exact div_le_div_of_nonneg_right hcardle hNpos.le
        _ = ((univ.filter fun σ : ι → Bool => a ≤ proj x σ).card : ℝ) /
              (Fintype.card (ι → Bool) : ℝ) +
            ((univ.filter fun σ : ι → Bool => proj x σ ≤ -a).card : ℝ) /
              (Fintype.card (ι → Bool) : ℝ) := by
              exact add_div _ _ _
        _ ≤ Real.exp (-lam / 2) + Real.exp (-lam / 2) := by
              exact add_le_add hupper' hlower'
        _ = 2 * Real.exp (-lam / 2) := by ring

-- Sketch: Cauchy–Schwarz with ‖σ‖² = |ι|.
theorem proj_sq_le (x : ι → ℝ) (σ : ι → Bool) :
    proj x σ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, x i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => x i) (fun i => sgn (σ i))
  rw [Finset.sum_congr rfl (fun i _ => x4g2_sgn_sq (σ i))] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  simpa [proj, mul_comm] using h

-- Sketch: avg D ≥ avg (1_G · κ Q) = κ (avg Q − avg (1_{Gᶜ} Q)); avg Q = Σ_u w_u ‖y_u‖² by
-- `avg_proj_sq`; avg(1_{Gᶜ} Q) ≤ P(Gᶜ) · |ι| Σ w ‖y‖² by `proj_sq_le`.
/-- **Expected drop from a good event.** If `D ≥ 0` always and `D ≥ κ Σ_u w_u ⟨y_u, σ⟩²` on a good
set of sign vectors whose complement has probability `≤ δ`, then
`E[D] ≥ κ (1 − |ι| δ) Σ_u w_u ‖y_u‖²`. -/
theorem avg_drop {U : Type} [Fintype U] (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (y : U → ι → ℝ)
    (D : (ι → Bool) → ℝ) (hD : ∀ σ, 0 ≤ D σ) {κ δ : ℝ} (hκ : 0 ≤ κ)
    (good : Finset (ι → Bool))
    (hgood : ∀ σ ∈ good, κ * ∑ u, w u * proj (y u) σ ^ 2 ≤ D σ)
    (hbad : ((univ \ good).card : ℝ) / (Fintype.card (ι → Bool) : ℝ) ≤ δ) :
    κ * (1 - (Fintype.card ι : ℝ) * δ) * ∑ u, w u * ∑ i, y u i ^ 2 ≤ avgSign D := by
  have hNpos := x4g2_card_pos (ι := ι)
  have hNne : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := ne_of_gt hNpos
  let Q : (ι → Bool) → ℝ := fun σ => ∑ u, w u * proj (y u) σ ^ 2
  let R : ℝ := ∑ u, w u * ∑ i, y u i ^ 2
  have hQnonneg : ∀ σ, 0 ≤ Q σ := by
    intro σ
    exact Finset.sum_nonneg (fun u _ => mul_nonneg (hw u) (sq_nonneg _))
  have hRnonneg : 0 ≤ R := by
    exact Finset.sum_nonneg (fun u _ =>
      mul_nonneg (hw u) (Finset.sum_nonneg (fun i _ => sq_nonneg (y u i))))
  have hprod_nonneg : 0 ≤ (Fintype.card ι : ℝ) * R :=
    mul_nonneg (Nat.cast_nonneg _) hRnonneg
  have havgQ : avgSign Q = R := by
    unfold avgSign
    calc
      (∑ σ : ι → Bool, Q σ) / (Fintype.card (ι → Bool) : ℝ)
          = (∑ σ : ι → Bool, ∑ u, w u * proj (y u) σ ^ 2) /
              (Fintype.card (ι → Bool) : ℝ) := by
              rfl
      _ = (∑ u, ∑ σ : ι → Bool, w u * proj (y u) σ ^ 2) /
              (Fintype.card (ι → Bool) : ℝ) := by
              rw [Finset.sum_comm]
      _ = ∑ u, (∑ σ : ι → Bool, w u * proj (y u) σ ^ 2) /
              (Fintype.card (ι → Bool) : ℝ) := by
              rw [Finset.sum_div]
      _ = ∑ u, w u * ((∑ σ : ι → Bool, proj (y u) σ ^ 2) /
              (Fintype.card (ι → Bool) : ℝ)) := by
              apply Finset.sum_congr rfl
              intro u hu
              rw [← Finset.mul_sum]
              ring
      _ = ∑ u, w u * avgSign (fun σ : ι → Bool => proj (y u) σ ^ 2) := by
              rfl
      _ = ∑ u, w u * ∑ i, y u i ^ 2 := by
              apply Finset.sum_congr rfl
              intro u hu
              rw [avg_proj_sq]
      _ = R := rfl
  have hsum1 : κ * ∑ σ ∈ good, Q σ ≤ ∑ σ : ι → Bool, D σ := by
    have hpoint : ∀ σ ∈ (univ : Finset (ι → Bool)),
        κ * (if σ ∈ good then Q σ else 0) ≤ D σ := by
      intro σ hσ
      by_cases hg : σ ∈ good
      · rw [if_pos hg]
        exact hgood σ hg
      · rw [if_neg hg]
        simpa using hD σ
    have hs := Finset.sum_le_sum hpoint
    have hL : (∑ σ : ι → Bool, κ * (if σ ∈ good then Q σ else 0)) =
        κ * ∑ σ ∈ good, Q σ := by
      rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter]
      congr 1
      ext σ
      simp
    rwa [hL] at hs
  have hQbound : ∀ σ : ι → Bool, Q σ ≤ (Fintype.card ι : ℝ) * R := by
    intro σ
    calc
      Q σ = ∑ u, w u * proj (y u) σ ^ 2 := rfl
      _ ≤ ∑ u, w u * ((Fintype.card ι : ℝ) * ∑ i, y u i ^ 2) := by
            apply Finset.sum_le_sum
            intro u hu
            exact mul_le_mul_of_nonneg_left (x4g2_proj_sq_le (y u) σ) (hw u)
      _ = (Fintype.card ι : ℝ) * R := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro u hu
            ring
  have hbadsum : (∑ σ ∈ univ \ good, Q σ) ≤
      ((univ \ good).card : ℝ) * ((Fintype.card ι : ℝ) * R) := by
    calc
      (∑ σ ∈ univ \ good, Q σ)
          ≤ ∑ σ ∈ univ \ good, ((Fintype.card ι : ℝ) * R) := by
              apply Finset.sum_le_sum
              intro σ hσ
              exact hQbound σ
      _ = ((univ \ good).card : ℝ) * ((Fintype.card ι : ℝ) * R) := by
              simp [Finset.sum_const, nsmul_eq_mul]
  have hbad_div : (∑ σ ∈ univ \ good, Q σ) / (Fintype.card (ι → Bool) : ℝ) ≤
      δ * ((Fintype.card ι : ℝ) * R) := by
    calc
      (∑ σ ∈ univ \ good, Q σ) / (Fintype.card (ι → Bool) : ℝ)
          ≤ (((univ \ good).card : ℝ) * ((Fintype.card ι : ℝ) * R)) /
              (Fintype.card (ι → Bool) : ℝ) := by
              exact div_le_div_of_nonneg_right hbadsum hNpos.le
      _ = (((univ \ good).card : ℝ) / (Fintype.card (ι → Bool) : ℝ)) *
              ((Fintype.card ι : ℝ) * R) := by ring
      _ ≤ δ * ((Fintype.card ι : ℝ) * R) := by
              exact mul_le_mul_of_nonneg_right hbad hprod_nonneg
  have hsplit : (∑ σ ∈ univ \ good, Q σ) + ∑ σ ∈ good, Q σ =
      ∑ σ : ι → Bool, Q σ := by
    simpa using Finset.sum_sdiff (s₁ := good) (s₂ := (univ : Finset (ι → Bool)))
      (subset_univ good) (f := Q)
  have hsumD_lower : κ * ((∑ σ : ι → Bool, Q σ) - ∑ σ ∈ univ \ good, Q σ) ≤
      ∑ σ : ι → Bool, D σ := by
    have hle : (∑ σ : ι → Bool, Q σ) - ∑ σ ∈ univ \ good, Q σ ≤
        ∑ σ ∈ good, Q σ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle hκ
    linarith
  have hsumQ_eq : (∑ σ : ι → Bool, Q σ) =
      (Fintype.card (ι → Bool) : ℝ) * R := by
    have h := havgQ
    unfold avgSign at h
    simpa [mul_comm] using (div_eq_iff hNne).mp h
  have hsum_bad_bound : (∑ σ ∈ univ \ good, Q σ) ≤
      (Fintype.card (ι → Bool) : ℝ) * δ * ((Fintype.card ι : ℝ) * R) := by
    have h := hbad_div
    have hmul := mul_le_mul_of_nonneg_left h hNpos.le
    -- hmul: N * (sum_bad/N) ≤ N*(δ*...)
    have hleft : (Fintype.card (ι → Bool) : ℝ) *
        ((∑ σ ∈ univ \ good, Q σ) / (Fintype.card (ι → Bool) : ℝ)) =
        ∑ σ ∈ univ \ good, Q σ := by
      field_simp [hNne]
    rw [hleft] at hmul
    calc
      (∑ σ ∈ univ \ good, Q σ)
          ≤ (Fintype.card (ι → Bool) : ℝ) *
              (δ * ((Fintype.card ι : ℝ) * R)) := hmul
      _ = (Fintype.card (ι → Bool) : ℝ) * δ * ((Fintype.card ι : ℝ) * R) := by ring
  have hinner : (Fintype.card (ι → Bool) : ℝ) *
      (κ * (1 - (Fintype.card ι : ℝ) * δ) * R) ≤
      κ * ((∑ σ : ι → Bool, Q σ) - ∑ σ ∈ univ \ good, Q σ) := by
    have hsub : (Fintype.card (ι → Bool) : ℝ) * R -
        (Fintype.card (ι → Bool) : ℝ) * δ * ((Fintype.card ι : ℝ) * R) ≤
        (∑ σ : ι → Bool, Q σ) - ∑ σ ∈ univ \ good, Q σ := by
      rw [hsumQ_eq]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hκ
    have heq : κ * ((Fintype.card (ι → Bool) : ℝ) * R -
        (Fintype.card (ι → Bool) : ℝ) * δ * ((Fintype.card ι : ℝ) * R)) =
        (Fintype.card (ι → Bool) : ℝ) *
          (κ * (1 - (Fintype.card ι : ℝ) * δ) * R) := by
      ring
    rw [heq] at hmul
    exact hmul
  have hsumD_final : (Fintype.card (ι → Bool) : ℝ) *
      (κ * (1 - (Fintype.card ι : ℝ) * δ) * R) ≤ ∑ σ : ι → Bool, D σ :=
    le_trans hinner hsumD_lower
  have havgD : avgSign D = (∑ σ : ι → Bool, D σ) / (Fintype.card (ι → Bool) : ℝ) := rfl
  rw [havgD, le_div_iff₀ hNpos]
  calc
    κ * (1 - (Fintype.card ι : ℝ) * δ) * R *
        (Fintype.card (ι → Bool) : ℝ)
        = (Fintype.card (ι → Bool) : ℝ) *
            (κ * (1 - (Fintype.card ι : ℝ) * δ) * R) := by ring
    _ ≤ ∑ σ : ι → Bool, D σ := hsumD_final

end BlockFlow.Approx
