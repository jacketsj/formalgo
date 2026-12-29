import BlockFlow.Approx.CMGGoodSign

/-!
# Sign expectation for a robust one-round inequality

This takes an arbitrary nonnegative drop estimate on all signs and
its full projected energy estimate on good signs. In particular,
the estimate may include an additive numerical error allowance.
-/

namespace BlockFlow.Approx

open Finset

variable {n : ℕ}

-- Sketch: Mask the inactive row weights, apply avg_drop to the
-- centered true rows, then identify its norm sum with fmPot.
theorem cmg_good_avg (d : Fin n → ℝ) (hd : ∀ u, 0 ≤ d u)
    (F : Fin n → Fin n → ℝ) (Ap : Finset (Fin n)) (hn : 0 < n)
    (lam : ℝ) (hlam : 0 < lam)
    (htail : ((n : ℝ) ^ 2 + n) * (2 * Real.exp (-lam / 2)) ≤ 1 / (2 * n))
    (D : (Fin n → Bool) → ℝ) (hDnonneg : ∀ σ, 0 ≤ D σ)
    (hgoodSign : ∀ σ, GoodProjection d F Ap lam σ →
      rstEnergy Ap d (fun u => fmProj d F σ u - proj (fmMean d F Ap) σ) / (69120 * lam) ≤ D σ) :
    fmPot d F Ap / (138240 * lam) ≤ avgSign D := by
  classical
  let μ := fmMean d F Ap
  let good := univ.filter (GoodProjection d F Ap lam)
  have hbad := goodProjection_bad d F Ap lam hlam.le htail good (by intro σ; simp [good])
  let w : Fin n → ℝ := fun u => if u ∈ Ap then d u else 0
  let y : Fin n → Fin n → ℝ := fun u i => F u i / d u - μ i
  let κ : ℝ := 1 / (69120 * lam)
  let δ : ℝ := 1 / (2 * (n : ℝ))
  have hw : ∀ u, 0 ≤ w u := by
    intro u
    dsimp [w]
    split_ifs with hu
    · linarith [hd u]
    · norm_num
  have hκ : 0 ≤ κ := by
    dsimp [κ]
    positivity
  have hgood : ∀ σ ∈ good,
      κ * ∑ u, w u * proj (y u) σ ^ 2 ≤ D σ := by
    intro σ hσ
    let p : Fin n → ℝ := fun u => fmProj d F σ u
    let mbar : ℝ := proj μ σ
    have hprojy : ∀ u, proj (y u) σ = p u - mbar := by
      intro u
      dsimp [y, p, mbar, μ]
      simp [proj, fmProj, sub_mul, sum_sub_distrib]
    let Qfull : ℝ := ∑ u ∈ Ap, d u * (p u - mbar) ^ 2
    have hQ : (∑ u : Fin n, w u * proj (y u) σ ^ 2) = Qfull := by
      dsimp [w, Qfull]
      calc
        (∑ u : Fin n, (if u ∈ Ap then d u else 0) * proj (y u) σ ^ 2)
            = ∑ u : Fin n, (if u ∈ Ap then d u * (p u - mbar) ^ 2 else 0) := by
              apply Finset.sum_congr rfl
              intro u _
              rw [hprojy u]
              split_ifs with hu <;> ring
        _ = ∑ u ∈ Finset.univ.filter (fun u : Fin n => u ∈ Ap),
              d u * (p u - mbar) ^ 2 := by
              rw [← Finset.sum_filter]
        _ = ∑ u ∈ Ap, d u * (p u - mbar) ^ 2 := by
              congr 1
              ext u
              simp
    rw [hQ]
    have hh := hgoodSign σ (by simpa [good] using hσ)
    dsimp [κ, Qfull, p, mbar, μ]
    simpa [rstEnergy, div_eq_mul_inv, mul_comm] using hh
  have havg := avg_drop (ι := Fin n) (U := Fin n) w hw y D hDnonneg hκ good hgood hbad
  have hR : (∑ u : Fin n, w u * ∑ i, y u i ^ 2) = fmPot d F Ap := by
    dsimp [w, y]
    calc
      (∑ u : Fin n, (if u ∈ Ap then d u else 0) *
            ∑ i, (F u i / d u - μ i) ^ 2)
          = ∑ u : Fin n, (if u ∈ Ap then
              d u * ∑ i, (F u i / d u - fmMean d F Ap i) ^ 2 else 0) := by
            apply Finset.sum_congr rfl
            intro u _
            dsimp [μ]
            split_ifs with hu <;> ring
      _ = ∑ u ∈ Finset.univ.filter (fun u : Fin n => u ∈ Ap),
            d u * ∑ i, (F u i / d u - fmMean d F Ap i) ^ 2 := by
            rw [← Finset.sum_filter]
      _ = ∑ u ∈ Ap, d u * ∑ i, (F u i / d u - fmMean d F Ap i) ^ 2 := by
            congr 1
            ext u
            simp
      _ = fmPot d F Ap := rfl
  rw [hR] at havg
  have hδ : (n : ℝ) * δ = 1 / 2 := by
    dsimp [δ]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [hnR]
  have hcardfin : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by simp
  rw [hcardfin] at havg
  have hfactor : κ * (1 - (n : ℝ) * δ) = 1 / (138240 * lam) := by
    rw [hδ]
    dsimp [κ]
    ring_nf
  rw [hfactor] at havg
  rw [div_eq_mul_one_div]
  -- goal: fmPot d F Ap * (1 / (138240*lam)) ≤ avgSign D
  calc
    fmPot d F Ap * (1 / (138240 * lam))
        = (1 / (138240 * lam)) * fmPot d F Ap := by ring
    _ ≤ avgSign D := havg

end BlockFlow.Approx
