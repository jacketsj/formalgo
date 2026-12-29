import BlockFlow.Approx.CMGRobustSeparation

/-!
# Robust potential drop on a good sign projection

LRW App. A.2: the exact matching update decreases true matrix
potential even when its cut was chosen from a rounded projection.
Both directions of each separated matching pair yield quantitative
slack. At the original rate the additive loss is bounded by four
times the active mass times the squared uniform projection error.
-/

namespace BlockFlow.Approx

open Finset

variable {n : ℕ}

/-- True matrix energies appearing in the potential-drop lemma. -/
noncomputable def vectorPairEnergy (d : Fin n → ℝ) (F M : Fin n → Fin n → ℝ) : ℝ :=
  ∑ u, ∑ v, M u v * ∑ w, (F u w / d u - F v w / d v) ^ 2

noncomputable def vectorRemovedEnergy (d : Fin n → ℝ) (F : Fin n → Fin n → ℝ)
    (Ap An : Finset (Fin n)) : ℝ :=
  ∑ u ∈ Ap \ An, d u * ∑ w, (F u w / d u - fmMean d F Ap w) ^ 2

-- Sketch: Apply the exact potential-drop lemma and nonnegativity
-- of both of its energy terms.
theorem cmg_drop_nonneg (d : Fin n → ℝ) (hd : ∀ v, 1 ≤ d v)
    (F M : Fin n → Fin n → ℝ) (Ap An : Finset (Fin n)) (hAn : An ⊆ Ap)
    (hM0 : ∀ u v, 0 ≤ M u v) (hMsym : ∀ u v, M u v = M v u)
    (hMsupp : ∀ u v, M u v ≠ 0 → u ∈ An ∧ v ∈ An)
    (hMdeg : ∀ u, ∑ v, M u v ≤ d u) :
    0 ≤ fmPot d F Ap - fmPot d (fmUpdate d F M) An := by
  have hE : 0 ≤ vectorPairEnergy d F M :=
    sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (hM0 u v) (sum_nonneg fun w _ => sq_nonneg _)
  have hH : 0 ≤ vectorRemovedEnergy d F Ap An :=
    sum_nonneg fun u _ => mul_nonneg (by linarith [hd u]) (sum_nonneg fun w _ => sq_nonneg _)
  have hD : vectorPairEnergy d F M / 4 + vectorRemovedEnergy d F Ap An ≤
      fmPot d F Ap - fmPot d (fmUpdate d F M) An :=
    fm_pot_drop d hd F Ap An hAn M hM0 hMsym hMsupp hMdeg
  linarith

-- Sketch: Sum the good-sign estimates with the matching weights
-- or the removed vertex weights, respectively.
theorem cmg_good_pair (d : Fin n → ℝ) (F M : Fin n → Fin n → ℝ)
    (σ : Fin n → Bool) (lam : ℝ) (hM0 : ∀ u v, 0 ≤ M u v)
    (hpair : ∀ u v, (fmProj d F σ u - fmProj d F σ v) ^ 2 ≤
      lam * ∑ w, (F u w / d u - F v w / d v) ^ 2) :
    projectionPairEnergy M (fmProj d F σ) ≤ lam * vectorPairEnergy d F M := by
  unfold projectionPairEnergy vectorPairEnergy
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hpair u v) (hM0 u v)

-- Sketch: Each removed coordinate contributes at most lambda
-- times its vector energy, and all degrees are nonnegative.
theorem cmg_good_removed (d : Fin n → ℝ) (F : Fin n → Fin n → ℝ)
    (Ap An : Finset (Fin n)) (σ : Fin n → Bool) (lam : ℝ) (hd : ∀ u, 0 ≤ d u)
    (hmean : ∀ u, (fmProj d F σ u - proj (fmMean d F Ap) σ) ^ 2 ≤
      lam * ∑ w, (F u w / d u - fmMean d F Ap w) ^ 2) :
    rstEnergy (Ap \ An) d (fun u => fmProj d F σ u - proj (fmMean d F Ap) σ) ≤
      lam * vectorRemovedEnergy d F Ap An := by
  unfold rstEnergy vectorRemovedEnergy
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hmean u) (hd u)

-- Sketch: With the 24th of the degree per surviving left vertex,
-- and the factor nine from RST separation, the centered left
-- energy costs at most 108 times the full pair energy.
theorem cmg_rounded_left_in (Ap An L Rt : Finset (Fin n)) (d q : Fin n → ℝ)
    (M : Fin n → Fin n → ℝ) (η : ℝ) (hd : ∀ u, 0 ≤ d u)
    (hM0 : ∀ u v, 0 ≤ M u v) (hMsym : ∀ u v, M u v = M v u)
    (hdeg : ∀ u ∈ L ∩ An, ∑ v, M u v = d u / 24)
    (hsupp : ∀ u ∈ L ∩ An, ∀ v, M u v ≠ 0 → v ∈ Rt)
    (hs : RSTSplitSpec Ap d q (rstMean Ap d q) L Rt η) :
    rstEnergy (L ∩ An) d (fun u => q u - rstMean Ap d q) ≤
      108 * projectionPairEnergy M q := by
  have hsep : (∀ u ∈ L ∩ An, ∀ v ∈ Rt, q u ≤ η ∧ η ≤ q v) ∨
      (∀ u ∈ L ∩ An, ∀ v ∈ Rt, q v ≤ η ∧ η ≤ q u) := by
    rcases hs.separated with h | h
    · exact Or.inl fun u hu => h u (mem_inter.mp hu).1
    · exact Or.inr fun u hu => h u (mem_inter.mp hu).1
  have h := twice_separated_energy (L ∩ An) Rt M q η hM0 hMsym
    (hs.disjoint.mono_left inter_subset_left) hsupp hsep
  have hh : rstEnergy (L ∩ An) d (fun u => q u - rstMean Ap d q) ≤
      216 * (∑ u ∈ L ∩ An, (∑ v, M u v) * (q u - η) ^ 2) := by
    unfold rstEnergy
    rw [mul_sum]
    apply sum_le_sum
    intro u hu
    rw [hdeg u hu]
    have hdv := mul_le_mul_of_nonneg_left (hs.deviation u (mem_inter.mp hu).1) (hd u)
    linarith only [hdv, show 216 * (d u / 24 * (q u - η) ^ 2) =
      9 * (d u * (q u - η) ^ 2) by ring,
      show d u * ((q u - rstMean Ap d q) ^ 2 / 9) =
        d u * (q u - rstMean Ap d q) ^ 2 / 9 by ring]
  linarith

-- Sketch: Compare the rounded pair energies and removed centered
-- energies to the exact ones. The surviving part costs 108 times
-- the rounded pair energy. The two parts retain 1/80 of the full
-- rounded energy, and comparison to the exact full energy leaves
-- sufficient slack for the original 69120*lambda bound.
theorem cmg_robust_good_drop (d : Fin n → ℝ) (hd : ∀ v, 1 ≤ d v)
    (F M : Fin n → Fin n → ℝ) (Ap An L Rt : Finset (Fin n))
    (σ : Fin n → Bool) (q : Fin n → ℝ) (η ρ lam : ℝ)
    (hne : Ap.Nonempty) (hρ : 0 ≤ ρ) (hlam : 1 ≤ lam)
    (hnear : ∀ v, |q v - fmProj d F σ v| ≤ ρ) (hAn : An ⊆ Ap)
    (hM0 : ∀ u v, 0 ≤ M u v) (hMsym : ∀ u v, M u v = M v u)
    (hMsupp : ∀ u v, M u v ≠ 0 → u ∈ An ∧ v ∈ An)
    (hMdeg : ∀ u, ∑ v, M u v ≤ d u)
    (hdeg : ∀ u ∈ L ∩ An, ∑ v, M u v = d u / 24)
    (hsupp : ∀ u ∈ L ∩ An, ∀ v, M u v ≠ 0 → v ∈ Rt)
    (hs : RSTSplitSpec Ap d q (rstMean Ap d q) L Rt η)
    (hpair : ∀ u v, (fmProj d F σ u - fmProj d F σ v) ^ 2 ≤
      lam * ∑ w, (F u w / d u - F v w / d v) ^ 2)
    (hmean : ∀ u, (fmProj d F σ u - proj (fmMean d F Ap) σ) ^ 2 ≤
      lam * ∑ w, (F u w / d u - fmMean d F Ap w) ^ 2) :
    rstEnergy Ap d (fun u => fmProj d F σ u - proj (fmMean d F Ap) σ) / (69120 * lam) ≤
      fmPot d F Ap - fmPot d (fmUpdate d F M) An + 4 * ρ ^ 2 * rstMass Ap d := by
  let p := fmProj d F σ
  let μ := proj (fmMean d F Ap) σ
  let ν := rstMean Ap d q
  let W := rstMass Ap d
  let E := vectorPairEnergy d F M
  let H := vectorRemovedEnergy d F Ap An
  let D := fmPot d F Ap - fmPot d (fmUpdate d F M) An
  let S := projectionPairEnergy M q
  let U := rstEnergy (L ∩ An) d (fun u => q u - ν)
  let V := rstEnergy (L \ An) d (fun u => q u - ν)
  let Q := rstEnergy Ap d (fun u => p u - μ)
  let Q' := rstEnergy Ap d (fun u => q u - ν)
  have hd0 : ∀ u, 0 ≤ d u := fun u => by linarith [hd u]
  have hdpos : ∀ u, 0 < d u := fun u => by linarith [hd u]
  have hW : 0 < W := sum_pos (fun u _ => hdpos u) hne
  have hm : |ν - μ| ≤ ρ := by
    rw [show μ = rstMean Ap d p from fmMean_proj d hdpos F Ap σ]
    exact rstMean_near Ap d q p ρ (fun u _ => hd0 u) hW fun u _ => hnear u
  have hQ : Q ≤ (5 / 4 : ℝ) * Q' + 20 * ρ ^ 2 * W :=
    cmg_centered_energy_near Ap d p q μ ν ρ hρ (fun u _ => hd0 u)
      (fun u _ => by rw [abs_sub_comm]; exact hnear u) (by rwa [abs_sub_comm])
  have hS : S ≤ (5 / 4 : ℝ) * (lam * E) + 20 * ρ ^ 2 * W := by
    refine (projectionPairEnergy_near M q p ρ hρ hM0 hnear).trans ?_
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (cmg_good_pair d F M σ lam hM0 hpair) (by norm_num)
    · exact mul_le_mul_of_nonneg_left (projectionPair_mass_le Ap An d M hAn hMsupp hMdeg)
        (by positivity)
  have hU : U ≤ 108 * S := cmg_rounded_left_in Ap An L Rt d q M η hd0 hM0 hMsym hdeg hsupp hs
  have hV : V ≤ (5 / 4 : ℝ) * (lam * H) + 20 * ρ ^ 2 * W := by
    have hsub : L \ An ⊆ Ap \ An := fun u hu =>
      mem_sdiff.mpr ⟨hs.left_sub (mem_sdiff.mp hu).1, (mem_sdiff.mp hu).2⟩
    have hle : V ≤ rstEnergy (Ap \ An) d (fun u => q u - ν) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => mul_nonneg (hd0 u) (sq_nonneg _))
    refine hle.trans ((cmg_centered_energy_near (Ap \ An) d q p ν μ ρ hρ
      (fun u _ => hd0 u) (fun u _ => hnear u) hm).trans ?_)
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (cmg_good_removed d F Ap An σ lam hd0 hmean) (by norm_num)
    · exact mul_le_mul_of_nonneg_left (rstMass_mono (fun u _ => hd0 u) sdiff_subset)
        (by positivity)
  have hQV : Q' / 80 ≤ U + V := by
    rw [show U + V = rstEnergy L d (fun u => q u - ν) from
      sum_inter_add_sum_sdiff L An (fun u => d u * (q u - ν) ^ 2)]
    exact hs.energy
  have hD : E / 4 + H ≤ D := fm_pot_drop d hd F Ap An hAn M hM0 hMsym hMsupp hMdeg
  have hE : 0 ≤ E := sum_nonneg fun u _ => sum_nonneg fun v _ =>
    mul_nonneg (hM0 u v) (sum_nonneg fun w _ => sq_nonneg _)
  have hH : 0 ≤ H := sum_nonneg fun u _ =>
    mul_nonneg (hd0 u) (sum_nonneg fun w _ => sq_nonneg _)
  have hD0 : 0 ≤ D := by linarith
  have h₁ : 0 ≤ lam * H := mul_nonneg (by linarith) hH
  have h₂ := mul_le_mul_of_nonneg_left hD (show 0 ≤ lam by linarith)
  have htotal : Q ≤ 54000 * lam * D + 218020 * ρ ^ 2 * W := by
    linarith only [hQ, hS, hU, hV, hQV, h₁, h₂,
      show lam * (E / 4 + H) = lam * E / 4 + lam * H by ring]
  have h₃ : 0 ≤ lam * D := mul_nonneg (by linarith) hD0
  have h₄ := mul_le_mul_of_nonneg_right hlam (show 0 ≤ ρ ^ 2 * W by positivity)
  change Q / (69120 * lam) ≤ D + 4 * ρ ^ 2 * W
  rw [div_le_iff₀ (show 0 < 69120 * lam by positivity)]
  calc
    Q ≤ 54000 * lam * D + 218020 * ρ ^ 2 * W := htotal
    _ ≤ (D + 4 * ρ ^ 2 * W) * (69120 * lam) := by
      linarith only [h₃, h₄, show 0 ≤ ρ ^ 2 * W by positivity,
        show (D + 4 * ρ ^ 2 * W) * (69120 * lam) =
          69120 * (lam * D) + 276480 * (lam * (ρ ^ 2 * W)) by ring]

end BlockFlow.Approx
