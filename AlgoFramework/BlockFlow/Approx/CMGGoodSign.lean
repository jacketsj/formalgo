import BlockFlow.Approx.CMGRobustDrop

/-!
# Expected drop from arbitrary rounded sign choices

The sign tail events constrain the true matrix projections. A robust
per-sign inequality is enough to apply the same finite union bound
and sign expectation lemma as LRW App. A.2. This module isolates
that probabilistic argument from the particular cut selector.
-/

namespace BlockFlow.Approx

open Finset

variable {n : ℕ}

private theorem cmg_proj_sub (a b : Fin n → ℝ) (σ : Fin n → Bool) :
    proj (fun i => a i - b i) σ = proj a σ - proj b σ := by
  simp [proj, sub_mul, Finset.sum_sub_distrib]

/-- A sign is good if its true row and centered row differences
satisfy the usual subgaussian projection bounds. -/
def GoodProjection (d : Fin n → ℝ) (F : Fin n → Fin n → ℝ)
    (Ap : Finset (Fin n)) (lam : ℝ) (σ : Fin n → Bool) : Prop :=
  (∀ u v, (fmProj d F σ u - fmProj d F σ v) ^ 2 ≤
    lam * ∑ w, (F u w / d u - F v w / d v) ^ 2) ∧
  (∀ u, (fmProj d F σ u - proj (fmMean d F Ap) σ) ^ 2 ≤
    lam * ∑ w, (F u w / d u - fmMean d F Ap w) ^ 2)

-- Sketch: Apply the sign-tail theorem to every row pair and every
-- centered row. Bound the union of their failure sets by the sum of
-- their cardinalities and divide by the number of sign vectors.
theorem goodProjection_bad (d : Fin n → ℝ) (F : Fin n → Fin n → ℝ)
    (Ap : Finset (Fin n)) (lam : ℝ) (hlam : 0 ≤ lam)
    (htail : ((n : ℝ) ^ 2 + n) * (2 * Real.exp (-lam / 2)) ≤ 1 / (2 * n)) :
    ∀ (goodSet : Finset (Fin n → Bool)),
    (∀ σ, σ ∈ goodSet ↔ GoodProjection d F Ap lam σ) →
    ((univ \ goodSet).card : ℝ) /
      Fintype.card (Fin n → Bool) ≤ 1 / (2 * (n : ℝ)) := by
  classical
  intro goodSet hgoodSet
  let μ := fmMean d F Ap
  let good : Finset (Fin n → Bool) :=
    Finset.univ.filter fun σ =>
      (∀ u v, (fmProj d F σ u - fmProj d F σ v) ^ 2 ≤
        lam * ∑ w, (F u w / d u - F v w / d v) ^ 2) ∧
      (∀ u, (fmProj d F σ u - proj μ σ) ^ 2 ≤
        lam * ∑ w, (F u w / d u - μ w) ^ 2)
  let Bpair : Fin n → Fin n → Finset (Fin n → Bool) := fun u v =>
    Finset.univ.filter fun σ =>
      lam * ∑ w, (F u w / d u - F v w / d v) ^ 2 <
        (fmProj d F σ u - fmProj d F σ v) ^ 2
  let Bmean : Fin n → Finset (Fin n → Bool) := fun u =>
    Finset.univ.filter fun σ =>
      lam * ∑ w, (F u w / d u - μ w) ^ 2 <
        (fmProj d F σ u - proj μ σ) ^ 2
  let badPair : Finset (Fin n → Bool) :=
    (Finset.univ : Finset (Fin n × Fin n)).biUnion fun pv => Bpair pv.1 pv.2
  let badMean : Finset (Fin n → Bool) :=
    (Finset.univ : Finset (Fin n)).biUnion fun u => Bmean u
  have hsubset : (Finset.univ \ good) ⊆ badPair ∪ badMean := by
    intro σ hσ
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hσ
    by_contra hnotmem
    apply hσ
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro u v
      have hmem : σ ∉ Bpair u v := by
        intro h
        apply hnotmem
        apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_univ _, h⟩
      simp only [Bpair, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmem
      exact hmem
    · intro u
      have hmem : σ ∉ Bmean u := by
        intro h
        apply hnotmem
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, h⟩
      simp only [Bmean, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmem
      exact hmem
  have hcard_le : (Finset.univ \ good).card ≤
      (∑ pv : Fin n × Fin n, (Bpair pv.1 pv.2).card) +
        ∑ u : Fin n, (Bmean u).card := by
    calc
      (Finset.univ \ good).card ≤ (badPair ∪ badMean).card :=
        Finset.card_le_card hsubset
      _ ≤ badPair.card + badMean.card := Finset.card_union_le _ _
      _ ≤ (∑ pv : Fin n × Fin n, (Bpair pv.1 pv.2).card) +
            ∑ u : Fin n, (Bmean u).card := by
            gcongr
            · exact Finset.card_biUnion_le
            · exact Finset.card_biUnion_le
  have hNpos : (0 : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) := by
    haveI : Nonempty (Fin n → Bool) := ⟨fun _ => false⟩
    exact_mod_cast Fintype.card_pos
  have hpair_card : ∀ u v, ((Bpair u v).card : ℝ) ≤
      (2 * Real.exp (-lam / 2)) * (Fintype.card (Fin n → Bool) : ℝ) := by
    intro u v
    have hst := sign_tail (fun w => F u w / d u - F v w / d v) hlam
    have hproj_eq : ∀ σ : Fin n → Bool,
        proj (fun w => F u w / d u - F v w / d v) σ =
          fmProj d F σ u - fmProj d F σ v := by
      intro σ
      have h := cmg_proj_sub (fun w => F u w / d u) (fun w => F v w / d v) σ
      simpa [fmProj] using h
    have hfilt : Bpair u v = Finset.univ.filter fun σ : Fin n → Bool =>
        lam * ∑ w, (F u w / d u - F v w / d v) ^ 2 <
          proj (fun w => F u w / d u - F v w / d v) σ ^ 2 := by
      apply Finset.filter_congr
      intro σ _
      rw [hproj_eq σ]
    have hst' : ((Bpair u v).card : ℝ) /
        (Fintype.card (Fin n → Bool) : ℝ) ≤ 2 * Real.exp (-lam / 2) := by
      rw [hfilt]
      exact hst
    exact (div_le_iff₀ hNpos).mp hst'
  have hmean_card : ∀ u, ((Bmean u).card : ℝ) ≤
      (2 * Real.exp (-lam / 2)) * (Fintype.card (Fin n → Bool) : ℝ) := by
    intro u
    have hst := sign_tail (fun w => F u w / d u - μ w) hlam
    have hproj_eq : ∀ σ : Fin n → Bool,
        proj (fun w => F u w / d u - μ w) σ =
          fmProj d F σ u - proj μ σ := by
      intro σ
      have h := cmg_proj_sub (fun w => F u w / d u) μ σ
      simpa [fmProj] using h
    have hfilt : Bmean u = Finset.univ.filter fun σ : Fin n → Bool =>
        lam * ∑ w, (F u w / d u - μ w) ^ 2 <
          proj (fun w => F u w / d u - μ w) σ ^ 2 := by
      apply Finset.filter_congr
      intro σ _
      rw [hproj_eq σ]
    have hst' : ((Bmean u).card : ℝ) /
        (Fintype.card (Fin n → Bool) : ℝ) ≤ 2 * Real.exp (-lam / 2) := by
      rw [hfilt]
      exact hst
    exact (div_le_iff₀ hNpos).mp hst'
  have hcard_real : ((Finset.univ \ good).card : ℝ) ≤
      (∑ pv : Fin n × Fin n, ((Bpair pv.1 pv.2).card : ℝ)) +
        ∑ u : Fin n, ((Bmean u).card : ℝ) := by
    exact_mod_cast hcard_le
  have hpair_sum : (∑ pv : Fin n × Fin n, ((Bpair pv.1 pv.2).card : ℝ)) ≤
      (n : ℝ) ^ 2 *
        ((2 * Real.exp (-lam / 2)) * (Fintype.card (Fin n → Bool) : ℝ)) := by
    calc
      (∑ pv : Fin n × Fin n, ((Bpair pv.1 pv.2).card : ℝ))
          ≤ ∑ pv : Fin n × Fin n,
              ((2 * Real.exp (-lam / 2)) * (Fintype.card (Fin n → Bool) : ℝ)) :=
            Finset.sum_le_sum fun pv _ => hpair_card pv.1 pv.2
      _ = (Fintype.card (Fin n × Fin n) : ℝ) *
            ((2 * Real.exp (-lam / 2)) * (Fintype.card (Fin n → Bool) : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (n : ℝ) ^ 2 *
            ((2 * Real.exp (-lam / 2)) * (Fintype.card (Fin n → Bool) : ℝ)) := by
            simp [Fintype.card_prod, pow_two]
  have hmean_sum : (∑ u : Fin n, ((Bmean u).card : ℝ)) ≤
      (n : ℝ) *
        ((2 * Real.exp (-lam / 2)) * (Fintype.card (Fin n → Bool) : ℝ)) := by
    calc
      (∑ u : Fin n, ((Bmean u).card : ℝ))
          ≤ ∑ u : Fin n,
              ((2 * Real.exp (-lam / 2)) * (Fintype.card (Fin n → Bool) : ℝ)) :=
            Finset.sum_le_sum fun u _ => hmean_card u
      _ = (Fintype.card (Fin n) : ℝ) *
            ((2 * Real.exp (-lam / 2)) * (Fintype.card (Fin n → Bool) : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (n : ℝ) *
            ((2 * Real.exp (-lam / 2)) * (Fintype.card (Fin n → Bool) : ℝ)) := by
            simp
  have hcard_total : ((Finset.univ \ good).card : ℝ) ≤
      ((n : ℝ) ^ 2 + n) * (2 * Real.exp (-lam / 2)) *
        (Fintype.card (Fin n → Bool) : ℝ) := by
    calc
      ((Finset.univ \ good).card : ℝ)
          ≤ (∑ pv : Fin n × Fin n, ((Bpair pv.1 pv.2).card : ℝ)) +
              ∑ u : Fin n, ((Bmean u).card : ℝ) := hcard_real
      _ ≤ (n : ℝ) ^ 2 *
            ((2 * Real.exp (-lam / 2)) * (Fintype.card (Fin n → Bool) : ℝ)) +
          (n : ℝ) *
            ((2 * Real.exp (-lam / 2)) * (Fintype.card (Fin n → Bool) : ℝ)) :=
            add_le_add hpair_sum hmean_sum
      _ = ((n : ℝ) ^ 2 + n) * (2 * Real.exp (-lam / 2)) *
            (Fintype.card (Fin n → Bool) : ℝ) := by ring
  have hbad : ((Finset.univ \ good).card : ℝ) /
      (Fintype.card (Fin n → Bool) : ℝ) ≤ 1 / (2 * (n : ℝ)) := by
    rw [div_le_iff₀ hNpos]
    have hmul := mul_le_mul_of_nonneg_right htail hNpos.le
    calc
      ((Finset.univ \ good).card : ℝ)
          ≤ ((n : ℝ) ^ 2 + n) * (2 * Real.exp (-lam / 2)) *
              (Fintype.card (Fin n → Bool) : ℝ) := hcard_total
      _ ≤ (1 / (2 * (n : ℝ))) * (Fintype.card (Fin n → Bool) : ℝ) := hmul
  have heq : goodSet = good := by
    ext σ
    rw [hgoodSet]
    simp [good, GoodProjection, μ]
  rw [heq]
  exact hbad

end BlockFlow.Approx
