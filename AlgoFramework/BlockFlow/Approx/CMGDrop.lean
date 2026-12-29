import BlockFlow.Approx.CMGPotential
import BlockFlow.Approx.SignProj

/-!
# Cut-matching: expected potential drop of a round (LRW Lemma `potential-reduction`, with sign
projections, D18) — task X4g3

For every sign vector `σ` the round produces a matching `cM σ`, a new active set `An σ ⊆ Ap` and a
separation `(L σ, η σ)` of the projections `p σ u = ⟨F(u)/d(u), σ⟩`. Hypotheses are exactly what
X4g1 (`fm_pot_drop`), X4d (`rst_partition` (c), (d)), X4e/X4f (degrees `d/24` on `L ∩ An`, the
separation sum `matching_sep`) provide; the conclusion is the expected drop
`E_σ[ψ_Ap(F) − ψ_{An σ}(F'_σ)] ≥ ψ_Ap(F) / (138240 λ)` once
`(n² + n) · 2e^{−λ/2} ≤ 1/(2n)` (union bound over the tail events, `sign_tail`).

Frozen (manager-written).
-/

namespace BlockFlow.Approx

open Finset

variable {n : ℕ}

/-- Projection of `F(u)/d(u)` onto `σ`. -/
noncomputable def fmProj (d : Fin n → ℝ) (F : Fin n → Fin n → ℝ) (σ : Fin n → Bool) (u : Fin n) :
    ℝ :=
  proj (fun w => F u w / d u) σ

private lemma x4g3_proj_sub {n : ℕ} (a b : Fin n → ℝ) (σ : Fin n → Bool) :
    proj (fun i => a i - b i) σ = proj a σ - proj b σ := by
  simp [proj, sub_mul, Finset.sum_sub_distrib]

-- Sketch. Good set: σ with (p u − p v)² ≤ λ‖F(u)/d(u) − F(v)/d(v)‖² for all u, v and
-- (p u − μ̄)² ≤ λ‖F(u)/d(u) − μ‖² for all u, where μ = fmMean d F Ap and μ̄ = proj μ σ (= the
-- d-weighted mean of p over Ap, by linearity of `proj`); its complement has probability
-- ≤ (n² + n)·2e^{−λ/2} (`sign_tail`, union bound). On it: drop ≥ ¼ Σ cM ‖·‖² + Σ_{Ap∖An} d‖·‖²
-- (`fm_pot_drop`) ≥ (1/(4λ)) Σ cM (p u − p v)² + (1/λ) Σ_{Ap∖An} d (p − μ̄)²
-- ≥ (1/(96λ)) Σ_{L∩An} d (p − η)² + (1/λ) Σ_{L∖An} d (p − μ̄)² (hsepsum, hdeg; L ⊆ Ap)
-- ≥ (1/(864λ)) Σ_L d (p − μ̄)² (hc) ≥ (1/(69120λ)) Σ_Ap d (p − μ̄)² (hd). Drop ≥ 0 always
-- (`fm_pot_drop`). Apply `avg_drop` with w = d·1_Ap, y_u = F(u)/d(u) − μ, δ ≤ 1/(2n):
-- E[drop] ≥ (1/(69120λ))(1/2) Σ_Ap d‖F(u)/d(u) − μ‖² = ψ/(138240λ).
theorem round_drop (d : Fin n → ℝ) (hd : ∀ v, 1 ≤ d v) (F : Fin n → Fin n → ℝ)
    (Ap : Finset (Fin n)) {lam : ℝ} (hlam : 0 < lam)
    (htail : ((n : ℝ) ^ 2 + n) * (2 * Real.exp (-lam / 2)) ≤ 1 / (2 * n))
    (cM : (Fin n → Bool) → Fin n → Fin n → ℝ) (An L : (Fin n → Bool) → Finset (Fin n))
    (η : (Fin n → Bool) → ℝ)
    (hAn : ∀ σ, An σ ⊆ Ap) (hLAp : ∀ σ, L σ ⊆ Ap)
    (hM0 : ∀ σ u v, 0 ≤ cM σ u v) (hMsym : ∀ σ u v, cM σ u v = cM σ v u)
    (hMsupp : ∀ σ u v, cM σ u v ≠ 0 → u ∈ An σ ∧ v ∈ An σ)
    (hMdeg : ∀ σ u, ∑ v, cM σ u v ≤ d u)
    (hdeg : ∀ σ, ∀ u ∈ L σ ∩ An σ, ∑ v, cM σ u v = d u / 24)
    (hsepsum : ∀ σ, ∑ u ∈ L σ ∩ An σ, (∑ v, cM σ u v) * (fmProj d F σ u - η σ) ^ 2 ≤
      ∑ u, ∑ v, cM σ u v * (fmProj d F σ u - fmProj d F σ v) ^ 2)
    (hc : ∀ σ, ∀ u ∈ L σ, (fmProj d F σ u - proj (fmMean d F Ap) σ) ^ 2 / 9 ≤
      (fmProj d F σ u - η σ) ^ 2)
    (hdd : ∀ σ, (∑ u ∈ Ap, d u * (fmProj d F σ u - proj (fmMean d F Ap) σ) ^ 2) / 80 ≤
      ∑ u ∈ L σ, d u * (fmProj d F σ u - proj (fmMean d F Ap) σ) ^ 2) :
    fmPot d F Ap / (138240 * lam) ≤
      avgSign (fun σ => fmPot d F Ap - fmPot d (fmUpdate d F (cM σ)) (An σ)) := by
  classical
  let μ : Fin n → ℝ := fmMean d F Ap
  let D : (Fin n → Bool) → ℝ := fun σ =>
    fmPot d F Ap - fmPot d (fmUpdate d F (cM σ)) (An σ)
  have hDnonneg : ∀ σ, 0 ≤ D σ := by
    intro σ
    have hdrop := fm_pot_drop d hd F Ap (An σ) (hAn σ) (cM σ) (hM0 σ) (hMsym σ)
      (hMsupp σ) (hMdeg σ)
    have h1 : 0 ≤ (∑ u, ∑ v, cM σ u v *
        ∑ w, (F u w / d u - F v w / d v) ^ 2) / 4 := by
      apply div_nonneg _ (by norm_num)
      apply Finset.sum_nonneg
      intro u _
      apply Finset.sum_nonneg
      intro v _
      apply mul_nonneg (hM0 σ u v)
      exact Finset.sum_nonneg fun w _ => sq_nonneg _
    have h2 : 0 ≤ ∑ u ∈ Ap \ An σ, d u *
        ∑ w, (F u w / d u - fmMean d F Ap w) ^ 2 := by
      apply Finset.sum_nonneg
      intro u _
      apply mul_nonneg
      · linarith [hd u]
      · exact Finset.sum_nonneg fun w _ => sq_nonneg _
    dsimp [D]
    linarith
  by_cases hn : n = 0
  · subst n
    have hApempty : Ap = ∅ := by
      ext u
      exact Fin.elim0 u
    have hpot0 : fmPot d F Ap = 0 := by
      simp [fmPot, hApempty]
    have hDsum : 0 ≤ ∑ σ : Fin 0 → Bool, D σ :=
      Finset.sum_nonneg fun σ _ => hDnonneg σ
    have hDavg : 0 ≤ avgSign D := by
      unfold avgSign
      exact div_nonneg hDsum (Nat.cast_nonneg _)
    rw [hpot0, zero_div]
    have hDavg' : 0 ≤ avgSign (fun σ => 0 - fmPot d (fmUpdate d F (cM σ)) (An σ)) := by
      have heq : (fun σ => 0 - fmPot d (fmUpdate d F (cM σ)) (An σ)) = D := by
        funext σ
        dsimp [D]
        rw [hpot0]
      rw [heq]
      exact hDavg
    exact hDavg'
  · let good : Finset (Fin n → Bool) :=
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
      have hst := sign_tail (fun w => F u w / d u - F v w / d v) hlam.le
      have hproj_eq : ∀ σ : Fin n → Bool,
          proj (fun w => F u w / d u - F v w / d v) σ =
            fmProj d F σ u - fmProj d F σ v := by
        intro σ
        have h := x4g3_proj_sub (fun w => F u w / d u) (fun w => F v w / d v) σ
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
      have hst := sign_tail (fun w => F u w / d u - μ w) hlam.le
      have hproj_eq : ∀ σ : Fin n → Bool,
          proj (fun w => F u w / d u - μ w) σ =
            fmProj d F σ u - proj μ σ := by
        intro σ
        have h := x4g3_proj_sub (fun w => F u w / d u) μ σ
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
      have hσ' : (∀ u v, (fmProj d F σ u - fmProj d F σ v) ^ 2 ≤
            lam * ∑ w, (F u w / d u - F v w / d v) ^ 2) ∧
          (∀ u, (fmProj d F σ u - proj μ σ) ^ 2 ≤
            lam * ∑ w, (F u w / d u - μ w) ^ 2) := by
        simpa only [good, Finset.mem_filter, Finset.mem_univ, true_and] using hσ
      obtain ⟨hpair, hmean⟩ := hσ'
      let p : Fin n → ℝ := fun u => fmProj d F σ u
      let mbar : ℝ := proj μ σ
      have hprojy : ∀ u, proj (y u) σ = p u - mbar := by
        intro u
        dsimp [y, p, mbar, μ]
        have h := x4g3_proj_sub (fun i => F u i / d u) (fmMean d F Ap) σ
        simpa [fmProj] using h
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
      let E : ℝ := ∑ u, ∑ v, cM σ u v *
        ∑ w, (F u w / d u - F v w / d v) ^ 2
      let M : ℝ := ∑ u ∈ Ap \ An σ, d u *
        ∑ w, (F u w / d u - μ w) ^ 2
      let S : ℝ := ∑ u, ∑ v, cM σ u v * (p u - p v) ^ 2
      let T : ℝ := ∑ u ∈ L σ ∩ An σ, d u * (p u - η σ) ^ 2
      let Uin : ℝ := ∑ u ∈ L σ ∩ An σ, d u * (p u - mbar) ^ 2
      let Uout : ℝ := ∑ u ∈ L σ \ An σ, d u * (p u - mbar) ^ 2
      let Sout : ℝ := ∑ u ∈ Ap \ An σ, d u * (p u - mbar) ^ 2
      let UL : ℝ := ∑ u ∈ L σ, d u * (p u - mbar) ^ 2
      have hdrop := fm_pot_drop d hd F Ap (An σ) (hAn σ) (cM σ) (hM0 σ) (hMsym σ)
        (hMsupp σ) (hMdeg σ)
      have hdrop' : E / 4 + M ≤ D σ := by
        simpa [E, M, D, μ] using hdrop
      have hS_le_E : S / lam ≤ E := by
        dsimp [S, E]
        rw [Finset.sum_div]
        apply Finset.sum_le_sum
        intro u _
        rw [Finset.sum_div]
        apply Finset.sum_le_sum
        intro v _
        have hp2 : (p u - p v) ^ 2 / lam ≤
            ∑ w, (F u w / d u - F v w / d v) ^ 2 := by
          rw [div_le_iff₀ hlam]
          calc
            (p u - p v) ^ 2 ≤ lam * ∑ w, (F u w / d u - F v w / d v) ^ 2 := hpair u v
            _ = (∑ w, (F u w / d u - F v w / d v) ^ 2) * lam := by ring
        calc
          cM σ u v * (p u - p v) ^ 2 / lam
              = cM σ u v * ((p u - p v) ^ 2 / lam) := by ring
          _ ≤ cM σ u v * ∑ w, (F u w / d u - F v w / d v) ^ 2 :=
                mul_le_mul_of_nonneg_left hp2 (hM0 σ u v)
      have hE4 : S / (4 * lam) ≤ E / 4 := by
        have hdiv := div_le_div_of_nonneg_right hS_le_E (by norm_num : (0 : ℝ) ≤ 4)
        calc
          S / (4 * lam) = (S / lam) / 4 := by
            field_simp [ne_of_gt hlam]
          _ ≤ E / 4 := hdiv
      have hS_sep : T / 24 ≤ S := by
        have hsep := hsepsum σ
        have hrew : (∑ u ∈ L σ ∩ An σ, (∑ v, cM σ u v) *
              (fmProj d F σ u - η σ) ^ 2) = T / 24 := by
          dsimp [T]
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro u hu
          rw [hdeg σ u hu]
          ring
        have hsep' : T / 24 ≤ S := by
          rw [← hrew]
          exact hsep
        exact hsep'
      have hT_ge : Uin / 9 ≤ T := by
        dsimp [Uin, T]
        rw [Finset.sum_div]
        apply Finset.sum_le_sum
        intro u hu
        have huL : u ∈ L σ := (Finset.mem_inter.mp hu).1
        have hhu := hc σ u huL
        have hdpos : 0 < d u := lt_of_lt_of_le zero_lt_one (hd u)
        calc
          d u * (p u - mbar) ^ 2 / 9 = d u * ((p u - mbar) ^ 2 / 9) := by ring
          _ ≤ d u * (p u - η σ) ^ 2 := mul_le_mul_of_nonneg_left hhu (le_of_lt hdpos)
      have hSout_ge : Sout / lam ≤ M := by
        dsimp [Sout, M]
        rw [Finset.sum_div]
        apply Finset.sum_le_sum
        intro u _
        have hp2 : (p u - mbar) ^ 2 / lam ≤
            ∑ w, (F u w / d u - μ w) ^ 2 := by
          rw [div_le_iff₀ hlam]
          calc
            (p u - mbar) ^ 2 ≤ lam * ∑ w, (F u w / d u - μ w) ^ 2 := hmean u
            _ = (∑ w, (F u w / d u - μ w) ^ 2) * lam := by ring
        calc
          d u * (p u - mbar) ^ 2 / lam
              = d u * ((p u - mbar) ^ 2 / lam) := by ring
          _ ≤ d u * ∑ w, (F u w / d u - μ w) ^ 2 :=
                mul_le_mul_of_nonneg_left hp2 (by linarith [hd u])
      have hUout_le : Uout ≤ Sout := by
        dsimp [Uout, Sout]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro u hu
          simp only [Finset.mem_sdiff] at hu ⊢
          exact ⟨hLAp σ hu.1, hu.2⟩
        · intro u _ _
          exact mul_nonneg (by linarith [hd u]) (sq_nonneg _)
      have hUout_term : Uout / (864 * lam) ≤ M := by
        have hnon : 0 ≤ Uout := by
          dsimp [Uout]
          exact Finset.sum_nonneg fun u _ => mul_nonneg (by linarith [hd u]) (sq_nonneg _)
        have h1 : Uout / lam ≤ Sout / lam :=
          div_le_div_of_nonneg_right hUout_le (le_of_lt hlam)
        have h2 : Uout / (864 * lam) ≤ Uout / lam := by
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 864 * lam) hlam]
          nlinarith [hnon, hlam]
        exact le_trans h2 (le_trans h1 hSout_ge)
      have hE4_term : Uin / (864 * lam) ≤ E / 4 := by
        have h1 : T / (96 * lam) ≤ S / (4 * lam) := by
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 96 * lam) (by positivity : (0 : ℝ) < 4 * lam)]
          nlinarith [hS_sep, hlam]
        have h2 : Uin / (864 * lam) ≤ T / (96 * lam) := by
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 864 * lam) (by positivity : (0 : ℝ) < 96 * lam)]
          nlinarith [hT_ge, hlam]
        exact le_trans h2 (le_trans h1 hE4)
      have hUL_ge : (Uin + Uout) / (864 * lam) ≤ E / 4 + M := by
        rw [add_div]
        exact add_le_add hE4_term hUout_term
      have hUinUout_eq : Uin + Uout = UL := by
        dsimp [Uin, Uout, UL]
        exact Finset.sum_inter_add_sum_sdiff (L σ) (An σ)
          (fun u => d u * (p u - mbar) ^ 2)
      have hL_le : UL / (864 * lam) ≤ E / 4 + M := by
        rw [← hUinUout_eq]
        exact hUL_ge
      have hQdiv : Qfull / 80 ≤ UL := by
        have hddσ := hdd σ
        dsimp [Qfull, UL, p, mbar, μ]
        convert hddσ using 2
      have hfinal : κ * Qfull ≤ E / 4 + M := by
        have h1 : Qfull / (80 * (864 * lam)) ≤ UL / (864 * lam) := by
          rw [← div_div]
          exact div_le_div_of_nonneg_right hQdiv (by positivity : (0 : ℝ) ≤ 864 * lam)
        have heq : κ * Qfull = Qfull / (80 * (864 * lam)) := by
          dsimp [κ]
          field_simp [ne_of_gt hlam]
          ring
        rw [heq]
        exact le_trans h1 hL_le
      have hD_bound : κ * Qfull ≤ D σ := le_trans hfinal hdrop'
      rw [hQ]
      exact hD_bound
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
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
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
