import Mathlib

/-!
# Cut-matching: the removed set stays sparse (LRW Lemma `set-R`, App. A) — task X4b

Generic charging argument. Rounds `t = 1, …, T` remove sets `S t ⊆ A` with
`δ(S t) ≤ φ·d(S t ∩ A_{t−1}) + φ/(6T²)·d(A)`, where `A_t = A ∖ (S 1 ∪ … ∪ S t)` and
`R_t = S 1 ∪ … ∪ S t`. For a subadditive cut function `δ` (`δ ∅ = 0`) and weights `d ≥ 0`:
`δ(R_t) ≤ φ d(R_t) + φ/(6T) d(A)`; and if `d(R_{t−1}) < d(A)/(6T)`, `d(S t) ≤ 0.6 d(A)` and
`T ≥ 3`, then `d(R_t) ≤ (2/3) d(A)`.

Frozen (manager-written).
-/

namespace BlockFlow.Approx

open Finset

variable {V : Type} [DecidableEq V] [Fintype V]

/-- `R_t = S 1 ∪ … ∪ S t`. -/
def removedUpTo (S : ℕ → Finset V) (t : ℕ) : Finset V := (Finset.Icc 1 t).biUnion S

/-- `A_t = A ∖ R_t`. -/
def activeAt (A : Finset V) (S : ℕ → Finset V) (t : ℕ) : Finset V := A \ removedUpTo S t

private lemma removedUpTo_succ (S : ℕ → Finset V) (t : ℕ) :
    removedUpTo S (t + 1) = removedUpTo S t ∪ S (t + 1) := by
  ext v
  simp only [removedUpTo, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_union]
  constructor
  · rintro ⟨s, ⟨hs1, hst⟩, hsv⟩
    rcases Nat.lt_or_ge s (t + 1) with hlt | hge
    · exact Or.inl ⟨s, ⟨hs1, by omega⟩, hsv⟩
    · have : s = t + 1 := by omega
      subst this
      exact Or.inr hsv
  · rintro (⟨s, ⟨hs1, hst⟩, hsv⟩ | hsv)
    · exact ⟨s, ⟨hs1, by omega⟩, hsv⟩
    · exact ⟨t + 1, ⟨by omega, le_rfl⟩, hsv⟩

private lemma removedUpTo_subset (A : Finset V) (S : ℕ → Finset V) {T : ℕ}
    (hSsub : ∀ s, 1 ≤ s → s ≤ T → S s ⊆ A) {t : ℕ} (ht : t ≤ T) :
    removedUpTo S t ⊆ A := by
  intro v hv
  simp only [removedUpTo, Finset.mem_biUnion, Finset.mem_Icc] at hv
  obtain ⟨s, ⟨hs1, hst⟩, hsv⟩ := hv
  exact hSsub s hs1 (le_trans hst ht) hsv

private lemma removed_sparse_aux (δ : Finset V → ℝ) (hδ0 : δ ∅ = 0)
    (hsub : ∀ X Y, δ (X ∪ Y) ≤ δ X + δ Y) (d : V → ℝ) (hd : ∀ v, 0 ≤ d v)
    (A : Finset V) (S : ℕ → Finset V) {T : ℕ} (hT : 0 < T) {φ : ℝ} (hφ : 0 ≤ φ)
    (hS : ∀ t, 1 ≤ t → t ≤ T → S t ⊆ A ∧
      δ (S t) ≤ φ * ∑ v ∈ S t ∩ activeAt A S (t - 1), d v +
        φ / (6 * (T : ℝ) ^ 2) * ∑ v ∈ A, d v)
    (t : ℕ) (ht : t ≤ T) :
    δ (removedUpTo S t) ≤ φ * ∑ v ∈ removedUpTo S t, d v +
      (t : ℝ) * (φ / (6 * (T : ℝ) ^ 2) * ∑ v ∈ A, d v) := by
  have hsumA : 0 ≤ ∑ v ∈ A, d v := Finset.sum_nonneg (fun v _ => hd v)
  induction t with
  | zero =>
      have hR0 : removedUpTo S 0 = ∅ := by
        ext v
        simp [removedUpTo]
      rw [hR0, Finset.sum_empty, hδ0]
      simp
  | succ t ih =>
      have htle : t ≤ T := by omega
      have ih' := ih htle
      have hsucc := removedUpTo_succ S t
      have hsub_step := hsub (removedUpTo S t) (S (t + 1))
      rw [← hsucc] at hsub_step
      have hSstep := hS (t + 1) (by omega) ht
      obtain ⟨hSsub, hSineq⟩ := hSstep
      have hSineq' : δ (S (t + 1)) ≤
          φ * ∑ v ∈ S (t + 1) ∩ activeAt A S t, d v +
            φ / (6 * (T : ℝ) ^ 2) * ∑ v ∈ A, d v := by
        simpa using hSineq
      have hsubset_inter : S (t + 1) ∩ activeAt A S t = S (t + 1) \ removedUpTo S t := by
        ext v
        simp only [activeAt, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hvS, hvA, hvR⟩
          exact ⟨hvS, hvR⟩
        · rintro ⟨hvS, hvR⟩
          exact ⟨hvS, hSsub hvS, hvR⟩
      have hdunion :
          ∑ v ∈ removedUpTo S (t + 1), d v =
            ∑ v ∈ removedUpTo S t, d v +
              ∑ v ∈ S (t + 1) \ removedUpTo S t, d v := by
        rw [hsucc, ← Finset.union_sdiff_self_eq_union
          (s := removedUpTo S t) (t := S (t + 1))]
        exact Finset.sum_union Finset.disjoint_sdiff
      have hcharge :
          δ (removedUpTo S t) + δ (S (t + 1)) ≤
            δ (removedUpTo S t) + (φ * ∑ v ∈ S (t + 1) ∩ activeAt A S t, d v +
              φ / (6 * (T : ℝ) ^ 2) * ∑ v ∈ A, d v) := by
        linarith [hSineq']
      have hcombine :
          φ * ∑ v ∈ removedUpTo S t, d v +
              ((t : ℝ) * (φ / (6 * (T : ℝ) ^ 2) * ∑ v ∈ A, d v)) +
            (φ * ∑ v ∈ S (t + 1) ∩ activeAt A S t, d v +
              φ / (6 * (T : ℝ) ^ 2) * ∑ v ∈ A, d v) =
          φ * ∑ v ∈ removedUpTo S (t + 1), d v +
            (((t + 1 : ℕ) : ℝ) * (φ / (6 * (T : ℝ) ^ 2) * ∑ v ∈ A, d v)) := by
        rw [hdunion, hsubset_inter]
        push_cast
        ring
      calc
        δ (removedUpTo S (t + 1))
            ≤ δ (removedUpTo S t) + δ (S (t + 1)) := hsub_step
        _ ≤ δ (removedUpTo S t) + (φ * ∑ v ∈ S (t + 1) ∩ activeAt A S t, d v +
              φ / (6 * (T : ℝ) ^ 2) * ∑ v ∈ A, d v) := hcharge
        _ ≤ (φ * ∑ v ∈ removedUpTo S t, d v +
              (t : ℝ) * (φ / (6 * (T : ℝ) ^ 2) * ∑ v ∈ A, d v)) +
              (φ * ∑ v ∈ S (t + 1) ∩ activeAt A S t, d v +
              φ / (6 * (T : ℝ) ^ 2) * ∑ v ∈ A, d v) := by
          gcongr
        _ = φ * ∑ v ∈ removedUpTo S (t + 1), d v +
              (((t + 1 : ℕ) : ℝ) * (φ / (6 * (T : ℝ) ^ 2) * ∑ v ∈ A, d v)) := hcombine

-- Sketch: δ(R_t) ≤ Σ_{s ≤ t} δ(S s) (subadditivity, induction); the sets S s ∩ A_{s−1} are pairwise
-- disjoint and contained in R_t, so Σ φ d(S s ∩ A_{s−1}) ≤ φ d(R_t) (d ≥ 0); and
-- t · φ/(6T²) d(A) ≤ φ/(6T) d(A) for t ≤ T.
theorem removed_sparse (δ : Finset V → ℝ) (hδ0 : δ ∅ = 0)
    (hsub : ∀ X Y, δ (X ∪ Y) ≤ δ X + δ Y) (d : V → ℝ) (hd : ∀ v, 0 ≤ d v)
    (A : Finset V) (S : ℕ → Finset V) {T : ℕ} (hT : 0 < T) {φ : ℝ} (hφ : 0 ≤ φ)
    (hS : ∀ t, 1 ≤ t → t ≤ T → S t ⊆ A ∧
      δ (S t) ≤ φ * ∑ v ∈ S t ∩ activeAt A S (t - 1), d v +
        φ / (6 * (T : ℝ) ^ 2) * ∑ v ∈ A, d v)
    (t : ℕ) (ht : t ≤ T) :
    δ (removedUpTo S t) ≤ φ * ∑ v ∈ removedUpTo S t, d v + φ / (6 * T) * ∑ v ∈ A, d v := by
  have hsumA : 0 ≤ ∑ v ∈ A, d v := Finset.sum_nonneg (fun v _ => hd v)
  have hmain := removed_sparse_aux δ hδ0 hsub d hd A S hT hφ hS t ht
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have htle : (t : ℝ) ≤ T := by exact_mod_cast ht
  have hcoeff : (t : ℝ) * (φ / (6 * (T : ℝ) ^ 2) * ∑ v ∈ A, d v) ≤
      φ / (6 * T) * ∑ v ∈ A, d v := by
    have hden : (0 : ℝ) < 6 * (T : ℝ) ^ 2 := by positivity
    have hcoef : (t : ℝ) * (φ / (6 * (T : ℝ) ^ 2)) ≤ φ / (6 * T) := by
      have h1 : (t : ℝ) / (6 * (T : ℝ) ^ 2) ≤ 1 / (6 * T) := by
        rw [div_le_div_iff₀ hden (by positivity)]
        nlinarith [mul_nonneg hTpos.le hTpos.le, hTpos, htle, sq_nonneg (T : ℝ)]
      have heq : (t : ℝ) * (φ / (6 * (T : ℝ) ^ 2)) = φ * ((t : ℝ) / (6 * (T : ℝ) ^ 2)) := by ring
      rw [heq]
      have hφ1 : φ * ((t : ℝ) / (6 * (T : ℝ) ^ 2)) ≤ φ * (1 / (6 * T)) :=
        mul_le_mul_of_nonneg_left h1 hφ
      have hφ2 : φ * (1 / (6 * T)) = φ / (6 * T) := by ring
      rwa [hφ2] at hφ1
    have hrewrite : (t : ℝ) * (φ / (6 * (T : ℝ) ^ 2) * ∑ v ∈ A, d v)
        = ((t : ℝ) * (φ / (6 * (T : ℝ) ^ 2))) * ∑ v ∈ A, d v := by ring
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_right hcoef hsumA
  linarith

-- Sketch: d(R_t) ≤ d(R_{t−1}) + d(S t) < d(A)/(6T) + 0.6 d(A) ≤ (2/3) d(A) for T ≥ 3.
theorem removed_small (d : V → ℝ) (hd : ∀ v, 0 ≤ d v) (A : Finset V) (S : ℕ → Finset V)
    {T t : ℕ} (hT : 3 ≤ T) (ht : 1 ≤ t)
    (hprev : ∑ v ∈ removedUpTo S (t - 1), d v < (∑ v ∈ A, d v) / (6 * T))
    (hSt : ∑ v ∈ S t, d v ≤ 0.6 * ∑ v ∈ A, d v) :
    ∑ v ∈ removedUpTo S t, d v ≤ 2 / 3 * ∑ v ∈ A, d v := by
  have hsumA : 0 ≤ ∑ v ∈ A, d v := Finset.sum_nonneg (fun v _ => hd v)
  have hR : removedUpTo S t = removedUpTo S (t - 1) ∪ S t := by
    have h := removedUpTo_succ S (t - 1)
    have ht1 : t - 1 + 1 = t := by omega
    simpa [ht1] using h
  have hsum_union_le :
      ∑ v ∈ removedUpTo S (t - 1) ∪ S t, d v ≤
        ∑ v ∈ removedUpTo S (t - 1), d v + ∑ v ∈ S t, d v := by
    have hsplit : ∑ v ∈ removedUpTo S (t - 1) ∪ S t, d v =
        ∑ v ∈ removedUpTo S (t - 1), d v +
          ∑ v ∈ S t \ removedUpTo S (t - 1), d v := by
      rw [← Finset.union_sdiff_self_eq_union
        (s := removedUpTo S (t - 1)) (t := S t)]
      exact Finset.sum_union Finset.disjoint_sdiff
    have hsd : ∑ v ∈ S t \ removedUpTo S (t - 1), d v ≤ ∑ v ∈ S t, d v :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun v _ _ => hd v)
    linarith
  have hTreal : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hfrac : (∑ v ∈ A, d v) / (6 * (T : ℝ)) ≤ (∑ v ∈ A, d v) / 18 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hsumA, hTreal]
  have hprev' : ∑ v ∈ removedUpTo S (t - 1), d v < (∑ v ∈ A, d v) / (6 * (T : ℝ)) := by
    simpa using hprev
  have hstep :
      ∑ v ∈ removedUpTo S t, d v ≤
        (∑ v ∈ A, d v) / (6 * (T : ℝ)) + 0.6 * ∑ v ∈ A, d v := by
    rw [hR]
    linarith [hsum_union_le, hprev', hSt]
  nlinarith [hstep, hfrac, hsumA]

end BlockFlow.Approx
