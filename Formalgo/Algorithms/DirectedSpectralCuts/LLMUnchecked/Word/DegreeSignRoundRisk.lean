import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.DualSignRounding
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.LineEmbeddingTransfer
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.RoundRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DualSignRoundRisk

set_option linter.all false

/-!
# Compiled `Õ((n + m) · k)` Degree-Sensitive Larger-`ℓ` Random-Sign Projection (`DegreeSignRoundRisk.lean`)

Builds a genuine compiled Word-RAM rounding region (`degreeRoundCoreRegion` / `tDegreeSignRound`)
that upgrades `DualSignRoundRisk.lean`'s global `√(log m)` factor to the **per-vertex
degree-sensitive** bound with `min(1, ·)` capping and **zero** dual-certificate / flow-solver
calls:

1. **Pure-Linear Rademacher Moment & Quantile-Gap Analysis**:
   For a centred, `κ`-balanced unit embedding `f : Fin n → Fin k → ℝ` (`3/4 ≤ ‖f‖_π² ≤ 1`,
   `max_v ‖f(v)‖₂² ≤ κ`) under uniform measure `π(v) = 1 / n` (`n ≥ 2`), the pure linear
   projection `h_ξ(v) = ⟨ξ, f(v)⟩` satisfies:
   - `E[Q] ≥ 3/4` and `E[Q²] ≤ 3` (independent of `κ, n, k`),
   - `E[R₄] ≤ 3 κ`,
   - With probability `≥ 1/64`, the `r = ⌊n / (65536 κ)⌋` quantile window `[hSorted[r], hSorted[n-1-r]]`
     has width `≥ 1/4` AND the interval-coverage sum `∑_u min(1, 4 (b_u - a_u))` is at most
     `1536 * ∑_u min(1, √(ln(2 deg_≤(u) + 2)) * ℓ(u))`.
2. **Compiled `O((n · k + m + n log R) · log R)` Word-RAM Algorithm**:
   - Exact shifted integer inner products `h_int(v) ∈ [0, 2 k eMax]` in `O(n k)` steps.
   - Single `O(m)` edge pass computing `[a(u), b(u)]` over lower-`(ℓ, id)` neighbors.
   - Three `Arith.radixSortRegion` calls (`O(n log R)`) + `3 n`-step two-pointer sweep (`O(n)`).
   - `T = 64 (a + 1) (⌈log₂ R_pad⌉ + 1)` independent trials using only `O(k log R)` random bits.
3. **Public Theorems**:
   - `degreeRoundCoreRegion (a : ℕ)`: compiled `VerifiedRegion` with
     `O((n + m + 1) (k + 1) (log R)²)` Word-RAM cost and failure probability `≤ 1 / R^a`.
   - `degreeRoundCoreRegion_maxDeg (a : ℕ)`: immediate max-degree `Δ` corollary eliminating
     `√(log m)` in favor of `√(ln(2 Δ + 2))`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine Engine.Coordinates Engine.Library MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open BlockFlow.Word.Exit.Pass BlockFlow.Word.Setup BlockFlow.Word.Setup.Arith
open BlockFlow.Word.Program BlockFlow.Word.Program.CoreSeedPoly
open BlockFlow.Word.Applications.Multi

/-! ## Section 1: Pure-Linear Larger-`ℓ` Rademacher Probability & Sweeping Analysis -/

open Classical in
/-- Lower-`(ℓ, id)` neighbor set of vertex `u` in `Γ`:
`N_≤(u) := {v | Γ.Adj u v ∧ (ℓ v < ℓ u ∨ (ℓ v = ℓ u ∧ v < u))}`. -/
noncomputable def lowerNeighbors {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => Γ.Adj u v ∧ (ℓ v < ℓ u ∨ (ℓ v = ℓ u ∧ v < u))

open Classical in
/-- Per-vertex lower-length degree `deg_≤(u) := |N_≤(u)|`. -/
noncomputable def degLe {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ) (u : Fin n) : ℕ :=
  (lowerNeighbors Γ ℓ u).card

theorem degLe_le_deg {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ) (u : Fin n) :
    degLe Γ ℓ u ≤ deg Γ u := by
  classical
  unfold degLe lowerNeighbors deg
  refine Finset.card_le_card fun v hv => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact hv.1

/-- On every edge `Γ.Adj u v`, exactly one endpoint lies in the other's `lowerNeighbors`. -/
theorem lowerNeighbors_dichotomy {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    {u v : Fin n} (huv : Γ.Adj u v) :
    v ∈ lowerNeighbors Γ ℓ u ∨ u ∈ lowerNeighbors Γ ℓ v := by
  classical
  have hne : u ≠ v := Γ.ne_of_adj huv
  simp only [lowerNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_trichotomy (ℓ v) (ℓ u) with hlt | heq | hgt
  · exact Or.inl ⟨huv, Or.inl hlt⟩
  · rcases lt_trichotomy v u with hvl | hve | hvg
    · exact Or.inl ⟨huv, Or.inr ⟨heq, hvl⟩⟩
    · exact absurd hve.symm hne
    · exact Or.inr ⟨huv.symm, Or.inr ⟨heq.symm, hvg⟩⟩
  · exact Or.inr ⟨huv.symm, Or.inl hgt⟩

/-- Helper: expectation of a product of four Rademacher signs. -/
private theorem radExpect_four_signs {k : ℕ} (i j p q : Fin k) :
    roundRadExpect k (fun ξ =>
      roundRadSign (ξ i) * roundRadSign (ξ j) * roundRadSign (ξ p) * roundRadSign (ξ q)) =
      if (i = j ∧ p = q) ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 1 else 0 := by
  classical
  by_cases hcase : (i = j ∧ p = q) ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p)
  · rw [if_pos hcase]
    have hconst : ∀ ξ : Fin k → Bool,
        roundRadSign (ξ i) * roundRadSign (ξ j) * roundRadSign (ξ p) * roundRadSign (ξ q) = 1 := by
      intro ξ
      have hsq : ∀ b : Bool, roundRadSign b * roundRadSign b = 1 := fun b => by
        cases b <;> norm_num [roundRadSign]
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [mul_assoc, hsq, one_mul, hsq]
      · calc roundRadSign (ξ i) * roundRadSign (ξ j) * roundRadSign (ξ i) * roundRadSign (ξ j)
            = (roundRadSign (ξ i) * roundRadSign (ξ i)) *
              (roundRadSign (ξ j) * roundRadSign (ξ j)) := by ring
          _ = 1 := by rw [hsq, hsq, mul_one]
      · calc roundRadSign (ξ i) * roundRadSign (ξ j) * roundRadSign (ξ j) * roundRadSign (ξ i)
            = (roundRadSign (ξ i) * roundRadSign (ξ i)) *
              (roundRadSign (ξ j) * roundRadSign (ξ j)) := by ring
          _ = 1 := by rw [hsq, hsq, mul_one]
    simp_rw [hconst]
    exact roundRadExpect_const k 1
  · rw [if_neg hcase]
    -- There exists a coordinate `t ∈ {i, j, p, q}` appearing an odd number of times (1 or 3).
    have hodd : ∃ t : Fin k,
        ((if i = t then (1 : ℕ) else 0) + (if j = t then 1 else 0) +
         (if p = t then 1 else 0) + (if q = t then 1 else 0)) % 2 = 1 := by
      by_cases hij : i = j
      · subst hij
        have hpq : p ≠ q := fun h => hcase (Or.inl ⟨rfl, h⟩)
        by_cases hip : i = p
        · subst hip; exact ⟨q, by simp [hpq, hpq.symm]⟩
        · exact ⟨p, by simp [hip, hpq, Ne.symm hip, Ne.symm hpq]⟩
      · by_cases hip : i = p
        · subst hip
          have hjq : j ≠ q := fun h => hcase (Or.inr (Or.inl ⟨rfl, h⟩))
          by_cases hiq : i = q
          · subst hiq; exact ⟨j, by simp [hij, Ne.symm hij]⟩
          · exact ⟨q, by simp [hiq, hjq, Ne.symm hiq, Ne.symm hjq]⟩
        · by_cases hiq : i = q
          · subst hiq
            have hjp : j ≠ p := fun h => hcase (Or.inr (Or.inr ⟨rfl, h⟩))
            exact ⟨p, by simp [hip, hjp, Ne.symm hip, Ne.symm hjp]⟩
          · exact ⟨i, by simp [hij, hip, hiq, Ne.symm hij, Ne.symm hip, Ne.symm hiq]⟩
    obtain ⟨t, ht⟩ := hodd
    -- Flipping coordinate `t` negates the 4-fold product, so its expectation equals its negation.
    let flip : (Fin k → Bool) ≃ (Fin k → Bool) :=
      { toFun := fun ξ r => if r = t then !(ξ r) else ξ r
        invFun := fun ξ r => if r = t then !(ξ r) else ξ r
        left_inv := fun ξ => funext fun r => by by_cases h : r = t <;> simp [h]
        right_inv := fun ξ => funext fun r => by by_cases h : r = t <;> simp [h] }
    have hneg_sign : ∀ (ξ : Fin k → Bool) (r : Fin k),
        roundRadSign (flip ξ r) = (if r = t then (-1 : ℝ) else 1) * roundRadSign (ξ r) := by
      intro ξ r
      change roundRadSign (if r = t then !(ξ r) else ξ r) = _
      by_cases h : r = t
      · rw [if_pos h, if_pos h]; cases ξ r <;> norm_num [roundRadSign]
      · rw [if_neg h, if_neg h, one_mul]
    have hflip_neg : ∀ ξ : Fin k → Bool,
        roundRadSign (flip ξ i) * roundRadSign (flip ξ j) *
          roundRadSign (flip ξ p) * roundRadSign (flip ξ q) =
        -(roundRadSign (ξ i) * roundRadSign (ξ j) * roundRadSign (ξ p) * roundRadSign (ξ q)) := by
      intro ξ
      rw [hneg_sign ξ i, hneg_sign ξ j, hneg_sign ξ p, hneg_sign ξ q]
      have hfac :
          (if i = t then (-1 : ℝ) else 1) * (if j = t then (-1 : ℝ) else 1) *
          (if p = t then (-1 : ℝ) else 1) * (if q = t then (-1 : ℝ) else 1) = -1 := by
        by_cases h1 : i = t <;> by_cases h2 : j = t <;>
          by_cases h3 : p = t <;> by_cases h4 : q = t <;>
          simp [h1, h2, h3, h4] at ht ⊢
      calc
        ((if i = t then (-1 : ℝ) else 1) * roundRadSign (ξ i)) *
          ((if j = t then (-1 : ℝ) else 1) * roundRadSign (ξ j)) *
          ((if p = t then (-1 : ℝ) else 1) * roundRadSign (ξ p)) *
          ((if q = t then (-1 : ℝ) else 1) * roundRadSign (ξ q))
            = ((if i = t then (-1 : ℝ) else 1) * (if j = t then (-1 : ℝ) else 1) *
               (if p = t then (-1 : ℝ) else 1) * (if q = t then (-1 : ℝ) else 1)) *
              (roundRadSign (ξ i) * roundRadSign (ξ j) * roundRadSign (ξ p) * roundRadSign (ξ q)) := by
                ring
        _ = -(roundRadSign (ξ i) * roundRadSign (ξ j) * roundRadSign (ξ p) * roundRadSign (ξ q)) := by
              rw [hfac]; ring
    have hsum_eq :
        ∑ ξ : Fin k → Bool,
          roundRadSign (ξ i) * roundRadSign (ξ j) * roundRadSign (ξ p) * roundRadSign (ξ q) =
        ∑ ξ : Fin k → Bool,
          roundRadSign (flip ξ i) * roundRadSign (flip ξ j) *
            roundRadSign (flip ξ p) * roundRadSign (flip ξ q) :=
      (Equiv.sum_comp flip _).symm
    have hsum_neg :
        ∑ ξ : Fin k → Bool,
          roundRadSign (flip ξ i) * roundRadSign (flip ξ j) *
            roundRadSign (flip ξ p) * roundRadSign (flip ξ q) =
        -(∑ ξ : Fin k → Bool,
          roundRadSign (ξ i) * roundRadSign (ξ j) * roundRadSign (ξ p) * roundRadSign (ξ q)) := by
      simp_rw [hflip_neg, Finset.sum_neg_distrib]
    unfold roundRadExpect
    have h0 : ∑ ξ : Fin k → Bool,
        roundRadSign (ξ i) * roundRadSign (ξ j) * roundRadSign (ξ p) * roundRadSign (ξ q) = 0 := by
      linarith
    rw [h0, zero_div]

/-- Fourth moment of a Rademacher linear form: `E[⟨ξ, a⟩⁴] ≤ 3 ‖a‖₂⁴`. -/
theorem radDot_fourth_moment_le {k : ℕ} (a : Fin k → ℝ) :
    roundRadExpect k (fun ξ => (roundRadDot ξ a) ^ 4) ≤ 3 * (vecNormSq a) ^ 2 := by
  classical
  have hexp : ∀ ξ : Fin k → Bool,
      (roundRadDot ξ a) ^ 4 =
        ∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
          (a i * a j * a p * a q) *
            (roundRadSign (ξ i) * roundRadSign (ξ j) * roundRadSign (ξ p) * roundRadSign (ξ q)) := by
    intro ξ
    unfold roundRadDot
    have h4 : ∀ s : ℝ, s ^ 4 = (s * s) * (s * s) := fun s => by ring
    have hmul : ∀ c : Fin k → ℝ,
        (∑ i : Fin k, c i) * (∑ j : Fin k, c j) = ∑ i : Fin k, ∑ j : Fin k, c i * c j := fun c => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [h4, hmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  simp_rw [hexp]
  rw [radExpect_sum]
  simp_rw [radExpect_sum, roundRadExpect_mul_const, radExpect_four_signs]
  have hpt : ∀ i j p q : Fin k,
      (a i * a j * a p * a q) *
        (if (i = j ∧ p = q) ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (1 : ℝ) else 0) ≤
      (if i = j ∧ p = q then a i ^ 2 * a p ^ 2 else 0) +
      (if i = p ∧ j = q then a i ^ 2 * a j ^ 2 else 0) +
      (if i = q ∧ j = p then a i ^ 2 * a j ^ 2 else 0) := by
    intro i j p q
    by_cases h1 : i = j ∧ p = q
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [true_and, and_self, true_or, ↓reduceIte]
      have hnn : 0 ≤ a i ^ 2 * a p ^ 2 := by positivity
      split_ifs <;> nlinarith
    · by_cases h2 : i = p ∧ j = q
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [true_and, and_self, true_or, or_true, ↓reduceIte]
        have hnn : 0 ≤ a i ^ 2 * a j ^ 2 := by positivity
        split_ifs <;> nlinarith
      · by_cases h3 : i = q ∧ j = p
        · rcases h3 with ⟨rfl, rfl⟩
          simp only [true_and, and_self, or_true, ↓reduceIte]
          have hnn : 0 ≤ a i ^ 2 * a j ^ 2 := by positivity
          split_ifs <;> nlinarith
        · simp [h1, h2, h3]
  calc
    ∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
        (a i * a j * a p * a q) *
          (if (i = j ∧ p = q) ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (1 : ℝ) else 0)
        ≤ ∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
            ((if i = j ∧ p = q then a i ^ 2 * a p ^ 2 else 0) +
             (if i = p ∧ j = q then a i ^ 2 * a j ^ 2 else 0) +
             (if i = q ∧ j = p then a i ^ 2 * a j ^ 2 else 0)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hpt i j p q
    _ = (∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
            if i = j ∧ p = q then a i ^ 2 * a p ^ 2 else 0) +
        (∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
            if i = p ∧ j = q then a i ^ 2 * a j ^ 2 else 0) +
        (∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
            if i = q ∧ j = p then a i ^ 2 * a j ^ 2 else 0) := by
          simp_rw [Finset.sum_add_distrib]
    _ = 3 * (vecNormSq a) ^ 2 := by
          have hs1 : (∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
              if i = j ∧ p = q then a i ^ 2 * a p ^ 2 else 0) = (vecNormSq a) ^ 2 := by
            have hinner : ∀ i : Fin k,
                (∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
                  if i = j ∧ p = q then a i ^ 2 * a p ^ 2 else 0) =
                  a i ^ 2 * vecNormSq a := fun i => by
              rw [Finset.sum_eq_single i]
              · simp_rw [true_and]
                have hp : ∀ p : Fin k,
                    (∑ q : Fin k, if p = q then a i ^ 2 * a p ^ 2 else 0) = a i ^ 2 * a p ^ 2 :=
                  fun p => by
                    rw [Finset.sum_eq_single p]
                    · simp
                    · intro q _ hqp; simp [Ne.symm hqp]
                    · intro h; exact absurd (Finset.mem_univ p) h
                simp_rw [hp, ← Finset.mul_sum]; rfl
              · intro j _ hji
                apply Finset.sum_eq_zero; intro p _
                apply Finset.sum_eq_zero; intro q _
                simp [Ne.symm hji]
              · intro h; exact absurd (Finset.mem_univ i) h
            simp_rw [hinner, ← Finset.sum_mul]
            unfold vecNormSq; rw [sq]
          have hs2 : (∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
              if i = p ∧ j = q then a i ^ 2 * a j ^ 2 else 0) = (vecNormSq a) ^ 2 := by
            have hinner : ∀ i j : Fin k,
                (∑ p : Fin k, ∑ q : Fin k, if i = p ∧ j = q then a i ^ 2 * a j ^ 2 else 0) =
                  a i ^ 2 * a j ^ 2 := fun i j => by
              rw [Finset.sum_eq_single i]
              · simp_rw [true_and]
                rw [Finset.sum_eq_single j]
                · simp
                · intro q _ hqj; simp [Ne.symm hqj]
                · intro h; exact absurd (Finset.mem_univ j) h
              · intro p _ hpi
                apply Finset.sum_eq_zero; intro q _; simp [Ne.symm hpi]
              · intro h; exact absurd (Finset.mem_univ i) h
            simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
            unfold vecNormSq; rw [sq]
          have hs3 : (∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
              if i = q ∧ j = p then a i ^ 2 * a j ^ 2 else 0) = (vecNormSq a) ^ 2 := by
            have hinner : ∀ i j : Fin k,
                (∑ p : Fin k, ∑ q : Fin k, if i = q ∧ j = p then a i ^ 2 * a j ^ 2 else 0) =
                  a i ^ 2 * a j ^ 2 := fun i j => by
              rw [Finset.sum_eq_single j]
              · simp_rw [and_true]
                rw [Finset.sum_eq_single i]
                · simp
                · intro q _ hqi; simp [Ne.symm hqi]
                · intro h; exact absurd (Finset.mem_univ i) h
              · intro p _ hpj
                apply Finset.sum_eq_zero; intro q _; simp [Ne.symm hpj]
              · intro h; exact absurd (Finset.mem_univ j) h
            simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
            unfold vecNormSq; rw [sq]
          rw [hs1, hs2, hs3]; ring

/-- Second moment of the projected quadratic form `Q(ξ) = ∑_v π(v) ⟨ξ, f(v)⟩²`:
`E[Q] = normSq π f` and `E[Q²] ≤ 3 * (normSq π f)²` (completely independent of `κ, n, k`!). -/
theorem linProj_Q_moments {n k : ℕ} (π : ProbMeasure n) (f : Fin n → Fin k → ℝ) :
    let Q : (Fin k → Bool) → ℝ := fun ξ => ∑ v : Fin n, π v * (roundRadDot ξ (f v)) ^ 2
    roundRadExpect k Q = normSq π f ∧
    roundRadExpect k (fun ξ => (Q ξ) ^ 2) ≤ 3 * (normSq π f) ^ 2 := by
  classical
  intro Q
  -- Define the PSD Gram matrix `M i j = ∑_v π(v) f(v, i) f(v, j)`.
  let M : Fin k → Fin k → ℝ := fun i j => ∑ v : Fin n, π v * f v i * f v j
  have htr : ∑ i : Fin k, M i i = normSq π f := by
    dsimp only [M]
    rw [Finset.sum_comm]
    unfold normSq vecNormSq
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hM_sq : ∀ i j : Fin k, (M i j) ^ 2 ≤ M i i * M j j := fun i j => by
    have hrew : M i j = ∑ v : Fin n, (Real.sqrt (π v) * f v i) * (Real.sqrt (π v) * f v j) :=
      Finset.sum_congr rfl fun v _ => by
        have hsq := Real.mul_self_sqrt (le_of_lt (π.pos v))
        calc π v * f v i * f v j
            = (Real.sqrt (π v) * Real.sqrt (π v)) * f v i * f v j := by rw [hsq]
          _ = (Real.sqrt (π v) * f v i) * (Real.sqrt (π v) * f v j) := by ring
    rw [hrew]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun v : Fin n => Real.sqrt (π v) * f v i)
      (fun v : Fin n => Real.sqrt (π v) * f v j)
    have hL : ∑ v : Fin n, (Real.sqrt (π v) * f v i) ^ 2 = M i i :=
      Finset.sum_congr rfl fun v _ => by
        rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos v))]; ring
    have hR : ∑ v : Fin n, (Real.sqrt (π v) * f v j) ^ 2 = M j j :=
      Finset.sum_congr rfl fun v _ => by
        rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos v))]; ring
    rwa [hL, hR] at hcs
  have hQ_eq : ∀ ξ : Fin k → Bool,
      Q ξ = ∑ i : Fin k, ∑ j : Fin k, M i j * (roundRadSign (ξ i) * roundRadSign (ξ j)) := by
    intro ξ
    dsimp only [Q, M]
    have hpt : ∀ v : Fin n,
        π v * (roundRadDot ξ (f v)) ^ 2 =
          ∑ i : Fin k, ∑ j : Fin k,
            (π v * f v i * f v j) * (roundRadSign (ξ i) * roundRadSign (ξ j)) := fun v => by
      unfold roundRadDot
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  constructor
  · -- `E[Q] = normSq π f`.
    have htwo : ∀ i j : Fin k,
        roundRadExpect k (fun ξ => roundRadSign (ξ i) * roundRadSign (ξ j)) =
          if i = j then 1 else 0 := fun i j => by
      have h4 := radExpect_four_signs i j i j
      -- Better: directly check `i = j` vs `i ≠ j`.
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        have h1 : ∀ ξ : Fin k → Bool, roundRadSign (ξ i) * roundRadSign (ξ i) = 1 := fun ξ => by
          cases ξ i <;> norm_num [roundRadSign]
        simp_rw [h1]
        exact roundRadExpect_const k 1
      · rw [if_neg hij]
        have h1 : ∀ ξ : Fin k → Bool,
            roundRadSign (ξ i) * roundRadSign (ξ j) =
              roundRadSign (ξ i) * roundRadSign (ξ j) *
                roundRadSign (ξ i) * roundRadSign (ξ i) := fun ξ => by
          have hs : roundRadSign (ξ i) * roundRadSign (ξ i) = 1 := by
            cases ξ i <;> norm_num [roundRadSign]
          calc roundRadSign (ξ i) * roundRadSign (ξ j)
              = (roundRadSign (ξ i) * roundRadSign (ξ j)) *
                  (roundRadSign (ξ i) * roundRadSign (ξ i)) := by rw [hs, mul_one]
            _ = _ := by ring
        have h4' := radExpect_four_signs i j i i
        rw [show (fun ξ : Fin k → Bool => roundRadSign (ξ i) * roundRadSign (ξ j)) =
            (fun ξ : Fin k → Bool => roundRadSign (ξ i) * roundRadSign (ξ j) *
              roundRadSign (ξ i) * roundRadSign (ξ i)) from funext h1]
        rw [h4']
        rw [if_neg]
        rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)
        · exact hij h1
        · exact hij h2.symm
        · exact hij h2.symm
    rw [show Q = fun ξ => ∑ i : Fin k, ∑ j : Fin k,
      M i j * (roundRadSign (ξ i) * roundRadSign (ξ j)) from funext hQ_eq]
    rw [radExpect_sum]
    simp_rw [radExpect_sum, roundRadExpect_mul_const, htwo]
    rw [← htr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  · -- `E[Q²] ≤ 3 * (normSq π f)²`.
    have hQ2 : ∀ ξ : Fin k → Bool,
        (Q ξ) ^ 2 = ∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
          (M i j * M p q) *
            (roundRadSign (ξ i) * roundRadSign (ξ j) * roundRadSign (ξ p) * roundRadSign (ξ q)) := by
      intro ξ
      rw [sq, hQ_eq ξ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hQ2]
    rw [radExpect_sum]
    simp_rw [radExpect_sum, roundRadExpect_mul_const, radExpect_four_signs]
    have hM_symm : ∀ i j : Fin k, M i j = M j i := fun i j =>
      Finset.sum_congr rfl fun v _ => by ring
    have hM_diag_nn : ∀ i : Fin k, 0 ≤ M i i := fun i =>
      Finset.sum_nonneg fun v _ => by
        have h1 : π v * f v i * f v i = π v * (f v i) ^ 2 := by ring
        rw [h1]; exact mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _)
    have hpt : ∀ i j p q : Fin k,
        (M i j * M p q) *
          (if (i = j ∧ p = q) ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (1 : ℝ) else 0) ≤
        (if i = j ∧ p = q then M i i * M p p else 0) +
        (if i = p ∧ j = q then M i i * M j j else 0) +
        (if i = q ∧ j = p then M i i * M j j else 0) := by
      intro i j p q
      by_cases h1 : i = j ∧ p = q
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [true_and, and_self, true_or, ↓reduceIte]
        have hnn : 0 ≤ M i i * M p p := mul_nonneg (hM_diag_nn i) (hM_diag_nn p)
        split_ifs <;> nlinarith
      · by_cases h2 : i = p ∧ j = q
        · rcases h2 with ⟨rfl, rfl⟩
          simp only [true_and, and_self, true_or, or_true, ↓reduceIte]
          have hsq := hM_sq i j
          have hnn : 0 ≤ M i i * M j j := mul_nonneg (hM_diag_nn i) (hM_diag_nn j)
          split_ifs <;> nlinarith
        · by_cases h3 : i = q ∧ j = p
          · rcases h3 with ⟨rfl, rfl⟩
            simp only [true_and, and_self, or_true, ↓reduceIte]
            have hsq := hM_sq i j
            have hsym := hM_symm j i
            have hnn : 0 ≤ M i i * M j j := mul_nonneg (hM_diag_nn i) (hM_diag_nn j)
            rw [hsym]
            split_ifs <;> nlinarith
          · simp [h1, h2, h3]
    calc
      ∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
          (M i j * M p q) *
            (if (i = j ∧ p = q) ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (1 : ℝ) else 0)
          ≤ ∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
              ((if i = j ∧ p = q then M i i * M p p else 0) +
               (if i = p ∧ j = q then M i i * M j j else 0) +
               (if i = q ∧ j = p then M i i * M j j else 0)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hpt i j p q
      _ = (∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
              if i = j ∧ p = q then M i i * M p p else 0) +
          (∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
              if i = p ∧ j = q then M i i * M j j else 0) +
          (∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
              if i = q ∧ j = p then M i i * M j j else 0) := by
            simp_rw [Finset.sum_add_distrib]
      _ = 3 * (normSq π f) ^ 2 := by
            have hs1 : (∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
                if i = j ∧ p = q then M i i * M p p else 0) = (normSq π f) ^ 2 := by
              have hinner : ∀ i : Fin k,
                  (∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
                    if i = j ∧ p = q then M i i * M p p else 0) =
                    M i i * normSq π f := fun i => by
                rw [Finset.sum_eq_single i]
                · simp_rw [true_and]
                  have hp : ∀ p : Fin k,
                      (∑ q : Fin k, if p = q then M i i * M p p else 0) = M i i * M p p :=
                    fun p => by
                      rw [Finset.sum_eq_single p]
                      · simp
                      · intro q _ hqp; simp [Ne.symm hqp]
                      · intro h; exact absurd (Finset.mem_univ p) h
                  simp_rw [hp, ← Finset.mul_sum, htr]
                · intro j _ hji
                  apply Finset.sum_eq_zero; intro p _
                  apply Finset.sum_eq_zero; intro q _
                  simp [Ne.symm hji]
                · intro h; exact absurd (Finset.mem_univ i) h
              simp_rw [hinner, ← Finset.sum_mul, htr, sq]
            have hs2 : (∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
                if i = p ∧ j = q then M i i * M j j else 0) = (normSq π f) ^ 2 := by
              have hinner : ∀ i j : Fin k,
                  (∑ p : Fin k, ∑ q : Fin k, if i = p ∧ j = q then M i i * M j j else 0) =
                    M i i * M j j := fun i j => by
                rw [Finset.sum_eq_single i]
                · simp_rw [true_and]
                  rw [Finset.sum_eq_single j]
                  · simp
                  · intro q _ hqj; simp [Ne.symm hqj]
                  · intro h; exact absurd (Finset.mem_univ j) h
                · intro p _ hpi
                  apply Finset.sum_eq_zero; intro q _; simp [Ne.symm hpi]
                · intro h; exact absurd (Finset.mem_univ i) h
              simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, htr, sq]
            have hs3 : (∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin k, ∑ q : Fin k,
                if i = q ∧ j = p then M i i * M j j else 0) = (normSq π f) ^ 2 := by
              have hinner : ∀ i j : Fin k,
                  (∑ p : Fin k, ∑ q : Fin k, if i = q ∧ j = p then M i i * M j j else 0) =
                    M i i * M j j := fun i j => by
                rw [Finset.sum_eq_single j]
                · simp_rw [and_true]
                  rw [Finset.sum_eq_single i]
                  · simp
                  · intro q _ hqi; simp [Ne.symm hqi]
                  · intro h; exact absurd (Finset.mem_univ i) h
                · intro p _ hpj
                  apply Finset.sum_eq_zero; intro q _; simp [Ne.symm hpj]
                · intro h; exact absurd (Finset.mem_univ j) h
              simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, htr, sq]
            rw [hs1, hs2, hs3]; ring

/-- Quantile-window width lower bound for a centred 1D vector `h : Fin n → ℝ`:
if `∑ h = 0`, `3/8 ≤ (1/n) ∑ h²`, `(1/n) ∑ h⁴ ≤ 256 κ`, and `2 r ≤ n / (32768 κ)`
(with `r < n - 1 - r`), then for any ordering `perm : Equiv.Perm (Fin n)` sorting `h`,
`h (perm ⟨n - 1 - r, _⟩) - h (perm ⟨r, _⟩) ≥ 1 / 4`. -/
theorem quantile_gap_ge_quarter {n : ℕ} (hn2 : 2 ≤ n) (h : Fin n → ℝ)
    {κ : ℝ} (hκ : 1 ≤ κ)
    (hcent : ∑ v : Fin n, h v = 0)
    (hQ : (3 / 8 : ℝ) ≤ (∑ v : Fin n, (h v) ^ 2) / (n : ℝ))
    (hR4 : (∑ v : Fin n, (h v) ^ 4) / (n : ℝ) ≤ 256 * κ)
    {r : ℕ} (hr_le : (r : ℝ) ≤ (n : ℝ) / (65536 * κ))
    (hr1 : r < n) (hr2 : n - 1 - r < n)
    (perm : Equiv.Perm (Fin n))
    (hmono : ∀ i j : Fin n, i ≤ j → h (perm i) ≤ h (perm j)) :
    (1 / 4 : ℝ) ≤ h (perm ⟨n - 1 - r, hr2⟩) - h (perm ⟨r, hr1⟩) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hκ_pos : 0 < κ := by linarith
  have h2r_le : 2 * r ≤ n - 2 := by
    have h1 : 2 * (r : ℝ) ≤ (n : ℝ) / 32768 := by
      have : (n : ℝ) / (65536 * κ) ≤ (n : ℝ) / 65536 :=
        div_le_div_of_nonneg_left (le_of_lt hn_pos) (by positivity) (by linarith)
      linarith
    have hnat : 2 * r * 32768 ≤ n := by
      have : (2 * (r : ℝ)) * 32768 ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    omega
  set tLo : ℝ := h (perm ⟨r, hr1⟩)
  set tHi : ℝ := h (perm ⟨n - 1 - r, hr2⟩)
  let M : Finset (Fin n) := Finset.univ.filter fun i => r ≤ i.val ∧ i.val ≤ n - 1 - r
  let E : Finset (Fin n) := Mᶜ
  have hM_card : M.card = n - 2 * r := by
    have hbij : M.card = (Finset.Icc r (n - 1 - r)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Icc.mpr hi
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
        exact ⟨⟨m, by omega⟩, by simp [M, hm1, hm2], rfl⟩
    rw [hbij, Nat.card_Icc]
    omega
  have hE_card : E.card = 2 * r := by
    have h1 : E.card + M.card = n := by
      simpa [E, Finset.card_univ, Fintype.card_fin] using Finset.card_compl_add_card M
    omega
  have hE_frac : (E.card : ℝ) / (n : ℝ) ≤ 1 / (32768 * κ) := by
    rw [hE_card, div_le_iff₀ hn_pos]
    have hcast : ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [hcast]
    have hmul := mul_le_mul_of_nonneg_left hr_le (by norm_num : (0 : ℝ) ≤ 2)
    have hrew : 2 * ((n : ℝ) / (65536 * κ)) = 1 / (32768 * κ) * (n : ℝ) := by ring
    linarith
  -- Sum over `perm` equals sum over `Fin n`.
  have hcent_p : ∑ i : Fin n, h (perm i) = 0 := by
    rw [Equiv.sum_comp perm h]; exact hcent
  have hQ_p : (3 / 8 : ℝ) ≤ (∑ i : Fin n, (h (perm i)) ^ 2) / (n : ℝ) := by
    rw [Equiv.sum_comp perm (fun v => (h v) ^ 2)]; exact hQ
  have hR4_p : (∑ i : Fin n, (h (perm i)) ^ 4) / (n : ℝ) ≤ 256 * κ := by
    rw [Equiv.sum_comp perm (fun v => (h v) ^ 4)]; exact hR4
  -- Cauchy-Schwarz on `E`: `(1/n) ∑_{i ∈ E} h(perm i)² ≤ 1 / 8`.
  have hE_sq : (∑ i ∈ E, (h (perm i)) ^ 2) / (n : ℝ) ≤ 1 / 8 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) (fun i => (h (perm i)) ^ 2)
    have hL : ∑ i ∈ E, (1 : ℝ) * (h (perm i)) ^ 2 = ∑ i ∈ E, (h (perm i)) ^ 2 := by simp
    have hR1 : ∑ _i ∈ E, (1 : ℝ) ^ 2 = (E.card : ℝ) := by simp
    have hR2 : ∑ i ∈ E, ((h (perm i)) ^ 2) ^ 2 ≤ ∑ i : Fin n, (h (perm i)) ^ 4 := by
      have h4 : ∀ i : Fin n, ((h (perm i)) ^ 2) ^ 2 = (h (perm i)) ^ 4 := fun _ => by ring
      simp_rw [h4]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    rw [hL, hR1] at hcs
    have hprod : (∑ i ∈ E, (h (perm i)) ^ 2) ^ 2 ≤ (E.card : ℝ) * ∑ i : Fin n, (h (perm i)) ^ 4 :=
      hcs.trans (mul_le_mul_of_nonneg_left hR2 (Nat.cast_nonneg _))
    have hdiv : ((∑ i ∈ E, (h (perm i)) ^ 2) / (n : ℝ)) ^ 2 ≤
        ((E.card : ℝ) / (n : ℝ)) * ((∑ i : Fin n, (h (perm i)) ^ 4) / (n : ℝ)) := by
      rw [div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right hprod (sq_nonneg _)
    have hbd : ((E.card : ℝ) / (n : ℝ)) * ((∑ i : Fin n, (h (perm i)) ^ 4) / (n : ℝ)) ≤ 1 / 128 := by
      have h1 := mul_le_mul hE_frac hR4_p
        (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (le_of_lt hn_pos))
        (by positivity)
      have h2 : (1 / (32768 * κ)) * (256 * κ) = 1 / 128 := by
        field_simp [ne_of_gt hκ_pos]; ring
      linarith only [h1, h2]
    have hnn : 0 ≤ (∑ i ∈ E, (h (perm i)) ^ 2) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hn_pos)
    nlinarith only [hdiv, hbd, hnn]
  -- Variance on `M`: `(1/n) ∑_{i ∈ M} h(perm i)² ≥ 1 / 4`.
  have hM_sq : (1 / 4 : ℝ) ≤ (∑ i ∈ M, (h (perm i)) ^ 2) / (n : ℝ) := by
    have hsplit : ∑ i ∈ E, (h (perm i)) ^ 2 + ∑ i ∈ M, (h (perm i)) ^ 2 =
        ∑ i : Fin n, (h (perm i)) ^ 2 := Finset.sum_compl_add_sum M _
    have hdiv : (∑ i ∈ E, (h (perm i)) ^ 2) / (n : ℝ) + (∑ i ∈ M, (h (perm i)) ^ 2) / (n : ℝ) =
        (∑ i : Fin n, (h (perm i)) ^ 2) / (n : ℝ) := by rw [← add_div, hsplit]
    linarith only [hQ_p, hE_sq, hdiv]
  -- Mean on `E`: `|(1/n) ∑_{i ∈ E} h(perm i)| ≤ 1 / 8`.
  have hE_mean : |(∑ i ∈ E, h (perm i)) / (n : ℝ)| ≤ 1 / 8 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) (fun i => h (perm i))
    have hL : ∑ i ∈ E, (1 : ℝ) * h (perm i) = ∑ i ∈ E, h (perm i) := by simp
    have hR1 : ∑ _i ∈ E, (1 : ℝ) ^ 2 = (E.card : ℝ) := by simp
    rw [hL, hR1] at hcs
    have hdiv : ((∑ i ∈ E, h (perm i)) / (n : ℝ)) ^ 2 ≤
        ((E.card : ℝ) / (n : ℝ)) * ((∑ i ∈ E, (h (perm i)) ^ 2) / (n : ℝ)) := by
      rw [div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
    have hbd : ((E.card : ℝ) / (n : ℝ)) * ((∑ i ∈ E, (h (perm i)) ^ 2) / (n : ℝ)) ≤ 1 / 64 := by
      have h1 := mul_le_mul hE_frac hE_sq
        (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hn_pos)) (by positivity)
      have h2 : (1 / (32768 * κ)) * (1 / 8) ≤ 1 / 64 := by
        have h3 : (8 : ℝ) ≤ 32768 * κ := by linarith only [hκ]
        have h4 : 1 / (32768 * κ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h3
        linarith only [h4]
      linarith only [h1, h2]
    have habs_sq : |(∑ i ∈ E, h (perm i)) / (n : ℝ)| ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [sq_abs]; linarith only [hdiv, hbd]
    nlinarith only [habs_sq, abs_nonneg ((∑ i ∈ E, h (perm i)) / (n : ℝ))]
  -- Mean on `M`: `|μ_M| ≤ 1 / 4` where `μ_M = (∑_{i ∈ M} h(perm i)) / |M|`.
  have hM_pos_nat : 0 < M.card := by omega
  have hM_pos : (0 : ℝ) < (M.card : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have hM_ge_half : (n : ℝ) / 2 ≤ (M.card : ℝ) := by
    have h1 : (E.card : ℝ) ≤ (n : ℝ) / 2 := by
      have h2 : (E.card : ℝ) / (n : ℝ) ≤ 1 / 2 := hE_frac.trans (by
        have h3 : (2 : ℝ) ≤ 32768 * κ := by linarith only [hκ]
        exact one_div_le_one_div_of_le (by norm_num) h3)
      exact (div_le_iff₀ hn_pos).mp h2 |>.trans_eq (by ring)
    have hadd : (E.card : ℝ) + (M.card : ℝ) = (n : ℝ) := by
      exact_mod_cast (by omega : E.card + M.card = n)
    linarith only [h1, hadd]
  let μM : ℝ := (∑ i ∈ M, h (perm i)) / (M.card : ℝ)
  have hM_sum_eq : ∑ i ∈ M, h (perm i) = -(∑ i ∈ E, h (perm i)) := by
    have hsplit : ∑ i ∈ E, h (perm i) + ∑ i ∈ M, h (perm i) = ∑ i : Fin n, h (perm i) :=
      Finset.sum_compl_add_sum M _
    linarith only [hsplit, hcent_p]
  have hμM_abs : |μM| ≤ 1 / 4 := by
    have h1 : |∑ i ∈ M, h (perm i)| ≤ (n : ℝ) / 8 := by
      rw [hM_sum_eq, abs_neg]
      have h2 := hE_mean
      rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos] at h2
      linarith only [h2]
    dsimp only [μM]
    rw [abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
    linarith only [h1, hM_ge_half]
  -- Every `i ∈ M` satisfies `tLo ≤ h(perm i) ≤ tHi`, hence `tLo ≤ μM ≤ tHi` and `|h(perm i) - μM| ≤ tHi - tLo`.
  have hM_bounds : ∀ i ∈ M, tLo ≤ h (perm i) ∧ h (perm i) ≤ tHi := by
    intro i hi
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨hmono ⟨r, hr1⟩ i hi.1, hmono i ⟨n - 1 - r, hr2⟩ hi.2⟩
  have hμM_bounds : tLo ≤ μM ∧ μM ≤ tHi := by
    dsimp only [μM]
    constructor
    · rw [le_div_iff₀ hM_pos]
      calc tLo * (M.card : ℝ) = ∑ _i ∈ M, tLo := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ M, h (perm i) := Finset.sum_le_sum fun i hi => (hM_bounds i hi).1
    · rw [div_le_iff₀ hM_pos]
      calc ∑ i ∈ M, h (perm i) ≤ ∑ _i ∈ M, tHi := Finset.sum_le_sum fun i hi => (hM_bounds i hi).2
        _ = tHi * (M.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hvar_M : (3 / 16 : ℝ) ≤ (∑ i ∈ M, (h (perm i) - μM) ^ 2) / (n : ℝ) := by
    have hid : ∑ i ∈ M, (h (perm i) - μM) ^ 2 =
        (∑ i ∈ M, (h (perm i)) ^ 2) - (M.card : ℝ) * μM ^ 2 := by
      have hexp : ∀ i : Fin n, (h (perm i) - μM) ^ 2 =
          (h (perm i)) ^ 2 - 2 * μM * h (perm i) + μM ^ 2 := fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      have hmsum : ∑ i ∈ M, h (perm i) = (M.card : ℝ) * μM := by
        dsimp only [μM]; rw [mul_div_cancel₀ _ (ne_of_gt hM_pos)]
      rw [hmsum]; ring
    rw [hid, sub_div]
    have hM_le_n : (M.card : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast (by omega : M.card ≤ n)
    have hμM_sq : μM ^ 2 ≤ 1 / 16 := by
      have h1 : |μM| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hμM_abs 2
      rw [sq_abs] at h1; linarith only [h1]
    have hterm : (M.card : ℝ) * μM ^ 2 / (n : ℝ) ≤ 1 / 16 := by
      rw [mul_div_right_comm]
      have h1 := mul_le_mul hM_le_n hμM_sq (sq_nonneg _) zero_le_one
      linarith only [h1]
    linarith only [hM_sq, hterm]
  have hgap_nn : 0 ≤ tHi - tLo := by linarith only [hμM_bounds.1, hμM_bounds.2]
  have hvar_le : (∑ i ∈ M, (h (perm i) - μM) ^ 2) / (n : ℝ) ≤ (tHi - tLo) ^ 2 := by
    have hsum_le : ∑ i ∈ M, (h (perm i) - μM) ^ 2 ≤ (M.card : ℝ) * (tHi - tLo) ^ 2 := by
      have hconst : ∑ _i ∈ M, (tHi - tLo) ^ 2 = (M.card : ℝ) * (tHi - tLo) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← hconst]
      refine Finset.sum_le_sum fun i hi => ?_
      have hb := hM_bounds i hi
      have habs : |h (perm i) - μM| ≤ tHi - tLo :=
        abs_le.mpr ⟨by linarith only [hb.1, hμM_bounds.2], by linarith only [hb.2, hμM_bounds.1]⟩
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at hsq
    rw [div_le_iff₀ hn_pos]
    have hM_le : (M.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : M.card ≤ n)
    have hmul : (M.card : ℝ) * (tHi - tLo) ^ 2 ≤ (tHi - tLo) ^ 2 * (n : ℝ) := by
      nlinarith only [hM_le, sq_nonneg (tHi - tLo)]
    linarith only [hsum_le, hmul]
  nlinarith only [hvar_M, hvar_le, hgap_nn]

/-- Normalized Rademacher ratio `|⟨ξ, a⟩| / ‖a‖₂` (or `0` if `a = 0`). -/
private noncomputable def degRadRatio {k : ℕ} (a : Fin k → ℝ) (ξ : Fin k → Bool) : ℝ :=
  if vecNormSq a = 0 then 0 else |roundRadDot ξ a| / Real.sqrt (vecNormSq a)

private theorem degRadRatio_nonneg {k : ℕ} (a : Fin k → ℝ) (ξ : Fin k → Bool) :
    0 ≤ degRadRatio a ξ := by
  unfold degRadRatio
  split_ifs
  · exact le_rfl
  · exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

private theorem abs_roundRadDot_eq_degRadRatio_mul {k : ℕ} (a : Fin k → ℝ) (ξ : Fin k → Bool) :
    |roundRadDot ξ a| = degRadRatio a ξ * Real.sqrt (vecNormSq a) := by
  unfold degRadRatio
  split_ifs with h0
  · have ha0 : ∀ j : Fin k, a j = 0 := fun j =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0
        j (Finset.mem_univ j))
    simp [roundRadDot, ha0]
  · have hpos : 0 < vecNormSq a := lt_of_le_of_ne (vecNormSq_nonneg a) (Ne.symm h0)
    rw [div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hpos))]

private theorem degRadRatio_mgf_le {k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (a : Fin k → ℝ) :
    roundRadExpect k (fun ξ => Real.exp (lam * degRadRatio a ξ)) ≤ 2 * Real.exp (lam ^ 2 / 2) := by
  by_cases h0 : vecNormSq a = 0
  · have hconst : (fun ξ : Fin k → Bool => Real.exp (lam * degRadRatio a ξ)) = fun _ => 1 := by
      funext ξ; simp [degRadRatio, h0]
    rw [hconst, roundRadExpect_const]
    linarith [Real.one_le_exp (by positivity : 0 ≤ lam ^ 2 / 2)]
  · have hpos : 0 < vecNormSq a := lt_of_le_of_ne (vecNormSq_nonneg a) (Ne.symm h0)
    let na := Real.sqrt (vecNormSq a)
    have hna_pos : 0 < na := Real.sqrt_pos.mpr hpos
    let u : Fin k → ℝ := fun j => a j / na
    have hu_norm : vecNormSq u = 1 := by
      unfold vecNormSq
      have h1 : ∑ j : Fin k, (a j / na) ^ 2 = vecNormSq a / na ^ 2 := by
        unfold vecNormSq; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by rw [div_pow]
      dsimp only [u]; rw [h1]; dsimp only [na]
      rw [Real.sq_sqrt (le_of_lt hpos), div_self (ne_of_gt hpos)]
    have hpt : ∀ ξ : Fin k → Bool, degRadRatio a ξ = |roundRadDot ξ u| := fun ξ => by
      unfold degRadRatio; rw [if_neg h0]
      have hdot : roundRadDot ξ u = roundRadDot ξ a / na := by
        unfold roundRadDot; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by dsimp only [u]; ring
      rw [hdot, abs_div, abs_of_pos hna_pos]
    simp_rw [hpt]
    have hmgf := rademacher_abs_mgf_le hlam u
    rwa [hu_norm, mul_one] at hmgf

open Classical in
/-- Expected maximum normalized Rademacher projection over the **lower-length neighbors**
`lowerNeighbors Γ ℓ u`:
`E_ξ[max_{v ∈ N_≤(u)} |⟨ξ, f u - f v⟩| / ‖f u - f v‖₂] ≤ 3 √(ln(2 deg_≤(u) + 2))`. -/
private theorem expected_max_lowerNeighbor_radRatio_le {n k : ℕ}
    (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ) (f : Fin n → Fin k → ℝ) (u : Fin n) :
    let Nu := lowerNeighbors Γ ℓ u
    let Mu : (Fin k → Bool) → ℝ := fun ξ =>
      if hNe : Nu.Nonempty then
        Nu.sup' hNe (fun v => degRadRatio (fun j => f u j - f v j) ξ)
      else 0
    roundRadExpect k Mu ≤ 3 * Real.sqrt (Real.log (2 * (degLe Γ ℓ u : ℝ) + 2)) := by
  intro Nu Mu
  by_cases hNe : Nu.Nonempty
  · have hd_pos : 0 < degLe Γ ℓ u := Finset.card_pos.mpr hNe
    have hdr_pos : (0 : ℝ) < (degLe Γ ℓ u : ℝ) := Nat.cast_pos.mpr hd_pos
    have hlog_pos : 0 < Real.log (2 * (degLe Γ ℓ u : ℝ) + 2) := Real.log_pos (by linarith)
    let lam : ℝ := Real.sqrt (2 * Real.log (2 * (degLe Γ ℓ u : ℝ) + 2))
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by linarith)
    have hlam_sq : lam ^ 2 = 2 * Real.log (2 * (degLe Γ ℓ u : ℝ) + 2) :=
      Real.sq_sqrt (by linarith)
    -- Jensen for `exp`: `exp(E[Y]) ≤ E[exp(Y)]`.
    have hexp_jensen : ∀ Y : (Fin k → Bool) → ℝ,
        Real.exp (roundRadExpect k Y) ≤ roundRadExpect k (fun ξ => Real.exp (Y ξ)) := fun Y => by
      set μ := roundRadExpect k Y
      have hpt : ∀ ξ : Fin k → Bool, 1 + (Y ξ - μ) ≤ Real.exp (Y ξ - μ) := fun ξ => by
        linarith [Real.add_one_le_exp (Y ξ - μ)]
      have h1 := radExpect_mono hpt
      rw [roundRadExpect_add, radExpect_sub, roundRadExpect_const, roundRadExpect_const,
        sub_self, add_zero] at h1
      have hdiv : roundRadExpect k (fun ξ => Real.exp (Y ξ - μ)) =
          roundRadExpect k (fun ξ => Real.exp (Y ξ)) / Real.exp μ := by
        have h2 : ∀ ξ, Real.exp (Y ξ - μ) = Real.exp (-μ) * Real.exp (Y ξ) := fun ξ => by
          rw [← Real.exp_add]; congr 1; ring
        simp_rw [h2]; rw [roundRadExpect_mul_const, Real.exp_neg, inv_mul_eq_div]
      rw [hdiv, one_le_div (Real.exp_pos μ)] at h1
      exact h1
    have hpt_exp : ∀ ξ : Fin k → Bool,
        Real.exp (lam * Mu ξ) ≤
          ∑ v ∈ Nu, Real.exp (lam * degRadRatio (fun j => f u j - f v j) ξ) := fun ξ => by
      dsimp only [Mu]; rw [dif_pos hNe]
      obtain ⟨vMax, hvMaxNu, hvMaxEq⟩ :=
        Finset.exists_mem_eq_sup' hNe (fun v => degRadRatio (fun j => f u j - f v j) ξ)
      rw [hvMaxEq]
      exact Finset.single_le_sum
        (f := fun v => Real.exp (lam * degRadRatio (fun j => f u j - f v j) ξ))
        (fun _ _ => le_of_lt (Real.exp_pos _)) hvMaxNu
    have hexp_le : Real.exp (lam * roundRadExpect k Mu) ≤
        2 * (degLe Γ ℓ u : ℝ) * Real.exp (lam ^ 2 / 2) := by
      rw [← roundRadExpect_mul_const]
      refine (hexp_jensen _).trans ((radExpect_mono hpt_exp).trans ?_)
      rw [radExpect_sum]
      calc ∑ v ∈ Nu, roundRadExpect k (fun ξ => Real.exp (lam * degRadRatio (fun j => f u j - f v j) ξ))
          ≤ ∑ _v ∈ Nu, (2 * Real.exp (lam ^ 2 / 2)) :=
            Finset.sum_le_sum fun v _ => degRadRatio_mgf_le (le_of_lt hlam_pos) _
        _ = (Nu.card : ℝ) * (2 * Real.exp (lam ^ 2 / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 2 * (degLe Γ ℓ u : ℝ) * Real.exp (lam ^ 2 / 2) := by change (degLe Γ ℓ u : ℝ) * _ = _; ring
    have hlog_le := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp, Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog_le
    have hlog2d : Real.log (2 * (degLe Γ ℓ u : ℝ)) ≤ Real.log (2 * (degLe Γ ℓ u : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlam_bound : lam * roundRadExpect k Mu ≤ 2 * Real.log (2 * (degLe Γ ℓ u : ℝ) + 2) := by
      linarith [hlog_le, hlog2d, hlam_sq]
    have hdiv_le : roundRadExpect k Mu ≤ 2 * Real.log (2 * (degLe Γ ℓ u : ℝ) + 2) / lam :=
      (le_div_iff₀' hlam_pos).mpr hlam_bound
    have hsqrt_le : 2 * Real.log (2 * (degLe Γ ℓ u : ℝ) + 2) / lam ≤
        3 * Real.sqrt (Real.log (2 * (degLe Γ ℓ u : ℝ) + 2)) := by
      rw [div_le_iff₀ hlam_pos]
      have hlam_eq : lam = Real.sqrt 2 * Real.sqrt (Real.log (2 * (degLe Γ ℓ u : ℝ) + 2)) := by
        dsimp only [lam]; rw [Real.sqrt_mul (by norm_num)]
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        have : (1 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      rw [hlam_eq]
      have hmul : 3 * Real.sqrt (Real.log (2 * (degLe Γ ℓ u : ℝ) + 2)) *
          (Real.sqrt 2 * Real.sqrt (Real.log (2 * (degLe Γ ℓ u : ℝ) + 2))) =
          3 * Real.sqrt 2 * Real.log (2 * (degLe Γ ℓ u : ℝ) + 2) := by
        have hsq := Real.mul_self_sqrt (le_of_lt hlog_pos)
        calc 3 * Real.sqrt (Real.log (2 * (degLe Γ ℓ u : ℝ) + 2)) *
              (Real.sqrt 2 * Real.sqrt (Real.log (2 * (degLe Γ ℓ u : ℝ) + 2)))
            = 3 * Real.sqrt 2 *
              (Real.sqrt (Real.log (2 * (degLe Γ ℓ u : ℝ) + 2)) *
                Real.sqrt (Real.log (2 * (degLe Γ ℓ u : ℝ) + 2))) := by ring
          _ = 3 * Real.sqrt 2 * Real.log (2 * (degLe Γ ℓ u : ℝ) + 2) := by rw [hsq]
      rw [hmul]; nlinarith
    exact hdiv_le.trans hsqrt_le
  · have hzero : roundRadExpect k Mu = 0 := by
      have : Mu = fun _ => 0 := by funext ξ; simp [Mu, hNe]
      rw [this, roundRadExpect_const]
    rw [hzero]; positivity

open Classical in
/-- Real interval endpoints `a_real` and `b_real` of vertex `u` over `{u} ∪ lowerNeighbors Γ ℓ u`. -/
noncomputable def lowerIntervalMin {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (h : Fin n → ℝ) (u : Fin n) : ℝ :=
  (insert u (lowerNeighbors Γ ℓ u)).inf' (Finset.insert_nonempty u _) h

open Classical in
noncomputable def lowerIntervalMax {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (h : Fin n → ℝ) (u : Fin n) : ℝ :=
  (insert u (lowerNeighbors Γ ℓ u)).sup' (Finset.insert_nonempty u _) h

/-- Degree-sensitive target potential `Φ(Γ, ℓ) = ∑_u min(1, √(ln(2 deg_≤(u) + 2)) · ℓ(u))`. -/
noncomputable def degreeSepPotential {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ) : ℝ :=
  ∑ u : Fin n, min 1 (Real.sqrt (Real.log (2 * (degLe Γ ℓ u : ℝ) + 2)) * ℓ u)

theorem degreeSepPotential_nonneg {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ u, 0 ≤ ℓ u) : 0 ≤ degreeSepPotential Γ ℓ :=
  Finset.sum_nonneg fun u _ => le_min zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (hℓ u))

/-- Single-trial probability lower bound (`≥ 1 / 64`): with probability at least `1 / 64` over
uniform `ξ : Fin k → Bool`, the pure linear projection `h_ξ(v) = ⟨ξ, f(v)⟩` simultaneously has
`Q(ξ) ≥ 3/8`, `R₄(ξ) ≤ 256 κ`, and interval-coverage sum `C(ξ) ≤ 1536 * degreeSepPotential Γ ℓ`. -/
theorem degreeSign_goodXi_prob {n k : ℕ} (Γ : SimpleGraph (Fin n))
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ}
    (hnorm_lo : (3 / 4 : ℝ) ≤ normSq π f) (hnorm_hi : normSq π f ≤ 1)
    (hlen : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v : Fin n, 0 ≤ ℓ v)
    (hℓ_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) :
    let h : (Fin k → Bool) → Fin n → ℝ := fun ξ v => roundRadDot ξ (f v)
    let Q : (Fin k → Bool) → ℝ := fun ξ => ∑ v : Fin n, π v * (h ξ v) ^ 2
    let R4 : (Fin k → Bool) → ℝ := fun ξ => ∑ v : Fin n, π v * (h ξ v) ^ 4
    let C : (Fin k → Bool) → ℝ := fun ξ =>
      ∑ u : Fin n, min 1 (4 * (lowerIntervalMax Γ ℓ (h ξ) u - lowerIntervalMin Γ ℓ (h ξ) u))
    let Good := Finset.univ.filter fun ξ : Fin k → Bool =>
      (3 / 8 : ℝ) ≤ Q ξ ∧ R4 ξ ≤ 256 * κ ∧ C ξ ≤ 1536 * degreeSepPotential Γ ℓ
    (1 / 64 : ℝ) ≤ (Good.card : ℝ) / (2 : ℝ) ^ k := by
  classical
  intro h Q R4 C Good
  have hκ_pos : 0 < κ := by linarith
  -- 1. Paley-Zygmund for `Q`: `Pr[Q ≥ 3/8] ≥ 3/64`.
  obtain ⟨hEQ, hEQ2⟩ := linProj_Q_moments π f
  have hEQ2_le : roundRadExpect k (fun ξ => (Q ξ) ^ 2) ≤ 3 := by
    have hsq : (normSq π f) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hQ_nn : ∀ ξ, 0 ≤ Q ξ := fun ξ =>
    Finset.sum_nonneg fun v _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _)
  let E_Q := Finset.univ.filter fun ξ : Fin k → Bool => (3 / 8 : ℝ) ≤ Q ξ
  have hPZ : (3 / 64 : ℝ) ≤ (E_Q.card : ℝ) / (2 : ℝ) ^ k := by
    have hpt : ∀ ξ : Fin k → Bool, Q ξ ≤ (3 / 8 : ℝ) + if ξ ∈ E_Q then Q ξ else 0 := fun ξ => by
      by_cases hm : ξ ∈ E_Q
      · rw [if_pos hm]; linarith
      · rw [if_neg hm, add_zero]
        have hlt : Q ξ < 3 / 8 := not_le.mp fun hge => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        linarith
    have h38 : (3 / 8 : ℝ) ≤ roundRadExpect k (fun ξ => if ξ ∈ E_Q then Q ξ else 0) := by
      have h1 := (hnorm_lo.trans_eq hEQ.symm).trans (radExpect_mono hpt)
      rw [roundRadExpect_add, roundRadExpect_const] at h1
      linarith
    have hcs : (roundRadExpect k (fun ξ => if ξ ∈ E_Q then Q ξ else 0)) ^ 2 ≤
        roundRadExpect k (fun ξ => (Q ξ) ^ 2) * ((E_Q.card : ℝ) / (2 : ℝ) ^ k) := by
      unfold roundRadExpect
      rw [div_pow, div_mul_div_comm, ← sq]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h1 : ∑ ξ : Fin k → Bool, (if ξ ∈ E_Q then Q ξ else 0) =
          ∑ ξ : Fin k → Bool, Q ξ * (if ξ ∈ E_Q then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun ξ _ => by split_ifs <;> ring
      rw [h1]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Q
        (fun ξ : Fin k → Bool => if ξ ∈ E_Q then (1 : ℝ) else 0)
      have hcard : ∑ ξ : Fin k → Bool, (if ξ ∈ E_Q then (1 : ℝ) else 0) ^ 2 = (E_Q.card : ℝ) := by
        have hsq : ∀ ξ : Fin k → Bool, (if ξ ∈ E_Q then (1 : ℝ) else 0) ^ 2 =
            if ξ ∈ E_Q then 1 else 0 := fun ξ => by split_ifs <;> ring
        simp_rw [hsq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      rwa [hcard] at h2
    have hsq : (3 / 8 : ℝ) ^ 2 ≤ (roundRadExpect k (fun ξ => if ξ ∈ E_Q then Q ξ else 0)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h38 2
    have hnn : 0 ≤ (E_Q.card : ℝ) / (2 : ℝ) ^ k := div_nonneg (Nat.cast_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hEQ2_le hnn]
  -- 2. Markov for `R4`: `Pr[R4 > 256 κ] ≤ 3 / 256`.
  have hER4 : roundRadExpect k R4 ≤ 3 * κ := by
    dsimp only [R4, h]
    rw [radExpect_sum]
    calc ∑ v : Fin n, roundRadExpect k (fun ξ => π v * (roundRadDot ξ (f v)) ^ 4)
        = ∑ v : Fin n, π v * roundRadExpect k (fun ξ => (roundRadDot ξ (f v)) ^ 4) :=
          Finset.sum_congr rfl fun v _ => roundRadExpect_mul_const _ _ _
      _ ≤ ∑ v : Fin n, π v * (3 * (vecNormSq (f v)) ^ 2) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (radDot_fourth_moment_le (f v))
            (le_of_lt (π.pos v))
      _ ≤ ∑ v : Fin n, π v * (3 * (κ * vecNormSq (f v))) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by nlinarith [hlen v, vecNormSq_nonneg (f v)]) (by norm_num))
            (le_of_lt (π.pos v))
      _ = 3 * κ * normSq π f := by
          unfold normSq; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ 3 * κ := by nlinarith
  let BadR4 := Finset.univ.filter fun ξ : Fin k → Bool => 256 * κ < R4 ξ
  have hMkR4 : (BadR4.card : ℝ) / (2 : ℝ) ^ k ≤ 3 / 256 := by
    have hpt : ∀ ξ : Fin k → Bool,
        (if ξ ∈ BadR4 then (1 : ℝ) else 0) ≤ R4 ξ / (256 * κ) := fun ξ => by
      by_cases hm : ξ ∈ BadR4
      · rw [if_pos hm]
        have hgt : 256 * κ < R4 ξ := (Finset.mem_filter.mp hm).2
        exact (one_le_div (by positivity)).mpr (le_of_lt hgt)
      · rw [if_neg hm]
        exact div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (le_of_lt (π.pos v)) (by positivity))
          (by positivity)
    have h1 := radExpect_mono hpt
    have hL : roundRadExpect k (fun ξ => if ξ ∈ BadR4 then (1 : ℝ) else 0) =
        (BadR4.card : ℝ) / (2 : ℝ) ^ k := by
      unfold roundRadExpect
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hR : roundRadExpect k (fun ξ => R4 ξ / (256 * κ)) = roundRadExpect k R4 / (256 * κ) := by
      simp_rw [div_eq_mul_inv, mul_comm (R4 _) (256 * κ)⁻¹]
      rw [roundRadExpect_mul_const, mul_comm]
    rw [hL, hR] at h1
    exact h1.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
  -- 3. Expectation & Markov for `C`: `E[C] ≤ 24 * degreeSepPotential Γ ℓ`, `Pr[C > 1536 Φ] ≤ 1/64`.
  have hEC : roundRadExpect k C ≤ 24 * degreeSepPotential Γ ℓ := by
    dsimp only [C]
    rw [radExpect_sum]
    unfold degreeSepPotential
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    let Nu := lowerNeighbors Γ ℓ u
    let Mu : (Fin k → Bool) → ℝ := fun ξ =>
      if hNe : Nu.Nonempty then
        Nu.sup' hNe (fun v => degRadRatio (fun j => f u j - f v j) ξ)
      else 0
    have hlen_u : ∀ ξ : Fin k → Bool,
        lowerIntervalMax Γ ℓ (h ξ) u - lowerIntervalMin Γ ℓ (h ξ) u ≤ 2 * Mu ξ * ℓ u := by
      intro ξ
      have hbound : ∀ w ∈ insert u Nu, |h ξ w - h ξ u| ≤ Mu ξ * ℓ u := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwNu
        · rw [sub_self, abs_zero]
          dsimp only [Mu]
          split_ifs with hNe
          · obtain ⟨v₀, hv₀⟩ := hNe
            exact mul_nonneg ((degRadRatio_nonneg (fun j => f w j - f v₀ j) ξ).trans
              (Finset.le_sup' (f := fun v => degRadRatio (fun j => f w j - f v j) ξ) hv₀)) (hℓ w)
          · simp
        · have hw' := (Finset.mem_filter.mp hwNu).2
          have hadj : Γ.Adj u w := hw'.1
          have hℓ_le : ℓ w ≤ ℓ u := by
            rcases hw'.2 with hlt | ⟨heq, _⟩
            · exact le_of_lt hlt
            · exact le_of_eq heq
          have hdiff : |h ξ w - h ξ u| = |roundRadDot ξ (fun j => f u j - f w j)| := by
            have hlin : roundRadDot ξ (fun j => f u j - f w j) = h ξ u - h ξ w := by
              dsimp only [h]; unfold roundRadDot
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
            rw [hlin, abs_sub_comm]
          rw [hdiff, abs_roundRadDot_eq_degRadRatio_mul]
          have hR_le : degRadRatio (fun j => f u j - f w j) ξ ≤ Mu ξ := by
            dsimp only [Mu]
            rw [dif_pos ⟨w, hwNu⟩]
            exact Finset.le_sup' (fun v => degRadRatio (fun j => f u j - f v j) ξ) hwNu
          have hsd : Real.sqrt (vecNormSq (fun j => f u j - f w j)) ≤ ℓ u := by
            have h1 := hℓ_lip u w hadj
            change Real.sqrt (vecNormSq (fun j => f u j - f w j)) ≤ (ℓ u + ℓ w) / 2 at h1
            linarith
          exact mul_le_mul hR_le hsd (Real.sqrt_nonneg _)
            ((degRadRatio_nonneg _ ξ).trans hR_le)
      have hmax : lowerIntervalMax Γ ℓ (h ξ) u ≤ h ξ u + Mu ξ * ℓ u := by
        unfold lowerIntervalMax
        rw [Finset.sup'_le_iff]
        intro w hw
        linarith [(abs_le.mp (hbound w hw)).2]
      have hmin : h ξ u - Mu ξ * ℓ u ≤ lowerIntervalMin Γ ℓ (h ξ) u := by
        unfold lowerIntervalMin
        rw [Finset.le_inf'_iff]
        intro w hw
        linarith [(abs_le.mp (hbound w hw)).1]
      linarith
    have hE_le1 : roundRadExpect k
        (fun ξ => min 1 (4 * (lowerIntervalMax Γ ℓ (h ξ) u - lowerIntervalMin Γ ℓ (h ξ) u))) ≤ 1 := by
      have hpt : ∀ ξ, min 1 (4 * (lowerIntervalMax Γ ℓ (h ξ) u - lowerIntervalMin Γ ℓ (h ξ) u)) ≤ 1 :=
        fun _ => min_le_left _ _
      exact (radExpect_mono hpt).trans_eq (roundRadExpect_const k 1)
    have hE_le2 : roundRadExpect k
        (fun ξ => min 1 (4 * (lowerIntervalMax Γ ℓ (h ξ) u - lowerIntervalMin Γ ℓ (h ξ) u))) ≤
        24 * (Real.sqrt (Real.log (2 * (degLe Γ ℓ u : ℝ) + 2)) * ℓ u) := by
      have hpt : ∀ ξ, min 1 (4 * (lowerIntervalMax Γ ℓ (h ξ) u - lowerIntervalMin Γ ℓ (h ξ) u)) ≤
          (8 * ℓ u) * Mu ξ := fun ξ =>
        (min_le_right _ _).trans (by linarith [hlen_u ξ])
      have h1 := (radExpect_mono hpt).trans_eq (roundRadExpect_mul_const k (8 * ℓ u) Mu)
      have h2 := expected_max_lowerNeighbor_radRatio_le Γ ℓ f u
      have h3 := mul_le_mul_of_nonneg_left h2 (by linarith [hℓ u] : 0 ≤ 8 * ℓ u)
      linarith
    have hmin_le : min 1 (24 * (Real.sqrt (Real.log (2 * (degLe Γ ℓ u : ℝ) + 2)) * ℓ u)) ≤
        24 * min 1 (Real.sqrt (Real.log (2 * (degLe Γ ℓ u : ℝ) + 2)) * ℓ u) := by
      by_cases hlt : Real.sqrt (Real.log (2 * (degLe Γ ℓ u : ℝ) + 2)) * ℓ u ≤ 1
      · rw [min_eq_right hlt]; exact min_le_right _ _
      · push Not at hlt
        rw [min_eq_left (le_of_lt hlt)]
        exact (min_le_left _ _).trans (by norm_num)
    exact (le_min hE_le1 hE_le2).trans hmin_le
  let BadC := Finset.univ.filter fun ξ : Fin k → Bool => 1536 * degreeSepPotential Γ ℓ < C ξ
  have hC_nn : ∀ ξ, 0 ≤ C ξ := fun ξ => Finset.sum_nonneg fun u _ => by
    have hle : lowerIntervalMin Γ ℓ (h ξ) u ≤ lowerIntervalMax Γ ℓ (h ξ) u :=
      (Finset.inf'_le (f := h ξ) (Finset.mem_insert_self u _)).trans
        (Finset.le_sup' (f := h ξ) (Finset.mem_insert_self u _))
    exact le_min zero_le_one (by linarith)
  have hMkC : (BadC.card : ℝ) / (2 : ℝ) ^ k ≤ 1 / 64 := by
    have hPhi_nn := degreeSepPotential_nonneg Γ hℓ
    rcases eq_or_lt_of_le hPhi_nn with hPhi0 | hPhi_pos
    · have hC0 : ∀ ξ : Fin k → Bool, C ξ = 0 := by
        have hEC0 : roundRadExpect k C = 0 :=
          le_antisymm (by linarith) (roundRadExpect_nonneg hC_nn)
        have hsum0 : ∑ ξ : Fin k → Bool, C ξ = 0 := by
          unfold roundRadExpect at hEC0
          exact (div_eq_zero_iff.mp hEC0).resolve_right (by positivity)
        intro ξ
        exact (Finset.sum_eq_zero_iff_of_nonneg fun ξ' _ => hC_nn ξ').mp hsum0 ξ (Finset.mem_univ ξ)
      have hemp : BadC = ∅ := by
        ext ξ; simp [BadC, ← hPhi0, hC0 ξ]
      rw [hemp]; norm_num
    · have hpt : ∀ ξ : Fin k → Bool,
          (if ξ ∈ BadC then (1 : ℝ) else 0) ≤ C ξ / (1536 * degreeSepPotential Γ ℓ) := fun ξ => by
        by_cases hm : ξ ∈ BadC
        · rw [if_pos hm]
          exact (one_le_div (by positivity)).mpr (le_of_lt (Finset.mem_filter.mp hm).2)
        · rw [if_neg hm]; exact div_nonneg (hC_nn ξ) (by positivity)
      have h1 := radExpect_mono hpt
      have hL : roundRadExpect k (fun ξ => if ξ ∈ BadC then (1 : ℝ) else 0) =
          (BadC.card : ℝ) / (2 : ℝ) ^ k := by
        unfold roundRadExpect
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have hR : roundRadExpect k (fun ξ => C ξ / (1536 * degreeSepPotential Γ ℓ)) =
          roundRadExpect k C / (1536 * degreeSepPotential Γ ℓ) := by
        simp_rw [div_eq_mul_inv, mul_comm (C _) (1536 * degreeSepPotential Γ ℓ)⁻¹]
        rw [roundRadExpect_mul_const, mul_comm]
      rw [hL, hR] at h1
      exact h1.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
  -- 4. Union bound: `E_Q ⊆ Good ∪ BadR4 ∪ BadC`, so `|Good| / 2^k ≥ 3/64 - 3/256 - 1/64 ≥ 1/64`.
  have hsub : E_Q ⊆ Good ∪ BadR4 ∪ BadC := by
    intro ξ hξ
    have hQξ : (3 / 8 : ℝ) ≤ Q ξ := (Finset.mem_filter.mp hξ).2
    by_cases hR : R4 ξ ≤ 256 * κ
    · by_cases hC : C ξ ≤ 1536 * degreeSepPotential Γ ℓ
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQξ, hR, hC⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hC⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hR⟩))
  have hcard_le : E_Q.card ≤ Good.card + BadR4.card + BadC.card := by
    calc E_Q.card ≤ (Good ∪ BadR4 ∪ BadC).card := Finset.card_le_card hsub
      _ ≤ (Good ∪ BadR4).card + BadC.card := Finset.card_union_le _ _
      _ ≤ Good.card + BadR4.card + BadC.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hcard_r : (E_Q.card : ℝ) ≤ (Good.card : ℝ) + (BadR4.card : ℝ) + (BadC.card : ℝ) := by
    exact_mod_cast hcard_le
  have hdiv := div_le_div_of_nonneg_right hcard_r (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
  rw [add_div, add_div] at hdiv
  linarith

/-- **Finite Telescoping Sweep Existence Lemma**:
given any 1D score `h : Fin n → ℝ`, its sorted order `perm : Equiv.Perm (Fin n)` with
`h(perm r) < h(perm (n - 1 - r))` and `tHi - tLo ≥ 1 / 4`, there exists an index
`i ∈ [r, n - 2 - r]` with `h(perm i) < h(perm (i + 1))` such that the interval separator
`S_i := {u | a(u) ≤ h(perm i) ∧ h(perm i) < b(u)}` satisfies
`(S_i.card : ℝ) ≤ ∑_u min 1 (4 * (b(u) - a(u)))`. -/
theorem exists_good_sweep_index {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (h : Fin n → ℝ) (perm : Equiv.Perm (Fin n))
    (hmono : ∀ i j : Fin n, i ≤ j → h (perm i) ≤ h (perm j))
    {r : ℕ} (hr : 2 * r + 2 ≤ n)
    (hgap : (1 / 4 : ℝ) ≤ h (perm ⟨n - 1 - r, by omega⟩) - h (perm ⟨r, by omega⟩)) :
    ∃ i : ℕ, ∃ hi1 : r ≤ i, ∃ hi2 : i + 1 ≤ n - 1 - r,
      h (perm ⟨i, by omega⟩) < h (perm ⟨i + 1, by omega⟩) ∧
      ((Finset.univ.filter fun u : Fin n =>
          lowerIntervalMin Γ ℓ h u ≤ h (perm ⟨i, by omega⟩) ∧
          h (perm ⟨i, by omega⟩) < lowerIntervalMax Γ ℓ h u).card : ℝ) ≤
        ∑ u : Fin n, min 1 (4 * (lowerIntervalMax Γ ℓ h u - lowerIntervalMin Γ ℓ h u)) := by
  classical
  set tLo : ℝ := h (perm ⟨r, by omega⟩)
  set tHi : ℝ := h (perm ⟨n - 1 - r, by omega⟩)
  set W : ℝ := tHi - tLo
  have hW_pos : 0 < W := by linarith
  set C : ℝ := ∑ u : Fin n, min 1 (4 * (lowerIntervalMax Γ ℓ h u - lowerIntervalMin Γ ℓ h u))
  -- Define `hs k = h (perm ⟨k, _⟩)` for `k < n` (default `0` otherwise).
  let hs : ℕ → ℝ := fun k => if hk : k < n then h (perm ⟨k, hk⟩) else 0
  let sepAt : ℕ → Finset (Fin n) := fun i =>
    Finset.univ.filter fun u : Fin n =>
      lowerIntervalMin Γ ℓ h u ≤ hs i ∧ hs i < lowerIntervalMax Γ ℓ h u
  -- Telescoping identity on `[r, n - 1 - r]`: `∑_{i ∈ Ico r (n - 1 - r)} (hs(i+1) - hs i) = W`.
  have htele : ∀ (g : ℕ → ℝ) (a b : ℕ), a ≤ b →
      ∑ i ∈ Finset.Ico a b, (g (i + 1) - g i) = g b - g a := by
    intro g a b hab
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp
    | succ b ih =>
      by_cases hab' : a ≤ b
      · rw [Finset.sum_Ico_succ_top hab', ih hab']; ring
      · have heq : a = b + 1 := by omega
        subst heq; simp
  have hW_tele : ∑ i ∈ Finset.Ico r (n - 1 - r), (hs (i + 1) - hs i) = W := by
    rw [htele hs r (n - 1 - r) (by omega)]
    simp [hs, W, tHi, tLo, (by omega : r < n), (by omega : n - 1 - r < n)]
  -- Key per-vertex bound: `∑_{i ∈ Ico r (n - 1 - r), u ∈ sepAt i} (hs(i+1) - hs i) ≤ W * min 1 (4 (b u - a u))`.
  have hper_u : ∀ u : Fin n,
      (∑ i ∈ Finset.Ico r (n - 1 - r), if u ∈ sepAt i then hs (i + 1) - hs i else 0) ≤
        W * min 1 (4 * (lowerIntervalMax Γ ℓ h u - lowerIntervalMin Γ ℓ h u)) := by
    intro u
    set au := lowerIntervalMin Γ ℓ h u
    set bu := lowerIntervalMax Γ ℓ h u
    have hau_le_bu : au ≤ bu :=
      (Finset.inf'_le (f := h) (Finset.mem_insert_self u _)).trans
        (Finset.le_sup' (f := h) (Finset.mem_insert_self u _))
    -- Note `bu = h w₀` for some `w₀`, so whenever `hs i < bu` (for `i + 1 < n`), `hs (i + 1) ≤ bu`!
    obtain ⟨w₀, _, hw₀⟩ := Finset.exists_mem_eq_sup' (Finset.insert_nonempty u (lowerNeighbors Γ ℓ u)) h
    have hbu_eq : bu = h w₀ := hw₀
    have hnext_le_bu : ∀ i : ℕ, i + 1 < n → hs i < bu → hs (i + 1) ≤ bu := by
      intro i hi1 hlt
      let j : Fin n := perm.symm w₀
      have hj_eq : h (perm j) = bu := by rw [Equiv.apply_symm_apply, hbu_eq]
      have hi_lt : i < n := by omega
      have hlt' : h (perm ⟨i, hi_lt⟩) < h (perm j) := by
        rw [hj_eq]; simpa [hs, hi_lt] using hlt
      have hij : i < j.val := by
        by_contra hge
        have hle := hmono j ⟨i, hi_lt⟩ (show j.val ≤ i by omega)
        linarith
      have hstep : h (perm ⟨i + 1, hi1⟩) ≤ h (perm j) :=
        hmono ⟨i + 1, hi1⟩ j (show i + 1 ≤ j.val by omega)
      rw [hj_eq] at hstep
      simpa [hs, hi1] using hstep
    -- Compare via clamped function `p k = max (max tLo au) (min (min tHi bu) (hs k))`.
    by_cases hnonempty : max tLo au ≤ min tHi bu
    · let lo := max tLo au
      let hi := min tHi bu
      let p : ℕ → ℝ := fun k => max lo (min hi (hs k))
      have hp_step : ∀ i ∈ Finset.Ico r (n - 1 - r),
          (if u ∈ sepAt i then hs (i + 1) - hs i else 0) ≤ p (i + 1) - p i := by
        intro i hiI
        rcases Finset.mem_Ico.mp hiI with ⟨hir, hi_ub⟩
        have hi_lt : i < n := by omega
        have hi1_lt : i + 1 < n := by omega
        have hhs_mono : hs i ≤ hs (i + 1) := by
          simpa [hs, hi_lt, hi1_lt] using hmono ⟨i, hi_lt⟩ ⟨i + 1, hi1_lt⟩ (show i ≤ i + 1 by omega)
        by_cases hu : u ∈ sepAt i
        · rw [if_pos hu]
          have hu' := (Finset.mem_filter.mp hu).2
          have htLo_le : tLo ≤ hs i := by
            simpa [hs, hi_lt, tLo] using hmono ⟨r, by omega⟩ ⟨i, hi_lt⟩ (show r ≤ i by omega)
          have hhi1_le_tHi : hs (i + 1) ≤ tHi := by
            simpa [hs, hi1_lt, tHi] using hmono ⟨i + 1, hi1_lt⟩ ⟨n - 1 - r, by omega⟩ (show i + 1 ≤ n - 1 - r by omega)
          have hhi1_le_bu : hs (i + 1) ≤ bu := hnext_le_bu i hi1_lt hu'.2
          have hlo_le_i : lo ≤ hs i := max_le htLo_le hu'.1
          have hi1_le_hi : hs (i + 1) ≤ hi := le_min hhi1_le_tHi hhi1_le_bu
          have hpi : p i = hs i := by
            dsimp only [p]
            rw [min_eq_right (hhs_mono.trans hi1_le_hi), max_eq_right hlo_le_i]
          have hpi1 : p (i + 1) = hs (i + 1) := by
            dsimp only [p]
            rw [min_eq_right hi1_le_hi, max_eq_right (hlo_le_i.trans hhs_mono)]
          rw [hpi, hpi1]
        · rw [if_neg hu]
          have : p i ≤ p (i + 1) := max_le_max_left lo (min_le_min_left hi hhs_mono)
          linarith
      have hsum_le : (∑ i ∈ Finset.Ico r (n - 1 - r), if u ∈ sepAt i then hs (i + 1) - hs i else 0) ≤
          hi - lo := by
        calc ∑ i ∈ Finset.Ico r (n - 1 - r), (if u ∈ sepAt i then hs (i + 1) - hs i else 0)
            ≤ ∑ i ∈ Finset.Ico r (n - 1 - r), (p (i + 1) - p i) :=
              Finset.sum_le_sum hp_step
          _ = p (n - 1 - r) - p r := htele p r (n - 1 - r) (by omega)
          _ ≤ hi - lo := by
              have hpr : lo ≤ p r := le_max_left _ _
              have hpnb : p (n - 1 - r) ≤ hi := max_le hnonempty (min_le_left _ _)
              linarith
      have hhi_lo_le1 : hi - lo ≤ W := by
        dsimp only [hi, lo, W]
        linarith [min_le_left tHi bu, le_max_left tLo au]
      have hhi_lo_le2 : hi - lo ≤ bu - au := by
        dsimp only [hi, lo]
        linarith [min_le_right tHi bu, le_max_right tLo au]
      have hW_min : min W (bu - au) ≤ W * min 1 (4 * (bu - au)) := by
        rw [mul_min_of_nonneg _ _ (le_of_lt hW_pos), mul_one]
        exact min_le_min_left W (by nlinarith)
      exact hsum_le.trans ((le_min hhi_lo_le1 hhi_lo_le2).trans hW_min)
    · -- `min tHi bu < max tLo au`: no `i ∈ [r, n-1-r)` has `u ∈ sepAt i`, so LHS is `0`!
      push Not at hnonempty
      have hzero : ∀ i ∈ Finset.Ico r (n - 1 - r), u ∉ sepAt i := by
        intro i hiI hu
        rcases Finset.mem_Ico.mp hiI with ⟨hir, hi_ub⟩
        have hi_lt : i < n := by omega
        have hi1_lt : i + 1 < n := by omega
        have hu' := (Finset.mem_filter.mp hu).2
        have htLo_le : tLo ≤ hs i := by
          simpa [hs, hi_lt, tLo] using hmono ⟨r, by omega⟩ ⟨i, hi_lt⟩ (show r ≤ i by omega)
        have hhi_le_tHi : hs i ≤ tHi := by
          simpa [hs, hi_lt, tHi] using hmono ⟨i, hi_lt⟩ ⟨n - 1 - r, by omega⟩ (show i ≤ n - 1 - r by omega)
        have hlo_le : max tLo au ≤ hs i := max_le htLo_le hu'.1
        have hhi_ge : hs i ≤ min tHi bu := le_min hhi_le_tHi (le_of_lt hu'.2)
        linarith
      have hsum0 : (∑ i ∈ Finset.Ico r (n - 1 - r), if u ∈ sepAt i then hs (i + 1) - hs i else 0) = 0 :=
        Finset.sum_eq_zero fun i hiI => by rw [if_neg (hzero i hiI)]
      rw [hsum0]
      exact mul_nonneg (le_of_lt hW_pos) (le_min zero_le_one (by linarith))
  -- Total weighted sum `∑_i (hs(i+1) - hs i) * |sepAt i| ≤ W * C`.
  have htotal : ∑ i ∈ Finset.Ico r (n - 1 - r), (hs (i + 1) - hs i) * ((sepAt i).card : ℝ) ≤ W * C := by
    have hswap :
        ∑ i ∈ Finset.Ico r (n - 1 - r), (hs (i + 1) - hs i) * ((sepAt i).card : ℝ) =
        ∑ u : Fin n, ∑ i ∈ Finset.Ico r (n - 1 - r),
          if u ∈ sepAt i then hs (i + 1) - hs i else 0 := by
      have hinner : ∀ i ∈ Finset.Ico r (n - 1 - r),
          (hs (i + 1) - hs i) * ((sepAt i).card : ℝ) =
            ∑ u : Fin n, if u ∈ sepAt i then hs (i + 1) - hs i else 0 := fun i _ => by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    rw [hswap]
    dsimp only [C]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => hper_u u
  -- By contradiction, some `i ∈ Ico r (n - 1 - r)` has `hs i < hs (i + 1)` and `|sepAt i| ≤ C`!
  by_contra hnone
  push Not at hnone
  have hstrict : W * C < ∑ i ∈ Finset.Ico r (n - 1 - r), (hs (i + 1) - hs i) * ((sepAt i).card : ℝ) := by
    rw [← hW_tele, Finset.sum_mul]
    have hle : ∀ i ∈ Finset.Ico r (n - 1 - r),
        (hs (i + 1) - hs i) * C ≤ (hs (i + 1) - hs i) * ((sepAt i).card : ℝ) := by
      intro i hiI
      rcases Finset.mem_Ico.mp hiI with ⟨hir, hi_ub⟩
      have hi_lt : i < n := by omega
      have hi1_lt : i + 1 < n := by omega
      have hhs_mono : hs i ≤ hs (i + 1) := by
        simpa [hs, hi_lt, hi1_lt] using hmono ⟨i, hi_lt⟩ ⟨i + 1, hi1_lt⟩ (show i ≤ i + 1 by omega)
      rcases eq_or_lt_of_le hhs_mono with heq | hlt
      · simp [heq]
      · have hlt' : h (perm ⟨i, hi_lt⟩) < h (perm ⟨i + 1, hi1_lt⟩) := by
          simpa [hs, hi_lt, hi1_lt] using hlt
        have hgt := hnone i hir (by omega) hlt'
        have hcard_eq : (sepAt i).card =
            (Finset.univ.filter fun u : Fin n =>
              lowerIntervalMin Γ ℓ h u ≤ h (perm ⟨i, hi_lt⟩) ∧
              h (perm ⟨i, hi_lt⟩) < lowerIntervalMax Γ ℓ h u).card := by
          simp [sepAt, hs, hi_lt]
        rw [hcard_eq]
        exact mul_le_mul_of_nonneg_left (le_of_lt hgt) (by linarith)
    -- At least one gap is strictly positive because `∑ (hs(i+1) - hs i) = W > 0`.
    have hex_pos : ∃ i ∈ Finset.Ico r (n - 1 - r), hs i < hs (i + 1) := by
      by_contra hall
      push Not at hall
      have hsum0 : ∑ i ∈ Finset.Ico r (n - 1 - r), (hs (i + 1) - hs i) ≤ 0 :=
        Finset.sum_nonpos fun i hiI => by linarith [hall i hiI]
      linarith
    obtain ⟨i₀, hi₀I, hi₀_lt⟩ := hex_pos
    refine Finset.sum_lt_sum hle ⟨i₀, hi₀I, ?_⟩
    rcases Finset.mem_Ico.mp hi₀I with ⟨hir, hi_ub⟩
    have hi_lt : i₀ < n := by omega
    have hi1_lt : i₀ + 1 < n := by omega
    have hlt' : h (perm ⟨i₀, hi_lt⟩) < h (perm ⟨i₀ + 1, hi1_lt⟩) := by
      simpa [hs, hi_lt, hi1_lt] using hi₀_lt
    have hgt := hnone i₀ hir (by omega) hlt'
    have hcard_eq : (sepAt i₀).card =
        (Finset.univ.filter fun u : Fin n =>
          lowerIntervalMin Γ ℓ h u ≤ h (perm ⟨i₀, hi_lt⟩) ∧
          h (perm ⟨i₀, hi_lt⟩) < lowerIntervalMax Γ ℓ h u).card := by
      simp [sepAt, hs, hi_lt]
    rw [hcard_eq]
    exact mul_lt_mul_of_pos_left hgt (by linarith)
  linarith

/-! ## Section 2: Data Structures, Acceptance Predicate, and Compiled Word-RAM Regions -/

/-- Flat RAM representation for degree-sensitive larger-`ℓ` rounding:
`(coreFlat, ellDen, ellNumList)` where `ellNumList` has length `n`. -/
abbrev DegreeRoundFlat := RoundCoreFlat × ℕ × List ℕ

/-- Mathematical input for degree-sensitive larger-`ℓ` random-sign projection rounding:
a `RoundCoreData` together with rational nonnegative vertex lengths `ℓ(v) = ellNum v / ellDen`. -/
structure DegreeRoundData where
  core : RoundCoreData
  ellNum : Fin core.d.n → ℕ
  ellDen : ℕ

namespace DegreeRoundData

variable (J : DegreeRoundData)

/-- Real rational vertex length `ℓ(v) = ellNum v / ellDen`. -/
noncomputable def ellReal (v : Fin J.core.d.n) : ℝ :=
  (J.ellNum v : ℝ) / (J.ellDen : ℝ)

theorem ellReal_nonneg (v : Fin J.core.d.n) : 0 ≤ J.ellReal v :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Maximum vertex length numerator `max_v ellNum v`. -/
def ellMax : ℕ :=
  (List.range J.core.d.n).foldl
    (fun acc v => max acc (if h : v < J.core.d.n then J.ellNum ⟨v, h⟩ else 0)) 0

/-- Public polynomial scale `R ≥ 128`. -/
def R : ℕ := J.core.R + J.ellMax + J.ellDen

/-- Flat RAM encoding of `J`. -/
def toFlat : DegreeRoundFlat :=
  (J.core.toFlat, J.ellDen, List.ofFn J.ellNum)

/-- Validity predicate for `DegreeRoundData` relative to an undirected simple graph `Γ`. -/
structure Valid (Γ : SimpleGraph (Fin J.core.d.n)) : Prop where
  core_valid : J.core.Valid
  ellDen_pos : 1 ≤ J.ellDen
  bidirected : IsBidirectedOf J.core.d.toDigraph Γ
  pi_unif : ∀ v : Fin J.core.d.n,
    (J.core.d.toMeasure core_valid.d_valid) v = 1 / (J.core.d.n : ℝ)
  ell_lip : ∀ u v : Fin J.core.d.n, Γ.Adj u v →
    Real.sqrt (sqDist (normalizeEmbed (J.core.d.toMeasure core_valid.d_valid)
      J.core.toEmbedding) u v) ≤ (J.ellReal u + J.ellReal v) / 2

theorem Valid.R_ge_128 {Γ : SimpleGraph (Fin J.core.d.n)} (hJ : J.Valid Γ) : 128 ≤ J.R := by
  have := hJ.core_valid.R_ge_128
  unfold R; omega

/-- Encoded vertex separator partition `(A, B, S)` extracted from `part : List (ℕ × ℕ)`:
- `S = {v | part[v] = (0, 1)}` (vertex separator),
- `A = {v | part[v] = (1, 0)}` (left side),
- `B = {v | part[v] = (0, 0)}` (right side). -/
def sepSet (part : List (ℕ × ℕ)) : Finset (Fin J.core.d.n) :=
  Finset.univ.filter fun v => part.getD v.val (0, 0) = (0, 1)

def leftSet (part : List (ℕ × ℕ)) : Finset (Fin J.core.d.n) :=
  Finset.univ.filter fun v => part.getD v.val (0, 0) = (1, 0)

def rightSet (part : List (ℕ × ℕ)) : Finset (Fin J.core.d.n) :=
  Finset.univ.filter fun v => part.getD v.val (0, 0) = (0, 0)

/-- Acceptance predicate for a balanced degree-sensitive vertex separator encoded in
`part : List (ℕ × ℕ)`:
1. `part.length = n` and every entry is `(0, 1)`, `(1, 0)`, or `(0, 0)` (so `A, B, S`
   partition `Fin n`);
2. Zero `Γ`-edges between `A` and `B`;
3. Balance: `|A| ≤ (1 - 1 / (65536 κ)) n` and `|B| ≤ (1 - 1 / (65536 κ)) n`;
4. Sharp degree-sensitive separator cardinality:
   `|S| ≤ 1536 * ∑ u, min 1 (√(ln(2 deg_≤(u) + 2)) * ℓ(u))`. -/
def AcceptsDegreeSep (Γ : SimpleGraph (Fin J.core.d.n)) (part : List (ℕ × ℕ)) : Prop :=
  let A := J.leftSet part
  let B := J.rightSet part
  let S := J.sepSet part
  part.length = J.core.d.n ∧
  (∀ v : Fin J.core.d.n,
    part.getD v.val (0, 0) = (0, 1) ∨
    part.getD v.val (0, 0) = (1, 0) ∨
    part.getD v.val (0, 0) = (0, 0)) ∧
  (∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v) ∧
  (A.card : ℝ) ≤ (1 - 1 / (65536 * J.core.kappaReal)) * (J.core.d.n : ℝ) ∧
  (B.card : ℝ) ≤ (1 - 1 / (65536 * J.core.kappaReal)) * (J.core.d.n : ℝ) ∧
  (S.card : ℝ) ≤ 1536 * degreeSepPotential Γ J.ellReal

open Classical in
/-- Immediate corollary: `AcceptsDegreeSep` implies the `√κ` + `n δ` form as well as the
max-degree `Δ` bound `|S| ≤ 1536 √(ln(2 Δ + 2)) ∑ ℓ` (and `√(κ ln(2 Δ + 2)) ∑ ℓ + 1536 n δ`). -/
theorem AcceptsDegreeSep.bounds {Γ : SimpleGraph (Fin J.core.d.n)}
    (hJ : J.Valid Γ) {part : List (ℕ × ℕ)} (hacc : J.AcceptsDegreeSep Γ part) :
    let S := J.sepSet part
    ((S.card : ℝ) ≤ 1536 * Real.sqrt J.core.kappaReal * degreeSepPotential Γ J.ellReal +
      1536 * (J.core.d.n : ℝ) * J.core.deltaReal) ∧
    (∀ Δ : ℕ, (∀ u : Fin J.core.d.n, Γ.degree u ≤ Δ) →
      (S.card : ℝ) ≤ 1536 * Real.sqrt (Real.log (2 * (Δ : ℝ) + 2)) *
        (∑ u : Fin J.core.d.n, J.ellReal u) ∧
      (S.card : ℝ) ≤ 1536 * Real.sqrt (J.core.kappaReal * Real.log (2 * (Δ : ℝ) + 2)) *
        (∑ u : Fin J.core.d.n, J.ellReal u) + 1536 * (J.core.d.n : ℝ) * J.core.deltaReal) := by
  have hκ1 : 1 ≤ J.core.kappaReal := hJ.core_valid.kappaReal_ge_one
  have hsqrtκ : 1 ≤ Real.sqrt J.core.kappaReal := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hκ1
  have hpot_nn : 0 ≤ degreeSepPotential Γ J.ellReal :=
    degreeSepPotential_nonneg Γ J.ellReal_nonneg
  have hdel_nn : 0 ≤ (J.core.d.n : ℝ) * J.core.deltaReal :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt hJ.core_valid.deltaReal_pos)
  have hcard := hacc.2.2.2.2.2
  constructor
  · have h1 : degreeSepPotential Γ J.ellReal ≤
        Real.sqrt J.core.kappaReal * degreeSepPotential Γ J.ellReal :=
      le_mul_of_one_le_left hpot_nn hsqrtκ
    nlinarith
  · intro Δ hΔ
    have hpot_le : degreeSepPotential Γ J.ellReal ≤
        Real.sqrt (Real.log (2 * (Δ : ℝ) + 2)) * (∑ u : Fin J.core.d.n, J.ellReal u) := by
      unfold degreeSepPotential
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      refine (min_le_right _ _).trans ?_
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (J.ellReal_nonneg u)
      refine Real.log_le_log (by positivity) ?_
      have hdeg_eq : (Finset.univ.filter fun v => Γ.Adj u v).card = Γ.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
      have hd : (degLe Γ J.ellReal u : ℝ) ≤ (Δ : ℝ) := by
        have h1 : degLe Γ J.ellReal u ≤ Γ.degree u := by
          rw [← hdeg_eq]
          unfold degLe lowerNeighbors
          exact Finset.card_le_card fun v hv => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact hv.1
        exact_mod_cast h1.trans (hΔ u)
      linarith
    have hbd1 : ((J.sepSet part).card : ℝ) ≤
        1536 * Real.sqrt (Real.log (2 * (Δ : ℝ) + 2)) * (∑ u : Fin J.core.d.n, J.ellReal u) := by
      linarith
    have hlog_nn : 0 ≤ Real.log (2 * (Δ : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Δ])
    have hsum_nn : 0 ≤ ∑ u : Fin J.core.d.n, J.ellReal u :=
      Finset.sum_nonneg fun u _ => J.ellReal_nonneg u
    have hsq_mul : Real.sqrt (J.core.kappaReal * Real.log (2 * (Δ : ℝ) + 2)) =
        Real.sqrt J.core.kappaReal * Real.sqrt (Real.log (2 * (Δ : ℝ) + 2)) :=
      Real.sqrt_mul (by linarith) _
    have hstep : Real.sqrt (Real.log (2 * (Δ : ℝ) + 2)) * (∑ u : Fin J.core.d.n, J.ellReal u) ≤
        Real.sqrt (J.core.kappaReal * Real.log (2 * (Δ : ℝ) + 2)) *
          (∑ u : Fin J.core.d.n, J.ellReal u) := by
      rw [hsq_mul, mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) hsum_nn) hsqrtκ
    exact ⟨hbd1, by nlinarith⟩

end DegreeRoundData

/-! ### Helper Word-RAM Primitives & Sub-Regions -/

private def degMin (a b : ℕ) : ℕ := if a ≤ b then a else b
private def degMax (a b : ℕ) : ℕ := if a ≤ b then b else a

private theorem degMin_eq (a b : ℕ) : degMin a b = min a b := by unfold degMin; split_ifs <;> omega
private theorem degMax_eq (a b : ℕ) : degMax a b = max a b := by unfold degMax; split_ifs <;> omega

private theorem degSizeOK_pairList {M : ℕ} {xs : List (ℕ × ℕ)}
    (hlen : xs.length < M) (h2len : 2 * xs.length < M)
    (hmem : ∀ p ∈ xs, p.1 < M ∧ p.2 < M) : SizeOK M xs := by
  have hrows_len : (rows xs).2.length = 2 * xs.length := by
    have h := length_payload (A := ℕ × ℕ) xs
    simpa [Layout.width] using h
  refine ⟨?_, ?_⟩
  · intro v hv
    change v ∈ [xs.length, (rows xs).2.length] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact hlen
    · rw [hrows_len]; exact h2len
  · intro a ha v hv
    change a ∈ [(rows xs).2.toArray] at ha
    have ha_eq := List.mem_singleton.mp ha
    subst a
    have hv' : v ∈ (rows xs).2 := by simpa using hv
    change v ∈ xs.flatMap words at hv'
    rw [List.mem_flatMap] at hv'
    obtain ⟨p, hp, hvp⟩ := hv'
    change v ∈ [p.1, p.2] at hvp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvp
    rcases hvp with rfl | rfl
    · exact (hmem p hp).1
    · exact (hmem p hp).2

/-- Helper `SizeOK` lemma for reading an element via `List.getD` from a `SizeOK m` list of `ℕ`. -/
private theorem degSizeOK_list_getD {m : ℕ} (hm : 0 < m) {xs : List ℕ}
    (hxs : SizeOK m xs) (idx : ℕ) : xs.getD idx 0 < m := by
  by_cases hi : idx < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hxs.2 xs.toArray (List.mem_singleton.mpr rfl) _ (by
      simpa using List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    exact hm

/-- Helper `SizeOK` lemma for reading `.1` from a `SizeOK m` list of `Entry` (`ℕ × (ℕ × ℕ)`). -/
private theorem degSizeOK_entryList_getD_fst {m : ℕ} (hm : 0 < m) {xs : List Entry}
    (hxs : SizeOK m xs) (idx : ℕ) : (xs.getD idx (0, (0, 0))).1 < m := by
  by_cases hi : idx < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hxs.2 (MachineKit.Control.rows xs).2.toArray (List.mem_singleton.mpr rfl) _ (by
      have hmem : xs[idx] ∈ xs := List.getElem_mem hi
      have hv : (xs[idx]).1 ∈ (MachineKit.Control.rows xs).2 := by
        change (xs[idx]).1 ∈ xs.flatMap words
        refine List.mem_flatMap.mpr ⟨xs[idx], hmem, ?_⟩
        rcases xs[idx] with ⟨a, b, c⟩
        change a ∈ [a, b, c]
        simp
      simpa using hv)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    exact hm

private def degCopyNatWord (xs : List ℕ) (i : ℕ) : ℕ := xs.getD i 0
private def degCopyNatWork (xs : List ℕ) : ℕ := 3 * xs.length + 4
private instance : Growth degCopyNatWork := by unfold degCopyNatWork; infer_instance

private theorem degCopyNat_map (xs : List ℕ) :
    (List.range xs.length).map (degCopyNatWord xs) = xs := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range, degCopyNatWord]
  exact List.getD_eq_getElem xs 0 hi2

private noncomputable def degCopyNatListReg :
    VerifiedRegion (fun xs : List ℕ => (xs, xs)) :=
  (verified_bounded(Algorithm.fillRows (fun xs : List ℕ => xs.length) degCopyNatWord,
    degCopyNatWork, fill_cost (fun xs : List ℕ => xs.length) degCopyNatWord))
    |>.congr (fun xs => by simp [degCopyNat_map])

/-! #### 2.1 Preprocessing Folds: `eMax` and `ellMax` -/

private def degEMaxStep (z : ℕ × List ℕ × List ℕ) (acc idx : ℕ) : ℕ :=
  degMax acc (degMax (z.2.1.getD idx 0) (z.2.2.getD idx 0))

private def degEMaxWork (z : (ℕ × List ℕ × List ℕ) × ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth degEMaxWork := by unfold degEMaxWork; infer_instance

private noncomputable def degEMaxFoldReg :
    VerifiedRegion (fun z : (ℕ × List ℕ × List ℕ) × ℕ =>
      (z.1, (List.range z.1.1).foldl (degEMaxStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : ℕ × List ℕ × List ℕ => u.1) degEMaxStep,
    degEMaxWork, foldPlan_cost (fun u : ℕ × List ℕ × List ℕ => u.1) degEMaxStep)

private def degEllMaxStep (z : ℕ × List ℕ) (acc v : ℕ) : ℕ :=
  degMax acc (z.2.getD v 0)

private def degEllMaxWork (z : (ℕ × List ℕ) × ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth degEllMaxWork := by unfold degEllMaxWork; infer_instance

private noncomputable def degEllMaxFoldReg :
    VerifiedRegion (fun z : (ℕ × List ℕ) × ℕ =>
      (z.1, (List.range z.1.1).foldl (degEllMaxStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : ℕ × List ℕ => u.1) degEllMaxStep,
    degEllMaxWork, foldPlan_cost (fun u : ℕ × List ℕ => u.1) degEllMaxStep)

private def degZeroPairWord (_n _i : ℕ) : ℕ × ℕ := (0, 0)
private def degZeroPairWork (n : ℕ) : ℕ := 3 * n + 4
private instance : Growth degZeroPairWork := by unfold degZeroPairWork; infer_instance

private noncomputable def degZeroPairFillReg :
    VerifiedRegion (fun n : ℕ => (n, (List.range n).map (degZeroPairWord n))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) degZeroPairWord,
    degZeroPairWork, fill_cost (fun n : ℕ => n) degZeroPairWord)

/-! #### 2.2 Linear Projection Loop `degLinLoopReg` (`n * k` steps) -/

private abbrev DegLinState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)
private def degLinRem (s : DegLinState) : ℕ := s.1.1
private def degLinFlag (_s : DegLinState) : ℕ := 0

private def degLinStep (s : DegLinState) : DegLinState :=
  let rem := s.1.1; let v := s.1.2.1; let j := s.1.2.2.1; let acc := s.1.2.2.2.1
  let k := s.1.2.2.2.2.1; let eMax := s.1.2.2.2.2.2.1
  let cap := s.1.2.2.2.2.2.2.1; let off := s.1.2.2.2.2.2.2.2
  let ePos := s.2.1; let eNeg := s.2.2.1; let xs := s.2.2.2.1; let outH := s.2.2.2.2
  let idx := v * k + j
  let ep := ePos.getD idx 0; let en := eNeg.getD idx 0
  let bit := xs.getD (off + j) 0
  let addP := if bit = 0 then en else ep
  let addN := if bit = 0 then ep else en
  let stepVal := eMax + addP - addN
  let acc' := degMin (acc + stepVal) cap
  if j + 1 < k then
    ((rem - 1, v, j + 1, acc', k, eMax, cap, off), (ePos, eNeg, xs, outH))
  else
    ((rem - 1, v + 1, 0, 0, k, eMax, cap, off), (ePos, eNeg, xs, outH.set v acc'))

private noncomputable def degLinStepReg : VerifiedRegion degLinStep := verified_action(degLinStep)
private noncomputable def degLinProbe : CheckedProbe (Countdown.more degLinRem degLinFlag) :=
  compile_checked_probe(Countdown.more degLinRem degLinFlag)

private def degLinBound : IterationBound (Kernel.call degLinStep degLinStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧ SizeOK (m + t) s.1.2.2.1 ∧
      SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2.1 ∧
      SizeOK m s.1.2.2.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧ SizeOK m s.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h122221, h122222⟩ := SizeOK.pair_iff.mp h12222
    obtain ⟨h1222221, h1222222⟩ := SizeOK.pair_iff.mp h122222
    obtain ⟨h12222221, h12222222⟩ := SizeOK.pair_iff.mp h1222222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h1221.widen (by omega),
      h12221, h122221, h1222221, h12222221, h12222222, h21, h221, h2221, h2222⟩
  step := by
    intro m t s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, hv, hj, hacc, hk, heM, hcap, hoff, hep, hen, hxs, hout⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hvv := SizeOK.nat_iff.mp hv
    have hjv := SizeOK.nat_iff.mp hj
    have hcapv := SizeOK.nat_iff.mp hcap
    have hmin_lt : ∀ u, degMin u s.1.2.2.2.2.2.2.1 < m := fun u => by
      rw [degMin_eq]; exact lt_of_le_of_lt (min_le_right _ _) hcapv
    unfold degLinStep; dsimp only
    split_ifs <;> dsimp only <;>
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by first | exact hmin_lt _ | omega),
        hk, heM, hcap, hoff, hep, hen, hxs,
        by first | exact hout | exact SizeOK.rowSet hout (SizeOK.nat_iff.mpr (hmin_lt _))⟩
  fits := by
    intro m t s _ hst
    obtain ⟨_, hr, hv, hj, hacc, hk, heM, hcap, hoff, hep, hen, hxs, hout⟩ := hst
    change SizeOK (m + 2 * t) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hj.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hacc.widen (by omega),
           SizeOK.pair_iff.mpr ⟨hk.widen (by omega),
            SizeOK.pair_iff.mpr ⟨heM.widen (by omega),
             SizeOK.pair_iff.mpr ⟨hcap.widen (by omega), hoff.widen (by omega)⟩⟩⟩⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hep.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hen.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hxs.widen (by omega), hout.widen (by omega)⟩⟩⟩⟩

private instance : Growth degLinRem := by unfold degLinRem; infer_instance

private noncomputable def degLinLoopReg :
    VerifiedRegion (Countdown.output degLinRem degLinFlag degLinStep) :=
  VerifiedRegion.countdown degLinRem degLinFlag degLinStep degLinStepReg degLinProbe
    (fun s _ => by unfold degLinRem degLinStep; dsimp only; split_ifs <;> rfl) degLinBound

/-! #### 2.3 Single-Pass Edge Lower-Interval Loop `degEdgeLoopReg` (`m` steps) -/

private abbrev DegEdgeState :=
  (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)
private def degEdgeRem (s : DegEdgeState) : ℕ := s.1.1
private def degEdgeFlag (_s : DegEdgeState) : ℕ := 0

private def degEdgeStep (s : DegEdgeState) : DegEdgeState :=
  let rem := s.1.1; let e := s.1.2
  let tail := s.2.1; let head := s.2.2.1; let ellList := s.2.2.2.1
  let hList := s.2.2.2.2.1; let aList := s.2.2.2.2.2.1; let bList := s.2.2.2.2.2.2
  let u := tail.getD e 0; let v := head.getD e 0
  let lu := ellList.getD u 0; let lv := ellList.getD v 0
  let hu := hList.getD u 0; let hv := hList.getD v 0
  if lv < lu ∨ (lv = lu ∧ v < u) then
    let aList' := aList.set u (degMin (aList.getD u 0) hv)
    let bList' := bList.set u (degMax (bList.getD u 0) hv)
    ((rem - 1, e + 1), (tail, head, ellList, hList, aList', bList'))
  else if lu < lv ∨ (lu = lv ∧ u < v) then
    let aList' := aList.set v (degMin (aList.getD v 0) hu)
    let bList' := bList.set v (degMax (bList.getD v 0) hu)
    ((rem - 1, e + 1), (tail, head, ellList, hList, aList', bList'))
  else
    ((rem - 1, e + 1), (tail, head, ellList, hList, aList, bList))

private noncomputable def degEdgeStepReg : VerifiedRegion degEdgeStep := verified_action(degEdgeStep)
private noncomputable def degEdgeProbe : CheckedProbe (Countdown.more degEdgeRem degEdgeFlag) :=
  compile_checked_probe(Countdown.more degEdgeRem degEdgeFlag)

private def degEdgeBound : IterationBound (Kernel.call degEdgeStep degEdgeStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧
      SizeOK m s.2.2.2.2.1 ∧ SizeOK m s.2.2.2.2.2.1 ∧ SizeOK m s.2.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    obtain ⟨h222221, h222222⟩ := SizeOK.pair_iff.mp h22222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h12.widen (by omega),
      h21, h221, h2221, h22221, h222221, h222222⟩
  step := by
    intro m t s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, he, htail, hhead, hell, hh, ha, hb⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hev := SizeOK.nat_iff.mp he
    have hmin_lt : ∀ a b, a < m → b < m → degMin a b < m := fun a b ha' hb' => by
      rw [degMin_eq]; exact lt_of_le_of_lt (min_le_left _ _) ha'
    have hmax_lt : ∀ a b, a < m → b < m → degMax a b < m := fun a b ha' hb' => by
      rw [degMax_eq]; exact max_lt ha' hb'
    unfold degEdgeStep; dsimp only
    split_ifs <;> dsimp only
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        htail, hhead, hell, hh,
        SizeOK.rowSet ha (SizeOK.nat_iff.mpr (hmin_lt _ _
          (degSizeOK_list_getD hm ha _) (degSizeOK_list_getD hm hh _))),
        SizeOK.rowSet hb (SizeOK.nat_iff.mpr (hmax_lt _ _
          (degSizeOK_list_getD hm hb _) (degSizeOK_list_getD hm hh _)))⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        htail, hhead, hell, hh,
        SizeOK.rowSet ha (SizeOK.nat_iff.mpr (hmin_lt _ _
          (degSizeOK_list_getD hm ha _) (degSizeOK_list_getD hm hh _))),
        SizeOK.rowSet hb (SizeOK.nat_iff.mpr (hmax_lt _ _
          (degSizeOK_list_getD hm hb _) (degSizeOK_list_getD hm hh _)))⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        htail, hhead, hell, hh, ha, hb⟩
  fits := by
    intro m t s _ hst
    obtain ⟨_, hr, he, htail, hhead, hell, hh, ha, hb⟩ := hst
    change SizeOK (m + 2 * t) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega), he.widen (by omega)⟩,
       SizeOK.pair_iff.mpr ⟨htail.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hhead.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hell.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hh.widen (by omega),
           SizeOK.pair_iff.mpr ⟨ha.widen (by omega), hb.widen (by omega)⟩⟩⟩⟩⟩⟩

private instance : Growth degEdgeRem := by unfold degEdgeRem; infer_instance

private noncomputable def degEdgeLoopReg :
    VerifiedRegion (Countdown.output degEdgeRem degEdgeFlag degEdgeStep) :=
  VerifiedRegion.countdown degEdgeRem degEdgeFlag degEdgeStep degEdgeStepReg degEdgeProbe
    (fun s _ => by unfold degEdgeRem degEdgeStep; dsimp only; split_ifs <;> rfl) degEdgeBound

/-! #### 2.4 Radix-Sorting Entries (`degBuildEntReg`) & Two-Pointer Sweep (`degSweepLoopReg`) -/

private def degEntWord (z : ℕ × List ℕ) (v : ℕ) : Entry := (z.2.getD v 0, (v, 0))
private def degEntWork (z : ℕ × List ℕ) : ℕ := 3 * z.1 + 4
private instance : Growth degEntWork := by unfold degEntWork; infer_instance

private noncomputable def degBuildEntReg :
    VerifiedRegion (fun z : ℕ × List ℕ => (z, (List.range z.1).map (degEntWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List ℕ => z.1) degEntWord,
    degEntWork, fill_cost (fun z : ℕ × List ℕ => z.1) degEntWord)

private abbrev DegSweepState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List Entry × List Entry × List Entry)
private def degSweepRem (s : DegSweepState) : ℕ := s.1.1
private def degSweepFlag (_s : DegSweepState) : ℕ := 0

private def degSweepStep (s : DegSweepState) : DegSweepState :=
  let rem := s.1.1; let i := s.1.2.1; let pA := s.1.2.2.1; let pB := s.1.2.2.2.1
  let bestFound := s.1.2.2.2.2.1; let bestCard := s.1.2.2.2.2.2.1
  let bestThresh := s.1.2.2.2.2.2.2.1; let r := s.1.2.2.2.2.2.2.2.1
  let n := s.1.2.2.2.2.2.2.2.2
  let hS := s.2.1; let aS := s.2.2.1; let bS := s.2.2.2
  let hi := (hS.getD i (0, (0, 0))).1
  let hi1 := (hS.getD (i + 1) (0, (0, 0))).1
  if i + r + 2 ≤ n then
    if pA < n ∧ (aS.getD pA (0, (0, 0))).1 ≤ hi then
      ((rem - 1, i, pA + 1, pB, bestFound, bestCard, bestThresh, r, n), (hS, aS, bS))
    else if pB < n ∧ (bS.getD pB (0, (0, 0))).1 ≤ hi then
      ((rem - 1, i, pA, pB + 1, bestFound, bestCard, bestThresh, r, n), (hS, aS, bS))
    else
      let card := pA - pB
      if hi < hi1 ∧ (bestFound = 0 ∨ card < bestCard) then
        ((rem - 1, i + 1, pA, pB, 1, degMin card n, hi, r, n), (hS, aS, bS))
      else
        ((rem - 1, i + 1, pA, pB, bestFound, bestCard, bestThresh, r, n), (hS, aS, bS))
  else
    ((rem - 1, i, pA, pB, bestFound, bestCard, bestThresh, r, n), (hS, aS, bS))

private noncomputable def degSweepStepReg : VerifiedRegion degSweepStep := verified_action(degSweepStep)
private noncomputable def degSweepProbe : CheckedProbe (Countdown.more degSweepRem degSweepFlag) :=
  compile_checked_probe(Countdown.more degSweepRem degSweepFlag)

private def degSweepBound : IterationBound (Kernel.call degSweepStep degSweepStepReg.plan.cost) where
  cap := (Envelope.plus.thenDo Envelope.plus).thenDo (Envelope.linear 2)
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧ SizeOK (m + t) s.1.2.2.1 ∧
      SizeOK (m + t) s.1.2.2.2.1 ∧ SizeOK (2 * m) s.1.2.2.2.2.1 ∧
      SizeOK (2 * m) s.1.2.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2.2.1 ∧
      SizeOK m s.1.2.2.2.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h122221, h122222⟩ := SizeOK.pair_iff.mp h12222
    obtain ⟨h1222221, h1222222⟩ := SizeOK.pair_iff.mp h122222
    obtain ⟨h12222221, h12222222⟩ := SizeOK.pair_iff.mp h1222222
    obtain ⟨h122222221, h122222222⟩ := SizeOK.pair_iff.mp h12222222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h1221.widen (by omega),
      h12221.widen (by omega), h122221.widen (by omega), h1222221.widen (by omega),
      h12222221, h122222221, h122222222, h21, h221, h222⟩
  step := by
    intro m t s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, hi, hpA, hpB, hbf, hbc, hbt, hrv, hnv, hhS, haS, hbS⟩ := hst
    have hrem := SizeOK.nat_iff.mp hr
    have hiv := SizeOK.nat_iff.mp hi
    have hpAv := SizeOK.nat_iff.mp hpA
    have hpBv := SizeOK.nat_iff.mp hpB
    have hnv' := SizeOK.nat_iff.mp hnv
    have hhi_lt : (s.2.1.getD s.1.2.1 (0, (0, 0))).1 < m := degSizeOK_entryList_getD_fst hm hhS _
    have hmin_lt : ∀ u, degMin u s.1.2.2.2.2.2.2.2.2 < 2 * m := fun u => by
      rw [degMin_eq]; exact lt_of_le_of_lt (min_le_right _ _) (by omega)
    unfold degSweepStep; dsimp only
    split_ifs <;> dsimp only <;>
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        by first | exact hbf | exact SizeOK.nat_iff.mpr (by omega),
        by first | exact hbc | exact SizeOK.nat_iff.mpr (hmin_lt _),
        by first | exact hbt | exact SizeOK.nat_iff.mpr hhi_lt,
        hrv, hnv, hhS, haS, hbS⟩
  fits := by
    intro m t s _ hst
    obtain ⟨_, hr, hi, hpA, hpB, hbf, hbc, hbt, hrv, hnv, hhS, haS, hbS⟩ := hst
    change SizeOK (m + m + (m + m) + 2 * t) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hi.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hpA.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hpB.widen (by omega),
           SizeOK.pair_iff.mpr ⟨hbf.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hbc.widen (by omega),
             SizeOK.pair_iff.mpr ⟨hbt.widen (by omega),
              SizeOK.pair_iff.mpr ⟨hrv.widen (by omega), hnv.widen (by omega)⟩⟩⟩⟩⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hhS.widen (by omega),
        SizeOK.pair_iff.mpr ⟨haS.widen (by omega), hbS.widen (by omega)⟩⟩⟩

private instance : Growth degSweepRem := by unfold degSweepRem; infer_instance

private noncomputable def degSweepLoopReg :
    VerifiedRegion (Countdown.output degSweepRem degSweepFlag degSweepStep) :=
  VerifiedRegion.countdown degSweepRem degSweepFlag degSweepStep degSweepStepReg degSweepProbe
    (fun s _ => by unfold degSweepRem degSweepStep; dsimp only; split_ifs <;> rfl) degSweepBound

/-! #### 2.5 Partition Builder `degBuildPartReg`, Single-Trial Region & Outer Trials Loop -/

private abbrev DegPartCtx := (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)

private def degPartWord (c : DegPartCtx) (u : ℕ) : ℕ × ℕ :=
  let thresh := c.1.2
  let hu := c.2.1.getD u 0; let au := c.2.2.1.getD u 0; let bu := c.2.2.2.getD u 0
  if au ≤ thresh ∧ thresh < bu then (0, 1)
  else if hu ≤ thresh then (1, 0)
  else (0, 0)

private def degPartWork (c : DegPartCtx) : ℕ := 3 * c.1.1 + 4
private instance : Growth degPartWork := by unfold degPartWork; infer_instance

private noncomputable def degBuildPartReg :
    VerifiedRegion (fun c : DegPartCtx => (c, (List.range c.1.1).map (degPartWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : DegPartCtx => c.1.1) degPartWord,
    degPartWork, fill_cost (fun c : DegPartCtx => c.1.1) degPartWord)

/-- Read-only environment shared across all Rademacher trials. -/
private abbrev DegEnvMeta := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
-- `(n, m, k, eMax, keyMax, cap, r, numTrials)`
private abbrev DegEnvArrays := List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ
-- `(tail, head, ePos, eNeg, ellList, xs)`
private abbrev DegEnv := DegEnvMeta × DegEnvArrays

/-- Outer trial loop state:
`((rem, trialIdx), ((bestFound, bestCard), bestPart), env)`. -/
private abbrev DegLoopState := (ℕ × ℕ) × ((ℕ × ℕ) × List (ℕ × ℕ)) × DegEnv

private def degLoopRem (s : DegLoopState) : ℕ := s.1.1
private def degLoopFlag (_s : DegLoopState) : ℕ := 0

/-- Pure single-trial computation for trial `trialIdx` (`off = trialIdx * k`), returning
both `((found, min card n), part)` and the unmodified `env` (zero array copies of `env`). -/
private def degSingleTrialFn (u : ℕ × DegEnv) : ((ℕ × ℕ) × List (ℕ × ℕ)) × DegEnv :=
  let trialIdx := u.1; let env := u.2
  let n := env.1.1; let m := env.1.2.1; let k := env.1.2.2.1; let eMax := env.1.2.2.2.1
  let keyMax := env.1.2.2.2.2.1; let cap := env.1.2.2.2.2.2.1; let r := env.1.2.2.2.2.2.2.1
  let tail := env.2.1; let head := env.2.2.1; let ePos := env.2.2.2.1
  let eNeg := env.2.2.2.2.1; let ellList := env.2.2.2.2.2.1; let xs := env.2.2.2.2.2.2
  let off := trialIdx * k
  let linFin := Countdown.output degLinRem degLinFlag degLinStep
    ((n * k, 0, 0, 0, k, eMax, cap, off), (ePos, eNeg, xs, List.replicate n 0))
  let hList := linFin.2.2.2.2
  let edgeFin := Countdown.output degEdgeRem degEdgeFlag degEdgeStep
    ((m, 0), (tail, head, ellList, hList, hList, hList))
  let aList := edgeFin.2.2.2.2.2.1
  let bList := edgeFin.2.2.2.2.2.2
  let hSorted := radixSort keyMax ((List.range n).map (degEntWord (n, hList)))
  let aSorted := radixSort keyMax ((List.range n).map (degEntWord (n, aList)))
  let bSorted := radixSort keyMax ((List.range n).map (degEntWord (n, bList)))
  let swFin := Countdown.output degSweepRem degSweepFlag degSweepStep
    ((3 * n, r, 0, 0, 0, n, 0, r, n), (hSorted, aSorted, bSorted))
  let found := swFin.1.2.2.2.2.1
  let card := swFin.1.2.2.2.2.2.1
  let thresh := swFin.1.2.2.2.2.2.2.1
  let part := (List.range n).map (degPartWord ((n, thresh), (hList, aList, bList)))
  (((found, degMin card n), part), env)

private theorem degLinLoop_keep_arrays (s : DegLinState) :
    let fin := Countdown.output degLinRem degLinFlag degLinStep s
    fin.2.1 = s.2.1 ∧ fin.2.2.1 = s.2.2.1 ∧ fin.2.2.2.1 = s.2.2.2.1 := by
  have aux : ∀ rem (st : DegLinState),
      let r := Countdown.run degLinFlag degLinStep rem st
      r.2.1 = st.2.1 ∧ r.2.2.1 = st.2.2.1 ∧ r.2.2.2.1 = st.2.2.2.1 := by
    intro rem
    induction rem with
    | zero => intro st; exact ⟨rfl, rfl, rfl⟩
    | succ rem ih =>
      intro st
      simp only [Countdown.run, degLinFlag, ↓reduceIte]
      have hst : (degLinStep st).2.1 = st.2.1 ∧ (degLinStep st).2.2.1 = st.2.2.1 ∧
          (degLinStep st).2.2.2.1 = st.2.2.2.1 := by
        unfold degLinStep; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
      have hih := ih (degLinStep st)
      exact ⟨hih.1.trans hst.1, hih.2.1.trans hst.2.1, hih.2.2.trans hst.2.2⟩
  exact aux (degLinRem s) s

private theorem degEdgeLoop_keep_arrays (s : DegEdgeState) :
    let fin := Countdown.output degEdgeRem degEdgeFlag degEdgeStep s
    fin.2.1 = s.2.1 ∧ fin.2.2.1 = s.2.2.1 ∧ fin.2.2.2.1 = s.2.2.2.1 ∧
    fin.2.2.2.2.1 = s.2.2.2.2.1 := by
  have aux : ∀ rem (st : DegEdgeState),
      let r := Countdown.run degEdgeFlag degEdgeStep rem st
      r.2.1 = st.2.1 ∧ r.2.2.1 = st.2.2.1 ∧ r.2.2.2.1 = st.2.2.2.1 ∧
      r.2.2.2.2.1 = st.2.2.2.2.1 := by
    intro rem
    induction rem with
    | zero => intro st; exact ⟨rfl, rfl, rfl, rfl⟩
    | succ rem ih =>
      intro st
      simp only [Countdown.run, degEdgeFlag, ↓reduceIte]
      have hst : (degEdgeStep st).2.1 = st.2.1 ∧ (degEdgeStep st).2.2.1 = st.2.2.1 ∧
          (degEdgeStep st).2.2.2.1 = st.2.2.2.1 ∧ (degEdgeStep st).2.2.2.2.1 = st.2.2.2.2.1 := by
        unfold degEdgeStep; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
      have hih := ih (degEdgeStep st)
      exact ⟨hih.1.trans hst.1, hih.2.1.trans hst.2.1, hih.2.2.1.trans hst.2.2.1,
        hih.2.2.2.trans hst.2.2.2⟩
  exact aux (degEdgeRem s) s

/-- Part 1 of a single trial: compute `(hList, aList, bList)` and return `env`. -/
private def degTrialBuildFn (u : ℕ × DegEnv) : (List ℕ × List ℕ × List ℕ) × DegEnv :=
  let trialIdx := u.1; let env := u.2
  let n := env.1.1; let m := env.1.2.1; let k := env.1.2.2.1; let eMax := env.1.2.2.2.1
  let cap := env.1.2.2.2.2.2.1
  let tail := env.2.1; let head := env.2.2.1; let ePos := env.2.2.2.1
  let eNeg := env.2.2.2.2.1; let ellList := env.2.2.2.2.2.1; let xs := env.2.2.2.2.2.2
  let off := trialIdx * k
  let linFin := Countdown.output degLinRem degLinFlag degLinStep
    ((n * k, 0, 0, 0, k, eMax, cap, off), (ePos, eNeg, xs, List.replicate n 0))
  let hList := linFin.2.2.2.2
  let edgeFin := Countdown.output degEdgeRem degEdgeFlag degEdgeStep
    ((m, 0), (tail, head, ellList, hList, hList, hList))
  let aList := edgeFin.2.2.2.2.2.1
  let bList := edgeFin.2.2.2.2.2.2
  ((hList, aList, bList), env)

private noncomputable def degTrialBuildReg : VerifiedRegion degTrialBuildFn :=
  let s1 := verified_moving_action (fun u : ℕ × DegEnv => (u.2.1.1, u))
  let s2 := s1.thenDo (zerosRegion.first (ℕ × DegEnv))
  let s3 := s2.thenDo (verified_moving_action
    (fun z : List ℕ × (ℕ × DegEnv) =>
      let trialIdx := z.2.1; let env := z.2.2
      let n := env.1.1; let k := env.1.2.2.1; let eMax := env.1.2.2.2.1
      let cap := env.1.2.2.2.2.2.1
      let tail := env.2.1; let head := env.2.2.1; let ePos := env.2.2.2.1
      let eNeg := env.2.2.2.2.1; let ellList := env.2.2.2.2.2.1; let xs := env.2.2.2.2.2.2
      (((n * k, 0, 0, 0, k, eMax, cap, trialIdx * k), (ePos, eNeg, xs, z.1)),
       (env.1, tail, head, ellList))))
  let s4 := s3.thenDo (degLinLoopReg.first (DegEnvMeta × List ℕ × List ℕ × List ℕ))
  let s5 := s4.thenDo (verified_moving_action
    (fun z : DegLinState × (DegEnvMeta × List ℕ × List ℕ × List ℕ) =>
      let ePos := z.1.2.1; let eNeg := z.1.2.2.1; let xs := z.1.2.2.2.1; let hList := z.1.2.2.2.2
      (hList, (z.2.1, z.2.2.1, z.2.2.2.1, ePos, eNeg, z.2.2.2.2, xs))))
  let s6 := s5.thenDo (degCopyNatListReg.first
    (DegEnvMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
  let s7 := s6.thenDo (verified_moving_action
    (fun z : (List ℕ × List ℕ) ×
        (DegEnvMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
      (z.1.1, (z.1.2, z.2))))
  let s8 := s7.thenDo (degCopyNatListReg.first
    (List ℕ × (DegEnvMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)))
  let s9 := s8.thenDo (verified_moving_action
    (fun z : (List ℕ × List ℕ) ×
        (List ℕ × (DegEnvMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) =>
      let h1 := z.1.1; let h2 := z.1.2; let h3 := z.2.1
      let metaE := z.2.2.1; let tail := z.2.2.2.1; let head := z.2.2.2.2.1
      let ePos := z.2.2.2.2.2.1; let eNeg := z.2.2.2.2.2.2.1
      let ellList := z.2.2.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2.2.2
      (((metaE.2.1, 0), (tail, head, ellList, h1, h2, h3)), (metaE, ePos, eNeg, xs))))
  let s10 := s9.thenDo (degEdgeLoopReg.first (DegEnvMeta × List ℕ × List ℕ × List ℕ))
  let s11 := s10.thenDo (verified_moving_action
    (fun z : DegEdgeState × (DegEnvMeta × List ℕ × List ℕ × List ℕ) =>
      let tail := z.1.2.1; let head := z.1.2.2.1; let ellList := z.1.2.2.2.1
      let hList := z.1.2.2.2.2.1; let aList := z.1.2.2.2.2.2.1; let bList := z.1.2.2.2.2.2.2
      let metaE := z.2.1; let ePos := z.2.2.1; let eNeg := z.2.2.2.1; let xs := z.2.2.2.2
      ((hList, aList, bList), ((metaE, (tail, head, ePos, eNeg, ellList, xs)) : DegEnv))))
  s11.congr (fun u => by
    unfold degTrialBuildFn
    dsimp only
    have hlin := degLinLoop_keep_arrays
      ((u.2.1.1 * u.2.1.2.2.1, 0, 0, 0, u.2.1.2.2.1, u.2.1.2.2.2.1,
        u.2.1.2.2.2.2.2.1, u.1 * u.2.1.2.2.1),
       (u.2.2.2.2.1, u.2.2.2.2.2.1, u.2.2.2.2.2.2.2, List.replicate u.2.1.1 0))
    have hedge := degEdgeLoop_keep_arrays
      ((u.2.1.2.1, 0),
       (u.2.2.1, u.2.2.2.1, u.2.2.2.2.2.2.1,
        (Countdown.output degLinRem degLinFlag degLinStep
          ((u.2.1.1 * u.2.1.2.2.1, 0, 0, 0, u.2.1.2.2.1, u.2.1.2.2.2.1,
            u.2.1.2.2.2.2.2.1, u.1 * u.2.1.2.2.1),
           (u.2.2.2.2.1, u.2.2.2.2.2.1, u.2.2.2.2.2.2.2, List.replicate u.2.1.1 0))).2.2.2.2,
        (Countdown.output degLinRem degLinFlag degLinStep
          ((u.2.1.1 * u.2.1.2.2.1, 0, 0, 0, u.2.1.2.2.1, u.2.1.2.2.2.1,
            u.2.1.2.2.2.2.2.1, u.1 * u.2.1.2.2.1),
           (u.2.2.2.2.1, u.2.2.2.2.2.1, u.2.2.2.2.2.2.2, List.replicate u.2.1.1 0))).2.2.2.2,
        (Countdown.output degLinRem degLinFlag degLinStep
          ((u.2.1.1 * u.2.1.2.2.1, 0, 0, 0, u.2.1.2.2.1, u.2.1.2.2.2.1,
            u.2.1.2.2.2.2.2.1, u.1 * u.2.1.2.2.1),
           (u.2.2.2.2.1, u.2.2.2.2.2.1, u.2.2.2.2.2.2.2, List.replicate u.2.1.1 0))).2.2.2.2))
    dsimp only at hlin hedge
    rw [hlin.1, hlin.2.1, hlin.2.2, hedge.1, hedge.2.1, hedge.2.2.1, hedge.2.2.2])

/-- Helper region: build `n` entries from a `List ℕ` and radix-sort them with key bound `keyMax`,
retaining the original list. -/
private def degSortOneFn (z : (ℕ × ℕ) × List ℕ) : List ℕ × List Entry :=
  (z.2, radixSort z.1.2 ((List.range z.1.1).map (degEntWord (z.1.1, z.2))))

private noncomputable def degSortOneReg : VerifiedRegion degSortOneFn :=
  ((verified_moving_action (fun z : (ℕ × ℕ) × List ℕ => ((z.1.1, z.2), z.1.2)))
    |>.thenDo (degBuildEntReg.first ℕ)
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × List Entry) × ℕ => ((z.2, z.1.2), z.1.1.2)))
    |>.thenDo (radixSortRegion.first (List ℕ))
    |>.thenDo (verified_moving_action (fun z : List Entry × List ℕ => (z.2, z.1))))
    |>.congr (fun _ => rfl)

/-- Part 2 of a single trial: radix-sort `(hList, aList, bList)`, two-pointer sweep, and build
the encoded partition `part`. -/
private def degTrialSortSweepFn (z : (List ℕ × List ℕ × List ℕ) × DegEnv) :
    ((ℕ × ℕ) × List (ℕ × ℕ)) × DegEnv :=
  let hList := z.1.1; let aList := z.1.2.1; let bList := z.1.2.2; let env := z.2
  let n := env.1.1; let keyMax := env.1.2.2.2.2.1; let r := env.1.2.2.2.2.2.2.1
  let hSorted := radixSort keyMax ((List.range n).map (degEntWord (n, hList)))
  let aSorted := radixSort keyMax ((List.range n).map (degEntWord (n, aList)))
  let bSorted := radixSort keyMax ((List.range n).map (degEntWord (n, bList)))
  let swFin := Countdown.output degSweepRem degSweepFlag degSweepStep
    ((3 * n, r, 0, 0, 0, n, 0, r, n), (hSorted, aSorted, bSorted))
  let found := swFin.1.2.2.2.2.1
  let card := swFin.1.2.2.2.2.2.1
  let thresh := swFin.1.2.2.2.2.2.2.1
  let part := (List.range n).map (degPartWord ((n, thresh), (hList, aList, bList)))
  (((found, degMin card n), part), env)

private noncomputable def degTrialSortSweepReg : VerifiedRegion degTrialSortSweepFn :=
  ((verified_moving_action
      (fun z : (List ℕ × List ℕ × List ℕ) × DegEnv =>
        (((z.2.1.1, z.2.1.2.2.2.2.1), z.1.1), (z.1.2.1, z.1.2.2, z.2))))
    |>.thenDo (degSortOneReg.first (List ℕ × List ℕ × DegEnv))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List Entry) × (List ℕ × List ℕ × DegEnv) =>
        let env := z.2.2.2
        (((env.1.1, env.1.2.2.2.2.1), z.2.1), (z.1.1, z.1.2, z.2.2.1, env))))
    |>.thenDo (degSortOneReg.first (List ℕ × List Entry × List ℕ × DegEnv))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List Entry) × (List ℕ × List Entry × List ℕ × DegEnv) =>
        let env := z.2.2.2.2
        (((env.1.1, env.1.2.2.2.2.1), z.2.2.2.1), (z.2.1, z.1.1, z.2.2.1, z.1.2, env))))
    |>.thenDo (degSortOneReg.first (List ℕ × List ℕ × List Entry × List Entry × DegEnv))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List Entry) × (List ℕ × List ℕ × List Entry × List Entry × DegEnv) =>
        let bList := z.1.1; let bS := z.1.2
        let hList := z.2.1; let aList := z.2.2.1
        let hS := z.2.2.2.1; let aS := z.2.2.2.2.1; let env := z.2.2.2.2.2
        let n := env.1.1; let r := env.1.2.2.2.2.2.2.1
        (((3 * n, r, 0, 0, 0, n, 0, r, n), (hS, aS, bS)), (hList, aList, bList, env))))
    |>.thenDo (degSweepLoopReg.first (List ℕ × List ℕ × List ℕ × DegEnv))
    |>.thenDo (verified_moving_action
      (fun z : DegSweepState × (List ℕ × List ℕ × List ℕ × DegEnv) =>
        let found := z.1.1.2.2.2.2.1; let card := z.1.1.2.2.2.2.2.1
        let thresh := z.1.1.2.2.2.2.2.2.1
        let hList := z.2.1; let aList := z.2.2.1; let bList := z.2.2.2.1; let env := z.2.2.2.2
        let n := env.1.1
        (((n, thresh), (hList, aList, bList)), ((found, degMin card n), env))))
    |>.thenDo (degBuildPartReg.first ((ℕ × ℕ) × DegEnv))
    |>.thenDo (verified_moving_action
      (fun z : (DegPartCtx × List (ℕ × ℕ)) × ((ℕ × ℕ) × DegEnv) =>
        ((z.2.1, z.1.2), z.2.2))))
    |>.congr (fun _ => rfl)

/-- Compiled `O((n + m) · k + n · log(keyMax + 1))` single-trial region, threading `env`
linearly with ZERO array copies of `env`. -/
private noncomputable def degSingleTrialReg : VerifiedRegion degSingleTrialFn :=
  (degTrialBuildReg.thenDo degTrialSortSweepReg).congr (fun _ => rfl)

private abbrev DegBestPart := (ℕ × ℕ) × List (ℕ × ℕ)

private def degBestUpdate (cur cand : DegBestPart) : DegBestPart :=
  if cand.1.1 = 1 ∧ (cur.1.1 = 0 ∨ cand.1.2 < cur.1.2) then ((1, cand.1.2), cand.2) else cur

private def degTakeCandPred (z : DegBestPart × DegBestPart) : Prop :=
  z.2.1.1 = 1 ∧ (z.1.1.1 = 0 ∨ z.2.1.2 < z.1.1.2)

private instance : DecidablePred degTakeCandPred := fun z => by
  unfold degTakeCandPred; infer_instance

private noncomputable def degTakeCandProbe : CheckedProbe degTakeCandPred :=
  compile_checked_probe(degTakeCandPred)

private noncomputable def degBestUpdateReg :
    VerifiedRegion (fun z : DegBestPart × DegBestPart => degBestUpdate z.1 z.2) :=
  (VerifiedRegion.branch degTakeCandPred degTakeCandProbe
    (verified_moving_action (fun z : DegBestPart × DegBestPart => ((1, z.2.1.2), z.2.2)))
    (verified_moving_action (fun z : DegBestPart × DegBestPart => z.1)))
    |>.congr (fun z => by
      unfold degBestUpdate degTakeCandPred
      by_cases h : z.2.1.1 = 1 ∧ (z.1.1.1 = 0 ∨ z.2.1.2 < z.1.1.2) <;> simp [h])

/-- Single outer-loop step: run `degSingleTrialFn` and keep the minimum-cardinality separator. -/
private def degTrialStep (s : DegLoopState) : DegLoopState :=
  let rem := s.1.1; let trialIdx := s.1.2
  let best := s.2.1; let env := s.2.2
  let out := degSingleTrialFn (trialIdx, env)
  ((rem - 1, trialIdx + 1), degBestUpdate best out.1, out.2)

private noncomputable def degTrialStepReg : VerifiedRegion degTrialStep :=
  ((verified_moving_action (fun s : DegLoopState => ((s.1.2, s.2.2), (s.1, s.2.1))))
    |>.thenDo (degSingleTrialReg.first ((ℕ × ℕ) × DegBestPart))
    |>.thenDo (verified_moving_action
      (fun z : (DegBestPart × DegEnv) × ((ℕ × ℕ) × DegBestPart) =>
        ((z.2.2, z.1.1), (z.2.1, z.1.2))))
    |>.thenDo (degBestUpdateReg.first ((ℕ × ℕ) × DegEnv))
    |>.thenDo (verified_moving_action
      (fun z : DegBestPart × ((ℕ × ℕ) × DegEnv) =>
        (((z.2.1.1 - 1, z.2.1.2 + 1), z.1, z.2.2) : DegLoopState))))
    |>.congr (fun _ => rfl)

private noncomputable def degLoopProbe : CheckedProbe (Countdown.more degLoopRem degLoopFlag) :=
  compile_checked_probe(Countdown.more degLoopRem degLoopFlag)

private theorem degSingleTrial_out_bounds (u : ℕ × DegEnv) :
    let res := (degSingleTrialFn u).1
    res.1.2 ≤ u.2.1.1 ∧
    res.2.length = u.2.1.1 ∧
    (∀ p ∈ res.2, p = (0, 1) ∨ p = (1, 0) ∨ p = (0, 0)) ∧
    (degSingleTrialFn u).2 = u.2 := by
  unfold degSingleTrialFn
  dsimp only
  refine ⟨by rw [degMin_eq]; exact min_le_right _ _, by simp, fun p hp => ?_, rfl⟩
  simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨v, _, rfl⟩ := hp
  unfold degPartWord; dsimp only
  split_ifs <;> simp

private def degLoopBound : IterationBound (Kernel.call degTrialStep degTrialStepReg.plan.cost) where
  cap := (Envelope.plus.thenDo Envelope.plus).thenDo (Envelope.linear 2)
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2 ∧
      SizeOK (4 * m) s.2.1 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h12.widen (by omega), h21.widen (by omega), h22⟩
  step := by
    intro m t s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, ht, hbest, henv⟩ := hst
    have hrem := SizeOK.nat_iff.mp hr
    have hti := SizeOK.nat_iff.mp ht
    have hn_lt : s.2.2.1.1 < m := by
      have h1 := (SizeOK.pair_iff.mp henv).1
      have h11 := (SizeOK.pair_iff.mp h1).1
      exact SizeOK.nat_iff.mp h11
    obtain ⟨hcard_le, hlen_eq, hmem_p, henv_eq⟩ := degSingleTrial_out_bounds (s.1.2, s.2.2)
    dsimp only at hcard_le hlen_eq henv_eq
    have htCard_lt : (degSingleTrialFn (s.1.2, s.2.2)).1.1.2 < 4 * m := by omega
    have htPart_ok : SizeOK (4 * m) (degSingleTrialFn (s.1.2, s.2.2)).1.2 :=
      degSizeOK_pairList (by omega) (by omega) fun p hp => by
        rcases hmem_p p hp with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
    unfold degTrialStep degBestUpdate; dsimp only
    rw [henv_eq]
    split_ifs
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
          SizeOK.nat_iff.mpr htCard_lt⟩, htPart_ok⟩,
        henv⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hbest, henv⟩
  fits := by
    intro m t s _ hst
    obtain ⟨_, hr, ht, hbest, henv⟩ := hst
    change SizeOK (m + m + (m + m) + 2 * t) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega), ht.widen (by omega)⟩,
       SizeOK.pair_iff.mpr ⟨hbest.widen (by omega), henv.widen (by omega)⟩⟩

private instance : Growth degLoopRem := by unfold degLoopRem; infer_instance

private noncomputable def degTrialsLoopReg :
    VerifiedRegion (Countdown.output degLoopRem degLoopFlag degTrialStep) :=
  VerifiedRegion.countdown degLoopRem degLoopFlag degTrialStep degTrialStepReg degLoopProbe
    (fun s _ => rfl) degLoopBound

/-! #### 2.6 Top-Level Preprocessing, Postprocessing, and `degRoundCoreRegionImpl` -/

private def degCorePrepFn (a : ℕ) (p : DegreeRoundFlat × List ℕ) : DegLoopState :=
  let x := p.1.1; let ellDen := p.1.2.1; let ellList := p.1.2.2; let xs := p.2
  let n := x.1.1.1; let m := x.1.1.2.1; let U := x.1.1.2.2.1; let k := x.1.1.2.2.2.1
  let den := x.1.1.2.2.2.2; let kapNum := x.1.2.1; let kapDen := x.1.2.2.1
  let delNum := x.1.2.2.2.1; let delDen := x.1.2.2.2.2
  let tail := x.2.1; let head := x.2.2.1
  let ePos := x.2.2.2.2.2.2.1; let eNeg := x.2.2.2.2.2.2.2
  let eMax := (List.range (n * k)).foldl (degEMaxStep (n * k, ePos, eNeg)) 0
  let ellMax := (List.range n).foldl (degEllMaxStep (n, ellList)) 0
  let pad := 128 + 2 * (2 + n + m + U) + 2 * k + den + kapNum + kapDen + delNum + delDen +
    eMax + ellMax + ellDen
  let logPad := Nat.clog 2 pad
  let numTrials := 64 * (a + 1) * (logPad + 1)
  let r := (n * kapDen) / (65536 * kapNum)
  let keyMax := 2 * k * eMax
  let cap := 2 * k * eMax + 2
  let initPart := (List.range n).map (degZeroPairWord n)
  ((numTrials, 0), ((0, n), initPart),
   ((n, m, k, eMax, keyMax, cap, r, numTrials), (tail, head, ePos, eNeg, ellList, xs)))

private noncomputable def degCorePrepReg (a : ℕ) : VerifiedRegion (degCorePrepFn a) :=
  ((verified_moving_action
      (fun p : DegreeRoundFlat × List ℕ =>
        let x := p.1.1
        (((x.1.1.1 * x.1.1.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2), (0 : ℕ)),
         (x.1, x.2.1, x.2.2.1, p.1.2.1, p.1.2.2, p.2))))
    |>.thenDo (degEMaxFoldReg.first (RoundCoreMeta × List ℕ × List ℕ × ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ × List ℕ) × ℕ) ×
          (RoundCoreMeta × List ℕ × List ℕ × ℕ × List ℕ × List ℕ) =>
        let ePos := z.1.1.2.1; let eNeg := z.1.1.2.2; let eMax := z.1.2
        let md := z.2.1; let tail := z.2.2.1; let head := z.2.2.2.1
        let ellDen := z.2.2.2.2.1; let ellList := z.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2
        (((md.1.1, ellList), (0 : ℕ)), (eMax, md, ellDen, tail, head, ePos, eNeg, xs))))
    |>.thenDo (degEllMaxFoldReg.first
      (ℕ × RoundCoreMeta × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × ℕ) ×
          (ℕ × RoundCoreMeta × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let ellList := z.1.1.2; let ellMax := z.1.2
        let eMax := z.2.1; let md := z.2.2.1; let ellDen := z.2.2.2.1
        let tail := z.2.2.2.2.1; let head := z.2.2.2.2.2.1
        let ePos := z.2.2.2.2.2.2.1; let eNeg := z.2.2.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2.2.2
        let n := md.1.1; let m := md.1.2.1; let U := md.1.2.2.1; let k := md.1.2.2.2.1
        let den := md.1.2.2.2.2; let kapNum := md.2.1; let kapDen := md.2.2.1
        let delNum := md.2.2.2.1; let delDen := md.2.2.2.2
        let pad := 128 + 2 * (2 + n + m + U) + 2 * k + den + kapNum + kapDen + delNum + delDen +
          eMax + ellMax + ellDen
        (pad, (eMax, md, tail, head, ePos, eNeg, ellList, xs))))
    |>.thenDo (ceilLogRegion.first
      (ℕ × RoundCoreMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ℕ × (ℕ × RoundCoreMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
        ((0 : ℕ), z)))
    |>.thenDo ((BlockFlow.MaxFlow.Public.Write.scalarRegion (64 * (a + 1))).first
      (ℕ × (ℕ × RoundCoreMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : ℕ × (ℕ × (ℕ × RoundCoreMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) =>
        let trialCoef := z.1; let logPad := z.2.1; let eMax := z.2.2.1; let md := z.2.2.2.1
        let tail := z.2.2.2.2.1; let head := z.2.2.2.2.2.1; let ePos := z.2.2.2.2.2.2.1
        let eNeg := z.2.2.2.2.2.2.2.1; let ellList := z.2.2.2.2.2.2.2.2.1
        let xs := z.2.2.2.2.2.2.2.2.2
        let n := md.1.1; let m := md.1.2.1; let k := md.1.2.2.2.1
        let kapNum := md.2.1; let kapDen := md.2.2.1
        let numTrials := trialCoef * (logPad + 1)
        let r := (n * kapDen) / (65536 * kapNum)
        let keyMax := 2 * k * eMax
        let cap := 2 * k * eMax + 2
        (n, (((n, m, k, eMax, keyMax, cap, r, numTrials),
              (tail, head, ePos, eNeg, ellList, xs)) : DegEnv))))
    |>.thenDo (degZeroPairFillReg.first DegEnv)
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List (ℕ × ℕ)) × DegEnv =>
        (((z.2.1.2.2.2.2.2.2.2, 0), ((0, z.1.1), z.1.2), z.2) : DegLoopState))))
    |>.congr (fun _ => rfl)

private def degCorePostFn (s : DegLoopState) : Output :=
  (s.2.1.1.1, s.2.1.1.2, s.2.1.2, [])

private noncomputable def degCorePostReg : VerifiedRegion degCorePostFn :=
  ((verified_moving_action (fun s : DegLoopState => ((0 : ℕ), (s.2.1.1.1, s.2.1.1.2, s.2.1.2))))
    |>.thenDo (degZeroPairFillReg.first (ℕ × ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ × List (ℕ × ℕ)) =>
        ((z.2.1, z.2.2.1, z.2.2.2, z.1.2) : Output))))
    |>.congr (fun _ => rfl)

/-- Pure functional degree-sensitive larger-`ℓ` rounding core. -/
def degRoundCoreFn (a : ℕ) (p : DegreeRoundFlat × List ℕ) : Output :=
  degCorePostFn (Countdown.output degLoopRem degLoopFlag degTrialStep (degCorePrepFn a p))

/-- Compiled `VerifiedRegion` implementing `degRoundCoreFn a`. -/
noncomputable def degRoundCoreRegionImpl (a : ℕ) : VerifiedRegion (degRoundCoreFn a) :=
  ((degCorePrepReg a |>.thenDo degTrialsLoopReg) |>.thenDo degCorePostReg).congr (fun _ => rfl)

/-! ## Section 3: Cost Bound, Functional Correctness, and Monte Carlo Risk Bound -/

/-! ### 3.1 Exact Word-RAM Cost Bound (`O((n + m) · k · log² R)`) -/

private theorem degLog2_le_poly {C d R : ℕ} (x : ℕ) (hx : x ≤ C * R ^ d) :
    x.log2 ≤ (C.log2 + 1) + d * Nat.clog 2 R := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  have h1 : C ≤ 2 ^ (Nat.log 2 C + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C)
  have h2 : R ≤ 2 ^ Nat.clog 2 R := Nat.le_pow_clog (by decide) R
  have hpow : x ≤ 2 ^ ((Nat.log 2 C + 1) + d * Nat.clog 2 R) := by
    calc x ≤ C * R ^ d := hx
      _ ≤ 2 ^ (Nat.log 2 C + 1) * (2 ^ Nat.clog 2 R) ^ d :=
          Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 d)
      _ = 2 ^ ((Nat.log 2 C + 1) + d * Nat.clog 2 R) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  exact (Nat.log_mono_right hpow).trans_eq (Nat.log_pow (by decide : 1 < 2) _)

private theorem degEMax_fold_eq (J : DegreeRoundData) :
    (List.range (J.core.d.n * J.core.k)).foldl
      (degEMaxStep (J.core.d.n * J.core.k, J.core.embedPosFlat, J.core.embedNegFlat)) 0 =
    J.core.embedMax := by
  have hstep_eq : ∀ acc idx,
      degEMaxStep (J.core.d.n * J.core.k, J.core.embedPosFlat, J.core.embedNegFlat) acc idx =
      max acc (max (J.core.embedPosFlat.getD idx 0) (J.core.embedNegFlat.getD idx 0)) := by
    intro acc idx; unfold degEMaxStep; rw [degMax_eq, degMax_eq]
  have hrew : (List.range (J.core.d.n * J.core.k)).foldl
      (degEMaxStep (J.core.d.n * J.core.k, J.core.embedPosFlat, J.core.embedNegFlat)) 0 =
      (List.range (J.core.d.n * J.core.k)).foldl
        (fun acc idx => max acc (max (J.core.embedPosFlat.getD idx 0)
          (J.core.embedNegFlat.getD idx 0))) 0 := by
    have hfun : degEMaxStep (J.core.d.n * J.core.k, J.core.embedPosFlat, J.core.embedNegFlat) =
        fun acc idx => max acc (max (J.core.embedPosFlat.getD idx 0)
          (J.core.embedNegFlat.getD idx 0)) := funext fun acc => funext fun idx => hstep_eq acc idx
    rw [hfun]
  rw [hrew]
  -- Compare both sides via `le_antisymm`.
  have hfold_le : ∀ m0 (b : ℕ), m0 ≤ J.core.d.n * J.core.k →
      (∀ idx < m0, max (J.core.embedPosFlat.getD idx 0) (J.core.embedNegFlat.getD idx 0) ≤ b) →
      (List.range m0).foldl (fun acc idx =>
        max acc (max (J.core.embedPosFlat.getD idx 0) (J.core.embedNegFlat.getD idx 0))) 0 ≤ b := by
    intro m0 b hm0 hbd
    induction m0 with
    | zero => simp
    | succ m0 ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact max_le (ih (by omega) fun idx hidx => hbd idx (by omega)) (hbd m0 (by omega))
  have hle_fold : ∀ m0, ∀ idx < m0,
      max (J.core.embedPosFlat.getD idx 0) (J.core.embedNegFlat.getD idx 0) ≤
      (List.range m0).foldl (fun acc i =>
        max acc (max (J.core.embedPosFlat.getD i 0) (J.core.embedNegFlat.getD i 0))) 0 := by
    intro m0
    induction m0 with
    | zero => intro idx h; omega
    | succ m0 ih =>
      intro idx hidx
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
      · exact (ih idx hlt).trans (le_max_left _ _)
      · exact le_max_right _ _
  apply le_antisymm
  · refine hfold_le (J.core.d.n * J.core.k) J.core.embedMax le_rfl fun idx hidx => ?_
    have hk_pos : 0 < J.core.k := by
      by_contra h0; push Not at h0
      have : J.core.k = 0 := by omega
      rw [this, Nat.mul_zero] at hidx; omega
    have hv : idx / J.core.k < J.core.d.n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hj : idx % J.core.k < J.core.k := Nat.mod_lt _ hk_pos
    have hgp : J.core.embedPosFlat.getD idx 0 = J.core.embedPos ⟨idx / J.core.k, hv⟩ ⟨idx % J.core.k, hj⟩ := by
      unfold RoundCoreData.embedPosFlat
      rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
      simp [hv, hj]
    have hgn : J.core.embedNegFlat.getD idx 0 = J.core.embedNeg ⟨idx / J.core.k, hv⟩ ⟨idx % J.core.k, hj⟩ := by
      unfold RoundCoreData.embedNegFlat
      rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
      simp [hv, hj]
    rw [hgp, hgn]
    unfold RoundCoreData.embedMax
    exact (Finset.le_sup (f := fun j : Fin J.core.k => max (J.core.embedPos ⟨idx / J.core.k, hv⟩ j)
      (J.core.embedNeg ⟨idx / J.core.k, hv⟩ j)) (Finset.mem_univ (⟨idx % J.core.k, hj⟩ : Fin J.core.k))).trans
      (Finset.le_sup (f := fun v : Fin J.core.d.n => Finset.univ.sup fun j : Fin J.core.k =>
        max (J.core.embedPos v j) (J.core.embedNeg v j))
        (Finset.mem_univ (⟨idx / J.core.k, hv⟩ : Fin J.core.d.n)))
  · unfold RoundCoreData.embedMax
    refine Finset.sup_le fun v _ => Finset.sup_le fun j _ => ?_
    have hk_pos : 0 < J.core.k := Nat.pos_of_ne_zero (by intro h0; exact Fin.elim0 (h0 ▸ j))
    set idx := v.val * J.core.k + j.val
    have hidx : idx < J.core.d.n * J.core.k := by
      calc idx < v.val * J.core.k + J.core.k := by omega
        _ = (v.val + 1) * J.core.k := by ring
        _ ≤ J.core.d.n * J.core.k := Nat.mul_le_mul_right _ v.isLt
    have hdiv : idx / J.core.k = v.val := by
      dsimp only [idx]; rw [Nat.mul_comm v.val J.core.k, Nat.mul_add_div hk_pos,
        Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : idx % J.core.k = j.val := by
      dsimp only [idx]; rw [Nat.mul_comm v.val J.core.k, Nat.mul_add_mod,
        Nat.mod_eq_of_lt j.isLt]
    have hgp : J.core.embedPosFlat.getD idx 0 = J.core.embedPos v j := by
      unfold RoundCoreData.embedPosFlat
      rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
      have hv' : idx / J.core.k < J.core.d.n := hdiv ▸ v.isLt
      have hj' : idx % J.core.k < J.core.k := hmod ▸ j.isLt
      simp only [hv', hj', and_self, ↓reduceDIte]
      congr 1 <;> exact Fin.ext (by assumption)
    have hgn : J.core.embedNegFlat.getD idx 0 = J.core.embedNeg v j := by
      unfold RoundCoreData.embedNegFlat
      rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
      have hv' : idx / J.core.k < J.core.d.n := hdiv ▸ v.isLt
      have hj' : idx % J.core.k < J.core.k := hmod ▸ j.isLt
      simp only [hv', hj', and_self, ↓reduceDIte]
      congr 1 <;> exact Fin.ext (by assumption)
    rw [← hgp, ← hgn]
    exact hle_fold (J.core.d.n * J.core.k) idx hidx

private theorem degEllMax_fold_eq (J : DegreeRoundData) :
    (List.range J.core.d.n).foldl
      (degEllMaxStep (J.core.d.n, List.ofFn J.ellNum)) 0 = J.ellMax := by
  unfold DegreeRoundData.ellMax
  have aux : ∀ m0 ≤ J.core.d.n,
      (List.range m0).foldl (degEllMaxStep (J.core.d.n, List.ofFn J.ellNum)) 0 =
      (List.range m0).foldl (fun acc v =>
        max acc (if h : v < J.core.d.n then J.ellNum ⟨v, h⟩ else 0)) 0 := by
    intro m0 hm0
    induction m0 with
    | zero => rfl
    | succ m0 ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      unfold degEllMaxStep; rw [degMax_eq]
      have hlt : m0 < J.core.d.n := by omega
      rw [dif_pos hlt, List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn]
  exact aux J.core.d.n le_rfl

private theorem degCorePrepReg_cost (a : ℕ) (p : DegreeRoundFlat × List ℕ) :
    let x := p.1.1; let ellDen := p.1.2.1; let ellList := p.1.2.2
    let n := x.1.1.1; let m := x.1.1.2.1; let U := x.1.1.2.2.1; let k := x.1.1.2.2.2.1
    let den := x.1.1.2.2.2.2; let kapNum := x.1.2.1; let kapDen := x.1.2.2.1
    let delNum := x.1.2.2.2.1; let delDen := x.1.2.2.2.2
    let ePos := x.2.2.2.2.2.2.1; let eNeg := x.2.2.2.2.2.2.2
    let eMax := (List.range (n * k)).foldl (degEMaxStep (n * k, ePos, eNeg)) 0
    let ellMax := (List.range n).foldl (degEllMaxStep (n, ellList)) 0
    let pad := 128 + 2 * (2 + n + m + U) + 2 * k + den + kapNum + kapDen + delNum + delDen +
      eMax + ellMax + ellDen
    (degCorePrepReg a).plan.cost p ≤ 4 * (n * k) + 7 * n + 2 * pad.log2 + 25 := by
  dsimp only [degCorePrepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, BlockFlow.MaxFlow.Public.Write.scalar_cost]
  change (((((((((1 + (4 * (p.1.1.1.1.1 * p.1.1.1.1.2.2.2.1) + 3)) + 1) +
    (4 * p.1.1.1.1.1 + 3)) + 1) +
    (2 * (128 + 2 * (2 + p.1.1.1.1.1 + p.1.1.1.1.2.1 + p.1.1.1.1.2.2.1) +
      2 * p.1.1.1.1.2.2.2.1 + p.1.1.1.1.2.2.2.2 + p.1.1.1.2.1 + p.1.1.1.2.2.1 +
      p.1.1.1.2.2.2.1 + p.1.1.1.2.2.2.2 +
      (List.range (p.1.1.1.1.1 * p.1.1.1.1.2.2.2.1)).foldl
        (degEMaxStep (p.1.1.1.1.1 * p.1.1.1.1.2.2.2.1, p.1.1.2.2.2.2.2.2.1,
          p.1.1.2.2.2.2.2.2.2)) 0 +
      (List.range p.1.1.1.1.1).foldl (degEllMaxStep (p.1.1.1.1.1, p.1.2.2)) 0 +
      p.1.2.1).log2 + 6)) + 1) + 1) + 1) + (3 * p.1.1.1.1.1 + 4)) + 1 ≤ _
  omega

private theorem degCorePostReg_cost (s : DegLoopState) :
    degCorePostReg.plan.cost s = 6 := by
  dsimp only [degCorePostReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((1 + (3 * 0 + 4)) + 1) = 6
  rfl

private theorem degLinLoop_hList_len (s : DegLinState) :
    (Countdown.output degLinRem degLinFlag degLinStep s).2.2.2.2.length = s.2.2.2.2.length := by
  have aux : ∀ rem (st : DegLinState),
      (Countdown.run degLinFlag degLinStep rem st).2.2.2.2.length = st.2.2.2.2.length := by
    intro rem
    induction rem with
    | zero => intro st; rfl
    | succ rem ih =>
      intro st
      simp only [Countdown.run, degLinFlag, ↓reduceIte]
      rw [ih]
      unfold degLinStep; dsimp only
      split_ifs <;> simp
  exact aux (degLinRem s) s

private theorem degSortOneReg_cost (z : (ℕ × ℕ) × List ℕ) :
    degSortOneReg.plan.cost z ≤
      (z.1.2.log2 + 1) * (11 * z.1.1 + 20) + 3 * z.1.1 + 17 := by
  dsimp only [degSortOneReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hrs := radixSortRegion_cost z.1.2 ((List.range z.1.1).map (degEntWord (z.1.1, z.2)))
  simp only [List.length_map, List.length_range] at hrs
  change (((1 + (3 * z.1.1 + 4)) + 1) +
    radixSortRegion.plan.cost (z.1.2, (List.range z.1.1).map (degEntWord (z.1.1, z.2)))) + 1 ≤ _
  omega

private theorem degTrialBuildReg_cost (u : ℕ × DegEnv) :
    let n := u.2.1.1; let m := u.2.1.2.1; let k := u.2.1.2.2.1
    degTrialBuildReg.plan.cost u ≤ 3 * (n * k) + 12 * n + 3 * m + 25 := by
  dsimp only [degTrialBuildReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  have hlin_c : ∀ st : DegLinState, degLinLoopReg.plan.cost st = 3 * st.1.1 + 1 := fun st =>
    countdown_charge_const_one degLinStep st.1.1 st
  have hedge_c : ∀ st : DegEdgeState, degEdgeLoopReg.plan.cost st = 3 * st.1.1 + 1 := fun st =>
    countdown_charge_const_one degEdgeStep st.1.1 st
  have hlen :
      (Countdown.output degLinRem degLinFlag degLinStep
        ((u.2.1.1 * u.2.1.2.2.1, 0, 0, 0, u.2.1.2.2.1, u.2.1.2.2.2.1,
          u.2.1.2.2.2.2.2.1, u.1 * u.2.1.2.2.1),
         (u.2.2.2.2.1, u.2.2.2.2.2.1, u.2.2.2.2.2.2.2, List.replicate u.2.1.1 0))).2.2.2.2.length =
      u.2.1.1 := by
    rw [degLinLoop_hList_len]; simp
  have hc1 : degCopyNatListReg.plan.cost
      (Countdown.output degLinRem degLinFlag degLinStep
        ((u.2.1.1 * u.2.1.2.2.1, 0, 0, 0, u.2.1.2.2.1, u.2.1.2.2.2.1,
          u.2.1.2.2.2.2.2.1, u.1 * u.2.1.2.2.1),
         (u.2.2.2.2.1, u.2.2.2.2.2.1, u.2.2.2.2.2.2.2, List.replicate u.2.1.1 0))).2.2.2.2 =
      3 * u.2.1.1 + 4 := by
    change 3 * _ + 4 = _; rw [hlen]
  rw [hlin_c, hedge_c]
  change (((((((((1 + (6 * u.2.1.1 + 5)) + 1) + (3 * (u.2.1.1 * u.2.1.2.2.1) + 1)) + 1) +
    degCopyNatListReg.plan.cost _) + 1) + degCopyNatListReg.plan.cost _) + 1) +
    (3 * u.2.1.2.1 + 1)) + 1 ≤ _
  rw [hc1]
  omega

private theorem degTrialSortSweepReg_cost (z : (List ℕ × List ℕ × List ℕ) × DegEnv) :
    let n := z.2.1.1; let keyMax := z.2.1.2.2.2.2.1
    degTrialSortSweepReg.plan.cost z ≤
      3 * ((keyMax.log2 + 1) * (11 * n + 20)) + 21 * n + 65 := by
  dsimp only [degTrialSortSweepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hs1 := degSortOneReg_cost ((z.2.1.1, z.2.1.2.2.2.2.1), z.1.1)
  have hs2 := degSortOneReg_cost ((z.2.1.1, z.2.1.2.2.2.2.1), z.1.2.1)
  have hs3 := degSortOneReg_cost ((z.2.1.1, z.2.1.2.2.2.2.1), z.1.2.2)
  have hsw : ∀ st : DegSweepState, degSweepLoopReg.plan.cost st = 3 * st.1.1 + 1 := fun st =>
    countdown_charge_const_one degSweepStep st.1.1 st
  rw [hsw]
  change (((((((((1 + degSortOneReg.plan.cost ((z.2.1.1, z.2.1.2.2.2.2.1), z.1.1)) + 1) +
    degSortOneReg.plan.cost ((z.2.1.1, z.2.1.2.2.2.2.1), z.1.2.1)) + 1) +
    degSortOneReg.plan.cost ((z.2.1.1, z.2.1.2.2.2.2.1), z.1.2.2)) + 1) +
    (3 * (3 * z.2.1.1) + 1)) + 1) + (3 * z.2.1.1 + 4)) + 1 ≤ _
  dsimp only at hs1 hs2 hs3
  omega

private theorem degTrialStepReg_cost (s : DegLoopState) :
    let n := s.2.2.1.1; let m := s.2.2.1.2.1; let k := s.2.2.1.2.2.1
    let keyMax := s.2.2.1.2.2.2.2.1
    degTrialStepReg.plan.cost s ≤
      3 * (n * k) + 3 * ((keyMax.log2 + 1) * (11 * n + 20)) + 33 * n + 3 * m + 96 := by
  dsimp only [degTrialStepReg, degSingleTrialReg, degBestUpdateReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, VerifiedRegion.branch_cost]
  have hb := degTrialBuildReg_cost (s.1.2, s.2.2)
  have hs := degTrialSortSweepReg_cost (degTrialBuildFn (s.1.2, s.2.2))
  have henv : (degTrialBuildFn (s.1.2, s.2.2)).2 = s.2.2 := rfl
  rw [henv] at hs
  dsimp only at hb hs
  have h1 : (if degTakeCandPred (s.2.1, (degSingleTrialFn (s.1.2, s.2.2)).1)
      then 1 else 1) = 1 := by split_ifs <;> rfl
  omega

private theorem degTrialsLoopReg_cost_eq (s : DegLoopState) :
    degTrialsLoopReg.plan.cost s =
      Countdown.charge degLoopFlag degTrialStep degTrialStepReg.plan.cost s.1.1 s := rfl

private theorem degRoundCoreRegionImpl_cost_eq (a : ℕ) (p : DegreeRoundFlat × List ℕ) :
    (degRoundCoreRegionImpl a).plan.cost p =
      (degCorePrepReg a).plan.cost p +
      degTrialsLoopReg.plan.cost (degCorePrepFn a p) + 6 := by
  dsimp only [degRoundCoreRegionImpl]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, degCorePostReg_cost]

/-- Exact `O((n + m + 1) · (k + 1) · (log J.R + 1)²)` word-RAM cost bound for
`degRoundCoreRegionImpl a`. -/
theorem degRoundCore_cost_bound (a : ℕ) (J : DegreeRoundData)
    {Γ : SimpleGraph (Fin J.core.d.n)} (hJ : J.Valid Γ) (xs : List ℕ) :
    (degRoundCoreRegionImpl a).plan.cost (J.toFlat, xs) ≤
      (100 + 30000 * (a + 1)) * (J.core.d.n + J.core.d.m + 1) * (J.core.k + 1) *
        (Nat.clog 2 J.R + 1) ^ 2 := by
  have hR128 : 128 ≤ J.R := hJ.R_ge_128
  have hlog1 : 1 ≤ Nat.clog 2 J.R + 1 := by omega
  set n := J.core.d.n
  set m := J.core.d.m
  set k := J.core.k
  have heMax_eq :
      (List.range (n * k)).foldl
        (degEMaxStep (n * k, J.core.embedPosFlat, J.core.embedNegFlat)) 0 = J.core.embedMax :=
    degEMax_fold_eq J
  have hellMax_eq :
      (List.range n).foldl (degEllMaxStep (n, List.ofFn J.ellNum)) 0 = J.ellMax :=
    degEllMax_fold_eq J
  set keyMax := 2 * k * J.core.embedMax
  have hkeyMax_le : keyMax ≤ 2 * J.R ^ 2 := by
    have hk_le : k ≤ J.R := by unfold DegreeRoundData.R RoundCoreData.R; omega
    have he_le : J.core.embedMax ≤ J.R := by unfold DegreeRoundData.R RoundCoreData.R; omega
    calc keyMax = 2 * (k * J.core.embedMax) := by dsimp only [keyMax]; ring
      _ ≤ 2 * (J.R * J.R) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hk_le he_le)
      _ = 2 * J.R ^ 2 := by ring
  have hlog_key : keyMax.log2 + 1 ≤ 3 * (Nat.clog 2 J.R + 1) := by
    have h1 := degLog2_le_poly keyMax hkeyMax_le
    have h2 : (2 : ℕ).log2 = 1 := by decide
    rw [h2] at h1; omega
  have hlog_R : J.R.log2 ≤ 2 * (Nat.clog 2 J.R + 1) := by
    have h1 : J.R ≤ 1 * J.R ^ 1 := by simp
    have h2 := degLog2_le_poly J.R h1
    have h3 : (1 : ℕ).log2 = 0 := rfl
    rw [h3] at h2; omega
  have hpad_eq :
      128 + 2 * (2 + n + m + J.core.d.U) + 2 * k + J.core.embedDen +
      J.core.kapNum + J.core.kapDen + J.core.deltaNum + J.core.deltaDen +
      J.core.embedMax + J.ellMax + J.ellDen = J.R := by
    unfold DegreeRoundData.R RoundCoreData.R DirectedCutData.R; rfl
  -- Per-trial step cost bound: `≤ 450 * (n + m + 1) * (k + 1) * (clog 2 J.R + 1)`.
  set s0 := degCorePrepFn a (J.toFlat, xs)
  have hs0_env : s0.2.2.1.1 = n ∧ s0.2.2.1.2.1 = m ∧ s0.2.2.1.2.2.1 = k ∧
      s0.2.2.1.2.2.2.2.1 = keyMax ∧ s0.1.1 = 64 * (a + 1) * (Nat.clog 2 J.R + 1) := by
    dsimp only [s0, degCorePrepFn, DegreeRoundData.toFlat, RoundCoreData.toFlat]
    rw [heMax_eq, hellMax_eq, hpad_eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hstep_bd : ∀ s : DegLoopState, s.2.2 = s0.2.2 →
      degTrialStepReg.plan.cost s ≤
        450 * (n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) := by
    intro s hs
    have hc := degTrialStepReg_cost s
    rw [hs, hs0_env.1, hs0_env.2.1, hs0_env.2.2.1, hs0_env.2.2.2.1] at hc
    have hnk : n * k ≤ (n + m + 1) * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have hn_le : n ≤ (n + m + 1) * (k + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega : 0 < k + 1))
    have hm_le : m ≤ (n + m + 1) * (k + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega : 0 < k + 1))
    have h1_le : 1 ≤ (n + m + 1) * (k + 1) := Nat.mul_pos (by omega) (by omega)
    have hsort : 3 * ((keyMax.log2 + 1) * (11 * n + 20)) ≤
        300 * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1)) := by
      have h11 : 11 * n + 20 ≤ 31 * ((n + m + 1) * (k + 1)) := by omega
      calc 3 * ((keyMax.log2 + 1) * (11 * n + 20))
          ≤ 3 * ((3 * (Nat.clog 2 J.R + 1)) * (31 * ((n + m + 1) * (k + 1)))) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul hlog_key h11)
        _ = 279 * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1)) := by ring
        _ ≤ 300 * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1)) :=
            Nat.mul_le_mul_right _ (by decide)
    have hlin : 3 * (n * k) + 33 * n + 3 * m + 96 ≤
        150 * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1)) := by
      have h0 : 3 * (n * k) + 33 * n + 3 * m + 96 ≤ 150 * ((n + m + 1) * (k + 1)) := by omega
      exact h0.trans (by
        calc 150 * ((n + m + 1) * (k + 1))
            = 150 * ((n + m + 1) * (k + 1) * 1) := by ring
          _ ≤ 150 * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlog1))
    have hsum : 450 * (n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) =
        300 * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1)) +
        150 * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1)) := by ring
    omega
  -- Outer loop cost across `numTrials = 64 * (a + 1) * (Nat.clog 2 J.R + 1)` trials.
  have hloop_bd : degTrialsLoopReg.plan.cost s0 ≤
      30000 * (a + 1) * (n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) ^ 2 := by
    have hcharge : ∀ (t : ℕ) (s : DegLoopState), s.2.2 = s0.2.2 →
        Countdown.charge degLoopFlag degTrialStep degTrialStepReg.plan.cost t s ≤
          t * (450 * (n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) + 2) + 1 := by
      intro t
      induction t with
      | zero => intro s _; simp [Countdown.charge]
      | succ t ih =>
        intro s hs
        simp only [Countdown.charge, degLoopFlag, ↓reduceIte]
        have h1 := hstep_bd s hs
        have hstep_env : (degTrialStep s).2.2 = s0.2.2 := by
          unfold degTrialStep; dsimp only
          rw [(degSingleTrial_out_bounds (s.1.2, s.2.2)).2.2.2, hs]
        have h2 := ih (degTrialStep s) hstep_env
        rw [Nat.succ_mul]; omega
    have hc := hcharge s0.1.1 s0 rfl
    rw [degTrialsLoopReg_cost_eq]
    rw [hs0_env.2.2.2.2] at hc ⊢
    have hge1 : 1 ≤ (n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hlog1
    have hge2 : 1 ≤ (a + 1) * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) ^ 2) :=
      Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.one_le_pow _ _ hlog1))
    refine hc.trans ?_
    calc 64 * (a + 1) * (Nat.clog 2 J.R + 1) *
            (450 * (n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) + 2) + 1
        ≤ 64 * (a + 1) * (Nat.clog 2 J.R + 1) *
            (452 * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1))) + 1 := by
          refine Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) 1
          have : 450 * (n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) =
              450 * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1)) := by ring
          omega
      _ = 28928 * ((a + 1) * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) ^ 2)) + 1 := by ring
      _ ≤ 30000 * ((a + 1) * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) ^ 2)) := by omega
      _ = 30000 * (a + 1) * (n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) ^ 2 := by ring
  -- Prep + Post cost bound: `≤ 100 * (n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) ^ 2`.
  have hprep_bd : (degCorePrepReg a).plan.cost (J.toFlat, xs) + 6 ≤
      100 * (n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) ^ 2 := by
    have hp : (degCorePrepReg a).plan.cost (J.toFlat, xs) ≤ 4 * (n * k) + 7 * n + 2 * J.R.log2 + 25 := by
      refine (degCorePrepReg_cost a (J.toFlat, xs)).trans_eq ?_
      dsimp only [DegreeRoundData.toFlat, RoundCoreData.toFlat]
      rw [heMax_eq, hellMax_eq, hpad_eq]
    have hnk : n * k ≤ (n + m + 1) * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have hn_le : n ≤ (n + m + 1) * (k + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega : 0 < k + 1))
    have h1_le : 1 ≤ (n + m + 1) * (k + 1) := Nat.mul_pos (by omega) (by omega)
    have hlog_sq : Nat.clog 2 J.R + 1 ≤ (Nat.clog 2 J.R + 1) ^ 2 := by
      calc Nat.clog 2 J.R + 1 = (Nat.clog 2 J.R + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (Nat.clog 2 J.R + 1) * (Nat.clog 2 J.R + 1) := Nat.mul_le_mul_left _ hlog1
        _ = (Nat.clog 2 J.R + 1) ^ 2 := by ring
    have h0 : 4 * (n * k) + 7 * n + 2 * J.R.log2 + 31 ≤
        100 * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) ^ 2) := by
      have hA : 4 * (n * k) + 7 * n + 31 ≤ 50 * ((n + m + 1) * (k + 1)) := by omega
      have hA' : 4 * (n * k) + 7 * n + 31 ≤
          50 * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) ^ 2) :=
        hA.trans (by
          calc 50 * ((n + m + 1) * (k + 1))
              = 50 * ((n + m + 1) * (k + 1) * 1) := by ring
            _ ≤ 50 * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) ^ 2) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hlog1)))
      have hB : 2 * J.R.log2 ≤ 4 * (Nat.clog 2 J.R + 1) ^ 2 := by omega
      have hB' : 2 * J.R.log2 ≤ 50 * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) ^ 2) := by
        calc 2 * J.R.log2 ≤ 4 * (Nat.clog 2 J.R + 1) ^ 2 := hB
          _ ≤ 50 * (1 * (Nat.clog 2 J.R + 1) ^ 2) := by omega
          _ ≤ 50 * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) ^ 2) :=
              Nat.mul_le_mul_left 50 (Nat.mul_le_mul_right _ h1_le)
      omega
    have hrew : 100 * (n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) ^ 2 =
        100 * ((n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) ^ 2) := by ring
    omega
  rw [degRoundCoreRegionImpl_cost_eq]
  have hs0_eq : degTrialsLoopReg.plan.cost (degCorePrepFn a (J.toFlat, xs)) =
      degTrialsLoopReg.plan.cost s0 := rfl
  rw [hs0_eq]
  have hdist : (100 + 30000 * (a + 1)) * (n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) ^ 2 =
      100 * (n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) ^ 2 +
      30000 * (a + 1) * (n + m + 1) * (k + 1) * (Nat.clog 2 J.R + 1) ^ 2 := by ring
  omega

/-! ### 3.2 Exact Functional Correctness of Linear Projection, Edge Pass, Sorting, and Sweep -/

/-- Exact integer projection computed by `degLinLoopReg` for valid `J` and bit offset `off`. -/
private theorem degLinLoop_eq (J : DegreeRoundData) {Γ : SimpleGraph (Fin J.core.d.n)}
    (hJ : J.Valid Γ) (xs : List ℕ) (off : ℕ) :
    let n := J.core.d.n; let k := J.core.k; let eMax := J.core.embedMax
    let cap := 2 * k * eMax + 2
    let fin := Countdown.output degLinRem degLinFlag degLinStep
      ((n * k, 0, 0, 0, k, eMax, cap, off),
       (J.core.embedPosFlat, J.core.embedNegFlat, xs, List.replicate n 0))
    let ξ : Fin k → Bool := fun j => decide (xs.getD (off + j.val) 0 ≠ 0)
    let hInt : Fin n → ℕ := fun v =>
      ∑ j : Fin k, (eMax + (if ξ j then J.core.embedPos v j else J.core.embedNeg v j) -
        (if ξ j then J.core.embedNeg v j else J.core.embedPos v j))
    fin.2.2.2.2.length = n ∧
    (∀ v : Fin n, fin.2.2.2.2.getD v.val 0 = hInt v) ∧
    (∀ v : Fin n, hInt v ≤ 2 * k * eMax) ∧
    (∀ v : Fin n,
      roundRadDot ξ (normalizeEmbed (J.core.d.toMeasure hJ.core_valid.d_valid)
        J.core.toEmbedding v) =
      (1 / (Real.sqrt (normSq (J.core.d.toMeasure hJ.core_valid.d_valid) J.core.toEmbedding) *
        (J.core.embedDen : ℝ))) * ((hInt v : ℝ) - (k : ℝ) * (eMax : ℝ))) := by
  intro n k eMax cap fin ξ hInt
  have hk_pos : 0 < k := hJ.core_valid.k_pos
  have he_le : ∀ (v : Fin n) (j : Fin k),
      J.core.embedPos v j ≤ eMax ∧ J.core.embedNeg v j ≤ eMax := by
    intro v j
    have h1 : max (J.core.embedPos v j) (J.core.embedNeg v j) ≤ eMax :=
      (Finset.le_sup (f := fun j' : Fin k => max (J.core.embedPos v j') (J.core.embedNeg v j'))
        (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun v' : Fin n => Finset.univ.sup fun j' : Fin k =>
          max (J.core.embedPos v' j') (J.core.embedNeg v' j')) (Finset.mem_univ v))
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1⟩
  have hflat : ∀ (v : Fin n) (j : Fin k),
      J.core.embedPosFlat.getD (v.val * k + j.val) 0 = J.core.embedPos v j ∧
      J.core.embedNegFlat.getD (v.val * k + j.val) 0 = J.core.embedNeg v j := by
    intro v j
    set idx := v.val * k + j.val
    have hidx : idx < n * k := by
      calc idx < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ n * k := Nat.mul_le_mul_right _ v.isLt
    have hdiv : idx / k = v.val := by
      dsimp only [idx]; rw [Nat.mul_comm v.val k, Nat.mul_add_div hk_pos,
        Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : idx % k = j.val := by
      dsimp only [idx]; rw [Nat.mul_comm v.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hidx' : idx < J.core.d.n * J.core.k := hidx
    have hv' : idx / J.core.k < J.core.d.n := hdiv ▸ v.isLt
    have hj' : idx % J.core.k < J.core.k := hmod ▸ j.isLt
    constructor
    · unfold RoundCoreData.embedPosFlat
      rw [List.getD_eq_getElem _ _ (by simp [hidx']), List.getElem_map, List.getElem_range]
      simp only [hv', hj', and_self, ↓reduceDIte]
      congr 1 <;> exact Fin.ext (by assumption)
    · unfold RoundCoreData.embedNegFlat
      rw [List.getD_eq_getElem _ _ (by simp [hidx']), List.getElem_map, List.getElem_range]
      simp only [hv', hj', and_self, ↓reduceDIte]
      congr 1 <;> exact Fin.ext (by assumption)
  -- Partial row sum `row v j`.
  let row : ℕ → ℕ → ℕ := fun v j =>
    (List.range j).foldl (fun acc i =>
      let ep := J.core.embedPosFlat.getD (v * k + i) 0
      let en := J.core.embedNegFlat.getD (v * k + i) 0
      let addP := if xs.getD (off + i) 0 = 0 then en else ep
      let addN := if xs.getD (off + i) 0 = 0 then ep else en
      acc + (eMax + addP - addN)) 0
  have hrow_eq_fin : ∀ (v : Fin n), row v.val k = hInt v := by
    intro v
    have haux : ∀ j (hj : j ≤ k),
        row v.val j = ∑ i : Fin k, if i.val < j then
          (eMax + (if ξ i then J.core.embedPos v i else J.core.embedNeg v i) -
            (if ξ i then J.core.embedNeg v i else J.core.embedPos v i)) else 0 := by
      intro j hj
      induction j with
      | zero => simp [row]
      | succ j ih =>
        dsimp only [row]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change row v.val j + _ = _
        rw [ih (by omega)]
        have hjlt : j < k := by omega
        have hf := hflat v ⟨j, hjlt⟩
        rw [hf.1, hf.2]
        have hstep_match :
            (eMax + (if xs.getD (off + j) 0 = 0 then J.core.embedNeg v ⟨j, hjlt⟩
                else J.core.embedPos v ⟨j, hjlt⟩) -
              (if xs.getD (off + j) 0 = 0 then J.core.embedPos v ⟨j, hjlt⟩
                else J.core.embedNeg v ⟨j, hjlt⟩)) =
            (eMax + (if ξ ⟨j, hjlt⟩ then J.core.embedPos v ⟨j, hjlt⟩
                else J.core.embedNeg v ⟨j, hjlt⟩) -
              (if ξ ⟨j, hjlt⟩ then J.core.embedNeg v ⟨j, hjlt⟩
                else J.core.embedPos v ⟨j, hjlt⟩)) := by
          dsimp only [ξ]
          by_cases hb : xs.getD (off + j) 0 = 0 <;> simp [hb]
        rw [hstep_match]
        have hsplit :
            (∑ i : Fin k, if i.val < j + 1 then
              (eMax + (if ξ i then J.core.embedPos v i else J.core.embedNeg v i) -
                (if ξ i then J.core.embedNeg v i else J.core.embedPos v i)) else 0) =
            (∑ i : Fin k, if i.val < j then
              (eMax + (if ξ i then J.core.embedPos v i else J.core.embedNeg v i) -
                (if ξ i then J.core.embedNeg v i else J.core.embedPos v i)) else 0) +
            (eMax + (if ξ ⟨j, hjlt⟩ then J.core.embedPos v ⟨j, hjlt⟩
                else J.core.embedNeg v ⟨j, hjlt⟩) -
              (if ξ ⟨j, hjlt⟩ then J.core.embedNeg v ⟨j, hjlt⟩
                else J.core.embedPos v ⟨j, hjlt⟩)) := by
          have hterm : ∀ i : Fin k,
              (if i.val < j + 1 then
                (eMax + (if ξ i then J.core.embedPos v i else J.core.embedNeg v i) -
                  (if ξ i then J.core.embedNeg v i else J.core.embedPos v i)) else 0) =
              (if i.val < j then
                (eMax + (if ξ i then J.core.embedPos v i else J.core.embedNeg v i) -
                  (if ξ i then J.core.embedNeg v i else J.core.embedPos v i)) else 0) +
              (if i = ⟨j, hjlt⟩ then
                (eMax + (if ξ i then J.core.embedPos v i else J.core.embedNeg v i) -
                  (if ξ i then J.core.embedNeg v i else J.core.embedPos v i)) else 0) := by
            intro i
            by_cases h1 : i.val < j
            · have hne : i ≠ ⟨j, hjlt⟩ := fun h => by subst h; exact Nat.lt_irrefl _ h1
              simp [h1, hne, show i.val < j + 1 by omega]
            · by_cases h2 : i = ⟨j, hjlt⟩
              · subst h2; simp
              · have hge : j + 1 ≤ i.val := by
                  have hne_v : i.val ≠ j := fun h => h2 (Fin.ext h)
                  omega
                simp [h1, h2, show ¬ i.val < j + 1 by omega]
          simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsplit]
    have h := haux k le_rfl
    simpa [hInt] using h
  have hrow_le : ∀ v < n, ∀ j ≤ k, row v j ≤ 2 * j * eMax := by
    intro v hv j hj
    induction j with
    | zero => simp [row]
    | succ j ih =>
      dsimp only [row]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change row v j + _ ≤ _
      have hih := ih (by omega)
      have hf := hflat ⟨v, hv⟩ ⟨j, by omega⟩
      have hb := he_le ⟨v, hv⟩ ⟨j, by omega⟩
      rw [hf.1, hf.2]
      have hsucc : 2 * (j + 1) * eMax = 2 * j * eMax + 2 * eMax := by ring
      split_ifs <;> omega
  -- Loop invariant on `Countdown.run`.
  have hinv : ∀ (rem v j : ℕ) (outH : List ℕ),
      v * k + j + rem = n * k → j < k → outH.length = n →
      (∀ u < v, outH.getD u 0 = row u k) →
      let res := Countdown.run degLinFlag degLinStep rem
        ((rem, v, j, row v j, k, eMax, cap, off),
         (J.core.embedPosFlat, J.core.embedNegFlat, xs, outH))
      res.2.2.2.2.length = n ∧ ∀ u < n, res.2.2.2.2.getD u 0 = row u k := by
    intro rem
    induction rem with
    | zero =>
      intro v j outH hsum hj hlen hout
      have hv_eq : v = n := by
        have h1 : v ≤ n := Nat.le_of_mul_le_mul_right (by omega : v * k ≤ n * k) hk_pos
        by_contra hne
        have : (v + 1) * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
        nlinarith
      simp only [Countdown.run]
      exact ⟨hlen, fun u hu => hout u (by omega)⟩
    | succ rem ih =>
      intro v j outH hsum hj hlen hout
      have hvlt : v < n := Nat.lt_of_mul_lt_mul_right (by omega : v * k < n * k)
      simp only [Countdown.run, degLinFlag, ↓reduceIte, degLinStep]
      have hstep_eq :
          row v j + (eMax +
            (if xs.getD (off + j) 0 = 0 then J.core.embedNegFlat.getD (v * k + j) 0
              else J.core.embedPosFlat.getD (v * k + j) 0) -
            (if xs.getD (off + j) 0 = 0 then J.core.embedPosFlat.getD (v * k + j) 0
              else J.core.embedNegFlat.getD (v * k + j) 0)) = row v (j + 1) := by
        dsimp only [row]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep_eq]
      have hle_cap : row v (j + 1) ≤ cap := by
        have h1 := hrow_le v hvlt (j + 1) (by omega)
        have h2 : 2 * (j + 1) * eMax ≤ 2 * k * eMax :=
          Nat.mul_le_mul_right eMax (Nat.mul_le_mul_left 2 (by omega))
        dsimp only [cap]; omega
      rw [degMin_eq, Nat.min_eq_left hle_cap]
      by_cases hj1 : j + 1 < k
      · rw [if_pos hj1]
        exact ih v (j + 1) outH (by omega) hj1 hlen hout
      · rw [if_neg hj1]
        have hj_eq : j + 1 = k := by omega
        rw [hj_eq]
        have hsum' : (v + 1) * k + 0 + rem = n * k := by
          have : (v + 1) * k = v * k + k := by ring
          omega
        have hres := ih (v + 1) 0 (outH.set v (row v k)) hsum' hk_pos (by simp [hlen])
          (fun u hu => by
            rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega)]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hult | rfl
            · rw [List.getElem_set_ne (by omega)]
              have hg := hout u hult
              rwa [List.getD_eq_getElem _ _ (by omega)] at hg
            · rw [List.getElem_set_self])
        simpa [row] using hres
  have hrun := hinv (n * k) 0 0 (List.replicate n 0) (by omega) hk_pos (by simp) (fun _ h => by omega)
  refine ⟨hrun.1, fun v => (hrun.2 v.val v.isLt).trans (hrow_eq_fin v), ?_, ?_⟩
  · intro v
    rw [← hrow_eq_fin v]
    exact hrow_le v.val v.isLt k le_rfl
  · intro v
    set π := J.core.d.toMeasure hJ.core_valid.d_valid
    set sN := Real.sqrt (normSq π J.core.toEmbedding)
    have hnorm_pos : 0 < normSq π J.core.toEmbedding := hJ.core_valid.nonzero
    have hsN_pos : 0 < sN := Real.sqrt_pos.mpr hnorm_pos
    have hden_pos : (0 : ℝ) < (J.core.embedDen : ℝ) := by exact_mod_cast hJ.core_valid.embedDen_pos
    have hcast_hInt : (hInt v : ℝ) - (k : ℝ) * (eMax : ℝ) =
        ∑ j : Fin k, roundRadSign (ξ j) *
          ((J.core.embedPos v j : ℝ) - (J.core.embedNeg v j : ℝ)) := by
      dsimp only [hInt]
      rw [Nat.cast_sum]
      have hke : (k : ℝ) * (eMax : ℝ) = ∑ _j : Fin k, (eMax : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hke, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hb := he_le v j
      cases hξ : ξ j
      · simp only [Bool.false_eq_true, ↓reduceIte, roundRadSign]
        have hsub : J.core.embedPos v j ≤ eMax + J.core.embedNeg v j := by omega
        rw [Nat.cast_sub hsub, Nat.cast_add]
        ring
      · simp only [↓reduceIte, roundRadSign]
        have hsub : J.core.embedNeg v j ≤ eMax + J.core.embedPos v j := by omega
        rw [Nat.cast_sub hsub, Nat.cast_add]
        ring
    rw [hcast_hInt, Finset.mul_sum]
    unfold roundRadDot normalizeEmbed
    refine Finset.sum_congr rfl fun j _ => ?_
    change roundRadSign (ξ j) * ((((J.core.embedPos v j : ℝ) - (J.core.embedNeg v j : ℝ)) /
      (J.core.embedDen : ℝ)) / sN) = _
    dsimp only [sN, π]
    field_simp [ne_of_gt hsN_pos, ne_of_gt hden_pos]

/-- Exact lower-interval endpoints computed by `degEdgeLoopReg` on a bidirected graph `(G, Γ)`. -/
private theorem degEdgeLoop_eq (J : DegreeRoundData) {Γ : SimpleGraph (Fin J.core.d.n)}
    (hJ : J.Valid Γ) (hList : List ℕ) (hh_len : hList.length = J.core.d.n) :
    let n := J.core.d.n; let m := J.core.d.m
    let tail := List.ofFn (fun e : Fin m => (J.core.d.tail e).val)
    let head := List.ofFn (fun e : Fin m => (J.core.d.head e).val)
    let ellList := List.ofFn J.ellNum
    let fin := Countdown.output degEdgeRem degEdgeFlag degEdgeStep
      ((m, 0), (tail, head, ellList, hList, hList, hList))
    let aList := fin.2.2.2.2.2.1
    let bList := fin.2.2.2.2.2.2
    let hInt : Fin n → ℕ := fun v => hList.getD v.val 0
    aList.length = n ∧ bList.length = n ∧
    (∀ u : Fin n, aList.getD u.val 0 ≤ hInt u ∧ hInt u ≤ bList.getD u.val 0) ∧
    (∀ u : Fin n, ∀ v ∈ lowerNeighbors Γ J.ellReal u,
      aList.getD u.val 0 ≤ hInt v ∧ hInt v ≤ bList.getD u.val 0) ∧
    (∀ u : Fin n, aList.getD u.val 0 = hInt u ∨
      ∃ v ∈ lowerNeighbors Γ J.ellReal u, aList.getD u.val 0 = hInt v) ∧
    (∀ u : Fin n, bList.getD u.val 0 = hInt u ∨
      ∃ v ∈ lowerNeighbors Γ J.ellReal u, bList.getD u.val 0 = hInt v) := by
  classical
  intro n m tail head ellList fin aList bList hInt
  have hden_pos : (0 : ℝ) < (J.ellDen : ℝ) := by exact_mod_cast hJ.ellDen_pos
  -- Exact equivalence between integer `(ellNum, id)` order and `ellReal` order.
  have hlt_iff : ∀ u v : Fin n,
      (J.ellNum v < J.ellNum u ∨ (J.ellNum v = J.ellNum u ∧ v.val < u.val)) ↔
      (J.ellReal v < J.ellReal u ∨ (J.ellReal v = J.ellReal u ∧ v.val < u.val)) := by
    intro u v
    unfold DegreeRoundData.ellReal
    constructor
    · rintro (h | ⟨heq, hv⟩)
      · left; exact div_lt_div_of_pos_right (by exact_mod_cast h) hden_pos
      · right; exact ⟨by rw [heq], hv⟩
    · rintro (h | ⟨heq, hv⟩)
      · left
        have h1 : (J.ellNum v : ℝ) < (J.ellNum u : ℝ) :=
          (div_lt_div_iff_of_pos_right hden_pos).mp h
        exact_mod_cast h1
      · right
        have h1 : (J.ellNum v : ℝ) = (J.ellNum u : ℝ) :=
          (div_left_inj' (ne_of_gt hden_pos)).mp heq
        exact ⟨by exact_mod_cast h1, hv⟩
  -- Loop invariant on `rem, e, aL, bL` tracking all arcs `< e`.
  have hinv : ∀ (rem e : ℕ) (aL bL : List ℕ),
      e + rem = m → aL.length = n → bL.length = n →
      (∀ u : Fin n, aL.getD u.val 0 ≤ hInt u ∧ hInt u ≤ bL.getD u.val 0) →
      (∀ (idx : Fin m), idx.val < e →
        ∀ u v : Fin n,
          ((J.core.d.tail idx = u ∧ J.core.d.head idx = v) ∨
           (J.core.d.tail idx = v ∧ J.core.d.head idx = u)) →
          v ∈ lowerNeighbors Γ J.ellReal u →
          aL.getD u.val 0 ≤ hInt v ∧ hInt v ≤ bL.getD u.val 0) →
      (∀ u : Fin n, aL.getD u.val 0 = hInt u ∨
        ∃ v ∈ lowerNeighbors Γ J.ellReal u, aL.getD u.val 0 = hInt v) →
      (∀ u : Fin n, bL.getD u.val 0 = hInt u ∨
        ∃ v ∈ lowerNeighbors Γ J.ellReal u, bL.getD u.val 0 = hInt v) →
      let res := Countdown.run degEdgeFlag degEdgeStep rem
        ((rem, e), (tail, head, ellList, hList, aL, bL))
      res.2.2.2.2.2.1.length = n ∧ res.2.2.2.2.2.2.length = n ∧
      (∀ u : Fin n, res.2.2.2.2.2.1.getD u.val 0 ≤ hInt u ∧ hInt u ≤ res.2.2.2.2.2.2.getD u.val 0) ∧
      (∀ (idx : Fin m), ∀ u v : Fin n,
        ((J.core.d.tail idx = u ∧ J.core.d.head idx = v) ∨
         (J.core.d.tail idx = v ∧ J.core.d.head idx = u)) →
        v ∈ lowerNeighbors Γ J.ellReal u →
        res.2.2.2.2.2.1.getD u.val 0 ≤ hInt v ∧ hInt v ≤ res.2.2.2.2.2.2.getD u.val 0) ∧
      (∀ u : Fin n, res.2.2.2.2.2.1.getD u.val 0 = hInt u ∨
        ∃ v ∈ lowerNeighbors Γ J.ellReal u, res.2.2.2.2.2.1.getD u.val 0 = hInt v) ∧
      (∀ u : Fin n, res.2.2.2.2.2.2.getD u.val 0 = hInt u ∨
        ∃ v ∈ lowerNeighbors Γ J.ellReal u, res.2.2.2.2.2.2.getD u.val 0 = hInt v) := by
    intro rem
    induction rem with
    | zero =>
      intro e aL bL hsum haL hbL hself harc haM hbM
      simp only [Countdown.run]
      exact ⟨haL, hbL, hself, fun idx => harc idx (by omega), haM, hbM⟩
    | succ rem ih =>
      intro e aL bL hsum haL hbL hself harc haM hbM
      have helt : e < m := by omega
      set eFin : Fin m := ⟨e, helt⟩
      set u0 : Fin n := J.core.d.tail eFin
      set v0 : Fin n := J.core.d.head eFin
      have htail_e : tail.getD e 0 = u0.val := by
        dsimp only [tail]; rw [List.getD_eq_getElem _ _ (by simp [helt]), List.getElem_ofFn]
      have hhead_e : head.getD e 0 = v0.val := by
        dsimp only [head]; rw [List.getD_eq_getElem _ _ (by simp [helt]), List.getElem_ofFn]
      have hell_u : ellList.getD u0.val 0 = J.ellNum u0 := by
        dsimp only [ellList]
        rw [List.getD_eq_getElem _ _ (by simp [show u0.val < J.core.d.n from u0.isLt]), List.getElem_ofFn]
      have hell_v : ellList.getD v0.val 0 = J.ellNum v0 := by
        dsimp only [ellList]
        rw [List.getD_eq_getElem _ _ (by simp [show v0.val < J.core.d.n from v0.isLt]), List.getElem_ofFn]
      have hadj : Γ.Adj u0 v0 := hJ.bidirected.adj_of_arc eFin
      simp only [Countdown.run, degEdgeFlag, ↓reduceIte, degEdgeStep]
      rw [htail_e, hhead_e, hell_u, hell_v]
      have hget_set : ∀ (L : List ℕ) (w x : Fin n) (val : ℕ), L.length = n →
          (L.set w.val val).getD x.val 0 = if x = w then val else L.getD x.val 0 := by
        intro L w x val hL
        rw [List.getD_eq_getElem _ _ (by simp [hL, x.isLt])]
        by_cases hxw : x = w
        · subst hxw; simp [List.getElem_set_self]
        · have hne : w.val ≠ x.val := fun h => hxw (Fin.ext h.symm)
          rw [if_neg hxw, List.getElem_set_ne hne, List.getD_eq_getElem _ _ (by omega)]
      by_cases h1 : J.ellNum v0 < J.ellNum u0 ∨ (J.ellNum v0 = J.ellNum u0 ∧ v0.val < u0.val)
      · rw [if_pos h1]
        have hv0_mem : v0 ∈ lowerNeighbors Γ J.ellReal u0 := by
          simp only [lowerNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hadj, (hlt_iff u0 v0).mp h1⟩
        have hu0_not : u0 ∉ lowerNeighbors Γ J.ellReal v0 := by
          intro hm
          simp only [lowerNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have h2 := (hlt_iff v0 u0).mpr hm.2
          omega
        refine ih (e + 1) _ _ (by omega) (by simp [haL]) (by simp [hbL]) ?_ ?_ ?_ ?_
        · intro x
          rw [hget_set aL u0 x _ haL, hget_set bL u0 x _ hbL]
          split_ifs with hxu
          · subst hxu; rw [degMin_eq, degMax_eq]
            exact ⟨(min_le_left _ _).trans (hself u0).1, (hself u0).2.trans (le_max_left _ _)⟩
          · exact hself x
        · intro idx hidx x y hxy hy_mem
          rw [hget_set aL u0 x _ haL, hget_set bL u0 x _ hbL]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | heq
          · have hprev := harc idx hlt x y hxy hy_mem
            split_ifs with hxu
            · subst hxu; rw [degMin_eq, degMax_eq]
              exact ⟨(min_le_left _ _).trans hprev.1, hprev.2.trans (le_max_left _ _)⟩
            · exact hprev
          · have hidx_eq : idx = eFin := Fin.ext heq
            subst hidx_eq
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [if_pos rfl, if_pos rfl, degMin_eq, degMax_eq]
              exact ⟨min_le_right _ _, le_max_right _ _⟩
            · exact False.elim (hu0_not hy_mem)
        · intro x
          rw [hget_set aL u0 x _ haL]
          split_ifs with hxu
          · subst hxu; rw [degMin_eq]
            rcases min_cases (aL.getD u0.val 0) (hList.getD v0.val 0) with ⟨heq, _⟩ | ⟨heq, _⟩
            · rw [heq]; exact haM u0
            · rw [heq]; exact Or.inr ⟨v0, hv0_mem, rfl⟩
          · exact haM x
        · intro x
          rw [hget_set bL u0 x _ hbL]
          split_ifs with hxu
          · subst hxu; rw [degMax_eq]
            rcases max_cases (bL.getD u0.val 0) (hList.getD v0.val 0) with ⟨heq, _⟩ | ⟨heq, _⟩
            · rw [heq]; exact hbM u0
            · rw [heq]; exact Or.inr ⟨v0, hv0_mem, rfl⟩
          · exact hbM x
      · rw [if_neg h1]
        have h2 : J.ellNum u0 < J.ellNum v0 ∨ (J.ellNum u0 = J.ellNum v0 ∧ u0.val < v0.val) := by
          have hne : u0.val ≠ v0.val := fun h => hadj.ne (Fin.ext h)
          omega
        rw [if_pos h2]
        have hu0_mem : u0 ∈ lowerNeighbors Γ J.ellReal v0 := by
          simp only [lowerNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hadj.symm, (hlt_iff v0 u0).mp h2⟩
        have hv0_not : v0 ∉ lowerNeighbors Γ J.ellReal u0 := by
          intro hm
          simp only [lowerNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact h1 ((hlt_iff u0 v0).mpr hm.2)
        refine ih (e + 1) _ _ (by omega) (by simp [haL]) (by simp [hbL]) ?_ ?_ ?_ ?_
        · intro x
          rw [hget_set aL v0 x _ haL, hget_set bL v0 x _ hbL]
          split_ifs with hxv
          · subst hxv; rw [degMin_eq, degMax_eq]
            exact ⟨(min_le_left _ _).trans (hself v0).1, (hself v0).2.trans (le_max_left _ _)⟩
          · exact hself x
        · intro idx hidx x y hxy hy_mem
          rw [hget_set aL v0 x _ haL, hget_set bL v0 x _ hbL]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | heq
          · have hprev := harc idx hlt x y hxy hy_mem
            split_ifs with hxv
            · subst hxv; rw [degMin_eq, degMax_eq]
              exact ⟨(min_le_left _ _).trans hprev.1, hprev.2.trans (le_max_left _ _)⟩
            · exact hprev
          · have hidx_eq : idx = eFin := Fin.ext heq
            subst hidx_eq
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact False.elim (hv0_not hy_mem)
            · rw [if_pos rfl, if_pos rfl, degMin_eq, degMax_eq]
              exact ⟨min_le_right _ _, le_max_right _ _⟩
        · intro x
          rw [hget_set aL v0 x _ haL]
          split_ifs with hxv
          · subst hxv; rw [degMin_eq]
            rcases min_cases (aL.getD v0.val 0) (hList.getD u0.val 0) with ⟨heq, _⟩ | ⟨heq, _⟩
            · rw [heq]; exact haM v0
            · rw [heq]; exact Or.inr ⟨u0, hu0_mem, rfl⟩
          · exact haM x
        · intro x
          rw [hget_set bL v0 x _ hbL]
          split_ifs with hxv
          · subst hxv; rw [degMax_eq]
            rcases max_cases (bL.getD v0.val 0) (hList.getD u0.val 0) with ⟨heq, _⟩ | ⟨heq, _⟩
            · rw [heq]; exact hbM v0
            · rw [heq]; exact Or.inr ⟨u0, hu0_mem, rfl⟩
          · exact hbM x
  have hrun := hinv m 0 hList hList (by omega) hh_len hh_len
    (fun u => ⟨le_rfl, le_rfl⟩) (fun _ h => by omega)
    (fun u => Or.inl rfl) (fun u => Or.inl rfl)
  refine ⟨hrun.1, hrun.2.1, hrun.2.2.1, ?_, hrun.2.2.2.2.1, hrun.2.2.2.2.2⟩
  intro u v hv_mem
  have hadj : Γ.Adj u v := (Finset.mem_filter.mp hv_mem).2.1
  obtain ⟨eFin, he_t, he_h⟩ := hJ.bidirected.exists_arc u v hadj
  exact hrun.2.2.2.1 eFin u v (Or.inl ⟨he_t, he_h⟩) hv_mem

/-- Radix-sorting `(List.range n).map (degEntWord (n, xs))` yields a permutation `perm : Equiv.Perm (Fin n)`
sorting `v ↦ xs.getD v.val 0`, and any prefix cutoff `p` counts `{u : Fin n | xs.getD u.val 0 ≤ t}` exactly. -/
private theorem degRadixSort_spec (n keyMax : ℕ) (xs : List ℕ)
    (hbd : ∀ v : Fin n, xs.getD v.val 0 ≤ keyMax) :
    let S := radixSort keyMax ((List.range n).map (degEntWord (n, xs)))
    S.length = n ∧
    (∃ perm : Equiv.Perm (Fin n),
      (∀ i : Fin n, (S.getD i.val (0, (0, 0))).1 = xs.getD (perm i).val 0) ∧
      (∀ i j : Fin n, i ≤ j → xs.getD (perm i).val 0 ≤ xs.getD (perm j).val 0)) ∧
    (∀ (p t : ℕ), p ≤ n →
      (∀ idx < p, (S.getD idx (0, (0, 0))).1 ≤ t) →
      (p < n → t < (S.getD p (0, (0, 0))).1) →
      p = (Finset.univ.filter fun u : Fin n => xs.getD u.val 0 ≤ t).card) := by
  classical
  intro S
  set L := (List.range n).map (degEntWord (n, xs))
  have hperm : S.Perm L := radixSort_perm keyMax L
  have hlen : S.length = n := by rw [hperm.length_eq]; simp [L]
  have hM : ∀ e ∈ L, e.1 ≤ keyMax := by
    intro e he
    simp only [L, List.mem_map, List.mem_range] at he
    obtain ⟨v, hv, rfl⟩ := he
    exact hbd ⟨v, hv⟩
  have hsorted : S.Pairwise (fun x y => x.1 ≤ y.1) := radixSort_sorted keyMax L hM
  -- Extract the permutation `Fin n ≃ Fin n` via `.2.1`.
  have hmem_L : ∀ i : Fin n, S[i.val]'(by omega) ∈ L := fun i =>
    hperm.subset (List.getElem_mem (by omega))
  have hval_lt : ∀ i : Fin n, (S[i.val]'(by omega)).2.1 < n ∧
      (S[i.val]'(by omega)).1 = xs.getD (S[i.val]'(by omega)).2.1 0 := by
    intro i
    have hm := hmem_L i
    simp only [L, List.mem_map, List.mem_range, degEntWord] at hm
    obtain ⟨v, hv, heq⟩ := hm
    have h1 := congrArg (fun e : Entry => e.1) heq
    have h2 := congrArg (fun e : Entry => e.2.1) heq
    dsimp only at h1 h2
    exact ⟨h2 ▸ hv, h1.symm.trans (by rw [h2])⟩
  let toF : Fin n → Fin n := fun i => ⟨(S[i.val]'(by omega)).2.1, (hval_lt i).1⟩
  have hnodup_L : (L.map fun e : Entry => e.2.1).Nodup := by
    have hmap : L.map (fun e : Entry => e.2.1) = List.range n := by
      simp [L, List.map_map, Function.comp_def, degEntWord]
    rw [hmap]
    exact List.nodup_range
  have hnodup_S : (S.map fun e : Entry => e.2.1).Nodup :=
    (hperm.map fun e : Entry => e.2.1).nodup_iff.mpr hnodup_L
  have hinj : Function.Injective toF := by
    intro i j hij
    have hi_len : i.val < (S.map fun e : Entry => e.2.1).length := by simp [hlen]
    have hj_len : j.val < (S.map fun e : Entry => e.2.1).length := by simp [hlen]
    have heq_v : (S.map fun e : Entry => e.2.1)[i.val]'hi_len =
        (S.map fun e : Entry => e.2.1)[j.val]'hj_len := by
      simp only [List.getElem_map]
      exact congrArg Fin.val hij
    have hinj_get := List.nodup_iff_injective_getElem.mp hnodup_S
    have hidx := hinj_get (a₁ := ⟨i.val, hi_len⟩) (a₂ := ⟨j.val, hj_len⟩) heq_v
    have hval : i.val = j.val :=
      congrArg (Fin.val : Fin (S.map fun e : Entry => e.2.1).length → ℕ) hidx
    exact Fin.ext hval
  let perm : Equiv.Perm (Fin n) := Equiv.ofBijective toF (Finite.injective_iff_bijective.mp hinj)
  have hperm_fst : ∀ i : Fin n, (S.getD i.val (0, (0, 0))).1 = xs.getD (perm i).val 0 := by
    intro i
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact (hval_lt i).2
  have hmono : ∀ i j : Fin n, i ≤ j → xs.getD (perm i).val 0 ≤ xs.getD (perm j).val 0 := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · rw [← hperm_fst i, ← hperm_fst j,
          List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact List.pairwise_iff_getElem.mp hsorted i.val j.val (by omega) (by omega) hlt
  refine ⟨hlen, ⟨perm, hperm_fst, hmono⟩, ?_⟩
  intro p t hp hle hgt
  -- Count `{i : Fin n | xs.getD (perm i).val 0 ≤ t}` = `{i : Fin n | i.val < p}`!
  have hcard_eq : (Finset.univ.filter fun u : Fin n => xs.getD u.val 0 ≤ t).card =
      (Finset.univ.filter fun i : Fin n => xs.getD (perm i).val 0 ≤ t).card := by
    refine Finset.card_bij (fun u _ => perm.symm u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hu ⊢
      exact hu
    · intro u₁ _ u₂ _ h; exact perm.symm.injective h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨perm i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi,
        perm.symm_apply_apply i⟩
  rw [hcard_eq]
  have hfilt : (Finset.univ.filter fun i : Fin n => xs.getD (perm i).val 0 ≤ t) =
      Finset.univ.filter fun i : Fin n => i.val < p := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hle_i
      by_contra hge
      push Not at hge
      have hplt : p < n := by omega
      have hmono_pi := hmono ⟨p, hplt⟩ i hge
      have hgt_p := hgt hplt
      rw [hperm_fst ⟨p, hplt⟩] at hgt_p
      omega
    · intro hlt_i
      have h := hle i.val hlt_i
      rwa [hperm_fst i] at h
  rw [hfilt]
  have hbij : (Finset.univ.filter fun i : Fin n => i.val < p).card = (Finset.range p).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro m hm
      have hmlt := Finset.mem_range.mp hm
      exact ⟨⟨m, by omega⟩, by simp [hmlt], rfl⟩
  rw [hbij, Finset.card_range]

/-- Exact soundness and optimality of the `3 * n`-step two-pointer sweep `degSweepLoopReg`. -/
private theorem degSweepLoop_spec (n r keyMax : ℕ) (h2r : 2 * r + 2 ≤ n)
    (hList aList bList : List ℕ)
    (ha_le_b : ∀ u : Fin n, aList.getD u.val 0 ≤ bList.getD u.val 0)
    (hh_bd : ∀ u : Fin n, hList.getD u.val 0 ≤ keyMax)
    (ha_bd : ∀ u : Fin n, aList.getD u.val 0 ≤ keyMax)
    (hb_bd : ∀ u : Fin n, bList.getD u.val 0 ≤ keyMax) :
    let hS := radixSort keyMax ((List.range n).map (degEntWord (n, hList)))
    let aS := radixSort keyMax ((List.range n).map (degEntWord (n, aList)))
    let bS := radixSort keyMax ((List.range n).map (degEntWord (n, bList)))
    let swFin := Countdown.output degSweepRem degSweepFlag degSweepStep
      ((3 * n, r, 0, 0, 0, n, 0, r, n), (hS, aS, bS))
    let found := swFin.1.2.2.2.2.1
    let card := swFin.1.2.2.2.2.2.1
    let thresh := swFin.1.2.2.2.2.2.2.1
    let sepCard (t : ℕ) : ℕ :=
      (Finset.univ.filter fun u : Fin n =>
        aList.getD u.val 0 ≤ t ∧ t < bList.getD u.val 0).card
    (found = 0 ∨ found = 1) ∧
    (found = 1 → ∃ i₀ : ℕ, r ≤ i₀ ∧ i₀ + r + 2 ≤ n ∧
      (hS.getD i₀ (0, (0, 0))).1 < (hS.getD (i₀ + 1) (0, (0, 0))).1 ∧
      thresh = (hS.getD i₀ (0, (0, 0))).1 ∧
      card = sepCard thresh) ∧
    (∀ i₀ : ℕ, r ≤ i₀ → i₀ + r + 2 ≤ n →
      (hS.getD i₀ (0, (0, 0))).1 < (hS.getD (i₀ + 1) (0, (0, 0))).1 →
      found = 1 ∧ card ≤ sepCard (hS.getD i₀ (0, (0, 0))).1) := by
  classical
  intro hS aS bS swFin found card thresh sepCard
  have hh_sp := degRadixSort_spec n keyMax hList hh_bd
  have ha_sp := degRadixSort_spec n keyMax aList ha_bd
  have hb_sp := degRadixSort_spec n keyMax bList hb_bd
  obtain ⟨permH, hpermH_fst, hmonoH⟩ := hh_sp.2.1
  have hS_mono : ∀ i j : ℕ, i ≤ j → j < n →
      (hS.getD i (0, (0, 0))).1 ≤ (hS.getD j (0, (0, 0))).1 := by
    intro i j hij hj
    rw [hpermH_fst ⟨i, by omega⟩, hpermH_fst ⟨j, hj⟩]
    exact hmonoH ⟨i, by omega⟩ ⟨j, hj⟩ hij
  have hsep_sub : ∀ (pA pB t : ℕ),
      pA = (Finset.univ.filter fun u : Fin n => aList.getD u.val 0 ≤ t).card →
      pB = (Finset.univ.filter fun u : Fin n => bList.getD u.val 0 ≤ t).card →
      pA - pB = sepCard t := by
    intro pA pB t hpA hpB
    set FA := Finset.univ.filter fun u : Fin n => aList.getD u.val 0 ≤ t
    set FB := Finset.univ.filter fun u : Fin n => bList.getD u.val 0 ≤ t
    have hsub : FB ⊆ FA := fun u hu => by
      simp only [FA, FB, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (ha_le_b u).trans hu
    have hsdiff : FA \ FB = Finset.univ.filter fun u : Fin n =>
        aList.getD u.val 0 ≤ t ∧ t < bList.getD u.val 0 := by
      ext u
      simp only [FA, FB, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hpA, hpB, ← Finset.card_sdiff_of_subset hsub, hsdiff]
  -- Invariant over `rem`.
  let Inv (rem i pA pB bf bc bt : ℕ) : Prop :=
    r ≤ i ∧ i + r + 1 ≤ n ∧ pA ≤ n ∧ pB ≤ n ∧
    (i + r + 2 ≤ n → pA + pB + (i - r) + rem = 3 * n) ∧
    (i + r + 2 ≤ n → ∀ idx < pA, (aS.getD idx (0, (0, 0))).1 ≤ (hS.getD i (0, (0, 0))).1) ∧
    (i + r + 2 ≤ n → ∀ idx < pB, (bS.getD idx (0, (0, 0))).1 ≤ (hS.getD i (0, (0, 0))).1) ∧
    (bf = 0 ∨ bf = 1) ∧
    (bf = 1 → ∃ i₀ : ℕ, r ≤ i₀ ∧ i₀ + r + 2 ≤ n ∧
      (hS.getD i₀ (0, (0, 0))).1 < (hS.getD (i₀ + 1) (0, (0, 0))).1 ∧
      bt = (hS.getD i₀ (0, (0, 0))).1 ∧ bc = sepCard bt) ∧
    (∀ i₀ : ℕ, r ≤ i₀ → i₀ < i →
      (hS.getD i₀ (0, (0, 0))).1 < (hS.getD (i₀ + 1) (0, (0, 0))).1 →
      bf = 1 ∧ bc ≤ sepCard (hS.getD i₀ (0, (0, 0))).1)
  have hstep : ∀ (rem i pA pB bf bc bt : ℕ),
      Inv (rem + 1) i pA pB bf bc bt →
      let fin := Countdown.run degSweepFlag degSweepStep (rem + 1)
        ((rem + 1, i, pA, pB, bf, bc, bt, r, n), (hS, aS, bS))
      Inv 0 fin.1.2.1 fin.1.2.2.1 fin.1.2.2.2.1
        fin.1.2.2.2.2.1 fin.1.2.2.2.2.2.1 fin.1.2.2.2.2.2.2.1 := by
    intro rem
    induction rem with
    | zero =>
      intro i pA pB bf bc bt hI
      -- With `rem + 1 = 1`, check one step!
      obtain ⟨hri, hir1, hpA_le, hpB_le, hsum, ha_inv, hb_inv, hbf01, hsound, hopt⟩ := hI
      simp only [Countdown.run, degSweepFlag, ↓reduceIte, degSweepStep, Nat.add_sub_cancel]
      by_cases hact : i + r + 2 ≤ n
      · rw [if_pos hact]
        -- Note `pA + pB + (i - r) + 1 = 3 * n`, so `pA = n`, `pB = n`, `i - r = n - 1` which contradicts `i + r + 2 ≤ n`!
        have := hsum hact
        omega
      · rw [if_neg hact]
        exact ⟨hri, hir1, hpA_le, hpB_le, fun h => False.elim (hact h),
          fun h => False.elim (hact h), fun h => False.elim (hact h), hbf01, hsound, hopt⟩
    | succ rem ih =>
      intro i pA pB bf bc bt hI
      obtain ⟨hri, hir1, hpA_le, hpB_le, hsum, ha_inv, hb_inv, hbf01, hsound, hopt⟩ := hI
      dsimp only
      rw [Countdown.run, degSweepFlag, if_pos rfl]
      dsimp only [degSweepStep]
      rw [Nat.add_sub_cancel]
      by_cases hact : i + r + 2 ≤ n
      · rw [if_pos hact]
        by_cases hcA : pA < n ∧ (aS.getD pA (0, (0, 0))).1 ≤ (hS.getD i (0, (0, 0))).1
        · rw [if_pos hcA]
          refine ih i (pA + 1) pB bf bc bt ⟨hri, hir1, by omega, hpB_le, fun _ => by have := hsum hact; omega,
            fun _ idx hidx => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
              · exact ha_inv hact idx hlt
              · exact hcA.2,
            hb_inv, hbf01, hsound, hopt⟩
        · rw [if_neg hcA]
          by_cases hcB : pB < n ∧ (bS.getD pB (0, (0, 0))).1 ≤ (hS.getD i (0, (0, 0))).1
          · rw [if_pos hcB]
            refine ih i pA (pB + 1) bf bc bt ⟨hri, hir1, hpA_le, by omega, fun _ => by have := hsum hact; omega,
              ha_inv,
              fun _ idx hidx => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
                · exact hb_inv hact idx hlt
                · exact hcB.2,
              hbf01, hsound, hopt⟩
          · rw [if_neg hcB]
            -- Both `pA` and `pB` have caught up to `hi`!
            set hi := (hS.getD i (0, (0, 0))).1
            have hpA_eq : pA = (Finset.univ.filter fun u : Fin n => aList.getD u.val 0 ≤ hi).card :=
              ha_sp.2.2 pA hi hpA_le (ha_inv hact) fun hlt => by
                by_contra hle; push Not at hle; exact hcA ⟨hlt, hle⟩
            have hpB_eq : pB = (Finset.univ.filter fun u : Fin n => bList.getD u.val 0 ≤ hi).card :=
              hb_sp.2.2 pB hi hpB_le (hb_inv hact) fun hlt => by
                by_contra hle; push Not at hle; exact hcB ⟨hlt, hle⟩
            have hdiff_eq : pA - pB = sepCard hi := hsep_sub pA pB hi hpA_eq hpB_eq
            have hcard_le_n : pA - pB ≤ n := by omega
            have hnext_a : i + 1 + r + 2 ≤ n →
                ∀ idx < pA, (aS.getD idx (0, (0, 0))).1 ≤ (hS.getD (i + 1) (0, (0, 0))).1 :=
              fun hact1 idx hidx =>
                (ha_inv hact idx hidx).trans (hS_mono i (i + 1) (by omega) (by omega))
            have hnext_b : i + 1 + r + 2 ≤ n →
                ∀ idx < pB, (bS.getD idx (0, (0, 0))).1 ≤ (hS.getD (i + 1) (0, (0, 0))).1 :=
              fun hact1 idx hidx =>
                (hb_inv hact idx hidx).trans (hS_mono i (i + 1) (by omega) (by omega))
            by_cases hupd : hi < (hS.getD (i + 1) (0, (0, 0))).1 ∧ (bf = 0 ∨ pA - pB < bc)
            · rw [if_pos hupd, degMin_eq, Nat.min_eq_left hcard_le_n]
              refine ih (i + 1) pA pB 1 (pA - pB) hi
                ⟨by omega, by omega, hpA_le, hpB_le, fun _ => by have := hsum hact; omega,
                  hnext_a, hnext_b, Or.inr rfl,
                  fun _ => ⟨i, hri, hact, hupd.1, rfl, hdiff_eq⟩,
                  fun i₀ hi₀r hi₀lt hlt0 => by
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hi₀lt with hprev | rfl
                    · obtain ⟨hbf1, hbc_le⟩ := hopt i₀ hi₀r hprev hlt0
                      rcases hupd.2 with h0 | hlt_c
                      · omega
                      · exact ⟨rfl, le_of_lt (lt_of_lt_of_le hlt_c hbc_le)⟩
                    · exact ⟨rfl, le_of_eq hdiff_eq⟩⟩
            · rw [if_neg hupd]
              refine ih (i + 1) pA pB bf bc bt
                ⟨by omega, by omega, hpA_le, hpB_le, fun _ => by have := hsum hact; omega,
                  hnext_a, hnext_b, hbf01, hsound,
                  fun i₀ hi₀r hi₀lt hlt0 => by
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hi₀lt with hprev | rfl
                    · exact hopt i₀ hi₀r hprev hlt0
                    · push Not at hupd
                      have hnot := hupd hlt0
                      have hbf1 : bf = 1 := by rcases hbf01 with h0 | h1 <;> omega
                      exact ⟨hbf1, by rw [← hdiff_eq]; exact hnot.2⟩⟩
      · rw [if_neg hact]
        refine ih i pA pB bf bc bt ⟨hri, hir1, hpA_le, hpB_le,
          fun h => False.elim (hact h), fun h => False.elim (hact h),
          fun h => False.elim (hact h), hbf01, hsound, hopt⟩
  have h3n_pos : 1 ≤ 3 * n := by omega
  have hinit : Inv (3 * n) r 0 0 0 n 0 :=
    ⟨le_rfl, by omega, Nat.zero_le _, Nat.zero_le _, fun _ => by omega,
      fun _ _ h => by omega, fun _ _ h => by omega, Or.inl rfl,
      fun h => by omega, fun _ h1 h2 => by omega⟩
  have hfin : Inv 0 swFin.1.2.1 swFin.1.2.2.1 swFin.1.2.2.2.1 found card thresh := by
    have hrew : 3 * n = (3 * n - 1) + 1 := by omega
    have hst := hstep (3 * n - 1) r 0 0 0 n 0 (hrew ▸ hinit)
    change Inv 0 (Countdown.run degSweepFlag degSweepStep (3 * n)
        ((3 * n, r, 0, 0, 0, n, 0, r, n), (hS, aS, bS))).1.2.1
      (Countdown.run degSweepFlag degSweepStep (3 * n)
        ((3 * n, r, 0, 0, 0, n, 0, r, n), (hS, aS, bS))).1.2.2.1
      (Countdown.run degSweepFlag degSweepStep (3 * n)
        ((3 * n, r, 0, 0, 0, n, 0, r, n), (hS, aS, bS))).1.2.2.2.1
      (Countdown.run degSweepFlag degSweepStep (3 * n)
        ((3 * n, r, 0, 0, 0, n, 0, r, n), (hS, aS, bS))).1.2.2.2.2.1
      (Countdown.run degSweepFlag degSweepStep (3 * n)
        ((3 * n, r, 0, 0, 0, n, 0, r, n), (hS, aS, bS))).1.2.2.2.2.2.1
      (Countdown.run degSweepFlag degSweepStep (3 * n)
        ((3 * n, r, 0, 0, 0, n, 0, r, n), (hS, aS, bS))).1.2.2.2.2.2.2.1
    simpa only [← hrew] using hst
  obtain ⟨_, _, hpA_le, hpB_le, hsum0, _, _, hbf01, hsound, hopt⟩ := hfin
  have hdone : ¬ swFin.1.2.1 + r + 2 ≤ n := by
    intro hact
    have := hsum0 hact
    omega
  refine ⟨hbf01, hsound, fun i₀ hi₀r hi₀ub hlt0 => hopt i₀ hi₀r (by omega) hlt0⟩

/-- Single-trial soundness and good-`ξ` optimality for `degSingleTrialFn`. -/
private theorem degSingleTrial_sound_and_opt (J : DegreeRoundData)
    {Γ : SimpleGraph (Fin J.core.d.n)} (hJ : J.Valid Γ) (xs : List ℕ) (trialIdx : ℕ)
    (numTrials : ℕ) :
    let n := J.core.d.n; let m := J.core.d.m; let k := J.core.k
    let eMax := J.core.embedMax; let keyMax := 2 * k * eMax; let cap := 2 * k * eMax + 2
    let r := (n * J.core.kapDen) / (65536 * J.core.kapNum)
    let env : DegEnv :=
      ((n, m, k, eMax, keyMax, cap, r, numTrials),
       (J.core.toFlat.2.1, J.core.toFlat.2.2.1, J.core.embedPosFlat, J.core.embedNegFlat,
        List.ofFn J.ellNum, xs))
    let res := (degSingleTrialFn (trialIdx, env)).1
    let ξ : Fin k → Bool := fun j => decide (xs.getD (trialIdx * k + j.val) 0 ≠ 0)
    (res.1.1 = 0 ∨ res.1.1 = 1) ∧
    (res.1.1 = 1 →
      let A := J.leftSet res.2; let B := J.rightSet res.2; let S := J.sepSet res.2
      res.2.length = n ∧
      (∀ v : Fin n, res.2.getD v.val (0, 0) = (0, 1) ∨ res.2.getD v.val (0, 0) = (1, 0) ∨
        res.2.getD v.val (0, 0) = (0, 0)) ∧
      (∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v) ∧
      (A.card : ℝ) ≤ (1 - 1 / (65536 * J.core.kappaReal)) * (n : ℝ) ∧
      (B.card : ℝ) ≤ (1 - 1 / (65536 * J.core.kappaReal)) * (n : ℝ) ∧
      S.card = res.1.2) ∧
    ((let π := J.core.d.toMeasure hJ.core_valid.d_valid
      let f := normalizeEmbed π J.core.toEmbedding
      (3 / 8 : ℝ) ≤ (∑ v : Fin n, (roundRadDot ξ (f v)) ^ 2) / (n : ℝ) ∧
      (∑ v : Fin n, (roundRadDot ξ (f v)) ^ 4) / (n : ℝ) ≤ 256 * J.core.kappaReal ∧
      (∑ u : Fin n, min (1 : ℝ) (4 * (lowerIntervalMax Γ J.ellReal (fun v => roundRadDot ξ (f v)) u -
        lowerIntervalMin Γ J.ellReal (fun v => roundRadDot ξ (f v)) u))) ≤
        1536 * degreeSepPotential Γ J.ellReal) →
      res.1.1 = 1 ∧ (res.1.2 : ℝ) ≤ 1536 * degreeSepPotential Γ J.ellReal) := by
  classical
  intro n m k eMax keyMax cap r env res ξ
  have hn2 : 2 ≤ n := hJ.core_valid.d_valid.n_ge_two
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hκ1 : 1 ≤ J.core.kappaReal := hJ.core_valid.kappaReal_ge_one
  have hκ_pos : 0 < J.core.kappaReal := lt_of_lt_of_le zero_lt_one hκ1
  have hkapD_pos : (0 : ℝ) < (J.core.kapDen : ℝ) := by exact_mod_cast hJ.core_valid.kapDen_pos
  have hkapN_pos : 0 < J.core.kapNum := by
    have := hJ.core_valid.kapDen_pos; have := hJ.core_valid.kapDen_le_kapNum; omega
  have hr_le : (r : ℝ) ≤ (n : ℝ) / (65536 * J.core.kappaReal) := by
    have hmul : r * (65536 * J.core.kapNum) ≤ n * J.core.kapDen :=
      Nat.div_mul_le_self _ _
    have hmul_r : (r : ℝ) * (65536 * (J.core.kapNum : ℝ)) ≤ (n : ℝ) * (J.core.kapDen : ℝ) := by
      exact_mod_cast hmul
    rw [le_div_iff₀ (by positivity)]
    unfold RoundCoreData.kappaReal
    have hrew : (r : ℝ) * (65536 * ((J.core.kapNum : ℝ) / (J.core.kapDen : ℝ))) =
        ((r : ℝ) * (65536 * (J.core.kapNum : ℝ))) / (J.core.kapDen : ℝ) := by ring
    rw [hrew, div_le_iff₀ hkapD_pos]
    exact hmul_r
  have hr_succ_gt : (n : ℝ) / (65536 * J.core.kappaReal) < (r : ℝ) + 1 := by
    have hlt : n * J.core.kapDen < (r + 1) * (65536 * J.core.kapNum) := by
      have hpos : 0 < 65536 * J.core.kapNum := Nat.mul_pos (by decide) hkapN_pos
      have hdm : 65536 * J.core.kapNum * r + n * J.core.kapDen % (65536 * J.core.kapNum) =
          n * J.core.kapDen := Nat.div_add_mod (n * J.core.kapDen) (65536 * J.core.kapNum)
      have hmod : n * J.core.kapDen % (65536 * J.core.kapNum) < 65536 * J.core.kapNum :=
        Nat.mod_lt _ hpos
      have hmul : (r + 1) * (65536 * J.core.kapNum) =
          65536 * J.core.kapNum * r + 65536 * J.core.kapNum := by ring
      calc n * J.core.kapDen
          = 65536 * J.core.kapNum * r + n * J.core.kapDen % (65536 * J.core.kapNum) := hdm.symm
        _ < 65536 * J.core.kapNum * r + 65536 * J.core.kapNum := Nat.add_lt_add_left hmod _
        _ = (r + 1) * (65536 * J.core.kapNum) := hmul.symm
    have hlt_r : (n : ℝ) * (J.core.kapDen : ℝ) < ((r : ℝ) + 1) * (65536 * (J.core.kapNum : ℝ)) := by
      exact_mod_cast hlt
    rw [div_lt_iff₀ (by positivity)]
    unfold RoundCoreData.kappaReal
    have hrew : ((r : ℝ) + 1) * (65536 * ((J.core.kapNum : ℝ) / (J.core.kapDen : ℝ))) =
        (((r : ℝ) + 1) * (65536 * (J.core.kapNum : ℝ))) / (J.core.kapDen : ℝ) := by ring
    rw [hrew, lt_div_iff₀ hkapD_pos]
    exact hlt_r
  have h2r : 2 * r + 2 ≤ n := by
    have hmul : r * (65536 * J.core.kapNum) ≤ n * J.core.kapDen := Nat.div_mul_le_self _ _
    have hle : J.core.kapDen ≤ J.core.kapNum := hJ.core_valid.kapDen_le_kapNum
    have hrn : r * 65536 ≤ n := by
      have hstep : r * 65536 * J.core.kapNum ≤ n * J.core.kapNum := by
        calc r * 65536 * J.core.kapNum = r * (65536 * J.core.kapNum) := by ring
          _ ≤ n * J.core.kapDen := hmul
          _ ≤ n * J.core.kapNum := Nat.mul_le_mul_left n hle
      exact Nat.le_of_mul_le_mul_right hstep hkapN_pos
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · rw [hr0]; exact hn2
    · have h4 : 2 * r + 2 ≤ r * 65536 := by
        calc 2 * r + 2 ≤ 2 * r + 2 * r := Nat.add_le_add_left (by omega) _
          _ = r * 4 := by ring
          _ ≤ r * 65536 := Nat.mul_le_mul_left r (by decide)
      exact h4.trans hrn
  -- Linear & edge stages.
  set linFin := Countdown.output degLinRem degLinFlag degLinStep
    ((n * k, 0, 0, 0, k, eMax, cap, trialIdx * k),
     (J.core.embedPosFlat, J.core.embedNegFlat, xs, List.replicate n 0))
  set hList := linFin.2.2.2.2
  have hlin := degLinLoop_eq J hJ xs (trialIdx * k)
  set tailL : List ℕ := List.ofFn (fun e : Fin m => (J.core.d.tail e).val)
  set headL : List ℕ := List.ofFn (fun e : Fin m => (J.core.d.head e).val)
  set edgeFin := Countdown.output degEdgeRem degEdgeFlag degEdgeStep
    ((m, 0), (tailL, headL, List.ofFn J.ellNum, hList, hList, hList))
  set aList := edgeFin.2.2.2.2.2.1
  set bList := edgeFin.2.2.2.2.2.2
  have hedge := degEdgeLoop_eq J hJ hList hlin.1
  have ha_self : ∀ u : Fin n, aList.getD u.val 0 ≤ hList.getD u.val 0 ∧
      hList.getD u.val 0 ≤ bList.getD u.val 0 := hedge.2.2.1
  have ha_low : ∀ u : Fin n, ∀ v ∈ lowerNeighbors Γ J.ellReal u,
      aList.getD u.val 0 ≤ hList.getD v.val 0 ∧ hList.getD v.val 0 ≤ bList.getD u.val 0 :=
    hedge.2.2.2.1
  have ha_mem : ∀ u : Fin n, aList.getD u.val 0 = hList.getD u.val 0 ∨
      ∃ v ∈ lowerNeighbors Γ J.ellReal u, aList.getD u.val 0 = hList.getD v.val 0 :=
    hedge.2.2.2.2.1
  have hb_mem : ∀ u : Fin n, bList.getD u.val 0 = hList.getD u.val 0 ∨
      ∃ v ∈ lowerNeighbors Γ J.ellReal u, bList.getD u.val 0 = hList.getD v.val 0 :=
    hedge.2.2.2.2.2
  have hh_bd : ∀ u : Fin n, hList.getD u.val 0 ≤ keyMax := fun u => by
    rw [hlin.2.1 u]; exact hlin.2.2.1 u
  have ha_le_b : ∀ u : Fin n, aList.getD u.val 0 ≤ bList.getD u.val 0 := fun u =>
    (ha_self u).1.trans (ha_self u).2
  have ha_bd : ∀ u : Fin n, aList.getD u.val 0 ≤ keyMax := fun u =>
    (ha_self u).1.trans (hh_bd u)
  have hb_bd : ∀ u : Fin n, bList.getD u.val 0 ≤ keyMax := fun u => by
    rcases hb_mem u with heq | ⟨v, _, heq⟩
    · rw [heq]; exact hh_bd u
    · rw [heq]; exact hh_bd v
  set hS := radixSort keyMax ((List.range n).map (degEntWord (n, hList)))
  set aS := radixSort keyMax ((List.range n).map (degEntWord (n, aList)))
  set bS := radixSort keyMax ((List.range n).map (degEntWord (n, bList)))
  have hsw := degSweepLoop_spec n r keyMax h2r hList aList bList ha_le_b hh_bd ha_bd hb_bd
  have hhS_sp := degRadixSort_spec n keyMax hList hh_bd
  obtain ⟨permH, hpermH_fst, hmonoH⟩ := hhS_sp.2.1
  set swFin := Countdown.output degSweepRem degSweepFlag degSweepStep
    ((3 * n, r, 0, 0, 0, n, 0, r, n), (hS, aS, bS))
  have hres_fst : res.1 = (swFin.1.2.2.2.2.1, degMin swFin.1.2.2.2.2.2.1 n) := rfl
  have hres_snd : res.2 =
      (List.range n).map (degPartWord ((n, swFin.1.2.2.2.2.2.2.1), (hList, aList, bList))) := rfl
  refine ⟨hsw.1, ?_, ?_⟩
  · -- Soundness when `found = 1`.
    intro hf1
    obtain ⟨i₀, hi₀r, hi₀ub, hlt0, hth_eq, hcard_eq⟩ := hsw.2.1 hf1
    set t := swFin.1.2.2.2.2.2.2.1
    have hpart_at : ∀ v : Fin n, res.2.getD v.val (0, 0) =
        degPartWord ((n, t), (hList, aList, bList)) v.val := by
      intro v
      rw [hres_snd, List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    have hlen_p : res.2.length = n := by rw [hres_snd]; simp
    have h01 : ∀ v : Fin n,
        res.2.getD v.val (0, 0) = (0, 1) ∨ res.2.getD v.val (0, 0) = (1, 0) ∨
        res.2.getD v.val (0, 0) = (0, 0) := by
      intro v; rw [hpart_at v]; unfold degPartWord; dsimp only; split_ifs <;> simp
    -- Characterize `A`, `B`, `S`.
    have hS_eq : J.sepSet res.2 = Finset.univ.filter fun u : Fin n =>
        aList.getD u.val 0 ≤ t ∧ t < bList.getD u.val 0 := by
      ext u
      simp only [DegreeRoundData.sepSet, Finset.mem_filter, Finset.mem_univ, true_and, hpart_at u]
      unfold degPartWord; dsimp only
      by_cases h1 : aList.getD u.val 0 ≤ t ∧ t < bList.getD u.val 0
      · rw [if_pos h1]; exact iff_of_true rfl h1
      · rw [if_neg h1]
        by_cases h2 : hList.getD u.val 0 ≤ t
        · rw [if_pos h2]; exact iff_of_false (by decide) h1
        · rw [if_neg h2]; exact iff_of_false (by decide) h1
    have hA_sub : J.leftSet res.2 ⊆ Finset.univ.filter fun u : Fin n => hList.getD u.val 0 ≤ t := by
      intro u hu
      simp only [DegreeRoundData.leftSet, Finset.mem_filter, Finset.mem_univ, true_and, hpart_at u] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold degPartWord at hu; dsimp only at hu
      by_cases h1 : aList.getD u.val 0 ≤ t ∧ t < bList.getD u.val 0
      · rw [if_pos h1] at hu; exact False.elim (by cases hu)
      · rw [if_neg h1] at hu
        by_cases h2 : hList.getD u.val 0 ≤ t
        · exact h2
        · rw [if_neg h2] at hu; exact False.elim (by cases hu)
    have hB_sub : J.rightSet res.2 ⊆ Finset.univ.filter fun u : Fin n => t < hList.getD u.val 0 := by
      intro u hu
      simp only [DegreeRoundData.rightSet, Finset.mem_filter, Finset.mem_univ, true_and, hpart_at u] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold degPartWord at hu; dsimp only at hu
      by_cases h1 : aList.getD u.val 0 ≤ t ∧ t < bList.getD u.val 0
      · rw [if_pos h1] at hu; exact False.elim (by cases hu)
      · rw [if_neg h1] at hu
        by_cases h2 : hList.getD u.val 0 ≤ t
        · rw [if_pos h2] at hu; exact False.elim (by cases hu)
        · omega
    -- Zero `Γ`-edges between `A` and `B`.
    have hsep : ∀ u ∈ J.leftSet res.2, ∀ v ∈ J.rightSet res.2, ¬ Γ.Adj u v := by
      intro u hu v hv hadj
      simp only [DegreeRoundData.leftSet, DegreeRoundData.rightSet, Finset.mem_filter,
        Finset.mem_univ, true_and, hpart_at] at hu hv
      unfold degPartWord at hu hv; dsimp only at hu hv
      have hu_notS : ¬ (aList.getD u.val 0 ≤ t ∧ t < bList.getD u.val 0) := by
        intro h1; rw [if_pos h1] at hu; cases hu
      rw [if_neg hu_notS] at hu
      have hu_h : hList.getD u.val 0 ≤ t := by
        by_contra h2; rw [if_neg h2] at hu; cases hu
      have hv_notS : ¬ (aList.getD v.val 0 ≤ t ∧ t < bList.getD v.val 0) := by
        intro h1; rw [if_pos h1] at hv; cases hv
      rw [if_neg hv_notS] at hv
      have hv_h : t < hList.getD v.val 0 := by
        by_contra h2; push Not at h2; rw [if_pos h2] at hv; cases hv
      have hu_b : bList.getD u.val 0 ≤ t := by
        have := (ha_self u).1; omega
      have hv_a : t < aList.getD v.val 0 := by
        have := (ha_self v).2; omega
      rcases lowerNeighbors_dichotomy Γ J.ellReal hadj with hvu | huv
      · have := (ha_low u v hvu).2; omega
      · have := (ha_low v u huv).1; omega
    -- Exact cardinality of `{u | hList[u] ≤ t}` = `i₀ + 1`.
    have hle_t_card : (Finset.univ.filter fun u : Fin n => hList.getD u.val 0 ≤ t).card = i₀ + 1 := by
      symm
      refine hhS_sp.2.2 (i₀ + 1) t (by omega) ?_ ?_
      · intro idx hidx
        rw [hth_eq, hpermH_fst ⟨idx, by omega⟩, hpermH_fst ⟨i₀, by omega⟩]
        exact hmonoH ⟨idx, by omega⟩ ⟨i₀, by omega⟩ (show idx ≤ i₀ by omega)
      · intro _
        rwa [hth_eq]
    have hgt_t_card : (Finset.univ.filter fun u : Fin n => t < hList.getD u.val 0).card = n - (i₀ + 1) := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun u : Fin n => hList.getD u.val 0 ≤ t)
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      have hnot : (Finset.univ.filter fun u : Fin n => ¬ hList.getD u.val 0 ≤ t) =
          Finset.univ.filter fun u : Fin n => t < hList.getD u.val 0 := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hnot, hle_t_card] at htot; omega
    have hA_le_nat : (J.leftSet res.2).card ≤ n - (r + 1) := by
      have h1 := Finset.card_le_card hA_sub
      rw [hle_t_card] at h1; omega
    have hB_le_nat : (J.rightSet res.2).card ≤ n - (r + 1) := by
      have h1 := Finset.card_le_card hB_sub
      rw [hgt_t_card] at h1; omega
    have hbal_rhs : ((n - (r + 1) : ℕ) : ℝ) ≤ (1 - 1 / (65536 * J.core.kappaReal)) * (n : ℝ) := by
      rw [Nat.cast_sub (by omega : r + 1 ≤ n), Nat.cast_add, Nat.cast_one]
      have hrew : (1 - 1 / (65536 * J.core.kappaReal)) * (n : ℝ) =
          (n : ℝ) - (n : ℝ) / (65536 * J.core.kappaReal) := by ring
      rw [hrew]; linarith only [hr_succ_gt]
    have hA_bal : ((J.leftSet res.2).card : ℝ) ≤ (1 - 1 / (65536 * J.core.kappaReal)) * (n : ℝ) :=
      (Nat.cast_le.mpr hA_le_nat).trans hbal_rhs
    have hB_bal : ((J.rightSet res.2).card : ℝ) ≤ (1 - 1 / (65536 * J.core.kappaReal)) * (n : ℝ) :=
      (Nat.cast_le.mpr hB_le_nat).trans hbal_rhs
    have hScard : (J.sepSet res.2).card = res.1.2 := by
      rw [hres_fst]; dsimp only
      dsimp only at hcard_eq
      rw [hS_eq, ← hcard_eq, degMin_eq, Nat.min_eq_left]
      rw [hcard_eq]
      exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
    exact ⟨hlen_p, h01, hsep, hA_bal, hB_bal, hScard⟩
  · -- Good-`ξ` optimality!
    rintro ⟨hQ, hR4, hC⟩
    set π := J.core.d.toMeasure hJ.core_valid.d_valid
    set f := normalizeEmbed π J.core.toEmbedding
    set hR : Fin n → ℝ := fun v => roundRadDot ξ (f v)
    set scale : ℝ := 1 / (Real.sqrt (normSq π J.core.toEmbedding) * (J.core.embedDen : ℝ))
    have hscale_pos : 0 < scale :=
      div_pos zero_lt_one (mul_pos (Real.sqrt_pos.mpr hJ.core_valid.nonzero)
        (by exact_mod_cast hJ.core_valid.embedDen_pos))
    have hR_eq : ∀ v : Fin n, hR v = scale * ((hList.getD v.val 0 : ℝ) - (k : ℝ) * (eMax : ℝ)) := by
      intro v; rw [hlin.2.1 v]; exact hlin.2.2.2 v
    have hR_le_iff : ∀ u v : Fin n, hList.getD u.val 0 ≤ hList.getD v.val 0 ↔ hR u ≤ hR v := by
      intro u v
      rw [hR_eq u, hR_eq v, mul_le_mul_iff_right₀ hscale_pos]
      constructor
      · intro h; have : (hList.getD u.val 0 : ℝ) ≤ (hList.getD v.val 0 : ℝ) := Nat.cast_le.mpr h; linarith
      · intro h
        exact Nat.cast_le.mp (show (hList.getD u.val 0 : ℝ) ≤ (hList.getD v.val 0 : ℝ) by linarith)
    have hR_lt_iff : ∀ u v : Fin n, hList.getD u.val 0 < hList.getD v.val 0 ↔ hR u < hR v := by
      intro u v
      rw [hR_eq u, hR_eq v, mul_lt_mul_iff_right₀ hscale_pos]
      constructor
      · intro h; have : (hList.getD u.val 0 : ℝ) < (hList.getD v.val 0 : ℝ) := Nat.cast_lt.mpr h; linarith
      · intro h
        exact Nat.cast_lt.mp (show (hList.getD u.val 0 : ℝ) < (hList.getD v.val 0 : ℝ) by linarith)
    have hcent : ∑ v : Fin n, hR v = 0 := by
      have hf_cent : IsCentred π f := isCentred_normalizeEmbed π hJ.core_valid.isCentred
      have h1 : ∑ v : Fin n, π v * hR v = 0 := by
        unfold hR roundRadDot
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : ∑ v : Fin n, π v * (roundRadSign (ξ j) * f v j) =
            roundRadSign (ξ j) * ∑ v : Fin n, π v * f v j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        rw [this, hf_cent j, mul_zero]
      have h2 : ∑ v : Fin n, π v * hR v = (1 / (n : ℝ)) * ∑ v : Fin n, hR v := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by rw [hJ.pi_unif v]
      rw [h2] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by positivity)
    have hmonoR : ∀ i j : Fin n, i ≤ j → hR (permH i) ≤ hR (permH j) := fun i j hij =>
      (hR_le_iff (permH i) (permH j)).mp (hmonoH i j hij)
    have hgap := quantile_gap_ge_quarter hn2 hR hκ1 hcent hQ hR4 hr_le
      (by omega : r < n) (by omega : n - 1 - r < n) permH hmonoR
    obtain ⟨i₀, hi₀r, hi₀ub, hltR, hcardR⟩ :=
      exists_good_sweep_index Γ J.ellReal hR permH hmonoR h2r hgap
    -- Match `aList[u]`, `bList[u]` with `lowerIntervalMin`, `lowerIntervalMax`!
    have ha_eq_min : ∀ u : Fin n,
        scale * ((aList.getD u.val 0 : ℝ) - (k : ℝ) * (eMax : ℝ)) =
        lowerIntervalMin Γ J.ellReal hR u := by
      intro u
      apply le_antisymm
      · unfold lowerIntervalMin
        refine Finset.le_inf' _ _ fun v hv => ?_
        rw [hR_eq v, mul_le_mul_iff_right₀ hscale_pos]
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · have : (aList.getD v.val 0 : ℝ) ≤ (hList.getD v.val 0 : ℝ) :=
            Nat.cast_le.mpr (ha_self v).1
          linarith
        · have : (aList.getD u.val 0 : ℝ) ≤ (hList.getD v.val 0 : ℝ) :=
            Nat.cast_le.mpr (ha_low u v hv').1
          linarith
      · unfold lowerIntervalMin
        rcases ha_mem u with heq | ⟨v, hv, heq⟩
        · rw [heq, ← hR_eq u]
          exact Finset.inf'_le hR (Finset.mem_insert_self u _)
        · rw [heq, ← hR_eq v]
          exact Finset.inf'_le hR (Finset.mem_insert_of_mem hv)
    have hb_eq_max : ∀ u : Fin n,
        scale * ((bList.getD u.val 0 : ℝ) - (k : ℝ) * (eMax : ℝ)) =
        lowerIntervalMax Γ J.ellReal hR u := by
      intro u
      apply le_antisymm
      · unfold lowerIntervalMax
        rcases hb_mem u with heq | ⟨v, hv, heq⟩
        · rw [heq, ← hR_eq u]
          exact Finset.le_sup' hR (Finset.mem_insert_self u _)
        · rw [heq, ← hR_eq v]
          exact Finset.le_sup' hR (Finset.mem_insert_of_mem hv)
      · unfold lowerIntervalMax
        refine Finset.sup'_le _ _ fun v hv => ?_
        rw [hR_eq v, mul_le_mul_iff_right₀ hscale_pos]
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · have : (hList.getD v.val 0 : ℝ) ≤ (bList.getD v.val 0 : ℝ) :=
            Nat.cast_le.mpr (ha_self v).2
          linarith
        · have : (hList.getD v.val 0 : ℝ) ≤ (bList.getD u.val 0 : ℝ) :=
            Nat.cast_le.mpr (ha_low u v hv').2
          linarith
    have hlt_int : (hS.getD i₀ (0, (0, 0))).1 < (hS.getD (i₀ + 1) (0, (0, 0))).1 := by
      rw [hpermH_fst ⟨i₀, by omega⟩, hpermH_fst ⟨i₀ + 1, by omega⟩]
      exact (hR_lt_iff _ _).mpr hltR
    have hopt_i₀ := hsw.2.2 i₀ hi₀r (by omega) hlt_int
    have hsep_eq :
        (Finset.univ.filter fun u : Fin n =>
          aList.getD u.val 0 ≤ (hS.getD i₀ (0, (0, 0))).1 ∧
          (hS.getD i₀ (0, (0, 0))).1 < bList.getD u.val 0) =
        (Finset.univ.filter fun u : Fin n =>
          lowerIntervalMin Γ J.ellReal hR u ≤ hR (permH ⟨i₀, by omega⟩) ∧
          hR (permH ⟨i₀, by omega⟩) < lowerIntervalMax Γ J.ellReal hR u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hpermH_fst ⟨i₀, by omega⟩, ← ha_eq_min u, ← hb_eq_max u, hR_eq (permH ⟨i₀, by omega⟩),
          mul_le_mul_iff_right₀ hscale_pos, mul_lt_mul_iff_right₀ hscale_pos]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : (aList.getD u.val 0 : ℝ) ≤ (hList.getD (permH ⟨i₀, by omega⟩).val 0 : ℝ) :=
          Nat.cast_le.mpr h1
        have h2' : (hList.getD (permH ⟨i₀, by omega⟩).val 0 : ℝ) < (bList.getD u.val 0 : ℝ) :=
          Nat.cast_lt.mpr h2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.cast_le.mp (show (aList.getD u.val 0 : ℝ) ≤
            (hList.getD (permH ⟨i₀, by omega⟩).val 0 : ℝ) by linarith),
          Nat.cast_lt.mp (show (hList.getD (permH ⟨i₀, by omega⟩).val 0 : ℝ) <
            (bList.getD u.val 0 : ℝ) by linarith)⟩
    refine ⟨hopt_i₀.1, ?_⟩
    have hres_card : res.1.2 ≤ swFin.1.2.2.2.2.2.1 := by
      rw [hres_fst]; dsimp only; rw [degMin_eq]; exact min_le_left _ _
    have hcard_le : (res.1.2 : ℝ) ≤
        ((Finset.univ.filter fun u : Fin n =>
          lowerIntervalMin Γ J.ellReal hR u ≤ hR (permH ⟨i₀, by omega⟩) ∧
          hR (permH ⟨i₀, by omega⟩) < lowerIntervalMax Γ J.ellReal hR u).card : ℝ) := by
      rw [← hsep_eq]
      exact_mod_cast hres_card.trans hopt_i₀.2
    exact hcard_le.trans (hcardR.trans hC)

/-! ### 3.3 Independent-Trial Amplification and Monte Carlo Risk Bound -/

/-- Elementary exponential bound: `(63 / 64) ^ (64 * (a + 1) * (clog 2 R + 1)) ≤ 1 / R ^ a`. -/
private theorem degAmp_pow_le (a R : ℕ) (hR : 1 ≤ R) :
    ((63 / 64 : ℝ)) ^ (64 * (a + 1) * (Nat.clog 2 R + 1)) ≤ 1 / (R : ℝ) ^ a := by
  have h63_le : (63 / 64 : ℝ) ≤ Real.exp (-1 / 64) := by
    have h := Real.add_one_le_exp (-1 / 64 : ℝ)
    linarith
  have h64 : ((63 / 64 : ℝ)) ^ 64 ≤ (1 / 2 : ℝ) := by
    calc ((63 / 64 : ℝ)) ^ 64
        ≤ (Real.exp (-1 / 64)) ^ 64 := pow_le_pow_left₀ (by norm_num) h63_le 64
      _ = Real.exp (64 * (-1 / 64 : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp (-1) := by norm_num
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ 1 / 2 := by
          rw [one_div]
          refine inv_anti₀ (by norm_num) ?_
          have h := Real.add_one_le_exp (1 : ℝ)
          linarith
  set T := 64 * (a + 1) * (Nat.clog 2 R + 1)
  have hstep1 : ((63 / 64 : ℝ)) ^ T ≤ (1 / 2 : ℝ) ^ ((a + 1) * (Nat.clog 2 R + 1)) := by
    have hrew : T = 64 * ((a + 1) * (Nat.clog 2 R + 1)) := by dsimp only [T]; ring
    rw [hrew, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h64 _
  have hexp_ge : a * Nat.clog 2 R ≤ (a + 1) * (Nat.clog 2 R + 1) := by
    calc a * Nat.clog 2 R ≤ (a + 1) * Nat.clog 2 R := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (a + 1) * (Nat.clog 2 R + 1) := Nat.mul_le_mul_left _ (by omega)
  have hstep2 : (1 / 2 : ℝ) ^ ((a + 1) * (Nat.clog 2 R + 1)) ≤ (1 / 2 : ℝ) ^ (a * Nat.clog 2 R) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_ge
  have hR_le : (R : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 R := by
    exact_mod_cast Nat.le_pow_clog (by decide) R
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hstep3 : (1 / 2 : ℝ) ^ (a * Nat.clog 2 R) ≤ 1 / (R : ℝ) ^ a := by
    rw [mul_comm, pow_mul, one_div_pow, one_div_pow]
    have h1 : (R : ℝ) ^ a ≤ ((2 : ℝ) ^ Nat.clog 2 R) ^ a :=
      pow_le_pow_left₀ (le_of_lt hR_pos) hR_le a
    exact one_div_le_one_div_of_le (pow_pos hR_pos a) h1
  exact hstep1.trans (hstep2.trans hstep3)

open Classical in
private theorem degTapeFraction_eq_bool_card (N : ℕ) (P : List Bool → Prop) :
    (tapeFraction N P : ℝ) =
      ((Finset.univ.filter fun f : Fin N → Bool => P (List.ofFn f)).card : ℝ) / (2 : ℝ) ^ N := by
  unfold tapeFraction
  push_cast
  congr 1
  norm_cast
  refine Finset.card_bij (fun (f : Fin N → Fin 2) _ => fun i => finTwoEquiv (f i)) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    rw [List.map_ofFn] at hf
    exact hf
  · intro f₁ _ f₂ _ h
    funext i
    exact finTwoEquiv.injective (congrFun h i)
  · intro g hg
    refine ⟨fun i => finTwoEquiv.symm (g i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [List.map_ofFn]
      have heq : (finTwoEquiv ∘ fun i => finTwoEquiv.symm (g i)) = g := by
        funext i; exact finTwoEquiv.apply_symm_apply (g i)
      rwa [heq]
    · funext i; exact finTwoEquiv.apply_symm_apply (g i)

open Classical in
/-- Independent disjoint-slice probability amplification: if a single `k`-bit predicate
`badSlice` holds on at most a `p`-fraction of `Fin k → Bool`, then the event that `badSlice`
holds on all `T` disjoint `k`-bit blocks of an `N`-bit tape (`T * k ≤ N`) has `tapeFraction`
at most `p ^ T`. -/
private theorem degTapeFraction_disjoint_blocks {k T N : ℕ} (hN : T * k ≤ N)
    (badSlice : (Fin k → Bool) → Prop) {p : ℝ}
    (hp : ((Finset.univ.filter fun ξ : Fin k → Bool => badSlice ξ).card : ℝ) / (2 : ℝ) ^ k ≤ p) :
    let badAll : List Bool → Prop :=
      fun bs => ∀ t : Fin T, badSlice (fun j : Fin k => bs.getD (t.val * k + j.val) false)
    (tapeFraction N badAll : ℝ) ≤ p ^ T := by
  intro badAll
  set B := Finset.univ.filter fun ξ : Fin k → Bool => badSlice ξ
  have hp_nn : 0 ≤ p :=
    le_trans (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) k)) hp
  -- Bijection `(Fin N → Bool) ≃ (Fin T → Fin k → Bool) × (Fin (N - T * k) → Bool)`.
  let toProd : (Fin N → Bool) → (Fin T → Fin k → Bool) × (Fin (N - T * k) → Bool) :=
    fun f =>
      (fun t j => f ⟨t.val * k + j.val, by
        have h1 : t.val * k + j.val < (t.val + 1) * k := by
          have : (t.val + 1) * k = t.val * k + k := by ring
          omega
        have h2 : (t.val + 1) * k ≤ T * k := Nat.mul_le_mul_right k t.isLt
        omega⟩,
       fun r => f ⟨T * k + r.val, by omega⟩)
  let ofProd : (Fin T → Fin k → Bool) × (Fin (N - T * k) → Bool) → (Fin N → Bool) :=
    fun q idx =>
      if h : idx.val < T * k then
        have hk_pos : 0 < k := by
          by_contra h0; push Not at h0
          have : k = 0 := by omega
          rw [this, Nat.mul_zero] at h; omega
        q.1 ⟨idx.val / k, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
            ⟨idx.val % k, Nat.mod_lt _ hk_pos⟩
      else
        q.2 ⟨idx.val - T * k, by omega⟩
  have hleft : Function.LeftInverse ofProd toProd := by
    intro f; funext idx
    dsimp only [ofProd, toProd]
    split_ifs with h
    · congr 1; apply Fin.ext; dsimp only
      have := Nat.div_add_mod idx.val k
      rw [Nat.mul_comm]; omega
    · congr 1; apply Fin.ext; dsimp only; omega
  have hright : Function.RightInverse ofProd toProd := by
    intro ⟨g, r⟩
    ext t j
    · dsimp only [toProd, ofProd]
      have hk_pos : 0 < k := Nat.pos_of_ne_zero (by intro h0; exact Fin.elim0 (h0 ▸ j))
      have hlt : t.val * k + j.val < T * k := by
        calc t.val * k + j.val < t.val * k + k := by omega
          _ = (t.val + 1) * k := by ring
          _ ≤ T * k := Nat.mul_le_mul_right k t.isLt
      rw [dif_pos hlt]
      have hdiv : (t.val * k + j.val) / k = t.val := by
        rw [Nat.mul_comm t.val k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (t.val * k + j.val) % k = j.val := by
        rw [Nat.mul_comm t.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      congr 1 <;> exact Fin.ext (by assumption)
    · dsimp only [toProd, ofProd]
      rw [dif_neg (by omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
  let eqv : (Fin N → Bool) ≃ (Fin T → Fin k → Bool) × (Fin (N - T * k) → Bool) :=
    ⟨toProd, ofProd, hleft, hright⟩
  have hbad_iff : ∀ f : Fin N → Bool,
      badAll (List.ofFn f) ↔ ∀ t : Fin T, (eqv f).1 t ∈ B := by
    intro f
    simp only [badAll, B, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun t => ?_
    have hfun : (fun j : Fin k => (List.ofFn f).getD (t.val * k + j.val) false) = (eqv f).1 t := by
      funext j
      have hlt : t.val * k + j.val < N := by
        have h1 : (t.val + 1) * k = t.val * k + k := by ring
        have h2 : (t.val + 1) * k ≤ T * k := Nat.mul_le_mul_right k t.isLt
        omega
      rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn]
      rfl
    rw [hfun]
  have hcard_eq :
      (Finset.univ.filter fun f : Fin N → Bool => badAll (List.ofFn f)).card =
      B.card ^ T * 2 ^ (N - T * k) := by
    have hbij :
        (Finset.univ.filter fun f : Fin N → Bool => badAll (List.ofFn f)).card =
        ((Fintype.piFinset fun _ : Fin T => B) ×ˢ
          (Finset.univ : Finset (Fin (N - T * k) → Bool))).card := by
      refine Finset.card_bij (fun f _ => eqv f) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        rw [Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨(hbad_iff f).mp hf, Finset.mem_univ _⟩
      · intro f₁ _ f₂ _ h; exact eqv.injective h
      · intro q hq
        rw [Finset.mem_product, Fintype.mem_piFinset] at hq
        refine ⟨eqv.symm q, ?_, eqv.apply_symm_apply q⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hbad_iff, eqv.apply_symm_apply]
        exact hq.1
    rw [hbij, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [degTapeFraction_eq_bool_card N badAll]
  have hgoal : (((B.card ^ T * 2 ^ (N - T * k) : ℕ) : ℝ)) / (2 : ℝ) ^ N ≤ p ^ T := by
    push_cast
    have h2N : (2 : ℝ) ^ N = ((2 : ℝ) ^ k) ^ T * (2 : ℝ) ^ (N - T * k) := by
      rw [← pow_mul, mul_comm k T, ← pow_add, Nat.add_sub_of_le hN]
    rw [h2N, mul_div_mul_right _ _ (by positivity), ← div_pow]
    exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by positivity)) hp T
  have hcard_same :
      ((Finset.univ.filter fun f : Fin N → Bool => badAll (List.ofFn f)).card : ℝ) =
      ((B.card ^ T * 2 ^ (N - T * k) : ℕ) : ℝ) := by
    norm_cast
  calc _ = (((B.card ^ T * 2 ^ (N - T * k) : ℕ) : ℝ)) / (2 : ℝ) ^ N := by
        congr 1; norm_cast; convert hcard_eq
    _ ≤ p ^ T := hgoal

/-- Binary output flag invariant of `degRoundCoreFn`. -/
private theorem degRoundCore_binary_flag (a : ℕ) (p : DegreeRoundFlat × List ℕ) :
    (degRoundCoreFn a p).1 = 0 ∨ (degRoundCoreFn a p).1 = 1 := by
  have hinv : ∀ (t : ℕ) (s : DegLoopState),
      (s.2.1.1.1 = 0 ∨ s.2.1.1.1 = 1) →
      (Countdown.run degLoopFlag degTrialStep t s).2.1.1.1 = 0 ∨
      (Countdown.run degLoopFlag degTrialStep t s).2.1.1.1 = 1 := by
    intro t
    induction t with
    | zero => intro s hs; exact hs
    | succ t ih =>
      intro s hs
      rw [Countdown.run, degLoopFlag, if_pos rfl]
      apply ih
      unfold degTrialStep degBestUpdate; dsimp only
      split_ifs
      · exact Or.inr rfl
      · exact hs
  unfold degRoundCoreFn degCorePostFn Countdown.output degLoopRem
  exact hinv _ _ (Or.inl rfl)

/-- **Monte Carlo Risk Bound (`degRoundCore_risk_bound`)**:
with `N ≥ 64 * (a + 1) * (J.core.k + 1) * (Nat.clog 2 J.R + 1)` random tape bits,
`degRoundCoreFn a` fails with probability at most `1 / J.R ^ a`, and on every good tape
outputs `y.1 = 1` together with a balanced degree-sensitive vertex separator satisfying
`J.AcceptsDegreeSep Γ y.2.2.1`. -/
theorem degRoundCore_risk_bound (a : ℕ) (J : DegreeRoundData)
    {Γ : SimpleGraph (Fin J.core.d.n)} (hJ : J.Valid Γ) (N : ℕ)
    (hN : 64 * (a + 1) * (J.core.k + 1) * (Nat.clog 2 J.R + 1) ≤ N) :
    ∃ bad : List Bool → Prop,
      (tapeFraction N bad : ℝ) ≤ 1 / (J.R : ℝ) ^ a ∧
      ∀ bs : List Bool, bs.length = N → ¬ bad bs →
        let y := degRoundCoreFn a (J.toFlat, bs.map fun b => if b then 1 else 0)
        y.1 = 1 ∧ J.AcceptsDegreeSep Γ y.2.2.1 := by
  classical
  let n := J.core.d.n
  let m := J.core.d.m
  let k := J.core.k
  set π := J.core.d.toMeasure hJ.core_valid.d_valid
  set f := normalizeEmbed π J.core.toEmbedding
  set T := 64 * (a + 1) * (Nat.clog 2 J.R + 1)
  have hT_k : T * k ≤ N := by
    have h1 : T * k ≤ 64 * (a + 1) * (k + 1) * (Nat.clog 2 J.R + 1) := by
      calc T * k = 64 * (a + 1) * k * (Nat.clog 2 J.R + 1) := by dsimp only [T]; ring
        _ ≤ 64 * (a + 1) * (k + 1) * (Nat.clog 2 J.R + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    exact h1.trans hN
  -- Good single-trial Rademacher event from `degreeSign_goodXi_prob`.
  let goodXi : (Fin k → Bool) → Prop := fun ξ =>
    (3 / 8 : ℝ) ≤ (∑ v : Fin n, (roundRadDot ξ (f v)) ^ 2) / (n : ℝ) ∧
    (∑ v : Fin n, (roundRadDot ξ (f v)) ^ 4) / (n : ℝ) ≤ 256 * J.core.kappaReal ∧
    (∑ u : Fin n, min (1 : ℝ) (4 * (lowerIntervalMax Γ J.ellReal (fun v => roundRadDot ξ (f v)) u -
      lowerIntervalMin Γ J.ellReal (fun v => roundRadDot ξ (f v)) u))) ≤
      1536 * degreeSepPotential Γ J.ellReal
  have hf_cent : IsCentred π f := isCentred_normalizeEmbed π hJ.core_valid.isCentred
  have hf_norm : normSq π f = 1 := normSq_normalizeEmbed π hJ.core_valid.nonzero
  have hf_bal : ∀ v : Fin n, vecNormSq (f v) ≤ J.core.kappaReal := fun v => by
    rw [vecNormSq_normalizeEmbed π hJ.core_valid.nonzero v]
    exact hJ.core_valid.balanced v
  have hgood_prob : (1 / 64 : ℝ) ≤
      ((Finset.univ.filter fun ξ : Fin k → Bool => goodXi ξ).card : ℝ) / (2 : ℝ) ^ k := by
    have hgp := degreeSign_goodXi_prob Γ π hJ.core_valid.kappaReal_ge_one
      (f := f) (by rw [hf_norm]; norm_num) (by rw [hf_norm]) hf_bal
      J.ellReal_nonneg hJ.ell_lip
    dsimp only at hgp
    have hfilt_eq :
        (Finset.univ.filter fun ξ : Fin k → Bool =>
          (3 / 8 : ℝ) ≤ ∑ v : Fin n, π v * (roundRadDot ξ (f v)) ^ 2 ∧
          ∑ v : Fin n, π v * (roundRadDot ξ (f v)) ^ 4 ≤ 256 * J.core.kappaReal ∧
          ∑ u : Fin n, min (1 : ℝ) (4 * (lowerIntervalMax Γ J.ellReal (fun v => roundRadDot ξ (f v)) u -
            lowerIntervalMin Γ J.ellReal (fun v => roundRadDot ξ (f v)) u)) ≤
            1536 * degreeSepPotential Γ J.ellReal) =
        (Finset.univ.filter fun ξ : Fin k → Bool => goodXi ξ) := by
      ext ξ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodXi]
      have hQ_eq : ∑ v : Fin n, π v * (roundRadDot ξ (f v)) ^ 2 =
          (∑ v : Fin n, (roundRadDot ξ (f v)) ^ 2) / (n : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hJ.pi_unif v]; ring
      have hR4_eq : ∑ v : Fin n, π v * (roundRadDot ξ (f v)) ^ 4 =
          (∑ v : Fin n, (roundRadDot ξ (f v)) ^ 4) / (n : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hJ.pi_unif v]; ring
      rw [hQ_eq, hR4_eq]
    rwa [hfilt_eq] at hgp
  have hbad_prob :
      ((Finset.univ.filter fun ξ : Fin k → Bool => ¬ goodXi ξ).card : ℝ) / (2 : ℝ) ^ k ≤
        63 / 64 := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k → Bool))) (p := goodXi)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcomp
    have hcomp_r :
        ((Finset.univ.filter goodXi).card : ℝ) +
        ((Finset.univ.filter fun ξ => ¬ goodXi ξ).card : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast hcomp
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [div_le_iff₀ h2k]
    have hg := (le_div_iff₀ h2k).mp hgood_prob
    linarith
  let badAll : List Bool → Prop :=
    fun bs => ∀ t : Fin T, ¬ goodXi (fun j : Fin k => bs.getD (t.val * k + j.val) false)
  refine ⟨badAll, ?_, ?_⟩
  · have hamp := degTapeFraction_disjoint_blocks hT_k (fun ξ => ¬ goodXi ξ) (by convert hbad_prob)
    exact hamp.trans (degAmp_pow_le a J.R (by have := hJ.R_ge_128; omega))
  · intro bs hbs hnb
    -- Not all `T` blocks are bad, so some `t₀ : Fin T` has `goodXi`!
    dsimp only [badAll] at hnb
    push Not at hnb
    obtain ⟨t₀, ht₀_good⟩ := hnb
    set xs : List ℕ := bs.map fun b => if b then 1 else 0
    set eMax := J.core.embedMax
    set keyMax := 2 * k * eMax
    set cap := 2 * k * eMax + 2
    set r := (n * J.core.kapDen) / (65536 * J.core.kapNum)
    set env : DegEnv :=
      ((n, m, k, eMax, keyMax, cap, r, T),
       (J.core.toFlat.2.1, J.core.toFlat.2.2.1, J.core.embedPosFlat, J.core.embedNegFlat,
        List.ofFn J.ellNum, xs))
    have hprep_eq : degCorePrepFn a (J.toFlat, xs) =
        ((T, 0), ((0, n), (List.range n).map (degZeroPairWord n)), env) := by
      dsimp only [degCorePrepFn, DegreeRoundData.toFlat, RoundCoreData.toFlat, env, T,
        eMax, keyMax, cap, r, n, m, k]
      rw [degEMax_fold_eq J, degEllMax_fold_eq J]
      have hpad : 128 + 2 * (2 + J.core.d.n + J.core.d.m + J.core.d.U) + 2 * J.core.k +
          J.core.embedDen + J.core.kapNum + J.core.kapDen + J.core.deltaNum + J.core.deltaDen +
          J.core.embedMax + J.ellMax + J.ellDen = J.R := by
        unfold DegreeRoundData.R RoundCoreData.R DirectedCutData.R; rfl
      rw [hpad]
    -- Outer loop invariant: soundness of `best` + monotonicity on every trial `t < tIdx`.
    let ValidBest (best : DegBestPart) : Prop :=
      best.1.1 = 1 →
        let A := J.leftSet best.2; let B := J.rightSet best.2; let S := J.sepSet best.2
        best.2.length = n ∧
        (∀ v : Fin n, best.2.getD v.val (0, 0) = (0, 1) ∨ best.2.getD v.val (0, 0) = (1, 0) ∨
          best.2.getD v.val (0, 0) = (0, 0)) ∧
        (∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v) ∧
        (A.card : ℝ) ≤ (1 - 1 / (65536 * J.core.kappaReal)) * (n : ℝ) ∧
        (B.card : ℝ) ≤ (1 - 1 / (65536 * J.core.kappaReal)) * (n : ℝ) ∧
        S.card = best.1.2
    have hloop_inv : ∀ (rem tIdx : ℕ) (best : DegBestPart),
        tIdx + rem = T →
        (best.1.1 = 0 ∨ best.1.1 = 1) →
        ValidBest best →
        (t₀.val < tIdx → best.1.1 = 1 ∧ (best.1.2 : ℝ) ≤ 1536 * degreeSepPotential Γ J.ellReal) →
        let fin := Countdown.run degLoopFlag degTrialStep rem ((rem, tIdx), best, env)
        ValidBest fin.2.1 ∧ fin.2.1.1.1 = 1 ∧
          (fin.2.1.1.2 : ℝ) ≤ 1536 * degreeSepPotential Γ J.ellReal := by
      intro rem
      induction rem with
      | zero =>
        intro tIdx best hsum _ hval hopt
        simp only [Countdown.run]
        have ht₀_lt : t₀.val < tIdx := by omega
        exact ⟨hval, hopt ht₀_lt⟩
      | succ rem ih =>
        intro tIdx best hsum h01 hval hopt
        dsimp only
        rw [Countdown.run, degLoopFlag, if_pos rfl]
        unfold degTrialStep; dsimp only
        rw [(degSingleTrial_out_bounds (tIdx, env)).2.2.2, Nat.add_sub_cancel]
        set cand := (degSingleTrialFn (tIdx, env)).1
        have hcand_sp := degSingleTrial_sound_and_opt J hJ xs tIdx T
        have hbest'_01 : (degBestUpdate best cand).1.1 = 0 ∨ (degBestUpdate best cand).1.1 = 1 := by
          unfold degBestUpdate; split_ifs
          · exact Or.inr rfl
          · exact h01
        have hbest'_val : ValidBest (degBestUpdate best cand) := by
          unfold degBestUpdate; split_ifs with hupd
          · intro _; exact hcand_sp.2.1 hupd.1
          · exact hval
        have hbest'_opt : t₀.val < tIdx + 1 →
            (degBestUpdate best cand).1.1 = 1 ∧
            ((degBestUpdate best cand).1.2 : ℝ) ≤ 1536 * degreeSepPotential Γ J.ellReal := by
          intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hprev | heq
          · obtain ⟨hb1, hbc⟩ := hopt hprev
            unfold degBestUpdate; split_ifs with hupd
            · refine ⟨rfl, ?_⟩
              rcases hupd.2 with h0 | hlt_c
              · omega
              · exact le_trans (Nat.cast_le.mpr (le_of_lt hlt_c)) hbc
            · exact ⟨hb1, hbc⟩
          · -- `tIdx = t₀.val`: trial `t₀` matches `ht₀_good`!
            have hxi_match : (fun j : Fin k => decide (xs.getD (tIdx * k + j.val) 0 ≠ 0)) =
                (fun j : Fin k => bs.getD (t₀.val * k + j.val) false) := by
              funext j
              rw [heq]
              have hidx_lt : tIdx * k + j.val < N := by
                have h1 : (tIdx + 1) * k = tIdx * k + k := by ring
                have h2 : (tIdx + 1) * k ≤ T * k := Nat.mul_le_mul_right k (by omega)
                omega
              rw [List.getD_eq_getElem _ _ (by simp [xs, hbs, hidx_lt]),
                  List.getD_eq_getElem _ _ (by omega)]
              dsimp only [xs]
              rw [List.getElem_map]
              cases bs[tIdx * k + j.val] <;> decide
            have hgood_t : goodXi (fun j : Fin k => decide (xs.getD (tIdx * k + j.val) 0 ≠ 0)) := by
              rw [hxi_match]; exact ht₀_good
            obtain ⟨hc1, hcc⟩ := hcand_sp.2.2 hgood_t
            unfold degBestUpdate; split_ifs with hupd
            · exact ⟨rfl, hcc⟩
            · push Not at hupd
              have hnot := hupd hc1
              have hb1 : best.1.1 = 1 := by rcases h01 with h0 | h1 <;> omega
              exact ⟨hb1, le_trans (Nat.cast_le.mpr hnot.2) hcc⟩
        exact ih (tIdx + 1) (degBestUpdate best cand) (by omega) hbest'_01 hbest'_val hbest'_opt
    have hfin := hloop_inv T 0 ((0, n), (List.range n).map (degZeroPairWord n))
      (by omega) (Or.inl rfl) (fun h => by dsimp only at h; omega) (fun h => by omega)
    dsimp only [degRoundCoreFn, degCorePostFn, Countdown.output, degLoopRem]
    rw [hprep_eq]
    dsimp only
    obtain ⟨hval_f, hf1, hcard_f⟩ := hfin
    obtain ⟨hlen, h01, hsep, hA_bal, hB_bal, hScard⟩ := hval_f hf1
    refine ⟨hf1, hlen, h01, hsep, hA_bal, hB_bal, ?_⟩
    rw [hScard]
    exact hcard_f

/-! ## Section 4: Public Exported Theorems -/

/-- **Compiled Genuine `Õ((n + m) · k)` Degree-Sensitive Larger-`ℓ` Random-Sign Projection Core**:
a single compiled `VerifiedRegion` running in `O((n + m + 1) · (k + 1) · (log J.R + 1)²)`
word-RAM steps using only `O((k + 1) · (log J.R + 1))` random bits and achieving failure
probability `≤ 1 / J.R ^ a`. On every good tape, it outputs a balanced vertex separator `(A, B, S)`
with `|A|, |B| ≤ (1 - 1 / (65536 κ)) n`, zero `Γ`-edges between `A` and `B`, and
`|S| ≤ 1536 * ∑_u min(1, √(ln(2 deg_≤(u) + 2)) * ℓ(u))`
(hence also `≤ 1536 √κ ∑_u min(1, √(ln(2 deg_≤(u) + 2)) * ℓ(u)) + 1536 n δ` and, for graphs of
maximum degree `≤ Δ`, `|S| ≤ 1536 √(ln(2 Δ + 2)) ∑_u ℓ(u)`). -/
theorem degreeRoundCoreRegion (a : ℕ) :
    ∃ (run : DegreeRoundFlat × List ℕ → Output)
      (R_reg : VerifiedRegion run)
      (C_tape C_cost : ℕ),
      ∀ (J : DegreeRoundData) {Γ : SimpleGraph (Fin J.core.d.n)} (hJ : J.Valid Γ),
        let tapeNeed := C_tape * (J.core.k + 1) * (Nat.clog 2 J.R + 1)
        (∀ xs : List ℕ, (run (J.toFlat, xs)).1 = 0 ∨ (run (J.toFlat, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          R_reg.plan.cost (J.toFlat, xs) ≤
            C_cost * (J.core.d.n + J.core.d.m + 1) * (J.core.k + 1) *
              (Nat.clog 2 J.R + 1) ^ 2) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (J.R : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              let y := run (J.toFlat, bs.map fun b => if b then 1 else 0)
              y.1 = 1 ∧ J.AcceptsDegreeSep Γ y.2.2.1) := by
  refine ⟨degRoundCoreFn a, degRoundCoreRegionImpl a,
    64 * (a + 1), 100 + 30000 * (a + 1), fun J Γ hJ => ⟨?_, ?_, ?_⟩⟩
  · intro xs; exact degRoundCore_binary_flag a (J.toFlat, xs)
  · intro xs; exact degRoundCore_cost_bound a J hJ xs
  · intro N hN; exact degRoundCore_risk_bound a J hJ N hN

open Classical in
/-- **Immediate Max-Degree `Δ` Corollary (`degreeRoundCoreRegion_maxDeg`)**:
eliminates the global `√(log m)` factor on ALL graphs of maximum degree `≤ Δ`, yielding
`|S| ≤ 1536 √(ln(2 Δ + 2)) ∑_u ℓ(u)` (and `≤ 1536 √(κ ln(2 Δ + 2)) ∑_u ℓ(u) + 1536 n δ`)
in `O((n + m + 1) · (k + 1) · (log J.R + 1)²)` compiled word-RAM steps. -/
theorem degreeRoundCoreRegion_maxDeg (a : ℕ) :
    ∃ (run : DegreeRoundFlat × List ℕ → Output)
      (R_reg : VerifiedRegion run)
      (C_tape C_cost : ℕ),
      ∀ (J : DegreeRoundData) {Γ : SimpleGraph (Fin J.core.d.n)} (hJ : J.Valid Γ)
        (Δ : ℕ) (_hΔ : ∀ u : Fin J.core.d.n, Γ.degree u ≤ Δ),
        let tapeNeed := C_tape * (J.core.k + 1) * (Nat.clog 2 J.R + 1)
        (∀ xs : List ℕ,
          R_reg.plan.cost (J.toFlat, xs) ≤
            C_cost * (J.core.d.n + J.core.d.m + 1) * (J.core.k + 1) *
              (Nat.clog 2 J.R + 1) ^ 2) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (J.R : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              let y := run (J.toFlat, bs.map fun b => if b then 1 else 0)
              let S := J.sepSet y.2.2.1
              y.1 = 1 ∧ J.AcceptsDegreeSep Γ y.2.2.1 ∧
              (S.card : ℝ) ≤ 1536 * Real.sqrt (Real.log (2 * (Δ : ℝ) + 2)) *
                (∑ u : Fin J.core.d.n, J.ellReal u) ∧
              (S.card : ℝ) ≤ 1536 * Real.sqrt (J.core.kappaReal * Real.log (2 * (Δ : ℝ) + 2)) *
                (∑ u : Fin J.core.d.n, J.ellReal u) + 1536 * (J.core.d.n : ℝ) * J.core.deltaReal) := by
  obtain ⟨run, R_reg, C_tape, C_cost, hCore⟩ := degreeRoundCoreRegion a
  refine ⟨run, R_reg, C_tape, C_cost, fun J Γ hJ Δ hΔ => ⟨(hCore J hJ).2.1, fun N hN => ?_⟩⟩
  obtain ⟨bad, hfrac, hok⟩ := (hCore J hJ).2.2 N hN
  refine ⟨bad, hfrac, fun bs hbs hnb => ?_⟩
  obtain ⟨h1, hacc⟩ := hok bs hbs hnb
  have hbd := (DegreeRoundData.AcceptsDegreeSep.bounds J hJ hacc).2 Δ hΔ
  exact ⟨h1, hacc, hbd.1, hbd.2⟩

/-! ### 4.2 Public Input Family & Compiled End-to-End `SolvesNearLinearMC` Theorem `tDegreeSignRound` -/

/-- Public rational input for degree-sensitive larger-`ℓ` random-sign projection rounding:
extends `SpectralRoundData` with rational nonnegative vertex lengths `ℓ(v) = ellNum v / ellDen`. -/
structure DegreeSignRoundData extends SpectralRoundData where
  ellDen : ℕ
  ellNum : Fin n → ℕ

namespace DegreeSignRoundData

variable (d : DegreeSignRoundData)

/-- Rational vertex length `ℓ(v) = ellNum v / ellDen`. -/
noncomputable def ellReal (v : Fin d.n) : ℝ := (d.ellNum v : ℝ) / (d.ellDen : ℝ)

/-- Lift to `DegreeRoundData` via `RoundCoreData.fromSpectralRound`. -/
def toDegreeRoundData : DegreeRoundData where
  core := RoundCoreData.fromSpectralRound d.toSpectralRoundData
  ellNum := d.ellNum
  ellDen := d.ellDen

/-- Pure table encoding into `List (List (List ℕ))`: `SpectralRoundData.sections` followed by
`[[[d.ellDen]], List.ofFn fun v => [d.ellNum v]]`. -/
def sections : List (List (List ℕ)) :=
  d.toSpectralRoundData.sections ++ [[[d.ellDen]], List.ofFn fun v => [d.ellNum v]]

theorem sections_injective : Function.Injective sections := by
  rintro ⟨b, eD, eN⟩ ⟨b', eD', eN'⟩ h
  have hlen : b.sections.length = b'.sections.length := rfl
  obtain ⟨hb_sec, hrest⟩ := List.append_inj h hlen
  have hb : b = b' := SpectralRoundData.sections_injective hb_sec
  subst hb
  simp only [List.cons.injEq, and_true] at hrest
  obtain ⟨rfl, heN⟩ := hrest
  have hfn := List.ofFn_injective heN
  have heq : eN = eN' := funext fun v => by
    have hv := congrFun hfn v
    simp only [List.cons.injEq, and_true] at hv
    exact hv
  subst heq
  rfl

/-- Validity predicate for `DegreeSignRoundData`: valid `SpectralRoundData` on a uniform-measure
bidirected simple graph `Γ` with rational vertex lengths `ℓ(v) = ellNum v / ellDen` covering
`normalizeEmbed π d.toEmbedding` on every edge of `Γ`. -/
structure Valid : Prop where
  sr_valid : d.toSpectralRoundData.Valid
  ellDen_pos : 1 ≤ d.ellDen
  ellDen_le : d.ellDen ≤ d.U
  ellNum_le : ∀ v : Fin d.n, d.ellNum v ≤ d.U ^ 2
  exists_bidirected_lip :
    ∃ Γ : SimpleGraph (Fin d.n),
      IsBidirectedOf d.toDirectedCutData.toDigraph Γ ∧
      (∀ v : Fin d.n, (d.toDirectedCutData.toMeasure sr_valid.base) v = 1 / (d.n : ℝ)) ∧
      (∀ u v : Fin d.n, Γ.Adj u v →
        Real.sqrt (sqDist (normalizeEmbed (d.toDirectedCutData.toMeasure sr_valid.base)
          d.toEmbedding) u v) ≤ (d.ellReal u + d.ellReal v) / 2)

theorem Valid.toDegreeRoundData_valid {d : DegreeSignRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDirectedCutData.toDigraph Γ) :
    d.toDegreeRoundData.Valid Γ := by
  obtain ⟨Γ₀, hbi₀, hpi₀, hlip₀⟩ := hd.exists_bidirected_lip
  have hΓ_eq : Γ = Γ₀ := by
    ext u v
    constructor
    · intro h; obtain ⟨e, ht, hh⟩ := hbi.exists_arc u v h
      have := hbi₀.adj_of_arc e; rwa [ht, hh] at this
    · intro h; obtain ⟨e, ht, hh⟩ := hbi₀.exists_arc u v h
      have := hbi.adj_of_arc e; rwa [ht, hh] at this
  subst hΓ_eq
  exact
    { core_valid := RoundCoreData.fromSpectralRound_valid d.toSpectralRoundData hd.sr_valid
      ellDen_pos := hd.ellDen_pos
      bidirected := hbi
      pi_unif := hpi₀
      ell_lip := hlip₀ }

theorem Valid.toDegreeRoundData_R_le {d : DegreeSignRoundData} (hd : d.Valid) :
    d.toDegreeRoundData.R ≤ 60 * d.R ^ 3 := by
  unfold toDegreeRoundData DegreeRoundData.R
  have hcore := RoundCoreData.fromSpectralRound_R_le d.toSpectralRoundData hd.sr_valid
  have hR4 : 4 ≤ d.R := by change 4 ≤ 2 * (2 + d.n + d.m + d.k + d.U); omega
  have hU_le : d.U ≤ d.R := by change d.U ≤ 2 * (2 + d.n + d.m + d.k + d.U); omega
  have hellMax_le : (toDegreeRoundData d).ellMax ≤ d.U ^ 2 := by
    unfold DegreeRoundData.ellMax toDegreeRoundData
    dsimp only
    have aux : ∀ m0 ≤ d.n,
        (List.range m0).foldl (fun acc v =>
          max acc (if h : v < d.n then d.ellNum ⟨v, h⟩ else 0)) 0 ≤ d.U ^ 2 := by
      intro m0 hm0
      induction m0 with
      | zero => simp
      | succ m0 ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine max_le (ih (by omega)) ?_
        split_ifs with h
        · exact hd.ellNum_le ⟨m0, h⟩
        · exact Nat.zero_le _
    exact aux d.n le_rfl
  have hU2_le : d.U ^ 2 ≤ d.R ^ 3 := by
    calc d.U ^ 2 ≤ d.R ^ 2 := Nat.pow_le_pow_left hU_le 2
      _ ≤ d.R ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have heD_le : d.ellDen ≤ d.R ^ 3 := by
    calc d.ellDen ≤ d.U := hd.ellDen_le
      _ ≤ d.R := hU_le
      _ = d.R ^ 1 := (pow_one _).symm
      _ ≤ d.R ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  change (RoundCoreData.fromSpectralRound d.toSpectralRoundData).R +
      (toDegreeRoundData d).ellMax + d.ellDen ≤ 60 * d.R ^ 3
  omega

theorem toDegreeRoundData_R_ge (d : DegreeSignRoundData) :
    d.R ≤ d.toDegreeRoundData.R :=
  (RoundCoreData.fromSpectralRound_R_ge d.toSpectralRoundData).trans (by
    unfold toDegreeRoundData DegreeRoundData.R; dsimp only; omega)

/-- Minimal canonical valid instance (`n = 2, m = 0, k = 1, ellDen = 1, ellNum = 1`). -/
def emptyData : DegreeSignRoundData where
  toSpectralRoundData := SpectralRoundData.emptyData
  ellDen := 1
  ellNum _ := 1

theorem emptyData_valid : emptyData.Valid where
  sr_valid := SpectralRoundData.emptyData_valid
  ellDen_pos := le_rfl
  ellDen_le := le_rfl
  ellNum_le _ := by dsimp only [emptyData, SpectralRoundData.emptyData, DirectedCutData.emptyData]; decide
  exists_bidirected_lip := by
    refine ⟨⊥, ?_, ?_, fun _ _ h => False.elim h⟩
    · exact
        { adj_of_arc := fun e => Fin.elim0 e
          exists_arc := fun _ _ h => False.elim h
          injective := fun e₁ _ => Fin.elim0 e₁ }
    · intro v
      unfold DirectedCutData.toMeasure DirectedSpectralData.toMeasure DirectedSpectralData.piTotal
      dsimp only [emptyData, SpectralRoundData.emptyData, DirectedCutData.emptyData,
        DirectedCutData.toSpectralData]
      erw [Fin.sum_univ_two]
      norm_num

end DegreeSignRoundData

/-- Validated public input type for compiled degree-sensitive larger-`ℓ` rounding. -/
abbrev DegreeSignRoundInput := { d : DegreeSignRoundData // d.Valid }

instance : Nonempty DegreeSignRoundInput :=
  ⟨⟨DegreeSignRoundData.emptyData, DegreeSignRoundData.emptyData_valid⟩⟩

instance : PublicInput DegreeSignRoundInput where
  encode x := x.1.sections
  injective := fun ⟨_, _⟩ ⟨_, _⟩ h =>
    Subtype.ext (DegreeSignRoundData.sections_injective h)
  size x := (x.1.n + x.1.m + 1) * (x.1.k + 1)
  R x := x.1.R
  witness := ⟨DegreeSignRoundData.emptyData, DegreeSignRoundData.emptyData_valid⟩

/-- Acceptance predicate for `tDegreeSignRound`: for every undirected simple graph `Γ` whose
bidirected digraph is `x.1.toDirectedCutData.toDigraph`, `y.2.2.1` encodes a balanced vertex
separator `(A, B, S)` with `|A|, |B| ≤ (1 - 1 / (65536 κ)) n`, zero `Γ`-edges between `A` and `B`,
and sharp degree-sensitive cardinality
`|S| ≤ 1536 * ∑_u min(1, √(ln(2 deg_≤(u) + 2)) * ℓ(u))`
(hence also `≤ 1536 √κ ∑_u min(1, √(ln(2 deg_≤(u) + 2)) * ℓ(u)) + 1536 n δ` and, for max degree
`≤ Δ`, `≤ 1536 √(ln(2 Δ + 2)) ∑_u ℓ(u)`). -/
def DegreeSignRoundInput.accepts (x : DegreeSignRoundInput) (y : Output) : Prop :=
  ∀ {Γ : SimpleGraph (Fin x.1.n)},
    IsBidirectedOf x.1.toDirectedCutData.toDigraph Γ →
    x.1.toDegreeRoundData.AcceptsDegreeSep Γ y.2.2.1

/-! #### Compiled Flat Stream Parser `parseDegreeSignRoundRegion` -/

private abbrev DegParseState := (ℕ × ℕ × ℕ) × List ℕ
-- `((n, ellOff, ellDen), raw)`

private def degParseExtract (raw : List ℕ) : DegParseState :=
  let n := raw.getD 3 0; let m := raw.getD 4 0
  let off3 := (10 + 4 * m) + 1 + 3 * n
  let k := raw.getD (off3 + 2) 0
  let off6 := (off3 + 4) + 1 + n * (k + 1) + 1 + n * (k + 1)
  let ellDen := raw.getD (off6 + 2) 0
  ((n, off6, ellDen), raw)

private def degParseEllWord (p : DegParseState) (v : ℕ) : ℕ :=
  p.2.getD (p.1.2.1 + 4 + 2 * v + 1) 0

private def degParseEllWork (p : DegParseState) : ℕ := 3 * p.1.1 + 4
private instance : Growth degParseEllWork := by unfold degParseEllWork; infer_instance

private noncomputable def degParseEllReg :
    VerifiedRegion (fun p : DegParseState => (p, (List.range p.1.1).map (degParseEllWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : DegParseState => p.1.1) degParseEllWord,
    degParseEllWork, fill_cost (fun p : DegParseState => p.1.1) degParseEllWord)

/-- Pure flat stream parser from `Code.encode d.sections` to `DegreeRoundFlat`. -/
def parseDegreeSignRound (raw : List ℕ) : DegreeRoundFlat :=
  let st := degParseExtract raw
  let ellList := (List.range st.1.1).map (degParseEllWord st)
  (parseSpectralRound raw, st.1.2.2, ellList)

/-- Compiled `O((n + m + 1) · (k + 1))` parser from flat `Code.encode d.sections` to
`DegreeRoundFlat`, reusing `parseSpectralRoundRegion` with zero copies of `raw`. -/
noncomputable def parseDegreeSignRoundRegion : VerifiedRegion parseDegreeSignRound :=
  ((verified_moving_action(degParseExtract))
    |>.thenDo degParseEllReg
    |>.thenDo (verified_moving_action
      (fun z : DegParseState × List ℕ => (z.1.2, (z.1.1.2.2, z.2))))
    |>.thenDo (parseSpectralRoundRegion.first (ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : RoundCoreFlat × (ℕ × List ℕ) => ((z.1, z.2.1, z.2.2) : DegreeRoundFlat))))
    |>.congr (fun _ => rfl)

private theorem parseDegreeSignRoundRegion_cost (raw : List ℕ) :
    let n := raw.getD 3 0
    let m := raw.getD 4 0
    let k := raw.getD (((10 + 4 * m) + 1 + 3 * n) + 2) 0
    parseDegreeSignRoundRegion.plan.cost raw ≤ 13 * n + 9 * m + 6 * (n * k) + 55 := by
  dsimp only [parseDegreeSignRoundRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hp := parseSpectralRoundRegion_cost raw
  dsimp only at hp
  change (((1 + (3 * raw.getD 3 0 + 4)) + 1) + parseSpectralRoundRegion.plan.cost raw) + 1 ≤ _
  omega

private theorem deg_code_encode_sections (secs : List (List (List ℕ))) :
    Formalgo.Code.encode (Value := ℕ) secs =
      secs.length :: secs.flatMap fun s =>
        s.length :: s.flatMap fun r => r.length :: r := by
  have hrow : ∀ r : List ℕ, Formalgo.Code.encode (Value := ℕ) r = r.length :: r := by
    intro r
    change r.length :: r.flatMap (Formalgo.Code.encode (Value := ℕ)) = r.length :: r
    congr 1
    induction r with
    | nil => rfl
    | cons a t ih =>
      change [a] ++ t.flatMap (Formalgo.Code.encode (Value := ℕ)) = a :: t
      simp [ih]
  change secs.length :: secs.flatMap (Formalgo.Code.encode (Value := ℕ)) = _
  congr 1
  refine List.flatMap_congr fun s _ => ?_
  change s.length :: s.flatMap (Formalgo.Code.encode (Value := ℕ)) = _
  congr 1
  exact List.flatMap_congr fun r _ => hrow r

private theorem deg_flatMap_uniform_length {m w : ℕ} (f : Fin m → List ℕ)
    (hw : ∀ i, (f i).length = w) :
    ((List.ofFn f).flatMap fun r => r.length :: r).length = m * (w + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.flatMap_cons, List.length_append, List.length_cons,
      hw 0, ih (fun i => f i.succ) (fun i => hw i.succ)]
    ring

private theorem parseDegreeSignRound_eq (d : DegreeSignRoundData) (hd : d.Valid) :
    parseDegreeSignRound (Formalgo.Code.encode (Value := ℕ) d.sections) =
      d.toDegreeRoundData.toFlat := by
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  set rawSR := Formalgo.Code.encode (Value := ℕ) d.toSpectralRoundData.sections
  set sArc := (List.ofFn fun e : Fin d.m => [(d.tail e).val, (d.head e).val, d.cENum e]).flatMap
    fun r => r.length :: r
  set sVert := (List.ofFn fun v : Fin d.n => [d.piNum v, d.cVNum v]).flatMap
    fun r => r.length :: r
  set sPos := (List.ofFn fun v : Fin d.n => List.ofFn fun j : Fin d.k => d.embedPos v j).flatMap
    fun r => r.length :: r
  set sNeg := (List.ofFn fun v : Fin d.n => List.ofFn fun j : Fin d.k => d.embedNeg v j).flatMap
    fun r => r.length :: r
  set sEll := (List.ofFn fun v : Fin d.n => [d.ellNum v]).flatMap fun r => r.length :: r
  have hlenA : sArc.length = 4 * d.m := by
    have h1 : sArc.length = d.m * (3 + 1) := deg_flatMap_uniform_length (w := 3)
      (fun e : Fin d.m => [(d.tail e).val, (d.head e).val, d.cENum e]) (fun _ => rfl)
    omega
  have hlenV : sVert.length = 3 * d.n := by
    have h1 : sVert.length = d.n * (2 + 1) := deg_flatMap_uniform_length (w := 2)
      (fun v : Fin d.n => [d.piNum v, d.cVNum v]) (fun _ => rfl)
    omega
  have hlenP : sPos.length = d.n * (d.k + 1) :=
    deg_flatMap_uniform_length (w := d.k)
      (fun v : Fin d.n => List.ofFn fun j : Fin d.k => d.embedPos v j) (fun _ => by simp)
  have hlenN : sNeg.length = d.n * (d.k + 1) :=
    deg_flatMap_uniform_length (w := d.k)
      (fun v : Fin d.n => List.ofFn fun j : Fin d.k => d.embedNeg v j) (fun _ => by simp)
  have hlenE : sEll.length = 2 * d.n := by
    have h1 : sEll.length = d.n * (1 + 1) :=
      deg_flatMap_uniform_length (w := 1) (fun v : Fin d.n => [d.ellNum v]) (fun _ => rfl)
    omega
  set body := [1, 6, d.n, d.m, d.U, d.delta, d.kappaNum, d.kappaDen, d.m] ++
    sArc ++ [d.n] ++ sVert ++ [1, 2, d.k, d.embedDen, d.n] ++ sPos ++ [d.n] ++ sNeg
  have hrawSR : rawSR = 6 :: body := by
    dsimp only [rawSR, body]
    rw [deg_code_encode_sections]
    unfold SpectralRoundData.sections DirectedCutData.sections
    simp only [List.length_cons, List.length_nil, List.length_ofFn,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.append_assoc]
    rfl
  have hraw : raw = (8 :: body) ++ [1, 1, d.ellDen, d.n] ++ sEll := by
    dsimp only [raw, body]
    rw [deg_code_encode_sections]
    unfold DegreeSignRoundData.sections SpectralRoundData.sections DirectedCutData.sections
    simp only [List.length_cons, List.length_nil, List.length_ofFn,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.append_assoc]
    rfl
  set off3 := (10 + 4 * d.m) + 1 + 3 * d.n
  set off6 := (off3 + 4) + 1 + d.n * (d.k + 1) + 1 + d.n * (d.k + 1)
  have hbody_len : body.length + 1 = off6 := by
    dsimp only [body, off6, off3]
    simp only [List.length_cons, List.length_append, List.length_nil, hlenA, hlenV, hlenP, hlenN]
    omega
  -- For all `1 ≤ i < off6`, `raw.getD i 0 = rawSR.getD i 0`.
  have hagree : ∀ i, 1 ≤ i → i < off6 → raw.getD i 0 = rawSR.getD i 0 := by
    intro i hi1 hilt
    rw [hraw, hrawSR]
    have hlt1 : i < (8 :: body).length := by simp only [List.length_cons]; omega
    rw [List.append_assoc,
        List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons]; omega),
        List.getElem_append_left hlt1,
        List.getD_eq_getElem _ _ (by simp only [List.length_cons]; omega)]
    cases i with
    | zero => omega
    | succ j => simp
  have hraw_3 : raw.getD 3 0 = d.n := by
    rw [hraw]; simp [body]
  have hraw_4 : raw.getD 4 0 = d.m := by
    rw [hraw]; simp [body]
  have hraw_k : raw.getD (off3 + 2) 0 = d.k := by
    have h1 := hagree (off3 + 2) (by omega) (by dsimp only [off6]; omega)
    rw [h1]
    have hsr := parseSpectralRound_eq d.toSpectralRoundData hd.sr_valid
    have hproj := congrArg (fun f : RoundCoreFlat => f.1.1.2.2.2.1) hsr
    have hsr3 : rawSR.getD 3 0 = d.n := by rw [hrawSR]; simp [body]
    have hsr4 : rawSR.getD 4 0 = d.m := by rw [hrawSR]; simp [body]
    dsimp only [parseSpectralRound, RoundCoreData.toFlat, RoundCoreData.fromSpectralRound] at hproj
    rw [hsr3, hsr4] at hproj
    exact hproj
  have hparse_sr_eq : parseSpectralRound raw = parseSpectralRound rawSR := by
    have hsr3 : rawSR.getD 3 0 = d.n := by rw [hrawSR]; simp [body]
    have hsr4 : rawSR.getD 4 0 = d.m := by rw [hrawSR]; simp [body]
    have hsr_k : rawSR.getD (off3 + 2) 0 = d.k := by
      rw [← hagree (off3 + 2) (by omega) (by dsimp only [off6]; omega)]; exact hraw_k
    unfold parseSpectralRound
    dsimp only
    rw [hraw_3, hraw_4, hsr3, hsr4]
    change ((((d.n, d.m, raw.getD 5 0, raw.getD (off3 + 2) 0, raw.getD (off3 + 3) 0), _), _)) =
           ((((d.n, d.m, rawSR.getD 5 0, rawSR.getD (off3 + 2) 0, rawSR.getD (off3 + 3) 0), _), _))
    have h5 := hagree 5 (by omega) (by dsimp only [off6, off3]; omega)
    have h6 := hagree 6 (by omega) (by dsimp only [off6, off3]; omega)
    have h7 := hagree 7 (by omega) (by dsimp only [off6, off3]; omega)
    have h8 := hagree 8 (by omega) (by dsimp only [off6, off3]; omega)
    have hk' := hagree (off3 + 2) (by omega) (by dsimp only [off6]; omega)
    have hden' := hagree (off3 + 3) (by omega) (by dsimp only [off6]; omega)
    have htail_eq : (List.range d.m).map (fun e => raw.getD (10 + 4 * e + 1) 0) =
        (List.range d.m).map (fun e => rawSR.getD (10 + 4 * e + 1) 0) :=
      List.map_congr_left fun e he =>
        hagree _ (by omega) (by have := List.mem_range.mp he; dsimp only [off6, off3]; omega)
    have hhead_eq : (List.range d.m).map (fun e => raw.getD (10 + 4 * e + 2) 0) =
        (List.range d.m).map (fun e => rawSR.getD (10 + 4 * e + 2) 0) :=
      List.map_congr_left fun e he =>
        hagree _ (by omega) (by have := List.mem_range.mp he; dsimp only [off6, off3]; omega)
    have hcE_eq : (List.range d.m).map (fun e => raw.getD (10 + 4 * e + 3) 0) =
        (List.range d.m).map (fun e => rawSR.getD (10 + 4 * e + 3) 0) :=
      List.map_congr_left fun e he =>
        hagree _ (by omega) (by have := List.mem_range.mp he; dsimp only [off6, off3]; omega)
    have hpi_eq : (List.range d.n).map (fun v => raw.getD (10 + 4 * d.m + 1 + 3 * v + 1) 0) =
        (List.range d.n).map (fun v => rawSR.getD (10 + 4 * d.m + 1 + 3 * v + 1) 0) :=
      List.map_congr_left fun v hv =>
        hagree _ (by omega) (by have := List.mem_range.mp hv; dsimp only [off6, off3]; omega)
    have hcV_eq : (List.range d.n).map (fun v => raw.getD (10 + 4 * d.m + 1 + 3 * v + 2) 0) =
        (List.range d.n).map (fun v => rawSR.getD (10 + 4 * d.m + 1 + 3 * v + 2) 0) :=
      List.map_congr_left fun v hv =>
        hagree _ (by omega) (by have := List.mem_range.mp hv; dsimp only [off6, off3]; omega)
    have hk_pos : 0 < d.k := hd.sr_valid.k_pos
    have hpos_eq :
        (List.range (d.n * d.k)).map (fun idx =>
          raw.getD (off3 + 4 + 1 + idx / d.k * (d.k + 1) + 1 + idx % d.k) 0) =
        (List.range (d.n * d.k)).map (fun idx =>
          rawSR.getD (off3 + 4 + 1 + idx / d.k * (d.k + 1) + 1 + idx % d.k) 0) :=
      List.map_congr_left fun idx hidx => by
        have hlt := List.mem_range.mp hidx
        have hv : idx / d.k < d.n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hj : idx % d.k < d.k := Nat.mod_lt _ hk_pos
        have hprod : idx / d.k * (d.k + 1) + 1 + idx % d.k < d.n * (d.k + 1) := by
          have h1 : (idx / d.k + 1) * (d.k + 1) ≤ d.n * (d.k + 1) :=
            Nat.mul_le_mul_right _ hv
          have h2 : (idx / d.k + 1) * (d.k + 1) = idx / d.k * (d.k + 1) + (d.k + 1) := by ring
          omega
        exact hagree _ (by omega) (by dsimp only [off6]; omega)
    have hneg_eq :
        (List.range (d.n * d.k)).map (fun idx =>
          raw.getD (off3 + 4 + 1 + d.n * (d.k + 1) + 1 + idx / d.k * (d.k + 1) + 1 + idx % d.k) 0) =
        (List.range (d.n * d.k)).map (fun idx =>
          rawSR.getD (off3 + 4 + 1 + d.n * (d.k + 1) + 1 + idx / d.k * (d.k + 1) + 1 + idx % d.k) 0) :=
      List.map_congr_left fun idx hidx => by
        have hlt := List.mem_range.mp hidx
        have hv : idx / d.k < d.n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hj : idx % d.k < d.k := Nat.mod_lt _ hk_pos
        have hprod : idx / d.k * (d.k + 1) + 1 + idx % d.k < d.n * (d.k + 1) := by
          have h1 : (idx / d.k + 1) * (d.k + 1) ≤ d.n * (d.k + 1) :=
            Nat.mul_le_mul_right _ hv
          have h2 : (idx / d.k + 1) * (d.k + 1) = idx / d.k * (d.k + 1) + (d.k + 1) := by ring
          omega
        exact hagree _ (by omega) (by dsimp only [off6]; omega)
    rw [h5, h6, h7, h8, hraw_k, hsr_k, hden', htail_eq, hhead_eq, hcE_eq, hpi_eq, hcV_eq,
      hpos_eq, hneg_eq]
  have hellDen_eq : raw.getD (off6 + 2) 0 = d.ellDen := by
    rw [hraw, List.append_assoc,
        List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
        List.getElem_append_right (by simp only [List.length_cons]; omega)]
    simp [hbody_len]
  have hsEll_at : ∀ v : Fin d.n, sEll.getD (2 * v.val + 1) 0 = d.ellNum v := by
    intro v
    have aux : ∀ (m0 : ℕ) (f : Fin m0 → ℕ) (i : Fin m0),
        ((List.ofFn fun u : Fin m0 => [f u]).flatMap fun r => r.length :: r).getD (2 * i.val + 1) 0 =
          f i := by
      intro m0
      induction m0 with
      | zero => intro _ i; exact Fin.elim0 i
      | succ m0 ih =>
        intro f i
        rw [List.ofFn_succ, List.flatMap_cons]
        simp only [List.length_singleton, List.cons_append, List.nil_append]
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          have h1 : 2 * j.succ.val + 1 = (2 * j.val + 1) + 2 := by simp; omega
          rw [h1]
          exact ih (fun u => f u.succ) j
    exact aux d.n d.ellNum v
  have hellList_eq :
      (List.range d.n).map (fun v => raw.getD (off6 + 4 + 2 * v + 1) 0) = List.ofFn d.ellNum := by
    apply List.ext_getElem (by simp)
    intro v hv _
    have hvlt : v < d.n := by simpa using hv
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hpre_len : ((8 :: body) ++ [1, 1, d.ellDen, d.n]).length = off6 + 4 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [hraw,
        List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE]; omega),
        List.getElem_append_right (by rw [hpre_len]; omega)]
    have hidx : off6 + 4 + 2 * v + 1 - ((8 :: body) ++ [1, 1, d.ellDen, d.n]).length = 2 * v + 1 := by
      rw [hpre_len]; omega
    simp only [hidx]
    rw [← List.getD_eq_getElem sEll 0 (by omega)]
    exact hsEll_at ⟨v, hvlt⟩
  unfold parseDegreeSignRound DegreeSignRoundData.toDegreeRoundData DegreeRoundData.toFlat
  dsimp only [degParseExtract, degParseEllWord]
  rw [hraw_3, hraw_4]
  change (parseSpectralRound raw, raw.getD (((off3 + 4) + 1 + d.n * (raw.getD (off3 + 2) 0 + 1) +
      1 + d.n * (raw.getD (off3 + 2) 0 + 1)) + 2) 0,
    (List.range d.n).map fun v => raw.getD (((off3 + 4) + 1 + d.n * (raw.getD (off3 + 2) 0 + 1) +
      1 + d.n * (raw.getD (off3 + 2) 0 + 1)) + 4 + 2 * v + 1) 0) = _
  rw [hraw_k]
  change (parseSpectralRound raw, raw.getD (off6 + 2) 0,
    (List.range d.n).map fun v => raw.getD (off6 + 4 + 2 * v + 1) 0) = _
  rw [hparse_sr_eq, parseSpectralRound_eq d.toSpectralRoundData hd.sr_valid, hellDen_eq, hellList_eq]
  rfl

private theorem degSignRound_encode_len_le (x : DegreeSignRoundInput) :
    (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
      25 * (PublicInput.size x + 1) := by
  set d := x.1
  change (Formalgo.Code.encode (Value := ℕ) d.sections).length ≤
    25 * ((d.n + d.m + 1) * (d.k + 1) + 1)
  have hsr : (Formalgo.Code.encode (Value := ℕ) d.toSpectralRoundData.sections).length ≤
      20 * ((d.n + d.m + 1) * (d.k + 1) + 1) :=
    spectralRound_encode_len_le ⟨d.toSpectralRoundData, x.2.sr_valid⟩
  rw [deg_code_encode_sections] at hsr ⊢
  unfold DegreeSignRoundData.sections
  rw [List.length_cons, List.flatMap_append, List.length_append]
  rw [List.length_cons] at hsr
  have htail_len :
      ([[[d.ellDen]], List.ofFn fun v => [d.ellNum v]].flatMap fun s =>
        s.length :: s.flatMap fun r => r.length :: r).length = 4 + 2 * d.n := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
      List.length_append, List.length_nil, List.length_ofFn]
    have h1 := deg_flatMap_uniform_length (w := 1) (fun v : Fin d.n => [d.ellNum v]) (fun _ => rfl)
    omega
  rw [htail_len]
  have hn_le : d.n ≤ (d.n + d.m + 1) * (d.k + 1) :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega : 0 < d.k + 1))
  omega

private theorem degSignRound_encode_metric_le (x : DegreeSignRoundInput) :
    inputMetric (PublicInput.encode x) ≤
      30 * (PublicInput.R x + PublicInput.size x + 2) ^ 2 := by
  set d := x.1
  have hlen := degSignRound_encode_len_le x
  have hsr_met : inputMetric d.toSpectralRoundData.sections ≤
      30 * (PublicInput.R x + PublicInput.size x + 2) ^ 2 :=
    spectralRound_encode_metric_le ⟨d.toSpectralRoundData, x.2.sr_valid⟩
  set M := 30 * (PublicInput.R x + PublicInput.size x + 2) ^ 2
  have hR4 : 4 ≤ PublicInput.R x := by change 4 ≤ 2 * (2 + d.n + d.m + d.k + d.U); omega
  have hM_ge : 30 ≤ M := by
    have h1 : 1 ≤ (PublicInput.R x + PublicInput.size x + 2) ^ 2 :=
      Nat.one_le_pow 2 _ (by omega)
    dsimp only [M]; omega
  have hlen_M : (Formalgo.Code.encode (Value := ℕ) d.sections).length ≤ M := by
    have h1 : PublicInput.size x + 1 ≤ (PublicInput.R x + PublicInput.size x + 2) ^ 2 := by
      have h2 : PublicInput.size x + 1 ≤ PublicInput.R x + PublicInput.size x + 2 := by omega
      exact h2.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    exact hlen.trans (by dsimp only [M]; omega)
  have hfold_bound : ∀ (L : List ℕ) (acc : ℕ), acc ≤ M → (∀ w ∈ L, w ≤ M) → L.foldr max acc ≤ M := by
    intro L
    induction L with
    | nil => intro acc hacc _; exact hacc
    | cons a t ih =>
      intro acc hacc hall
      simp only [List.foldr_cons]
      exact max_le (hall a (List.mem_cons_self ..))
        (ih acc hacc fun w hw => hall w (List.mem_cons_of_mem _ hw))
  have hmem_sr : ∀ w ∈ Formalgo.Code.encode (Value := ℕ) d.toSpectralRoundData.sections, w ≤ M := by
    intro w hw
    have aux : ∀ (L : List ℕ) (acc : ℕ), ∀ a ∈ L, a ≤ L.foldr max acc := by
      intro L
      induction L with
      | nil => intro _ _ h; cases h
      | cons b t ih =>
        intro acc a ha
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp ha with rfl | ht
        · exact le_max_left _ _
        · exact (ih acc a ht).trans (le_max_right _ _)
    exact (aux _ _ w hw).trans hsr_met
  have hU : d.U ≤ PublicInput.R x := by change d.U ≤ 2 * (2 + d.n + d.m + d.k + d.U); omega
  have hn_le : d.n ≤ PublicInput.R x := by change d.n ≤ 2 * (2 + d.n + d.m + d.k + d.U); omega
  have hU2_M : d.U ^ 2 ≤ M := by
    have h1 : d.U ^ 2 ≤ (PublicInput.R x + PublicInput.size x + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    dsimp only [M]; omega
  have hval : ∀ w ∈ Formalgo.Code.encode (Value := ℕ) d.sections, w ≤ M := by
    intro w hw
    rw [deg_code_encode_sections] at hw
    unfold DegreeSignRoundData.sections at hw
    rw [List.flatMap_append] at hw
    rcases List.mem_cons.mp hw with rfl | hrest
    · have h8 : (d.toSpectralRoundData.sections ++
          [[[d.ellDen]], List.ofFn fun v => [d.ellNum v]]).length = 8 := by
        simp [SpectralRoundData.sections, DirectedCutData.sections]
      rw [h8]; omega
    · rcases List.mem_append.mp hrest with h1 | h2
      · refine hmem_sr w ?_
        rw [deg_code_encode_sections]
        exact List.mem_cons_of_mem _ h1
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.length_cons, List.length_nil, List.length_ofFn,
          List.cons_append, List.nil_append, List.mem_cons, List.mem_flatMap,
          List.mem_ofFn] at h2
        rcases h2 with rfl | rfl | rfl | rfl | ⟨_, ⟨v, rfl⟩, hv⟩
        · omega
        · omega
        · exact (x.2.ellDen_le.trans (Nat.le_self_pow (by decide : 2 ≠ 0) d.U)).trans hU2_M
        · have h1 : PublicInput.R x ≤ (PublicInput.R x + PublicInput.size x + 2) ^ 2 :=
            (by omega : PublicInput.R x ≤ PublicInput.R x + PublicInput.size x + 2).trans
              (Nat.le_self_pow (by decide : 2 ≠ 0) _)
          dsimp only [M]; omega
        · simp only [List.length_singleton, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · omega
          · exact (x.2.ellNum_le v).trans hU2_M
  unfold inputMetric
  exact hfold_bound _ _ hlen_M hval

/-- **Compiled Near-Linear Monte Carlo Word-RAM Theorem (`tDegreeSignRound`)**:
rounds any valid `k`-dimensional embedding with rational vertex lengths `ℓ(v) = ellNum v / ellDen`
on a uniform-measure bidirected simple graph `Γ` into a balanced vertex separator `(A, B, S)` in
genuine `Õ((n + m) · k)` Word-RAM time with failure probability `≤ R⁻ᵃ`, achieving:
- `|A|, |B| ≤ (1 - 1 / (65536 κ)) n`, zero `Γ`-edges between `A` and `B`,
- `|S| ≤ 1536 * ∑_u min(1, √(ln(2 deg_≤(u) + 2)) * ℓ(u))`
  (hence also `≤ 1536 √κ ∑_u min(1, √(ln(2 deg_≤(u) + 2)) * ℓ(u)) + 1536 n δ` and, for graphs
  of maximum degree `≤ Δ`, `≤ 1536 √(ln(2 Δ + 2)) ∑_u ℓ(u)`). -/
theorem tDegreeSignRound (a : ℕ) :
    SolvesNearLinearMC DegreeSignRoundInput DegreeSignRoundInput.accepts a := by
  obtain ⟨coreRun, coreReg, C_t0, C_c0, hCore⟩ := degreeRoundCoreRegion a
  let fullRun : List ℕ × List ℕ → Output := fun p => coreRun (parseDegreeSignRound p.1, p.2)
  let fullReg : VerifiedRegion fullRun :=
    ((parseDegreeSignRoundRegion.first (List ℕ)).thenDo coreReg).congr (fun _ => rfl)
  let C_tape := C_t0 * 7
  let C_cost := 60 + C_c0 * 49
  have hlog_ratio : ∀ x : DegreeSignRoundInput,
      Nat.clog 2 x.1.toDegreeRoundData.R + 1 ≤ 7 * logScale x := by
    intro x
    have hR4 : 4 ≤ PublicInput.R x := by
      change 4 ≤ 2 * (2 + x.1.n + x.1.m + x.1.k + x.1.U); omega
    have h60 : 60 ≤ (PublicInput.R x) ^ 3 := by
      have : (4 : ℕ) ^ 3 ≤ (PublicInput.R x) ^ 3 := Nat.pow_le_pow_left hR4 3; omega
    have hRpow : x.1.toDegreeRoundData.R ≤ (PublicInput.R x) ^ 6 := by
      calc x.1.toDegreeRoundData.R
          ≤ 60 * x.1.R ^ 3 := x.2.toDegreeRoundData_R_le
        _ ≤ (PublicInput.R x) ^ 3 * (PublicInput.R x) ^ 3 := Nat.mul_le_mul_right _ h60
        _ = (PublicInput.R x) ^ 6 := by ring
    have h2 : x.1.toDegreeRoundData.R ≤ 2 ^ (6 * Nat.clog 2 (PublicInput.R x)) := by
      have h1 : PublicInput.R x ≤ 2 ^ Nat.clog 2 (PublicInput.R x) := Nat.le_pow_clog (by decide) _
      calc _ ≤ (PublicInput.R x) ^ 6 := hRpow
        _ ≤ (2 ^ Nat.clog 2 (PublicInput.R x)) ^ 6 := Nat.pow_le_pow_left h1 6
        _ = 2 ^ (6 * Nat.clog 2 (PublicInput.R x)) := by rw [← pow_mul, Nat.mul_comm]
    have hc := Nat.clog_le_of_le_pow h2
    unfold logScale; omega
  refine solvesNearLinearMC_of_region fullReg C_tape 1 C_cost 2 30 2 3
    (fun x => by change 1 ≤ (x.1.n + x.1.m + 1) * (x.1.k + 1); exact Nat.mul_pos (by omega) (by omega))
    (fun x => by change 2 ≤ 2 * (2 + x.1.n + x.1.m + x.1.k + x.1.U); omega)
    (fun x => by
      change (x.1.n + x.1.m + 1) * (x.1.k + 1) ≤ (2 * (2 + x.1.n + x.1.m + x.1.k + x.1.U) + 2) ^ 3
      set R2 := 2 * (2 + x.1.n + x.1.m + x.1.k + x.1.U) + 2
      have h1 : x.1.n + x.1.m + 1 ≤ R2 := by dsimp only [R2]; omega
      have h2 : x.1.k + 1 ≤ R2 := by dsimp only [R2]; omega
      have h3 : 1 ≤ R2 := by dsimp only [R2]; omega
      calc (x.1.n + x.1.m + 1) * (x.1.k + 1)
          ≤ R2 * R2 := Nat.mul_le_mul h1 h2
        _ ≤ R2 * R2 * R2 := Nat.le_mul_of_pos_right _ h3
        _ = R2 ^ 3 := by ring)
    (fun x => by
      have h1 := degSignRound_encode_len_le x
      have hlog1 : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ (by unfold logScale; omega)
      calc (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length
          ≤ 25 * (PublicInput.size x + 1) := h1
        _ ≤ 30 * (PublicInput.size x + 1) * 1 := by omega
        _ ≤ 30 * (PublicInput.size x + 1) * (logScale x) ^ 2 := Nat.mul_le_mul_left _ hlog1)
    degSignRound_encode_metric_le
    (fun x xs => by
      obtain ⟨Γ₀, hbi₀, _, _⟩ := x.2.exists_bidirected_lip
      set J := x.1.toDegreeRoundData
      have hJ : J.Valid Γ₀ := x.2.toDegreeRoundData_valid hbi₀
      have hparse := parseDegreeSignRound_eq x.1 x.2
      have henc : PublicInput.encode x = x.1.sections := rfl
      have hpc := parseDegreeSignRoundRegion_cost (Formalgo.Code.encode (Value := ℕ) x.1.sections)
      have hhdr : (Formalgo.Code.encode (Value := ℕ) x.1.sections).getD 3 0 = x.1.n ∧
          (Formalgo.Code.encode (Value := ℕ) x.1.sections).getD 4 0 = x.1.m ∧
          (Formalgo.Code.encode (Value := ℕ) x.1.sections).getD
            (((10 + 4 * (Formalgo.Code.encode (Value := ℕ) x.1.sections).getD 4 0) + 1 +
              3 * (Formalgo.Code.encode (Value := ℕ) x.1.sections).getD 3 0) + 2) 0 = x.1.k := by
        have h1 := congrArg (fun f : DegreeRoundFlat => (f.1.1.1.1, f.1.1.1.2.1, f.1.1.1.2.2.2.1)) hparse
        simpa only [parseDegreeSignRound, parseSpectralRound, DegreeRoundData.toFlat,
          RoundCoreData.toFlat, DegreeSignRoundData.toDegreeRoundData,
          RoundCoreData.fromSpectralRound, Prod.mk.injEq] using h1
      have hcc := (hCore J hJ).2.1 xs
      have hlog := hlog_ratio x
      have hlog1 : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ (by unfold logScale; omega)
      dsimp only [fullReg]
      simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost]
      rw [henc, hparse]
      have hparse_le : parseDegreeSignRoundRegion.plan.cost
          (Formalgo.Code.encode (Value := ℕ) x.1.sections) ≤
          60 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ 2 := by
        have h0 : parseDegreeSignRoundRegion.plan.cost
            (Formalgo.Code.encode (Value := ℕ) x.1.sections) ≤
            60 * ((x.1.n + x.1.m + 1) * (x.1.k + 1) + xs.length + 1) := by
          dsimp only at hpc
          have hk_eq := hhdr.2.2
          rw [hhdr.1, hhdr.2.1] at hk_eq hpc
          rw [hk_eq] at hpc
          have hnk : x.1.n * x.1.k ≤ (x.1.n + x.1.m + 1) * (x.1.k + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hn : x.1.n ≤ (x.1.n + x.1.m + 1) * (x.1.k + 1) :=
            le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega : 0 < x.1.k + 1))
          have hm : x.1.m ≤ (x.1.n + x.1.m + 1) * (x.1.k + 1) :=
            le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega : 0 < x.1.k + 1))
          omega
        exact h0.trans (Nat.le_mul_of_pos_right _ hlog1)
      have hcore_le : coreReg.plan.cost (J.toFlat, xs) ≤
          (C_c0 * 49) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ 2 := by
        have hpow : (Nat.clog 2 J.R + 1) ^ 2 ≤ 49 * (logScale x) ^ 2 := by
          calc (Nat.clog 2 J.R + 1) ^ 2 ≤ (7 * logScale x) ^ 2 := Nat.pow_le_pow_left hlog 2
            _ = 49 * (logScale x) ^ 2 := by ring
        have hsz : (J.core.d.n + J.core.d.m + 1) * (J.core.k + 1) ≤
            PublicInput.size x + xs.length + 1 := by
          change (x.1.n + x.1.m + 1) * (x.1.k + 1) ≤ (x.1.n + x.1.m + 1) * (x.1.k + 1) + xs.length + 1
          omega
        calc coreReg.plan.cost (J.toFlat, xs)
            ≤ C_c0 * ((J.core.d.n + J.core.d.m + 1) * (J.core.k + 1)) * (Nat.clog 2 J.R + 1) ^ 2 := by
              simpa [Nat.mul_assoc] using hcc
          _ ≤ C_c0 * (PublicInput.size x + xs.length + 1) * (49 * (logScale x) ^ 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz) hpow
          _ = (C_c0 * 49) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ 2 := by ring
      have hdist : 60 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ 2 +
          (C_c0 * 49) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ 2 =
          C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ 2 := by
        dsimp only [C_cost]; ring
      dsimp only [J] at hcore_le
      omega)
    (fun x N hN => by
      obtain ⟨Γ₀, hbi₀, _, _⟩ := x.2.exists_bidirected_lip
      set J := x.1.toDegreeRoundData
      have hJ : J.Valid Γ₀ := x.2.toDegreeRoundData_valid hbi₀
      have hneed : C_t0 * (J.core.k + 1) * (Nat.clog 2 J.R + 1) ≤ N := by
        have hk_le : J.core.k + 1 ≤ PublicInput.size x := by
          change x.1.k + 1 ≤ (x.1.n + x.1.m + 1) * (x.1.k + 1)
          exact Nat.le_mul_of_pos_left _ (by omega)
        calc C_t0 * (J.core.k + 1) * (Nat.clog 2 J.R + 1)
            ≤ C_t0 * PublicInput.size x * (7 * logScale x) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hk_le) (hlog_ratio x)
          _ = C_tape * PublicInput.size x * (logScale x) ^ 1 := by dsimp only [C_tape]; ring
          _ ≤ N := hN
      obtain ⟨bad, hfrac, hok⟩ := (hCore J hJ).2.2 N hneed
      refine ⟨bad, ?_, ?_⟩
      · have hRge : (PublicInput.R x : ℝ) ≤ (J.R : ℝ) := by
          exact_mod_cast x.1.toDegreeRoundData_R_ge
        have hRpos : (0 : ℝ) < (PublicInput.R x : ℝ) ^ a :=
          pow_pos (by exact_mod_cast (by change 0 < 2 * (2 + x.1.n + x.1.m + x.1.k + x.1.U); omega)) a
        have hdiv : 1 / (J.R : ℝ) ^ a ≤ 1 / (PublicInput.R x : ℝ) ^ a :=
          one_div_le_one_div_of_le hRpos (pow_le_pow_left₀ (by positivity) hRge a)
        exact hfrac.trans hdiv
      · intro bs hbs hnb
        dsimp only [fullRun]
        have henc : PublicInput.encode x = x.1.sections := rfl
        rw [henc, parseDegreeSignRound_eq x.1 x.2]
        obtain ⟨h1, hacc⟩ := hok bs hbs hnb
        refine ⟨h1, fun {Γ} hbi => ?_⟩
        have hΓ_eq : Γ = Γ₀ := by
          ext u v
          constructor
          · intro h; obtain ⟨e, ht, hh⟩ := hbi.exists_arc u v h
            have := hbi₀.adj_of_arc e; rwa [ht, hh] at this
          · intro h; obtain ⟨e, ht, hh⟩ := hbi₀.exists_arc u v h
            have := hbi.adj_of_arc e; rwa [ht, hh] at this
        rwa [hΓ_eq])

end BlockFlow.Word.DirectedSpectral
