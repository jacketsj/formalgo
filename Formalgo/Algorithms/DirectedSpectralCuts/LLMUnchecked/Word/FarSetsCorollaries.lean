import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.FarSetsRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.TaRoundCorollaries
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SCCTopo

set_option linter.all false

/-!
# End-to-End Parameter-Free `Õ(n + m)` & Almost-Linear `m^{1 + o(1)}` `FarSets` Spectral Cuts

Composes the compiled inverse-degree spectral solver + dual certificate pipeline (Stages 0–2 of
`TaRoundCorollaries.lean`) with an `O(n + m)` giant-component reduction adapter (`SCCTopo.lean`)
and the compiled deterministic `FarSets` rounding regions (`FarSetsRegion.lean`) — plus, for the
unrestricted almost-linear solver, the oblivious dual-length sign-projection core
(`DualSignRoundRisk.lean`) — directly on `UnifiedVertexCutInput` with **ZERO `Γ.Connected`
hypothesis** and **ZERO `√(log m)` factor**:

1. **Section 1 (Pure-Math Giant-Component & Subgraph Inheritance Lemmas):**
   - `inducedSubgraph_isInducedMinorFree` & `inducedSubgraph_hasHereditaryL1AvgDistortion`
   - `giantComp_embedding_shift`: shifting `f` by its mean on a giant component `C` with
     `|C| > (1 - 1 / (8 κ)) n` and scaling by `2` yields a centered, `normSq ≥ 3/4`,
     `16 κ`-bounded, `(2 ℓ)`-Lipschitz embedding on the connected induced subgraph `Γ[C]`.
   - `giantComp_clog_sq_bound`: `max 4 ((clog 2 n)^2) ≤ max 4 (2 * (clog 2 n')^2)` and
     `2 ^ (sqrt (clog 2 n)) ≤ max 4 (2 ^ (sqrt (clog 2 n') + 1))`.
   - `outBoundary_of_unif_balance_sep`: bridges `min |T| |Tᶜ|` and `|∂⁺ T|` to
     `HasComponentSeparator Γ π B (1 - α)`.

2. **Section 2 (`O(n + m)` Giant-Component Reduction Adapter & Compiled `FarSets` Modes):**
   - `fsAdapterRegion`: parameterized over any `giantReg : VerifiedRegion giantFn` on `FSFlatIn`;
     runs `sccTopoRegion`, greedily bipartitions if no giant component exists (`|∂⁺ T| = 0`), or
     extracts the connected induced subgraph `Γ[C]` with doubled lengths `2 ℓ` and `κ' = 16 κ`,
     invokes `giantReg`, lifts `(A', B', S')` back to `V`, and converts to a balanced `Output`.
   - `fsAdapterFullReg`: genuine `Õ(n + m)` instantiation (`M_cap = max 4 (2 * (clog 2 n')^2)`).
   - `fsAdapterAlmostLinearReg`: almost-linear `m^{1 + o(1)}` instantiation calling
     `farSetsRoundAlmostLinearReg` on the encoded `FarSetsRoundData`.

3. **Section 3 (Compiled Genuine `Õ(n + m)` End-to-End `tSpectralFarSetsCut`):**
   - `spectralFarSetsCoreRegion` / `tSpectralFarSetsCut`
     (`SolvesNearLinearMC UnifiedVertexCutInput`)
   - `tSpectralFarSetsCut_inducedMinorFree`, `tSpectralFarSetsCut_L1AvgDistortion`,
     `tSpectralFarSetsCut_lineAvgDistortion`, `tSpectralFarSetsCut_lineAvgDistortion_spread`.

4. **Section 4 (Compiled Unrestricted Almost-Linear `m^{1 + o(1)}`
   `tSpectralFarSetsCutAlmostLinear`):**
   - Composes Branch A (`fsAdapterAlmostLinearReg`) + Branch B (`roundCoreRegion_dualLen` on
     `TaRoundFlat`) + `O(n + m)` balanced cut selector inside `stFullRegionImpl`, achieving
     **ZERO size cap on `H`**, **ZERO cap on `D`**, **ZERO `Γ.Connected`**, **ZERO `√(log m)`**!
   - `tSpectralFarSetsCutAlmostLinear_inducedMinorFree`,
     `tSpectralFarSetsCutAlmostLinear_L1AvgDistortion`,
     `tSpectralFarSetsCutAlmostLinear_lineAvgDistortion`,
     `tSpectralFarSetsCutAlmostLinear_lineAvgDistortion_spread`.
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
open BlockFlow.Word.Applications.Multi

private abbrev FSDigraph (n m : ℕ) :=
  Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m

/-! ## Section 1: Pure-Math Foundations (Subgraph Inheritance & Giant-Component Shift) -/

/-- Every induced subgraph `Γ.comap ι` inherits `IsInducedMinorFree H Γ`. -/
theorem inducedSubgraph_isInducedMinorFree {n n' h : ℕ}
    {H : SimpleGraph (Fin h)} {Γ : SimpleGraph (Fin n)} (ι : Fin n' ↪ Fin n)
    (hfree : IsInducedMinorFree H Γ) :
    IsInducedMinorFree H (Γ.comap ι) :=
  hfree.comap ι

/-- Every induced subgraph `Γ.comap ι` inherits `HasHereditaryL1AvgDistortion Γ D`. -/
theorem inducedSubgraph_hasHereditaryL1AvgDistortion {n n' : ℕ}
    {Γ : SimpleGraph (Fin n)} {D : ℝ} (ι : Fin n' ↪ Fin n)
    (hL1 : HasHereditaryL1AvgDistortion Γ D) :
    HasHereditaryL1AvgDistortion (Γ.comap ι) D :=
  fun k j μ ℓ hconn hℓ => hL1 k (j.trans ι) μ ℓ hconn hℓ

/-- Every induced subgraph `Γ.comap ι` inherits `HasHereditaryLineAvgDistortion Γ D`. -/
theorem inducedSubgraph_hasHereditaryLineAvgDistortion {n n' : ℕ}
    {Γ : SimpleGraph (Fin n)} {D : ℝ} (ι : Fin n' ↪ Fin n)
    (hLine : HasHereditaryLineAvgDistortion Γ D) :
    HasHereditaryLineAvgDistortion (Γ.comap ι) D :=
  fun k j μ ℓ hconn hℓ => hLine k (j.trans ι) μ ℓ hconn hℓ

/-- Giant-component embedding shift lemma: on any subset `C = im(ι)` of size `n'` satisfying
`8 * κ * (n - n') < n` (with `1 ≤ κ`, `2 ≤ n`), shifting a centered, `normSq ≥ 3/4`,
`κ`-bounded, `ℓ`-Lipschitz embedding `f` by its mean on `C` and scaling by `2` produces a
centered, `normSq ≥ 3/4`, `16 κ`-bounded, `(2 ℓ)`-Lipschitz embedding on `Γ.comap ι`. -/
theorem giantComp_embedding_shift {n n' k : ℕ} (hn : 2 ≤ n) (hn' : 1 ≤ n')
    {Γ : SimpleGraph (Fin n)} (ι : Fin n' ↪ Fin n)
    {κ : ℝ} (hκ : 1 ≤ κ)
    (hgiant : 8 * κ * ((n : ℝ) - (n' : ℝ)) < (n : ℝ))
    {f : Fin n → Fin k → ℝ} {ℓ : Fin n → ℝ}
    (hcent : IsCentred (unifProbMeasure n (by omega)) f)
    (hnorm : (3 / 4 : ℝ) ≤ normSq (unifProbMeasure n (by omega)) f)
    (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    (hflip : ∀ u v : Fin n, Γ.Adj u v →
      Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) :
    ∃ g : Fin n' → Fin k → ℝ,
      IsCentred (unifProbMeasure n' (by omega)) g ∧
      (3 / 4 : ℝ) ≤ normSq (unifProbMeasure n' (by omega)) g ∧
      (∀ i : Fin n', vecNormSq (g i) ≤ 16 * κ) ∧
      (∀ u v : Fin n', (Γ.comap ι).Adj u v →
        Real.sqrt (sqDist g u v) ≤ (2 * ℓ (ι u) + 2 * ℓ (ι v)) / 2) := by
  classical
  let π := unifProbMeasure n (by omega)
  let π' := unifProbMeasure n' (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (by omega : 0 < n')
  have hn'_le_n : n' ≤ n := by
    have := Fintype.card_le_of_injective ι ι.injective
    simpa using this
  have hn'_le_nR : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'_le_n
  let C : Finset (Fin n) := Finset.univ.image ι
  have hC_card : C.card = n' := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_fin]
  have hCc_card : Cᶜ.card = n - n' := by
    have := Finset.card_compl C
    rw [Fintype.card_fin, hC_card] at this
    exact this
  have hCc_cardR : (Cᶜ.card : ℝ) = (n : ℝ) - (n' : ℝ) := by
    rw [hCc_card, Nat.cast_sub hn'_le_n]
  let μC : Fin k → ℝ := fun j => (1 / (n' : ℝ)) * ∑ i : Fin n', f (ι i) j
  let g : Fin n' → Fin k → ℝ := fun i j => 2 * (f (ι i) j - μC j)
  have hsumC : ∀ hfn : Fin n → ℝ, (∑ i : Fin n', hfn (ι i)) = ∑ v ∈ C, hfn v := fun hfn => by
    rw [Finset.sum_image (fun a _ b _ h => ι.injective h)]
  have hcent_raw : ∀ j : Fin k, (∑ v : Fin n, f v j) = 0 := fun j => by
    have hj := hcent j
    simp only [unifProbMeasure, one_div] at hj
    rw [← Finset.mul_sum] at hj
    have hinv : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hn_pos)
    exact (mul_eq_zero.mp hj).resolve_left hinv
  have hsumC_eq_neg : ∀ j : Fin k, (∑ i : Fin n', f (ι i) j) = - ∑ v ∈ Cᶜ, f v j := fun j => by
    rw [hsumC (fun v => f v j)]
    have hadd := Finset.sum_add_sum_compl C (fun v => f v j)
    rw [hcent_raw j] at hadd
    linarith
  have hμC_sq_le : vecNormSq μC ≤ 1 / (49 * κ) := by
    have hcs_coord : ∀ j : Fin k,
        (∑ v ∈ Cᶜ, f v j) ^ 2 ≤ (Cᶜ.card : ℝ) * ∑ v ∈ Cᶜ, (f v j) ^ 2 := fun j => by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Cᶜ (fun _ => (1 : ℝ)) (fun v => f v j)
      simpa [Finset.sum_const, nsmul_eq_mul] using h
    have hsum_sq : (∑ j : Fin k, (∑ v ∈ Cᶜ, f v j) ^ 2) ≤
        (Cᶜ.card : ℝ) ^ 2 * κ := by
      calc ∑ j : Fin k, (∑ v ∈ Cᶜ, f v j) ^ 2
          ≤ ∑ j : Fin k, (Cᶜ.card : ℝ) * ∑ v ∈ Cᶜ, (f v j) ^ 2 :=
            Finset.sum_le_sum fun j _ => hcs_coord j
        _ = (Cᶜ.card : ℝ) * ∑ j : Fin k, ∑ v ∈ Cᶜ, (f v j) ^ 2 := by rw [Finset.mul_sum]
        _ = (Cᶜ.card : ℝ) * ∑ v ∈ Cᶜ, vecNormSq (f v) := by
            congr 1; rw [Finset.sum_comm]; rfl
        _ ≤ (Cᶜ.card : ℝ) * ∑ _v ∈ Cᶜ, κ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hbound v) (Nat.cast_nonneg _)
        _ = (Cᶜ.card : ℝ) ^ 2 * κ := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hμ_eq : vecNormSq μC = (1 / (n' : ℝ) ^ 2) * ∑ j : Fin k, (∑ v ∈ Cᶜ, f v j) ^ 2 := by
      unfold vecNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [μC]
      rw [hsumC_eq_neg j]; ring
    have hfrac_le : (Cᶜ.card : ℝ) / (n' : ℝ) ≤ 1 / (7 * κ) := by
      have h7n : (7 / 8 : ℝ) * (n : ℝ) ≤ (n' : ℝ) := by nlinarith
      rw [hCc_cardR, div_le_div_iff₀ hn'_pos (by positivity)]
      nlinarith
    have hsq_le : ((Cᶜ.card : ℝ) / (n' : ℝ)) ^ 2 ≤ (1 / (7 * κ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hfrac_le 2
    rw [hμ_eq]
    calc (1 / (n' : ℝ) ^ 2) * ∑ j : Fin k, (∑ v ∈ Cᶜ, f v j) ^ 2
        ≤ (1 / (n' : ℝ) ^ 2) * ((Cᶜ.card : ℝ) ^ 2 * κ) :=
          mul_le_mul_of_nonneg_left hsum_sq (by positivity)
      _ = ((Cᶜ.card : ℝ) / (n' : ℝ)) ^ 2 * κ := by ring
      _ ≤ (1 / (7 * κ)) ^ 2 * κ := mul_le_mul_of_nonneg_right hsq_le (by linarith)
      _ = 1 / (49 * κ) := by field_simp; ring
  have hμC_le_1 : vecNormSq μC ≤ 1 / 49 :=
    hμC_sq_le.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · -- Centered on `π'`
    intro j
    simp only [unifProbMeasure, g, one_div]
    rw [← Finset.mul_sum]
    have hzero : (∑ i : Fin n', 2 * (f (ι i) j - μC j)) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
      dsimp only [μC]
      have hne : (n' : ℝ) ≠ 0 := ne_of_gt hn'_pos
      field_simp [hne]; ring
    rw [hzero, mul_zero]
  · -- `3/4 ≤ normSq π' g`
    have hsumV : (3 / 4 : ℝ) * (n : ℝ) ≤ ∑ v : Fin n, vecNormSq (f v) := by
      unfold normSq at hnorm
      simp only [unifProbMeasure, one_div] at hnorm
      rw [← Finset.mul_sum] at hnorm
      have := mul_le_mul_of_nonneg_left hnorm (le_of_lt hn_pos)
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp [hne] at this
      linarith
    have hsumCc : (∑ v ∈ Cᶜ, vecNormSq (f v)) ≤ (Cᶜ.card : ℝ) * κ := by
      calc ∑ v ∈ Cᶜ, vecNormSq (f v)
          ≤ ∑ _v ∈ Cᶜ, κ := Finset.sum_le_sum fun v _ => hbound v
        _ = (Cᶜ.card : ℝ) * κ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsumC_sq : (5 / 8 : ℝ) * (n : ℝ) ≤ ∑ i : Fin n', vecNormSq (f (ι i)) := by
      rw [hsumC (fun v => vecNormSq (f v))]
      have hadd := Finset.sum_add_sum_compl C (fun v => vecNormSq (f v))
      rw [hCc_cardR] at hsumCc
      nlinarith
    have havgC_sq : (5 / 8 : ℝ) ≤ (1 / (n' : ℝ)) * ∑ i : Fin n', vecNormSq (f (ι i)) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hn'_pos]
      nlinarith
    have hvar_id :
        normSq π' g =
          4 * ((1 / (n' : ℝ)) * (∑ i : Fin n', vecNormSq (f (ι i))) - vecNormSq μC) := by
      unfold normSq vecNormSq
      simp only [π', unifProbMeasure, g, one_div]
      rw [← Finset.mul_sum]
      have h1 : (∑ i : Fin n', ∑ j : Fin k, (2 * (f (ι i) j - μC j)) ^ 2) =
          4 * ((∑ i : Fin n', ∑ j : Fin k, (f (ι i) j) ^ 2) -
            (n' : ℝ) * ∑ j : Fin k, (μC j) ^ 2) := by
        have hstep : ∀ i : Fin n', ∑ j : Fin k, (2 * (f (ι i) j - μC j)) ^ 2 =
            4 * (∑ j : Fin k, (f (ι i) j) ^ 2 - 2 * ∑ j : Fin k, f (ι i) j * μC j +
              ∑ j : Fin k, (μC j) ^ 2) := fun i => by
          have : ∀ j : Fin k, (2 * (f (ι i) j - μC j)) ^ 2 =
              4 * ((f (ι i) j) ^ 2 - 2 * (f (ι i) j * μC j) + (μC j) ^ 2) := fun j => by ring
          simp_rw [this, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum]
        simp_rw [hstep, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hcross : (∑ i : Fin n', ∑ j : Fin k, f (ι i) j * μC j) =
            (n' : ℝ) * ∑ j : Fin k, (μC j) ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul]
          dsimp only [μC]
          have hne : (n' : ℝ) ≠ 0 := ne_of_gt hn'_pos
          field_simp [hne]
        rw [hcross]; ring
      rw [h1]
      have hne : (n' : ℝ) ≠ 0 := ne_of_gt hn'_pos
      field_simp [hne]
    rw [hvar_id]; linarith
  · -- `vecNormSq (g i) ≤ 16 * κ`
    intro i
    have hpw : vecNormSq (g i) ≤ 8 * (vecNormSq (f (ι i)) + vecNormSq μC) := by
      unfold vecNormSq
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [g]
      nlinarith [sq_nonneg (f (ι i) j + μC j)]
    have hbi := hbound (ι i)
    linarith
  · -- `(2 ℓ)`-Lipschitz on `Γ.comap ι`
    intro u v huv
    have hsd : sqDist g u v = 4 * sqDist f (ι u) (ι v) := by
      unfold sqDist; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [g]; ring
    rw [hsd, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hl := hflip (ι u) (ι v) huv
    linarith

/-- Giant-component scale comparison: for `2 ≤ n` and `n' ≤ n` with `20480 * (n - n') < 3 * n`,
we have `2 ≤ n'`, `n ≤ 2 * n'`, `max 4 ((clog 2 n)^2) ≤ max 4 (2 * (clog 2 n')^2)`, and
`2 ^ (sqrt (clog 2 n)) ≤ max 4 (2 ^ (sqrt (clog 2 n') + 1))`. -/
theorem giantComp_clog_sq_bound {n n' : ℕ} (hn : 2 ≤ n) (hle : n' ≤ n)
    (hgiant : 20480 * (n - n') < 3 * n) :
    2 ≤ n' ∧ n ≤ 2 * n' ∧
    max 4 ((Nat.clog 2 n) ^ 2) ≤ max 4 (2 * (Nat.clog 2 n') ^ 2) ∧
    2 ^ (Nat.sqrt (Nat.clog 2 n)) ≤ max 4 (2 ^ (Nat.sqrt (Nat.clog 2 n') + 1)) := by
  have hn'2 : 2 ≤ n' := by omega
  have h2n' : n ≤ 2 * n' := by omega
  have hcl_step : Nat.clog 2 n ≤ Nat.clog 2 n' + 1 := by
    have h1 : n ≤ 2 ^ (Nat.clog 2 n' + 1) := by
      have := Nat.le_pow_clog (by decide : 1 < 2) n'
      rw [pow_succ]; omega
    exact Nat.clog_le_of_le_pow h1
  refine ⟨hn'2, h2n', ?_, ?_⟩
  · by_cases hsmall : n ≤ 6826
    · have heq : n' = n := by omega
      rw [heq]
      have : (Nat.clog 2 n) ^ 2 ≤ 2 * (Nat.clog 2 n) ^ 2 := by omega
      exact max_le_max_left 4 this
    · have hn'_big : 4097 ≤ n' := by omega
      have hcl_ge : 13 ≤ Nat.clog 2 n' := by
        by_contra hlt
        have hle12 : Nat.clog 2 n' ≤ 12 := by omega
        have h1 : n' ≤ 2 ^ 12 :=
          (Nat.le_pow_clog (by decide : 1 < 2) n').trans (Nat.pow_le_pow_right (by decide) hle12)
        omega
      have hsq : (Nat.clog 2 n) ^ 2 ≤ 2 * (Nat.clog 2 n') ^ 2 := by
        have h1 : (Nat.clog 2 n) ^ 2 ≤ (Nat.clog 2 n' + 1) ^ 2 := Nat.pow_le_pow_left hcl_step 2
        nlinarith
      exact max_le_max_left 4 hsq
  · have hsqrt : Nat.sqrt (Nat.clog 2 n) ≤ Nat.sqrt (Nat.clog 2 n') + 1 := by
      by_contra hlt
      have hge : Nat.sqrt (Nat.clog 2 n') + 2 ≤ Nat.sqrt (Nat.clog 2 n) := by omega
      have hsq1 : (Nat.sqrt (Nat.clog 2 n') + 2) * (Nat.sqrt (Nat.clog 2 n') + 2) ≤
          Nat.clog 2 n :=
        (Nat.mul_le_mul hge hge).trans (Nat.sqrt_le (Nat.clog 2 n))
      have h2 : Nat.clog 2 n' < (Nat.sqrt (Nat.clog 2 n') + 1) * (Nat.sqrt (Nat.clog 2 n') + 1) :=
        Nat.lt_succ_sqrt (Nat.clog 2 n')
      nlinarith
    exact (Nat.pow_le_pow_right (by decide) hsqrt).trans (le_max_right _ _)

/-- Bridge from uniform integer cut balance & out-boundary cardinality to
`HasComponentSeparator Γ π B (1 - cNum / cDen)`. -/
theorem outBoundary_to_componentSep {n m cNum cDen : ℕ} (hn : 2 ≤ n) (hcDen : 1 ≤ cDen)
    {G : FSDigraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (S : Finset (Fin n)) {B : ℝ}
    (hbal : cNum * n ≤ cDen * min S.card Sᶜ.card)
    (hcut : ((G.outBoundary S).card : ℝ) ≤ B) :
    HasComponentSeparator Γ (unifProbMeasure n (by omega)) B (1 - (cNum : ℝ) / (cDen : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcD_pos : (0 : ℝ) < (cDen : ℝ) := by exact_mod_cast hcDen
  have hm : ∀ T : Finset (Fin n),
      (unifProbMeasure n (by omega)).measure T = (T.card : ℝ) / (n : ℝ) := fun T => by
    unfold ProbMeasure.measure unifProbMeasure
    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_comm]
  have hbalR : (cNum : ℝ) / (cDen : ℝ) ≤
      min ((unifProbMeasure n (by omega)).measure S)
          ((unifProbMeasure n (by omega)).measure Sᶜ) := by
    rw [hm S, hm Sᶜ, le_min_iff]
    have hbal' : (cNum : ℝ) * (n : ℝ) ≤ (cDen : ℝ) * ((min S.card Sᶜ.card : ℕ) : ℝ) := by
      exact_mod_cast hbal
    have h1 : ((min S.card Sᶜ.card : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast min_le_left _ _
    have h2 : ((min S.card Sᶜ.card : ℕ) : ℝ) ≤ (Sᶜ.card : ℝ) := by exact_mod_cast min_le_right _ _
    constructor
    · rw [div_le_div_iff₀ hcD_pos hn_pos]; nlinarith
    · rw [div_le_div_iff₀ hcD_pos hn_pos]; nlinarith
  exact componentSeparator_of_outBoundary hbi (unifProbMeasure n (by omega)) S hbalR hcut

private theorem outBoundary_to_componentSep_655360 {n m : ℕ} (hn : 2 ≤ n)
    {G : FSDigraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (S : Finset (Fin n)) {B : ℝ}
    (hbal : 3 * n ≤ 655360 * min S.card Sᶜ.card)
    (hcut : ((G.outBoundary S).card : ℝ) ≤ B) :
    HasComponentSeparator Γ (unifProbMeasure n (by omega)) B (1 - 3 / 655360) := by
  have h := outBoundary_to_componentSep (cNum := 3) (cDen := 655360) hn (by omega) hbi S hbal hcut
  simpa only [Nat.cast_ofNat] using h

private theorem outBoundary_to_componentSep_671088640 {n m : ℕ} (hn : 2 ≤ n)
    {G : FSDigraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (S : Finset (Fin n)) {B : ℝ}
    (hbal : 9 * n ≤ 671088640 * min S.card Sᶜ.card)
    (hcut : ((G.outBoundary S).card : ℝ) ≤ B) :
    HasComponentSeparator Γ (unifProbMeasure n (by omega)) B (1 - 9 / 671088640) := by
  have h := outBoundary_to_componentSep (cNum := 9) (cDen := 671088640)
    hn (by omega) hbi S hbal hcut
  simpa only [Nat.cast_ofNat] using h

/-- On a bidirected graph `(G, Γ)`, `Reachable` on the corresponding `BlockFlow.Digraph`
holds iff `Γ.Reachable u v`. -/
private theorem bidirected_reachable_iff {n m : ℕ} {G : FSDigraph n m}
    {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ) (u v : Fin n) :
    Reachable (⟨G.tail, G.head⟩ : BlockFlow.Digraph n m) u v ↔ Γ.Reachable u v := by
  let GB : BlockFlow.Digraph n m := ⟨G.tail, G.head⟩
  change Reachable GB u v ↔ Γ.Reachable u v
  constructor
  · intro h
    induction h with
    | refl _ => exact SimpleGraph.Reachable.refl _
    | step e ht hh _ ih =>
      have hadj : Γ.Adj (GB.tail e) (GB.head e) := hbi.adj_of_arc e
      rw [ht, hh] at hadj
      exact (SimpleGraph.Adj.reachable hadj).trans ih
  · rintro ⟨w⟩
    induction w with
    | nil => exact Reachable.refl _
    | cons hadj _ ih =>
      obtain ⟨e, ht, hh⟩ := hbi.exists_arc _ _ hadj
      exact Reachable.step e ht hh ih

/-! ## Section 2: Compiled `O(n + m)` Giant-Component Reduction Adapter -/

/-! ### 2.1 Reusable `O(n)` / `O(m)` Primitives (Copy, Replicate, Component Count, Argmax) -/

private def fscCopyWord (xs : List ℕ) (i : ℕ) : ℕ := xs.getD i 0
private def fscCopyWork (xs : List ℕ) : ℕ := 3 * xs.length + 4
private instance : Growth fscCopyWork := by unfold fscCopyWork; infer_instance

private noncomputable def fscCopyKeepReg :
    VerifiedRegion (fun xs : List ℕ => (xs, (List.range xs.length).map (fscCopyWord xs))) :=
  verified_bounded(Algorithm.fillRows (fun xs : List ℕ => xs.length) fscCopyWord,
    fscCopyWork, fill_cost (fun xs : List ℕ => xs.length) fscCopyWord)

private theorem fscCopy_eq (xs : List ℕ) : (List.range xs.length).map (fscCopyWord xs) = xs := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [List.getElem_map, List.getElem_range]
  unfold fscCopyWord
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]

private def fscConstWord (p : ℕ × ℕ) (_ : ℕ) : ℕ := p.2
private def fscConstWork (p : ℕ × ℕ) : ℕ := 3 * p.1 + 4
private instance : Growth fscConstWork := by unfold fscConstWork; infer_instance

private noncomputable def fscConstFillReg :
    VerifiedRegion (fun p : ℕ × ℕ => (p, (List.range p.1).map (fscConstWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : ℕ × ℕ => p.1) fscConstWord,
    fscConstWork, fill_cost (fun p : ℕ × ℕ => p.1) fscConstWord)

private noncomputable def fscReplicateReg :
    VerifiedRegion (fun p : ℕ × ℕ => List.replicate p.1 p.2) :=
  (fscConstFillReg.thenDo (verified_action (fun z : (ℕ × ℕ) × List ℕ => z.2))).congr (fun p => by
    change (List.range p.1).map (fun _ => p.2) = List.replicate p.1 p.2
    rw [List.map_const', List.length_range])

private theorem fscReplicateReg_cost (p : ℕ × ℕ) :
    fscReplicateReg.plan.cost p ≤ 3 * p.1 + 5 := by
  dsimp only [fscReplicateReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  change fscConstWork p + 1 ≤ 3 * p.1 + 5
  unfold fscConstWork; omega

private theorem fscGetD_map_range {α : Type} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

private theorem fscSizeOK_list {B : ℕ} {xs : List ℕ}
    (hlen : xs.length < B) (hmem : ∀ x ∈ xs, x < B) : SizeOK B xs :=
  SizeOK.list_iff.mpr ⟨hlen, hmem⟩

private theorem fscSizeOK_set {B : ℕ} {xs : List ℕ} (hxs : SizeOK B xs) (idx val : ℕ)
    (hv : val < B) : SizeOK B (xs.set idx val) := by
  obtain ⟨hlen, hmem⟩ := SizeOK.list_iff.mp hxs
  refine SizeOK.list_iff.mpr ⟨by simp [hlen], fun y hy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  rw [List.getElem_set]
  split_ifs
  · exact hv
  · exact hmem _ (List.getElem_mem (by simpa using hi))

private theorem fscGetD_set (xs : List ℕ) (idx val i : ℕ) (hidx : idx < xs.length) :
    (xs.set idx val).getD i 0 = if i = idx then val else xs.getD i 0 := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set]
    by_cases heq : idx = i
    · rw [if_pos heq, if_pos heq.symm]
    · rw [if_neg heq, if_neg (Ne.symm heq), List.getD_eq_getElem _ _ hi]
  · rw [if_neg (by omega),
      List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by omega)]

private theorem fscCountdown_run_succ {A : Type} (step : A → A) (k : ℕ) (s : A) :
    Countdown.run (fun _ => 0) step (k + 1) s = step (Countdown.run (fun _ => 0) step k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    change Countdown.run (fun _ => 0) step (k + 1) (step s) = _
    exact ih (step s)

private theorem fscCountdown_charge_const_one {A : Type} (flag : A → ℕ) (step : A → A)
    (cost : A → ℕ) (hcost : ∀ s, cost s ≤ 1) (k : ℕ) (s : A) :
    Countdown.charge flag step cost k s ≤ 3 * k + 1 := by
  induction k generalizing s with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    simp only [Countdown.charge]
    split_ifs
    · have := ih (step s); have := hcost s; omega
    · omega

/-- Component-size counting loop: `((rem, v), (compL, szArr))` increments `szArr[compL[v]]`. -/
private abbrev FSCCompCntState := (ℕ × ℕ) × (List ℕ × List ℕ)
private def fscCompCntRem (s : FSCCompCntState) : ℕ := s.1.1
private def fscCompCntFlag (_ : FSCCompCntState) : ℕ := 0

private def fscCompCntStep (s : FSCCompCntState) : FSCCompCntState :=
  let rem := s.1.1; let v := s.1.2
  let compL := s.2.1; let szArr := s.2.2
  let c := compL.getD v 0
  let cur := szArr.getD c 0
  ((rem - 1, v + 1), (compL, szArr.set c (cur + 1)))

private noncomputable def fscCompCntStepReg : VerifiedRegion fscCompCntStep :=
  verified_action(fscCompCntStep)

private noncomputable def fscCompCntProbe :
    CheckedProbe (Countdown.more fscCompCntRem fscCompCntFlag) :=
  compile_checked_probe(Countdown.more fscCompCntRem fscCompCntFlag)

private def fscCompCntBound :
    IterationBound (Kernel.call fscCompCntStep fscCompCntStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2 ∧
    SizeOK m s.2.1 ∧ SizeOK (m + k) s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h12.widen (by omega), h21, h22.widen (by omega)⟩
  step := by
    intro m k s y j ⟨hm, hrem, hv, hcomp, hsz⟩ hrun
    rcases hrun with ⟨rfl, _⟩
    have hrv := SizeOK.nat_iff.mp hrem
    have hvv := SizeOK.nat_iff.mp hv
    have hcv := sizeOK_getD_lt hsz (by omega) (s.2.1.getD s.1.2 0)
    unfold fscCompCntStep; dsimp only
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hcomp,
      fscSizeOK_set (hsz.widen (by omega)) _ _ (by omega)⟩
  fits := by
    intro m k s _ ⟨_, hrem, hv, hcomp, hsz⟩
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), hv.widen (by omega)⟩,
       SizeOK.pair_iff.mpr ⟨hcomp.widen (by omega), hsz.widen (by omega)⟩⟩

private instance : Growth fscCompCntRem := by unfold fscCompCntRem; infer_instance

private noncomputable def fscCompCntLoopReg :
    VerifiedRegion (Countdown.output fscCompCntRem fscCompCntFlag fscCompCntStep) :=
  VerifiedRegion.countdown fscCompCntRem fscCompCntFlag fscCompCntStep fscCompCntStepReg
    fscCompCntProbe (fun _ _ => rfl) fscCompCntBound

private theorem fscCompCnt_spec (n numComps : ℕ) (compL : List ℕ)
    (hnc : numComps ≤ n) (hlt : ∀ v : Fin n, compL.getD v.val 0 < numComps) :
    let out := (Countdown.output fscCompCntRem fscCompCntFlag fscCompCntStep
      ((n, 0), (compL, List.replicate n 0))).2.2
    out.length = n ∧
    ∀ c < numComps, out.getD c 0 =
      (Finset.univ.filter fun v : Fin n => compL.getD v.val 0 = c).card := by
  have hinv : ∀ k ≤ n,
      let s := Countdown.run fscCompCntFlag fscCompCntStep k ((n, 0), (compL, List.replicate n 0))
      s.1 = (n - k, k) ∧ s.2.1 = compL ∧ s.2.2.length = n ∧
      ∀ c < numComps, s.2.2.getD c 0 =
        (Finset.univ.filter fun v : Fin n => v.val < k ∧ compL.getD v.val 0 = c).card := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨rfl, rfl, by simp [Countdown.run], fun c hc => ?_⟩
      change (List.replicate n 0).getD c 0 = _
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
      symm; apply Finset.card_eq_zero.mpr; ext v; simp
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2, hlen, hcnt⟩ := ih (by omega)
      have hstep : Countdown.run fscCompCntFlag fscCompCntStep (k + 1)
          ((n, 0), (compL, List.replicate n 0)) =
          fscCompCntStep (Countdown.run fscCompCntFlag fscCompCntStep k
            ((n, 0), (compL, List.replicate n 0))) :=
        fscCountdown_run_succ fscCompCntStep k _
      rw [hstep]
      set s := Countdown.run fscCompCntFlag fscCompCntStep k ((n, 0), (compL, List.replicate n 0))
      unfold fscCompCntStep; dsimp only; rw [h1, h2]
      refine ⟨Prod.ext (by omega) rfl, rfl, by simp [hlen], fun c hc => ?_⟩
      set ck := compL.getD k 0
      have hck_lt : ck < n := (hlt ⟨k, by omega⟩).trans_le hnc
      rw [fscGetD_set s.2.2 ck (s.2.2.getD ck 0 + 1) c (by omega)]
      have hfilt : (Finset.univ.filter fun v : Fin n => v.val < k + 1 ∧ compL.getD v.val 0 = c) =
          if c = ck then
            insert ⟨k, by omega⟩
              (Finset.univ.filter fun v : Fin n => v.val < k ∧ compL.getD v.val 0 = c)
          else
            Finset.univ.filter fun v : Fin n => v.val < k ∧ compL.getD v.val 0 = c := by
        split_ifs with heq
        · ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          constructor
          · rintro ⟨hlt', hce⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with hlt'' | heqv
            · exact Or.inr ⟨hlt'', hce⟩
            · exact Or.inl heqv
          · rintro (rfl | ⟨hlt', hce⟩)
            · exact ⟨by omega, heq.symm⟩
            · exact ⟨by omega, hce⟩
        · ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt', hce⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with hlt'' | heqv
            · exact ⟨hlt'', hce⟩
            · exfalso; apply heq; dsimp only [ck]; rw [← heqv]; exact hce.symm
          · rintro ⟨hlt', hce⟩; exact ⟨by omega, hce⟩
      rw [hfilt]
      split_ifs with heq
      · rw [heq, Finset.card_insert_of_notMem (by simp), hcnt ck (by rw [← heq]; exact hc)]
      · exact hcnt c hc
  have hfin := hinv n le_rfl
  refine ⟨hfin.2.2.1, fun c hc => ?_⟩
  have h := hfin.2.2.2 c hc
  have hall : (Finset.univ.filter fun v : Fin n => v.val < n ∧ compL.getD v.val 0 = c) =
      Finset.univ.filter fun v : Fin n => compL.getD v.val 0 = c := by ext v; simp
  rwa [hall] at h

/-- Find `(maxSz, cStar)` = argmax of `szArr[0 .. numComps - 1]` via `foldPlan`. -/
private def fscArgmaxStep (z : ℕ × List ℕ) (acc : ℕ × ℕ) (c : ℕ) : ℕ × ℕ :=
  let sz := z.2.getD c 0
  if acc.1 < sz then (sz, c) else acc

private def fscArgmaxWork (z : (ℕ × List ℕ) × (ℕ × ℕ)) : ℕ := 4 * z.1.1 + 3
private instance : Growth fscArgmaxWork := by unfold fscArgmaxWork; infer_instance

private noncomputable def fscArgmaxReg :
    VerifiedRegion (fun z : (ℕ × List ℕ) × (ℕ × ℕ) =>
      (z.1, (List.range z.1.1).foldl (fscArgmaxStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun z : ℕ × List ℕ => z.1) fscArgmaxStep,
    fscArgmaxWork, foldPlan_cost (fun z : ℕ × List ℕ => z.1) fscArgmaxStep)

private theorem fscArgmax_spec (numComps : ℕ) (hnc : 1 ≤ numComps) (szArr : List ℕ)
    (hpos : ∀ c < numComps, 1 ≤ szArr.getD c 0) :
    let res := (List.range numComps).foldl (fscArgmaxStep (numComps, szArr)) (0, 0)
    res.2 < numComps ∧ res.1 = szArr.getD res.2 0 ∧
    ∀ c < numComps, szArr.getD c 0 ≤ res.1 := by
  have hinv : ∀ k ≤ numComps,
      let r := (List.range k).foldl (fscArgmaxStep (numComps, szArr)) (0, 0)
      (k = 0 → r = (0, 0)) ∧
      (1 ≤ k → r.2 < k ∧ r.1 = szArr.getD r.2 0) ∧
      (∀ c < k, szArr.getD c 0 ≤ r.1) := by
    intro k; induction k with
    | zero => intro _; refine ⟨fun _ => rfl, fun h => by omega, fun _ h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨h0, h1, h2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set r := (List.range k).foldl (fscArgmaxStep (numComps, szArr)) (0, 0)
      unfold fscArgmaxStep; dsimp only
      refine ⟨fun h => by omega, fun _ => ?_, fun c hc => ?_⟩
      · split_ifs with hlt
        · exact ⟨by omega, rfl⟩
        · by_cases hk0 : k = 0
          · subst hk0; rw [h0 rfl] at hlt; dsimp only at hlt
            have := hpos 0 (by omega); omega
          · obtain ⟨h1a, h1b⟩ := h1 (by omega)
            exact ⟨by omega, h1b⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt' | rfl
        · split_ifs with hlt <;> [exact (h2 c hlt').trans (le_of_lt hlt); exact h2 c hlt']
        · split_ifs with hlt <;> [exact le_rfl; omega]
  have hfin := hinv numComps le_rfl
  exact ⟨(hfin.2.1 hnc).1, (hfin.2.1 hnc).2, hfin.2.2⟩

/-! ### 2.2 Case 1 (No Giant Component): Greedy Component Bipartition (`|∂⁺ T| = 0`) -/

/-- State `(found, c0, pref)`: first `c0 < numComps` with `3 * n ≤ 20480 * (∑_{c ≤ c0} sz[c])`. -/
private def fscGreedyStep (z : (ℕ × ℕ) × List ℕ) (acc : ℕ × ℕ × ℕ) (c : ℕ) : ℕ × ℕ × ℕ :=
  let n := z.1.1; let sz := z.2.getD c 0
  if acc.1 = 1 then acc
  else
    let pref' := acc.2.2 + sz
    if 3 * n ≤ 20480 * pref' then (1, c, pref') else (0, c, pref')

private def fscGreedyWork (z : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ × ℕ)) : ℕ := 4 * z.1.1.2 + 3
private instance : Growth fscGreedyWork := by unfold fscGreedyWork; infer_instance

private noncomputable def fscGreedyReg :
    VerifiedRegion (fun z : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ × ℕ) =>
      (z.1, (List.range z.1.1.2).foldl (fscGreedyStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun z : (ℕ × ℕ) × List ℕ => z.1.2) fscGreedyStep,
    fscGreedyWork, foldPlan_cost (fun z : (ℕ × ℕ) × List ℕ => z.1.2) fscGreedyStep)

private theorem fscGreedy_spec (n numComps : ℕ) (hn : 2 ≤ n) (szArr : List ℕ)
    (hsum : (∑ c ∈ Finset.range numComps, szArr.getD c 0) = n) :
    let res := (List.range numComps).foldl (fscGreedyStep ((n, numComps), szArr)) (0, 0, 0)
    res.1 = 1 ∧ res.2.1 < numComps ∧
    res.2.2 = ∑ c ∈ Finset.range (res.2.1 + 1), szArr.getD c 0 ∧
    3 * n ≤ 20480 * res.2.2 ∧
    20480 * (∑ c ∈ Finset.range res.2.1, szArr.getD c 0) < 3 * n := by
  have hinv : ∀ k ≤ numComps,
      let r := (List.range k).foldl (fscGreedyStep ((n, numComps), szArr)) (0, 0, 0)
      (r.1 = 0 → r.2.2 = ∑ c ∈ Finset.range k, szArr.getD c 0 ∧ 20480 * r.2.2 < 3 * n) ∧
      (r.1 = 1 → r.2.1 < k ∧ r.2.2 = ∑ c ∈ Finset.range (r.2.1 + 1), szArr.getD c 0 ∧
        3 * n ≤ 20480 * r.2.2 ∧
        20480 * (∑ c ∈ Finset.range r.2.1, szArr.getD c 0) < 3 * n) ∧
      (r.1 = 0 ∨ r.1 = 1) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨fun _ => ⟨by simp, by dsimp; omega⟩, fun h => by simp at h, Or.inl rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨h0, h1, h01⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set r := (List.range k).foldl (fscGreedyStep ((n, numComps), szArr)) (0, 0, 0)
      unfold fscGreedyStep; dsimp only
      rcases h01 with hr0 | hr1
      · rw [if_neg (by omega)]
        obtain ⟨hpref, hlt⟩ := h0 hr0
        have hsum_succ : r.2.2 + szArr.getD k 0 =
            ∑ c ∈ Finset.range (k + 1), szArr.getD c 0 := by
          rw [Finset.sum_range_succ, hpref]
        split_ifs with hge
        · refine ⟨fun h => by simp at h,
            fun _ => ⟨by dsimp only; omega, hsum_succ, hge, by rwa [← hpref]⟩, Or.inr rfl⟩
        · refine ⟨fun _ => ⟨hsum_succ, by dsimp only; omega⟩,
            fun h => by simp at h, Or.inl rfl⟩
      · rw [if_pos hr1]
        obtain ⟨h1a, h1b, h1c, h1d⟩ := h1 hr1
        exact ⟨fun h => by omega, fun _ => ⟨by omega, h1b, h1c, h1d⟩, Or.inr hr1⟩
  have hfin := hinv numComps le_rfl
  rcases hfin.2.2 with h0 | h1
  · obtain ⟨hpref, hlt⟩ := hfin.1 h0
    rw [hsum] at hpref; omega
  · exact ⟨h1, hfin.2.1 h1⟩

private def fscCase1CutWord (z : (ℕ × ℕ × ℕ) × List ℕ) (v : ℕ) : ℕ × ℕ :=
  let c0 := z.1.2.1; let mode := z.1.2.2; let c := z.2.getD v 0
  let inT := if mode = 1 then (if c ≤ c0 then 1 else 0) else (if c = c0 then 1 else 0)
  (inT, 0)

private def fscCase1CutWork (z : (ℕ × ℕ × ℕ) × List ℕ) : ℕ := 3 * z.1.1 + 4
private instance : Growth fscCase1CutWork := by unfold fscCase1CutWork; infer_instance

private noncomputable def fscCase1CutReg :
    VerifiedRegion (fun z : (ℕ × ℕ × ℕ) × List ℕ =>
      (z, (List.range z.1.1).map (fscCase1CutWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : (ℕ × ℕ × ℕ) × List ℕ => z.1.1) fscCase1CutWord,
    fscCase1CutWork, fill_cost (fun z : (ℕ × ℕ × ℕ) × List ℕ => z.1.1) fscCase1CutWord)

private def fscCase1Fn (z : (ℕ × ℕ) × List ℕ × List ℕ) : Output :=
  let n := z.1.1; let numComps := z.1.2; let compL := z.2.1; let szArr := z.2.2
  let gr := (List.range numComps).foldl (fscGreedyStep ((n, numComps), szArr)) (0, 0, 0)
  let mode := if 20480 * gr.2.2 ≤ 20477 * n then 1 else 0
  let cutOut := (List.range n).map (fscCase1CutWord ((n, gr.2.1, mode), compL))
  (1, 1, cutOut, [])

private noncomputable def fscCase1Reg : VerifiedRegion fscCase1Fn :=
  ((verified_moving_action (fun z : (ℕ × ℕ) × List ℕ × List ℕ =>
      ((((z.1.1, z.1.2), z.2.2), ((0 : ℕ), (0 : ℕ), (0 : ℕ))), (z.1.1, z.2.1))))
    |>.thenDo (fscGreedyReg.first (ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × List ℕ) =>
        let n := z.2.1; let gr := z.1.2
        let mode := if 20480 * gr.2.2 ≤ 20477 * n then 1 else 0
        (((n, gr.2.1, mode), z.2.2), (0 : ℕ))))
    |>.thenDo (fscCase1CutReg.first ℕ)
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ × ℕ) × List ℕ) × List (ℕ × ℕ)) × ℕ => (z.2, z.1.2)))
    |>.thenDo (fsSepPairFillReg.first (List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) => (((1 : ℕ), (1 : ℕ), z.2, z.1.2) : Output))))
    |>.congr (fun z => by
      unfold fscCase1Fn; dsimp only
      have h0 : (List.range 0).map (fsSepPairWord 0) = [] := rfl
      rw [h0])

private theorem fscCase1Reg_cost (z : (ℕ × ℕ) × List ℕ × List ℕ) :
    fscCase1Reg.plan.cost z ≤ 3 * z.1.1 + 4 * z.1.2 + 20 := by
  dsimp only [fscCase1Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((((1 + (4 * z.1.2 + 3)) + 1) + (3 * z.1.1 + 4)) + 1) + (3 * 0 + 4)) + 1) ≤ _
  omega

/-! ### 2.3 Case 2 (Giant Component): Re-indexing, Subgraph Extraction & Lifting -/

/-- Re-index vertices belonging to giant component `cStar`:
state `((rem, v, cnt, cStar), (compL, v2new, new2v))`. -/
private abbrev FSCReidxState := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
private def fscReidxRem (s : FSCReidxState) : ℕ := s.1.1
private def fscReidxFlag (_ : FSCReidxState) : ℕ := 0

private def fscReidxStep (s : FSCReidxState) : FSCReidxState :=
  let rem := s.1.1; let v := s.1.2.1; let cnt := s.1.2.2.1; let cStar := s.1.2.2.2
  let compL := s.2.1; let v2new := s.2.2.1; let new2v := s.2.2.2
  if compL.getD v 0 = cStar then
    ((rem - 1, v + 1, cnt + 1, cStar), (compL, v2new.set v cnt, new2v.set cnt v))
  else
    ((rem - 1, v + 1, cnt, cStar), (compL, v2new, new2v))

private noncomputable def fscReidxStepReg : VerifiedRegion fscReidxStep :=
  verified_action(fscReidxStep)

private noncomputable def fscReidxProbe :
    CheckedProbe (Countdown.more fscReidxRem fscReidxFlag) :=
  compile_checked_probe(Countdown.more fscReidxRem fscReidxFlag)

private def fscReidxBound :
    IterationBound (Kernel.call fscReidxStep fscReidxStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
    SizeOK (m + k) s.1.2.2.1 ∧ SizeOK m s.1.2.2.2 ∧
    SizeOK m s.2.1 ∧ SizeOK (m + k) s.2.2.1 ∧ SizeOK (m + k) s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h1221.widen (by omega), h1222,
      h21, h221.widen (by omega), h222.widen (by omega)⟩
  step := by
    intro m k s y j ⟨hm, hrem, hv, hcnt, hcs, hcomp, hv2n, hn2v⟩ hrun
    rcases hrun with ⟨rfl, _⟩
    have hrv := SizeOK.nat_iff.mp hrem
    have hvv := SizeOK.nat_iff.mp hv
    have hcv := SizeOK.nat_iff.mp hcnt
    unfold fscReidxStep; dsimp only
    by_cases hcond : s.2.1.getD s.1.2.1 0 = s.1.2.2.2
    · rw [if_pos hcond]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hcs, hcomp,
        fscSizeOK_set (hv2n.widen (by omega)) _ _ (by omega),
        fscSizeOK_set (hn2v.widen (by omega)) _ _ (by omega)⟩
    · rw [if_neg hcond]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        hcnt.widen (by omega), hcs, hcomp, hv2n.widen (by omega), hn2v.widen (by omega)⟩
  fits := by
    intro m k s _ ⟨_, hrem, hv, hcnt, hcs, hcomp, hv2n, hn2v⟩
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hcnt.widen (by omega), hcs.widen (by omega)⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hcomp.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hv2n.widen (by omega), hn2v.widen (by omega)⟩⟩⟩

private instance : Growth fscReidxRem := by unfold fscReidxRem; infer_instance

private noncomputable def fscReidxLoopReg :
    VerifiedRegion (Countdown.output fscReidxRem fscReidxFlag fscReidxStep) :=
  VerifiedRegion.countdown fscReidxRem fscReidxFlag fscReidxStep fscReidxStepReg fscReidxProbe
    (fun _ _ => by unfold fscReidxRem fscReidxStep; dsimp only; split_ifs <;> rfl) fscReidxBound

private theorem fscReidx_spec (n cStar : ℕ) (compL : List ℕ) :
    let init : FSCReidxState :=
      ((n, 0, 0, cStar), (compL, List.replicate n 0, List.replicate n 0))
    let out := Countdown.output fscReidxRem fscReidxFlag fscReidxStep init
    let n' := out.1.2.2.1
    let v2new := out.2.2.1
    let new2v := out.2.2.2
    n' = (Finset.univ.filter fun v : Fin n => compL.getD v.val 0 = cStar).card ∧
    v2new.length = n ∧ new2v.length = n ∧
    (∀ i < n', new2v.getD i 0 < n) ∧
    (∀ i < n', compL.getD (new2v.getD i 0) 0 = cStar) ∧
    (∀ i < n', v2new.getD (new2v.getD i 0) 0 = i) ∧
    (∀ v : Fin n, compL.getD v.val 0 = cStar →
      v2new.getD v.val 0 < n' ∧ new2v.getD (v2new.getD v.val 0) 0 = v.val) := by
  set init : FSCReidxState :=
    ((n, 0, 0, cStar), (compL, List.replicate n 0, List.replicate n 0))
  have hinv : ∀ k ≤ n,
      let s := Countdown.run fscReidxFlag fscReidxStep k init
      let cnt := s.1.2.2.1
      let v2n := s.2.2.1
      let n2v := s.2.2.2
      s.1.1 = n - k ∧ s.1.2.1 = k ∧ s.1.2.2.2 = cStar ∧ s.2.1 = compL ∧
      cnt = (Finset.univ.filter fun v : Fin n => v.val < k ∧ compL.getD v.val 0 = cStar).card ∧
      cnt ≤ k ∧ v2n.length = n ∧ n2v.length = n ∧
      (∀ i < cnt, n2v.getD i 0 < k) ∧
      (∀ i < cnt, compL.getD (n2v.getD i 0) 0 = cStar) ∧
      (∀ i < cnt, v2n.getD (n2v.getD i 0) 0 = i) ∧
      (∀ v : Fin n, v.val < k → compL.getD v.val 0 = cStar →
        v2n.getD v.val 0 < cnt ∧ n2v.getD (v2n.getD v.val 0) 0 = v.val) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨rfl, rfl, rfl, rfl, ?_, le_rfl,
        by simp [Countdown.run, init], by simp [Countdown.run, init],
        fun _ h => by simp [Countdown.run, init] at h,
        fun _ h => by simp [Countdown.run, init] at h,
        fun _ h => by simp [Countdown.run, init] at h,
        fun _ h => by omega⟩
      symm; apply Finset.card_eq_zero.mpr; ext v; simp
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2, h3, h4, hcnt, hcnt_le, hl1, hl2, hlt, hcmp, hinv1, hinv2⟩ := ih (by omega)
      have hstep : Countdown.run fscReidxFlag fscReidxStep (k + 1) init =
          fscReidxStep (Countdown.run fscReidxFlag fscReidxStep k init) :=
        fscCountdown_run_succ fscReidxStep k init
      rw [hstep]
      set s := Countdown.run fscReidxFlag fscReidxStep k init
      unfold fscReidxStep; dsimp only; rw [h1, h2, h3, h4]
      by_cases hc : compL.getD k 0 = cStar
      · rw [if_pos hc]
        have hcard : s.1.2.2.1 + 1 =
            (Finset.univ.filter fun v : Fin n =>
              v.val < k + 1 ∧ compL.getD v.val 0 = cStar).card := by
          have hf : (Finset.univ.filter fun v : Fin n =>
              v.val < k + 1 ∧ compL.getD v.val 0 = cStar) =
            insert ⟨k, by omega⟩
              (Finset.univ.filter fun v : Fin n => v.val < k ∧ compL.getD v.val 0 = cStar) := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            constructor
            · rintro ⟨hv, hcv⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt' | rfl
              · exact Or.inr ⟨hlt', hcv⟩
              · exact Or.inl rfl
            · rintro (rfl | ⟨hv, hcv⟩)
              · exact ⟨by omega, hc⟩
              · exact ⟨by omega, hcv⟩
          rw [hf, Finset.card_insert_of_notMem (by simp), ← hcnt]
        have hget_n2v : ∀ i < s.1.2.2.1 + 1,
            (s.2.2.2.set s.1.2.2.1 k).getD i 0 =
              if i = s.1.2.2.1 then k else s.2.2.2.getD i 0 := fun i _ =>
          fscGetD_set s.2.2.2 s.1.2.2.1 k i (by omega)
        have hget_v2n : ∀ x < n,
            (s.2.2.1.set k s.1.2.2.1).getD x 0 =
              if x = k then s.1.2.2.1 else s.2.2.1.getD x 0 := fun x _ =>
          fscGetD_set s.2.2.1 k s.1.2.2.1 x (by omega)
        refine ⟨by dsimp; omega, rfl, rfl, rfl, hcard, by dsimp; omega,
          by simp [hl1], by simp [hl2], ?_, ?_, ?_, ?_⟩
        · intro i hi; dsimp only at hi ⊢; rw [hget_n2v i hi]
          split_ifs with heq
          · omega
          · have := hlt i (by omega); omega
        · intro i hi; dsimp only at hi ⊢; rw [hget_n2v i hi]
          split_ifs with heq
          · exact hc
          · exact hcmp i (by omega)
        · intro i hi; dsimp only at hi ⊢; rw [hget_n2v i hi]
          split_ifs with heq
          · subst heq; rw [hget_v2n k (by omega), if_pos rfl]
          · have hlti := hlt i (by omega)
            rw [hget_v2n _ (by omega), if_neg (by omega)]
            exact hinv1 i (by omega)
        · intro v hv hcv; dsimp only
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt' | heq
          · obtain ⟨hva, hvb⟩ := hinv2 v hlt' hcv
            rw [hget_v2n v.val v.isLt, if_neg (by omega)]
            refine ⟨by omega, ?_⟩
            rw [hget_n2v _ (by omega), if_neg (by omega)]; exact hvb
          · rw [hget_v2n v.val v.isLt, if_pos heq]
            refine ⟨by omega, ?_⟩
            rw [hget_n2v _ (by omega), if_pos rfl, heq]
      · rw [if_neg hc]
        have hcard : s.1.2.2.1 =
            (Finset.univ.filter fun v : Fin n =>
              v.val < k + 1 ∧ compL.getD v.val 0 = cStar).card := by
          have hf : (Finset.univ.filter fun v : Fin n =>
              v.val < k + 1 ∧ compL.getD v.val 0 = cStar) =
            Finset.univ.filter fun v : Fin n => v.val < k ∧ compL.getD v.val 0 = cStar := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hv, hcv⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt' | heq
              · exact ⟨hlt', hcv⟩
              · exfalso; apply hc; rw [← heq]; exact hcv
            · rintro ⟨hv, hcv⟩; exact ⟨by omega, hcv⟩
          rw [hf, hcnt]
        refine ⟨by change n - k - 1 = n - (k + 1); omega, rfl, rfl, rfl, hcard,
          by change s.1.2.2.1 ≤ k + 1; omega, hl1, hl2,
          fun i hi => by dsimp only at hi ⊢; have := hlt i hi; omega, hcmp, hinv1,
          fun v hv hcv => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt' | heq
        · exact hinv2 v hlt' hcv
        · exfalso; apply hc; rw [← heq]; exact hcv
  have hfin := hinv n le_rfl
  have hall : (Finset.univ.filter fun v : Fin n => v.val < n ∧ compL.getD v.val 0 = cStar) =
      Finset.univ.filter fun v : Fin n => compL.getD v.val 0 = cStar := by ext v; simp
  refine ⟨by rw [← hall]; exact hfin.2.2.2.2.1, hfin.2.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2.1,
    hfin.2.2.2.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2.2.2.2.1,
    fun v hcv => hfin.2.2.2.2.2.2.2.2.2.2.2 v v.isLt hcv⟩

/-- Extract arcs inside giant component `cStar`:
state `((rem, e, m', cStar), (tailL, headL, compL, v2new, tailC, headC))`. -/
private abbrev FSCEdgeState :=
  (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)
private def fscEdgeRem (s : FSCEdgeState) : ℕ := s.1.1
private def fscEdgeFlag (_ : FSCEdgeState) : ℕ := 0

private def fscEdgeStep (s : FSCEdgeState) : FSCEdgeState :=
  let rem := s.1.1; let e := s.1.2.1; let m' := s.1.2.2.1; let cStar := s.1.2.2.2
  let tailL := s.2.1; let headL := s.2.2.1; let compL := s.2.2.2.1
  let v2new := s.2.2.2.2.1; let tailC := s.2.2.2.2.2.1; let headC := s.2.2.2.2.2.2
  let u := tailL.getD e 0; let v := headL.getD e 0
  if compL.getD u 0 = cStar ∧ compL.getD v 0 = cStar then
    let u' := v2new.getD u 0; let v' := v2new.getD v 0
    ((rem - 1, e + 1, m' + 1, cStar),
      (tailL, headL, compL, v2new, tailC.set m' u', headC.set m' v'))
  else
    ((rem - 1, e + 1, m', cStar),
      (tailL, headL, compL, v2new, tailC, headC))

private noncomputable def fscEdgeStepReg : VerifiedRegion fscEdgeStep :=
  verified_action(fscEdgeStep)

private noncomputable def fscEdgeProbe :
    CheckedProbe (Countdown.more fscEdgeRem fscEdgeFlag) :=
  compile_checked_probe(Countdown.more fscEdgeRem fscEdgeFlag)

private def fscEdgeBound :
    IterationBound (Kernel.call fscEdgeStep fscEdgeStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
    SizeOK (m + k) s.1.2.2.1 ∧ SizeOK m s.1.2.2.2 ∧
    SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧
    SizeOK m s.2.2.2.2.1 ∧ SizeOK m s.2.2.2.2.2.1 ∧ SizeOK m s.2.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    obtain ⟨h222221, h222222⟩ := SizeOK.pair_iff.mp h22222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h1221.widen (by omega), h1222,
      h21, h221, h2221, h22221, h222221, h222222⟩
  step := by
    intro m k s y j ⟨hm, hrem, he, hm', hcs, ht, hh, hcmp, hv2n, htC, hhC⟩ hrun
    rcases hrun with ⟨rfl, _⟩
    have hrv := SizeOK.nat_iff.mp hrem
    have hev := SizeOK.nat_iff.mp he
    have hm'v := SizeOK.nat_iff.mp hm'
    have hu' := sizeOK_getD_lt hv2n hm (s.2.1.getD s.1.2.1 0)
    have hv' := sizeOK_getD_lt hv2n hm (s.2.2.1.getD s.1.2.1 0)
    unfold fscEdgeStep; dsimp only
    by_cases hcond :
        s.2.2.2.1.getD (s.2.1.getD s.1.2.1 0) 0 = s.1.2.2.2 ∧
        s.2.2.2.1.getD (s.2.2.1.getD s.1.2.1 0) 0 = s.1.2.2.2
    · rw [if_pos hcond]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hcs, ht, hh, hcmp, hv2n,
        fscSizeOK_set htC _ _ hu', fscSizeOK_set hhC _ _ hv'⟩
    · rw [if_neg hcond]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        hm'.widen (by omega), hcs, ht, hh, hcmp, hv2n, htC, hhC⟩
  fits := by
    intro m k s _ ⟨_, hrem, he, hm', hcs, ht, hh, hcmp, hv2n, htC, hhC⟩
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), SizeOK.pair_iff.mpr ⟨he.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hm'.widen (by omega), hcs.widen (by omega)⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨ht.widen (by omega), SizeOK.pair_iff.mpr ⟨hh.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hcmp.widen (by omega), SizeOK.pair_iff.mpr ⟨hv2n.widen (by omega),
         SizeOK.pair_iff.mpr ⟨htC.widen (by omega), hhC.widen (by omega)⟩⟩⟩⟩⟩⟩

private instance : Growth fscEdgeRem := by unfold fscEdgeRem; infer_instance

private noncomputable def fscEdgeLoopReg :
    VerifiedRegion (Countdown.output fscEdgeRem fscEdgeFlag fscEdgeStep) :=
  VerifiedRegion.countdown fscEdgeRem fscEdgeFlag fscEdgeStep fscEdgeStepReg fscEdgeProbe
    (fun _ _ => by unfold fscEdgeRem fscEdgeStep; dsimp only; split_ifs <;> rfl) fscEdgeBound

/-- Semantic specification of `fscEdgeLoopReg`: outputs `m' ≤ m` and `tailC, headC` listing
exactly the arcs `(v2new[tail e], v2new[head e])` with both endpoints in component `cStar`,
preserving arc injectivity and bidirectedness. -/
private theorem fscEdge_spec {n m n' : ℕ} (cStar : ℕ)
    (tail head : Fin m → Fin n) (tailL headL compL v2new : List ℕ)
    (htail : ∀ e : Fin m, tailL.getD e.val 0 = (tail e).val)
    (hhead : ∀ e : Fin m, headL.getD e.val 0 = (head e).val)
    (hv2n_lt : ∀ v : Fin n, compL.getD v.val 0 = cStar → v2new.getD v.val 0 < n') :
    let init : FSCEdgeState :=
      ((m, 0, 0, cStar), (tailL, headL, compL, v2new, List.replicate m 0, List.replicate m 0))
    let out := Countdown.output fscEdgeRem fscEdgeFlag fscEdgeStep init
    let m' := out.1.2.2.1
    let tailC := out.2.2.2.2.2.1
    let headC := out.2.2.2.2.2.2
    m' ≤ m ∧ tailC.length = m ∧ headC.length = m ∧
    (∃ orig : Fin m' → Fin m,
      Function.Injective orig ∧
      (∀ e' : Fin m',
        compL.getD (tail (orig e')).val 0 = cStar ∧
        compL.getD (head (orig e')).val 0 = cStar ∧
        tailC.getD e'.val 0 = v2new.getD (tail (orig e')).val 0 ∧
        headC.getD e'.val 0 = v2new.getD (head (orig e')).val 0) ∧
      (∀ e : Fin m,
        compL.getD (tail e).val 0 = cStar → compL.getD (head e).val 0 = cStar →
        ∃ e' : Fin m', orig e' = e)) := by
  classical
  set init : FSCEdgeState :=
    ((m, 0, 0, cStar), (tailL, headL, compL, v2new, List.replicate m 0, List.replicate m 0))
  have hinv : ∀ k ≤ m,
      let s := Countdown.run fscEdgeFlag fscEdgeStep k init
      let m' := s.1.2.2.1
      let tC := s.2.2.2.2.2.1
      let hC := s.2.2.2.2.2.2
      s.1.1 = m - k ∧ s.1.2.1 = k ∧ s.1.2.2.2 = cStar ∧
      s.2.1 = tailL ∧ s.2.2.1 = headL ∧ s.2.2.2.1 = compL ∧ s.2.2.2.2.1 = v2new ∧
      m' ≤ k ∧ tC.length = m ∧ hC.length = m ∧
      (∃ orig : Fin m' → Fin m,
        (∀ i : Fin m', (orig i).val < k) ∧
        Function.Injective orig ∧
        (∀ i : Fin m',
          compL.getD (tail (orig i)).val 0 = cStar ∧
          compL.getD (head (orig i)).val 0 = cStar ∧
          tC.getD i.val 0 = v2new.getD (tail (orig i)).val 0 ∧
          hC.getD i.val 0 = v2new.getD (head (orig i)).val 0) ∧
        (∀ e : Fin m, e.val < k →
          compL.getD (tail e).val 0 = cStar → compL.getD (head e).val 0 = cStar →
          ∃ i : Fin m', orig i = e)) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl,
        by simp [Countdown.run, init], by simp [Countdown.run, init],
        ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
         fun i => Fin.elim0 i, fun _ h => by omega⟩⟩
    | succ k ih =>
      intro hk
      set s := Countdown.run fscEdgeFlag fscEdgeStep k init
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, hm'k, hltC, hlhC,
        ⟨orig, horig_lt, horig_inj, horig_sp, horig_surj⟩⟩ := ih (by omega)
      have hstep : Countdown.run fscEdgeFlag fscEdgeStep (k + 1) init = fscEdgeStep s :=
        fscCountdown_run_succ fscEdgeStep k init
      rw [hstep]
      unfold fscEdgeStep; dsimp only; rw [h1, h2, h3, h4, h5, h6, h7]
      set ek : Fin m := ⟨k, by omega⟩
      rw [htail ek, hhead ek]
      by_cases hc : compL.getD (tail ek).val 0 = cStar ∧ compL.getD (head ek).val 0 = cStar
      · rw [if_pos hc]
        let orig' : Fin (s.1.2.2.1 + 1) → Fin m := fun i =>
          if h : i.val < s.1.2.2.1 then orig ⟨i.val, h⟩ else ek
        refine ⟨by change m - k - 1 = m - (k + 1); omega, rfl, rfl, rfl, rfl, rfl, rfl,
          by change s.1.2.2.1 + 1 ≤ k + 1; omega,
          by simp [hltC], by simp [hlhC], ⟨orig', ?_, ?_, ?_, ?_⟩⟩
        · intro i; dsimp only [orig']
          by_cases h : i.val < s.1.2.2.1
          · rw [dif_pos h]; have := horig_lt ⟨i.val, h⟩; omega
          · rw [dif_neg h]; exact Nat.lt_succ_self k
        · intro i j heq
          dsimp only [orig'] at heq
          by_cases hi : i.val < s.1.2.2.1 <;> by_cases hj : j.val < s.1.2.2.1
          · rw [dif_pos hi, dif_pos hj] at heq
            have := congrArg Fin.val (horig_inj heq); exact Fin.ext this
          · rw [dif_pos hi, dif_neg hj] at heq
            have hlt' := horig_lt ⟨i.val, hi⟩; rw [heq] at hlt'; dsimp only [ek] at hlt'; omega
          · rw [dif_neg hi, dif_pos hj] at heq
            have hlt' := horig_lt ⟨j.val, hj⟩; rw [← heq] at hlt'; dsimp only [ek] at hlt'; omega
          · have hi_lt : i.val < s.1.2.2.1 + 1 := i.isLt
            have hj_lt : j.val < s.1.2.2.1 + 1 := j.isLt
            exact Fin.ext (by omega)
        · intro i; dsimp only [orig']
          have hi_lt : i.val < s.1.2.2.1 + 1 := i.isLt
          change compL.getD (tail (if h : i.val < s.1.2.2.1 then orig ⟨i.val, h⟩ else ek)).val 0 =
              cStar ∧
            compL.getD (head (if h : i.val < s.1.2.2.1 then orig ⟨i.val, h⟩ else ek)).val 0 =
              cStar ∧
            (s.2.2.2.2.2.1.set s.1.2.2.1 (v2new.getD (tail ek).val 0)).getD i.val 0 =
              v2new.getD (tail (if h : i.val < s.1.2.2.1 then orig ⟨i.val, h⟩ else ek)).val 0 ∧
            (s.2.2.2.2.2.2.set s.1.2.2.1 (v2new.getD (head ek).val 0)).getD i.val 0 =
              v2new.getD (head (if h : i.val < s.1.2.2.1 then orig ⟨i.val, h⟩ else ek)).val 0
          rw [fscGetD_set s.2.2.2.2.2.1 s.1.2.2.1 (v2new.getD (tail ek).val 0) i.val (by omega),
              fscGetD_set s.2.2.2.2.2.2 s.1.2.2.1 (v2new.getD (head ek).val 0) i.val (by omega)]
          by_cases h : i.val < s.1.2.2.1
          · rw [dif_pos h, if_neg (by omega), if_neg (by omega)]; exact horig_sp ⟨i.val, h⟩
          · rw [dif_neg h, if_pos (by omega), if_pos (by omega)]; exact ⟨hc.1, hc.2, rfl, rfl⟩
        · intro e he h1e h2e
          rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt' | heq
          · obtain ⟨i, hi⟩ := horig_surj e hlt' h1e h2e
            refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
            dsimp only [orig']; rw [dif_pos i.isLt]; exact hi
          · refine ⟨⟨s.1.2.2.1, Nat.lt_succ_self _⟩, ?_⟩
            dsimp only [orig']; rw [dif_neg (by omega)]; exact Fin.ext heq.symm
      · rw [if_neg hc]
        refine ⟨by change m - k - 1 = m - (k + 1); omega, rfl, rfl, rfl, rfl, rfl, rfl,
          by change s.1.2.2.1 ≤ k + 1; omega, hltC, hlhC,
          ⟨orig, fun i => by have := horig_lt i; omega, horig_inj, horig_sp,
           fun e he h1e h2e => ?_⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt' | heq
        · exact horig_surj e hlt' h1e h2e
        · exfalso; apply hc
          have : e = ek := Fin.ext heq
          subst this; exact ⟨h1e, h2e⟩
  have hfin := hinv m le_rfl
  obtain ⟨orig, _, hinj, hsp, hsurj⟩ := hfin.2.2.2.2.2.2.2.2.2.2
  have _ := hv2n_lt
  exact ⟨hfin.2.2.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2.2.2.1,
    ⟨orig, hinj, hsp, fun e h1 h2 => hsurj e e.isLt h1 h2⟩⟩

/-- Slice first `len` elements of a `List ℕ` via `fillRows`. -/
private def fscTakeWord (z : ℕ × List ℕ) (i : ℕ) : ℕ := z.2.getD i 0
private def fscTakeWork (z : ℕ × List ℕ) : ℕ := 3 * z.1 + 4
private instance : Growth fscTakeWork := by unfold fscTakeWork; infer_instance

private noncomputable def fscTakeReg :
    VerifiedRegion (fun z : ℕ × List ℕ => (z, (List.range z.1).map (fscTakeWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List ℕ => z.1) fscTakeWord,
    fscTakeWork, fill_cost (fun z : ℕ × List ℕ => z.1) fscTakeWord)

/-- Build `ellNumC[i] := 2 * ellNumL[new2v[i]]` via `fillRows`. -/
private def fscEllCWord (z : ℕ × List ℕ × List ℕ) (i : ℕ) : ℕ :=
  2 * z.2.1.getD (z.2.2.getD i 0) 0
private def fscEllCWork (z : ℕ × List ℕ × List ℕ) : ℕ := 3 * z.1 + 4
private instance : Growth fscEllCWork := by unfold fscEllCWork; infer_instance

private noncomputable def fscEllCReg :
    VerifiedRegion (fun z : ℕ × List ℕ × List ℕ => (z, (List.range z.1).map (fscEllCWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List ℕ × List ℕ => z.1) fscEllCWord,
    fscEllCWork, fill_cost (fun z : ℕ × List ℕ × List ℕ => z.1) fscEllCWord)

/-- Count `(cntA, cntB, cntS)` in `partC : List (ℕ × ℕ)` of length `n'`. -/
private def fscPartCntStep (z : ℕ × List (ℕ × ℕ)) (acc : ℕ × ℕ × ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  let q := z.2.getD i (0, 0)
  if q.1 = 1 ∧ q.2 = 0 then (acc.1 + 1, acc.2.1, acc.2.2)
  else if q.1 = 0 ∧ q.2 = 0 then (acc.1, acc.2.1 + 1, acc.2.2)
  else (acc.1, acc.2.1, acc.2.2 + 1)

private def fscPartCntWork (z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) : ℕ := 4 * z.1.1 + 3
private instance : Growth fscPartCntWork := by unfold fscPartCntWork; infer_instance

private noncomputable def fscPartCntReg :
    VerifiedRegion (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
      (z.1, (List.range z.1.1).foldl (fscPartCntStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun z : ℕ × List (ℕ × ℕ) => z.1) fscPartCntStep,
    fscPartCntWork, foldPlan_cost (fun z : ℕ × List (ℕ × ℕ) => z.1) fscPartCntStep)

private theorem fscPartCnt_spec (n' : ℕ) (partC : List (ℕ × ℕ))
    (hvalid : ∀ i : Fin n', partC.getD i.val (0, 0) = (0, 1) ∨
      partC.getD i.val (0, 0) = (1, 0) ∨ partC.getD i.val (0, 0) = (0, 0)) :
    let res := (List.range n').foldl (fscPartCntStep (n', partC)) (0, 0, 0)
    res.1 = (FarSetsRoundData.leftSet n' partC).card ∧
    res.2.1 = (FarSetsRoundData.rightSet n' partC).card ∧
    res.2.2 = (FarSetsRoundData.sepSet n' partC).card := by
  have hinv : ∀ k ≤ n',
      let r := (List.range k).foldl (fscPartCntStep (n', partC)) (0, 0, 0)
      r.1 = (Finset.univ.filter fun i : Fin n' =>
        i.val < k ∧ partC.getD i.val (0, 0) = (1, 0)).card ∧
      r.2.1 = (Finset.univ.filter fun i : Fin n' =>
        i.val < k ∧ partC.getD i.val (0, 0) = (0, 0)).card ∧
      r.2.2 = (Finset.univ.filter fun i : Fin n' =>
        i.val < k ∧ partC.getD i.val (0, 0) = (0, 1)).card := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨?_, ?_, ?_⟩ <;> (symm; apply Finset.card_eq_zero.mpr; ext i; simp)
    | succ k ih =>
      intro hk
      obtain ⟨hA, hB, hS⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set r := (List.range k).foldl (fscPartCntStep (n', partC)) (0, 0, 0)
      unfold fscPartCntStep; dsimp only
      have hins : ∀ p : ℕ × ℕ,
          (Finset.univ.filter fun i : Fin n' => i.val < k + 1 ∧ partC.getD i.val (0, 0) = p).card =
            (Finset.univ.filter fun i : Fin n' => i.val < k ∧ partC.getD i.val (0, 0) = p).card +
            (if partC.getD k (0, 0) = p then 1 else 0) := fun p => by
        by_cases hp : partC.getD k (0, 0) = p
        · rw [if_pos hp]
          have hf : (Finset.univ.filter fun i : Fin n' =>
              i.val < k + 1 ∧ partC.getD i.val (0, 0) = p) =
            insert ⟨k, by omega⟩
              (Finset.univ.filter fun i : Fin n' => i.val < k ∧ partC.getD i.val (0, 0) = p) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            constructor
            · rintro ⟨hi, hpi⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact Or.inr ⟨hlt, hpi⟩
              · exact Or.inl rfl
            · rintro (rfl | ⟨hi, hpi⟩)
              · exact ⟨by omega, hp⟩
              · exact ⟨by omega, hpi⟩
          rw [hf, Finset.card_insert_of_notMem (by simp)]
        · simp only [if_neg hp, Nat.add_zero]
          apply congrArg Finset.card; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hi, hpi⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact ⟨hlt, hpi⟩
            · exact absurd hpi hp
          · rintro ⟨hi, hpi⟩; exact ⟨by omega, hpi⟩
      rcases hvalid ⟨k, by omega⟩ with h01 | h10 | h00
      · dsimp only at h01
        rw [hins (1, 0), hins (0, 0), hins (0, 1), h01]
        simp only [Prod.mk.injEq, and_self, zero_ne_one, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_zero]
        exact ⟨hA, hB, by omega⟩
      · dsimp only at h10
        rw [hins (1, 0), hins (0, 0), hins (0, 1), h10]
        simp only [Prod.mk.injEq, and_self, zero_ne_one, one_ne_zero, false_and,
          ↓reduceIte, Nat.add_zero]
        exact ⟨by omega, hB, hS⟩
      · dsimp only at h00
        rw [hins (1, 0), hins (0, 0), hins (0, 1), h00]
        simp only [Prod.mk.injEq, and_self, zero_ne_one, and_false, false_and,
          ↓reduceIte, Nat.add_zero]
        exact ⟨hA, by omega, hS⟩
  have hfin := hinv n' le_rfl
  unfold FarSetsRoundData.leftSet FarSetsRoundData.rightSet FarSetsRoundData.sepSet
  have hf : ∀ p : ℕ × ℕ,
      (Finset.univ.filter fun i : Fin n' => i.val < n' ∧ partC.getD i.val (0, 0) = p) =
      Finset.univ.filter fun i : Fin n' => partC.getD i.val (0, 0) = p := fun p => by ext i; simp
  rw [hf, hf, hf] at hfin
  exact hfin

/-- Lift `partC` on `C` back to a standard `Output.cutSet` indicator on `Fin n`. -/
private abbrev FSCLiftIn := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List (ℕ × ℕ))

private def fscLiftWord (z : FSCLiftIn) (v : ℕ) : ℕ × ℕ :=
  let n := z.1.1; let cStar := z.1.2.1; let offInA := z.1.2.2.1; let smallSep := z.1.2.2.2
  let compL := z.2.1; let v2new := z.2.2.1; let partC := z.2.2.2
  if smallSep = 1 then
    if compL.getD v 0 = cStar then
      let q := partC.getD (v2new.getD v 0) (0, 0)
      if q.1 = 1 ∧ q.2 = 0 then (1, 0) else (0, 0)
    else
      if offInA = 1 then (1, 0) else (0, 0)
  else
    if v < n / 2 then (1, 0) else (0, 0)

private def fscLiftWork (z : FSCLiftIn) : ℕ := 3 * z.1.1 + 4
private instance : Growth fscLiftWork := by unfold fscLiftWork; infer_instance

private noncomputable def fscLiftReg :
    VerifiedRegion (fun z : FSCLiftIn => (z, (List.range z.1.1).map (fscLiftWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : FSCLiftIn => z.1.1) fscLiftWord,
    fscLiftWork, fill_cost (fun z : FSCLiftIn => z.1.1) fscLiftWord)

/-- Case 2 complete pure function: re-index `C`, build `FSFlatIn`, run `giantFn`, lift cut. -/
private abbrev FSCCase2In :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)

private def fscBuildFSFlatFn (z : FSCCase2In) :
    FSFlatIn × ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) :=
  let n := z.1.1; let m := z.1.2.1; let U := z.1.2.2.1
  let ellDen := z.1.2.2.2.1; let cStar := z.1.2.2.2.2
  let tailL := z.2.1; let headL := z.2.2.1; let ellNumL := z.2.2.2.1; let compL := z.2.2.2.2
  let rIdx := Countdown.output fscReidxRem fscReidxFlag fscReidxStep
    ((n, 0, 0, cStar), (compL, List.replicate n 0, List.replicate n 0))
  let n' := rIdx.1.2.2.1; let v2new := rIdx.2.2.1; let new2v := rIdx.2.2.2
  let rEdge := Countdown.output fscEdgeRem fscEdgeFlag fscEdgeStep
    ((m, 0, 0, cStar), (tailL, headL, rIdx.2.1, v2new, List.replicate m 0, List.replicate m 0))
  let m' := rEdge.1.2.2.1
  let tailC := (List.range m').map (fscTakeWord (m', rEdge.2.2.2.2.2.1))
  let headC := (List.range m').map (fscTakeWord (m', rEdge.2.2.2.2.2.2))
  let piNumC := List.replicate n' 1
  let ellNumC := (List.range n').map (fscEllCWord (n', ellNumL, new2v))
  let U' := fsMax 40960 (2 * U)
  let fsFlat : FSFlatIn := ((n', m', U', 40960, 3, ellDen), (tailC, headC, piNumC, ellNumC))
  (fsFlat, ((n, n', cStar), (rEdge.2.2.2.1, rEdge.2.2.2.2.1)))

private abbrev FSCReidxEdgeOut :=
  FSCEdgeState × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ))

private def fscReidxStageFn (z : FSCCase2In) :
    FSCReidxState × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) :=
  let n := z.1.1; let cStar := z.1.2.2.2.2
  let rIdx := Countdown.output fscReidxRem fscReidxFlag fscReidxStep
    ((n, 0, 0, cStar), (z.2.2.2.2, List.replicate n 0, List.replicate n 0))
  (rIdx, ((z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2.1, cStar), (z.2.1, z.2.2.1, z.2.2.2.1)))

private noncomputable def fscReidxStageReg : VerifiedRegion fscReidxStageFn :=
  ((verified_moving_action (fun z : FSCCase2In => ((z.1.1, (0 : ℕ)), z)))
    |>.thenDo (fscReplicateReg.first FSCCase2In)
    |>.thenDo (verified_moving_action (fun z : List ℕ × FSCCase2In =>
      ((z.2.1.1, (0 : ℕ)), (z.1, z.2))))
    |>.thenDo (fscReplicateReg.first (List ℕ × FSCCase2In))
    |>.thenDo (verified_moving_action (fun z : List ℕ × (List ℕ × FSCCase2In) =>
      let cz := z.2.2
      let n := cz.1.1; let cStar := cz.1.2.2.2.2
      ((((n, 0, 0, cStar), (cz.2.2.2.2, z.2.1, z.1)) : FSCReidxState),
        ((cz.1.1, cz.1.2.1, cz.1.2.2.1, cz.1.2.2.2.1, cStar),
          (cz.2.1, cz.2.2.1, cz.2.2.2.1)))))
    |>.thenDo (fscReidxLoopReg.first
      ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)))).congr (fun _ => rfl)

private theorem fscReidxStageReg_cost (z : FSCCase2In) :
    fscReidxStageReg.plan.cost z ≤ 9 * z.1.1 + 15 := by
  dsimp only [fscReidxStageReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hr1 := fscReplicateReg_cost (z.1.1, 0)
  have hl1 : fscReidxLoopReg.plan.cost
      ((z.1.1, 0, 0, z.1.2.2.2.2),
        (z.2.2.2.2, List.replicate z.1.1 0, List.replicate z.1.1 0)) ≤ 3 * z.1.1 + 1 :=
    fscCountdown_charge_const_one fscReidxFlag fscReidxStep fscReidxStepReg.plan.cost
      (fun _ => le_rfl) z.1.1 _
  omega

private def fscEdgeStageFn
    (z : FSCReidxState × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ))) :
    FSCReidxEdgeOut :=
  let rIdx := z.1; let rest := z.2
  let m := rest.1.2.1; let cStar := rest.1.2.2.2.2
  let rEdge := Countdown.output fscEdgeRem fscEdgeFlag fscEdgeStep
    ((m, 0, 0, cStar),
      (rest.2.1, rest.2.2.1, rIdx.2.1, rIdx.2.2.1, List.replicate m 0, List.replicate m 0))
  (rEdge, ((rest.1.1, rIdx.1.2.2.1, rest.1.2.2.1, rest.1.2.2.2.1, cStar),
    (rest.2.2.2, rIdx.2.2.2)))

private noncomputable def fscEdgeStageReg : VerifiedRegion fscEdgeStageFn :=
  ((verified_moving_action
      (fun z : FSCReidxState × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) =>
        ((z.2.1.2.1, (0 : ℕ)), z)))
    |>.thenDo (fscReplicateReg.first
      (FSCReidxState × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (FSCReidxState × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ))) =>
        ((z.2.2.1.2.1, (0 : ℕ)), (z.1, z.2))))
    |>.thenDo (fscReplicateReg.first
      (List ℕ × FSCReidxState × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (List ℕ × FSCReidxState ×
          ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ))) =>
        let rIdx := z.2.2.1; let rest := z.2.2.2
        let m := rest.1.2.1; let cStar := rest.1.2.2.2.2
        ((((m, 0, 0, cStar),
            (rest.2.1, rest.2.2.1, rIdx.2.1, rIdx.2.2.1, z.2.1, z.1)) : FSCEdgeState),
          ((rest.1.1, rIdx.1.2.2.1, rest.1.2.2.1, rest.1.2.2.2.1, cStar),
            (rest.2.2.2, rIdx.2.2.2)))))
    |>.thenDo (fscEdgeLoopReg.first
      ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)))).congr (fun _ => rfl)

private theorem fscEdgeStageReg_cost
    (z : FSCReidxState × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ))) :
    fscEdgeStageReg.plan.cost z ≤ 9 * z.2.1.2.1 + 15 := by
  dsimp only [fscEdgeStageReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hr2 := fscReplicateReg_cost (z.2.1.2.1, 0)
  have hl2 : fscEdgeLoopReg.plan.cost
      ((z.2.1.2.1, 0, 0, z.2.1.2.2.2.2),
        (z.2.2.1, z.2.2.2.1, z.1.2.1, z.1.2.2.1,
          List.replicate z.2.1.2.1 0, List.replicate z.2.1.2.1 0)) ≤ 3 * z.2.1.2.1 + 1 :=
    fscCountdown_charge_const_one fscEdgeFlag fscEdgeStep fscEdgeStepReg.plan.cost
      (fun _ => le_rfl) z.2.1.2.1 _
  omega

private def fscPackStageFn (z : FSCReidxEdgeOut) :
    FSFlatIn × ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) :=
  let rE := z.1; let m' := rE.1.2.2.1
  let tailC := (List.range m').map (fscTakeWord (m', rE.2.2.2.2.2.1))
  let headC := (List.range m').map (fscTakeWord (m', rE.2.2.2.2.2.2))
  let n := z.2.1.1; let n' := z.2.1.2.1; let U := z.2.1.2.2.1
  let ellDen := z.2.1.2.2.2.1; let cStar := z.2.1.2.2.2.2
  let piNumC := List.replicate n' 1
  let ellNumC := (List.range n').map (fscEllCWord (n', z.2.2.1, z.2.2.2))
  let U' := fsMax 40960 (2 * U)
  (((n', m', U', 40960, 3, ellDen), (tailC, headC, piNumC, ellNumC)),
    ((n, n', cStar), (rE.2.2.2.1, rE.2.2.2.2.1)))

private noncomputable def fscPackStageReg : VerifiedRegion fscPackStageFn :=
  ((verified_moving_action (fun z : FSCReidxEdgeOut =>
      let rE := z.1; let m' := rE.1.2.2.1
      ((m', rE.2.2.2.2.2.1),
        ((m', rE.2.2.2.2.2.2), (rE.2.2.2.1, rE.2.2.2.2.1), z.2))))
    |>.thenDo (fscTakeReg.first
      ((ℕ × List ℕ) × (List ℕ × List ℕ) × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × List ℕ) ×
          ((ℕ × List ℕ) × (List ℕ × List ℕ) × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ))) =>
        (z.2.1, (z.1.2, z.2.2))))
    |>.thenDo (fscTakeReg.first
      (List ℕ × (List ℕ × List ℕ) × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × List ℕ) ×
          (List ℕ × (List ℕ × List ℕ) × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ))) =>
        let m' := z.1.1.1; let headC := z.1.2; let tailC := z.2.1
        let n' := z.2.2.2.1.2.1
        ((n', (1 : ℕ)), (m', tailC, headC, z.2.2.1, z.2.2.2))))
    |>.thenDo (fscReplicateReg.first
      (ℕ × List ℕ × List ℕ × (List ℕ × List ℕ) × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (ℕ × List ℕ × List ℕ × (List ℕ × List ℕ) ×
          ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ))) =>
        let piNumC := z.1; let m' := z.2.1; let tailC := z.2.2.1; let headC := z.2.2.2.1
        let compV2 := z.2.2.2.2.1; let metaL := z.2.2.2.2.2
        let n' := metaL.1.2.1
        ((n', metaL.2.1, metaL.2.2), (m', tailC, headC, piNumC, compV2, metaL.1))))
    |>.thenDo (fscEllCReg.first
      (ℕ × List ℕ × List ℕ × List ℕ × (List ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ × List ℕ) × List ℕ) ×
          (ℕ × List ℕ × List ℕ × List ℕ × (List ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) =>
        let ellNumC := z.1.2
        let m' := z.2.1; let tailC := z.2.2.1; let headC := z.2.2.2.1
        let piNumC := z.2.2.2.2.1; let compV2 := z.2.2.2.2.2.1; let hdr := z.2.2.2.2.2.2
        let n := hdr.1; let n' := hdr.2.1; let U := hdr.2.2.1
        let ellDen := hdr.2.2.2.1; let cStar := hdr.2.2.2.2
        let U' := fsMax 40960 (2 * U)
        ((((n', m', U', (40960 : ℕ), (3 : ℕ), ellDen), (tailC, headC, piNumC, ellNumC)) : FSFlatIn),
          ((n, n', cStar), compV2))))).congr (fun _ => rfl)

private theorem fscPackStageReg_cost (z : FSCReidxEdgeOut) :
    fscPackStageReg.plan.cost z ≤ 6 * z.2.1.2.1 + 6 * z.1.1.2.2.1 + 25 := by
  dsimp only [fscPackStageReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hr3 := fscReplicateReg_cost (z.2.1.2.1, 1)
  change (((((((1 + (3 * z.1.1.2.2.1 + 4)) + 1) + (3 * z.1.1.2.2.1 + 4)) + 1) +
    fscReplicateReg.plan.cost (z.2.1.2.1, 1)) + 1) + (3 * z.2.1.2.1 + 4)) + 1 ≤ _
  omega

private noncomputable def fscBuildFSFlatReg : VerifiedRegion fscBuildFSFlatFn :=
  (fscReidxStageReg |>.thenDo fscEdgeStageReg |>.thenDo fscPackStageReg).congr (fun _ => rfl)

private theorem fscBuildFSFlatReg_cost (z : FSCCase2In) :
    fscBuildFSFlatReg.plan.cost z ≤ 20 * z.1.1 + 20 * z.1.2.1 + 60 := by
  dsimp only [fscBuildFSFlatReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
  have h1 := fscReidxStageReg_cost z
  have h2 := fscEdgeStageReg_cost (fscReidxStageFn z)
  have h3 := fscPackStageReg_cost (fscEdgeStageFn (fscReidxStageFn z))
  have hn'_le : (fscReidxStageFn z).1.1.2.2.1 ≤ z.1.1 := by
    have h := (fscReidx_spec z.1.1 z.1.2.2.2.2 z.2.2.2.2).1
    have h1 : (fscReidxStageFn z).1.1.2.2.1 =
        (Finset.univ.filter fun v : Fin z.1.1 => z.2.2.2.2.getD v.val 0 = z.1.2.2.2.2).card := h
    rw [h1]
    exact (Finset.card_le_univ _).trans_eq (Finset.card_fin z.1.1)
  have hm'_le : (fscEdgeStageFn (fscReidxStageFn z)).1.1.2.2.1 ≤ z.1.2.1 := by
    have hinv : ∀ k (s : FSCEdgeState),
        (Countdown.run fscEdgeFlag fscEdgeStep k s).1.2.2.1 ≤ s.1.2.2.1 + k := by
      intro k; induction k with
      | zero => intro s; simp [Countdown.run]
      | succ k ih =>
        intro s
        change (Countdown.run fscEdgeFlag fscEdgeStep k (fscEdgeStep s)).1.2.2.1 ≤ _
        have ha := ih (fscEdgeStep s)
        have hb : (fscEdgeStep s).1.2.2.1 ≤ s.1.2.2.1 + 1 := by
          unfold fscEdgeStep; dsimp only; split_ifs <;> dsimp only <;> omega
        omega
    have h0 := hinv z.1.2.1 ((z.1.2.1, 0, 0, z.1.2.2.2.2),
      (z.2.1, z.2.2.1, (fscReidxStageFn z).1.2.1, (fscReidxStageFn z).1.2.2.1,
        List.replicate z.1.2.1 0, List.replicate z.1.2.1 0))
    exact h0.trans (by dsimp only; omega)
  have h2' : fscEdgeStageReg.plan.cost (fscReidxStageFn z) ≤ 9 * z.1.2.1 + 15 := h2
  have h3' : fscPackStageReg.plan.cost (fscEdgeStageFn (fscReidxStageFn z)) ≤
      6 * (fscReidxStageFn z).1.1.2.2.1 +
      6 * (fscEdgeStageFn (fscReidxStageFn z)).1.1.2.2.1 + 25 := h3
  omega

private def fscLiftOutFn (z : Output × ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ))) : Output :=
  let partC := z.1.2.2.1
  let n := z.2.1.1; let n' := z.2.1.2.1; let cStar := z.2.1.2.2
  let compL := z.2.2.1; let v2new := z.2.2.2
  let cnts := (List.range n').foldl (fscPartCntStep (n', partC)) (0, 0, 0)
  let offInA := if cnts.1 ≤ cnts.2.1 then 1 else 0
  let smallSep := if 655360 * cnts.2.2 < 3 * n then 1 else 0
  let cutOut := (List.range n).map
    (fscLiftWord ((n, cStar, offInA, smallSep), (compL, v2new, partC)))
  (1, 1, cutOut, [])

private noncomputable def fscLiftOutReg : VerifiedRegion fscLiftOutFn :=
  ((verified_moving_action (fun z : Output × ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) =>
      (((z.2.1.2.1, z.1.2.2.1), ((0 : ℕ), (0 : ℕ), (0 : ℕ))),
        (z.2.1.1, z.2.1.2.2, z.2.2.1, z.2.2.2))))
    |>.thenDo (fscPartCntReg.first (ℕ × ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × List ℕ × List ℕ) =>
        let partC := z.1.1.2; let cnts := z.1.2
        let n := z.2.1; let cStar := z.2.2.1; let compL := z.2.2.2.1; let v2new := z.2.2.2.2
        let offInA := if cnts.1 ≤ cnts.2.1 then 1 else 0
        let smallSep := if 655360 * cnts.2.2 < 3 * n then 1 else 0
        ((((n, cStar, offInA, smallSep), (compL, v2new, partC)) : FSCLiftIn), (0 : ℕ))))
    |>.thenDo (fscLiftReg.first ℕ)
    |>.thenDo (verified_moving_action (fun z : (FSCLiftIn × List (ℕ × ℕ)) × ℕ => (z.2, z.1.2)))
    |>.thenDo (fsSepPairFillReg.first (List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) => (((1 : ℕ), (1 : ℕ), z.2, z.1.2) : Output))))
    |>.congr (fun z => by
      unfold fscLiftOutFn; dsimp only
      have h0 : (List.range 0).map (fsSepPairWord 0) = [] := rfl
      rw [h0])

private theorem fscLiftOutReg_cost (z : Output × ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ))) :
    fscLiftOutReg.plan.cost z ≤ 3 * z.2.1.1 + 4 * z.2.1.2.1 + 20 := by
  dsimp only [fscLiftOutReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((((1 + (4 * z.2.1.2.1 + 3)) + 1) + (3 * z.2.1.1 + 4)) + 1) + (3 * 0 + 4)) + 1) ≤ _
  omega

/-- Generic compiled `O(n + m)` giant-component reduction adapter from `TaRoundFlat` to `Output`,
parameterized by `giantFn : FSFlatIn → Output` (Mode 1 = genuine `Õ(n + m)`, Mode 2 =
almost-linear `m^{1 + o(1)}`). -/
private abbrev FSCBranchIn :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

private def fscIsGiantPred (z : FSCBranchIn) : Prop := 20477 * z.1.1 < 20480 * z.1.2.2.2.2.2.1
private instance : DecidablePred fscIsGiantPred := fun z => by
  unfold fscIsGiantPred; infer_instance
private noncomputable def fscIsGiantProbe : CheckedProbe fscIsGiantPred :=
  compile_checked_probe(fscIsGiantPred)

private def fscAdapterPrepFn (taFlat : TaRoundFlat) : FSCBranchIn :=
  let n := taFlat.1.1.1; let m := taFlat.1.1.2.1
  let U := taFlat.1.1.2.2.2.1; let ellDen := taFlat.1.2.1
  let tailL := taFlat.2.1; let headL := taFlat.2.2.1; let ellNumL := taFlat.2.2.2.1
  let tailCopy := (List.range tailL.length).map (fscCopyWord tailL)
  let headCopy := (List.range headL.length).map (fscCopyWord headL)
  let topo := sccTopo ((n, m), (tailCopy, headCopy))
  let numComps := topo.1; let compL := topo.2.1
  let rCnt := Countdown.output fscCompCntRem fscCompCntFlag fscCompCntStep
    ((n, 0), (compL, List.replicate n 0))
  let szArr := rCnt.2.2
  let am := (List.range numComps).foldl (fscArgmaxStep (numComps, szArr)) (0, 0)
  ((n, m, U, ellDen, numComps, am.1, am.2), (tailL, headL, ellNumL, rCnt.2.1, szArr))

private def fscAdapterTopoFn (taFlat : TaRoundFlat) :
    SccTopoOut × ((ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ) :=
  let tailL := taFlat.2.1; let headL := taFlat.2.2.1
  let tailCopy := (List.range tailL.length).map (fscCopyWord tailL)
  let headCopy := (List.range headL.length).map (fscCopyWord headL)
  (sccTopo ((taFlat.1.1.1, taFlat.1.1.2.1), (tailCopy, headCopy)),
    ((taFlat.1.1.1, taFlat.1.1.2.1, taFlat.1.1.2.2.2.1, taFlat.1.2.1),
      tailL, headL, taFlat.2.2.2.1))

private noncomputable def fscAdapterTopoReg : VerifiedRegion fscAdapterTopoFn :=
  ((verified_moving_action (fun ta : TaRoundFlat =>
      (ta.2.1, ((ta.1.1.1, ta.1.1.2.1, ta.1.1.2.2.2.1, ta.1.2.1),
        (ta.2.2.1, ta.2.2.2.1)))))
    |>.thenDo (fscCopyKeepReg.first ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) =>
        (z.2.2.1, (z.2.1, z.1.1, z.1.2, z.2.2.2))))
    |>.thenDo (fscCopyKeepReg.first ((ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × ((ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ) =>
        let hdr := z.2.1
        ((((hdr.1, hdr.2.1), (z.2.2.2.1, z.1.2)) : FlatGraph),
          (hdr, z.2.2.1, z.1.1, z.2.2.2.2))))
    |>.thenDo (sccTopoRegion.first ((ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ))).congr
    (fun _ => rfl)

private theorem fscAdapterTopoReg_cost (ta : TaRoundData) :
    fscAdapterTopoReg.plan.cost ta.toFlat ≤ 125 * ta.n + 90 * ta.m + 220 := by
  dsimp only [fscAdapterTopoReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set tailL := List.ofFn (fun e : Fin ta.m => (ta.tail e).val)
  set headL := List.ofFn (fun e : Fin ta.m => (ta.head e).val)
  have htl : tailL.length = ta.m := by simp [tailL]
  have hhl : headL.length = ta.m := by simp [headL]
  have hcp1 := fscCopy_eq tailL
  have hcp2 := fscCopy_eq headL
  have hscc := sccTopoRegion_cost ((ta.n, ta.m), (tailL, headL))
  dsimp only at hscc; rw [htl, hhl] at hscc
  change ((((1 + (3 * tailL.length + 4)) + 1) + (3 * headL.length + 4)) + 1) +
    sccTopoRegion.plan.cost ((ta.n, ta.m),
      ((List.range tailL.length).map (fscCopyWord tailL),
       (List.range headL.length).map (fscCopyWord headL))) ≤ _
  rw [hcp1, hcp2, htl, hhl]
  omega

private def fscAdapterCntFn
    (z : SccTopoOut × ((ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ)) : FSCBranchIn :=
  let numComps := z.1.1; let compL := z.1.2.1; let rest := z.2; let hdr := rest.1
  let rCnt := Countdown.output fscCompCntRem fscCompCntFlag fscCompCntStep
    ((hdr.1, 0), (compL, List.replicate hdr.1 0))
  let szArr := rCnt.2.2
  let am := (List.range numComps).foldl (fscArgmaxStep (numComps, szArr)) (0, 0)
  ((hdr.1, hdr.2.1, hdr.2.2.1, hdr.2.2.2, numComps, am.1, am.2),
    (rest.2.1, rest.2.2.1, rest.2.2.2, rCnt.2.1, szArr))

private noncomputable def fscAdapterCntReg : VerifiedRegion fscAdapterCntFn :=
  ((verified_moving_action
      (fun z : SccTopoOut × ((ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ) =>
        ((z.2.1.1, (0 : ℕ)), (z.1.1, z.1.2.1, z.2))))
    |>.thenDo (fscReplicateReg.first
      (ℕ × List ℕ × ((ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (ℕ × List ℕ × ((ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ)) =>
        let sz0 := z.1; let numComps := z.2.1; let compL := z.2.2.1; let rest := z.2.2.2
        ((((rest.1.1, 0), (compL, sz0)) : FSCCompCntState), (numComps, rest))))
    |>.thenDo (fscCompCntLoopReg.first
      (ℕ × ((ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : FSCCompCntState × (ℕ × ((ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ)) =>
        let numComps := z.2.1; let rest := z.2.2
        (((numComps, z.1.2.2), ((0 : ℕ), (0 : ℕ))), (z.1.2.1, rest))))
    |>.thenDo (fscArgmaxReg.first
      (List ℕ × ((ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × (ℕ × ℕ)) ×
          (List ℕ × ((ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ)) =>
        let numComps := z.1.1.1; let szArr := z.1.1.2
        let maxSz := z.1.2.1; let cStar := z.1.2.2
        let compL := z.2.1; let rest := z.2.2; let hdr := rest.1
        (((hdr.1, hdr.2.1, hdr.2.2.1, hdr.2.2.2, numComps, maxSz, cStar),
          (rest.2.1, rest.2.2.1, rest.2.2.2, compL, szArr)) : FSCBranchIn)))).congr (fun _ => rfl)

private theorem fscAdapterCntReg_cost
    (z : SccTopoOut × ((ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ)) :
    fscAdapterCntReg.plan.cost z ≤ 6 * z.2.1.1 + 4 * z.1.1 + 20 := by
  dsimp only [fscAdapterCntReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hrep := fscReplicateReg_cost (z.2.1.1, 0)
  have hcnt : fscCompCntLoopReg.plan.cost
      ((z.2.1.1, 0), (z.1.2.1, List.replicate z.2.1.1 0)) ≤ 3 * z.2.1.1 + 1 :=
    fscCountdown_charge_const_one fscCompCntFlag fscCompCntStep fscCompCntStepReg.plan.cost
      (fun _ => le_rfl) z.2.1.1 _
  change (((((1 + fscReplicateReg.plan.cost (z.2.1.1, 0)) + 1) +
    fscCompCntLoopReg.plan.cost ((z.2.1.1, 0), (z.1.2.1, List.replicate z.2.1.1 0))) + 1) +
    (4 * z.1.1 + 3)) + 1 ≤ _
  omega

def fsAdapterFn (giantFn : FSFlatIn → Output) (taFlat : TaRoundFlat) : Output :=
  let b := fscAdapterPrepFn taFlat
  if 20477 * b.1.1 < 20480 * b.1.2.2.2.2.2.1 then
    let built := fscBuildFSFlatFn
      ((b.1.1, b.1.2.1, b.1.2.2.1, b.1.2.2.2.1, b.1.2.2.2.2.2.2),
        (b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1))
    fscLiftOutFn (giantFn built.1, built.2)
  else
    fscCase1Fn ((b.1.1, b.1.2.2.2.2.1), (b.2.2.2.2.1, b.2.2.2.2.2))

noncomputable def fsAdapterRegion {giantFn : FSFlatIn → Output}
    (giantReg : VerifiedRegion giantFn) : VerifiedRegion (fsAdapterFn giantFn) :=
  let rCase2 : VerifiedRegion (fun z : FSCBranchIn =>
      let built := fscBuildFSFlatFn
        ((z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2.2.2),
          (z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1))
      fscLiftOutFn (giantFn built.1, built.2)) :=
    ((verified_moving_action (fun z : FSCBranchIn =>
        (((z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2.2.2),
          (z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1)) : FSCCase2In)))
      |>.thenDo fscBuildFSFlatReg
      |>.thenDo (giantReg.first ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ)))
      |>.thenDo fscLiftOutReg).congr (fun _ => rfl)
  let rCase1 : VerifiedRegion (fun z : FSCBranchIn =>
      fscCase1Fn ((z.1.1, z.1.2.2.2.2.1), (z.2.2.2.2.1, z.2.2.2.2.2))) :=
    ((verified_moving_action (fun z : FSCBranchIn =>
        ((z.1.1, z.1.2.2.2.2.1), (z.2.2.2.2.1, z.2.2.2.2.2))))
      |>.thenDo fscCase1Reg).congr (fun _ => rfl)
  (fscAdapterTopoReg
    |>.thenDo fscAdapterCntReg
    |>.thenDo (VerifiedRegion.branch fscIsGiantPred fscIsGiantProbe rCase2 rCase1))
    |>.congr (fun _ => rfl)

/-! ### 2.4 Cost & Soundness of `fsAdapterRegion` -/

/-- Exact cost decomposition of `fsAdapterRegion`: `O(n + m)` adapter overhead PLUS `giantReg`
called ONLY when a giant component exists! -/
private theorem fsAdapterRegion_cost {giantFn : FSFlatIn → Output}
    (giantReg : VerifiedRegion giantFn) (ta : TaRoundData) :
    let taF := ta.toFlat
    let topo := sccTopo ((ta.n, ta.m),
      (List.ofFn fun e => (ta.tail e).val, List.ofFn fun e => (ta.head e).val))
    let rCnt := Countdown.output fscCompCntRem fscCompCntFlag fscCompCntStep
      ((ta.n, 0), (topo.2.1, List.replicate ta.n 0))
    let am := (List.range topo.1).foldl (fscArgmaxStep (topo.1, rCnt.2.2)) (0, 0)
    (fsAdapterRegion giantReg).plan.cost taF ≤
      200 * ta.n + 150 * ta.m + 400 +
      if 20477 * ta.n < 20480 * am.1 then
        giantReg.plan.cost
          (fscBuildFSFlatFn ((ta.n, ta.m, ta.U, ta.ellDen, am.2),
            (List.ofFn fun e => (ta.tail e).val, List.ofFn fun e => (ta.head e).val,
              List.ofFn ta.ellNum, rCnt.2.1))).1
      else 0 := by
  dsimp only [fsAdapterRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.branch_cost]
  set tailL := List.ofFn (fun e : Fin ta.m => (ta.tail e).val)
  set headL := List.ofFn (fun e : Fin ta.m => (ta.head e).val)
  set ellL := List.ofFn ta.ellNum
  have hcp1 : (List.range tailL.length).map (fscCopyWord tailL) = tailL := fscCopy_eq tailL
  have hcp2 : (List.range headL.length).map (fscCopyWord headL) = headL := fscCopy_eq headL
  have htopo_eq : fscAdapterTopoFn ta.toFlat =
      (sccTopo ((ta.n, ta.m), (tailL, headL)),
        ((ta.n, ta.m, ta.U, ta.ellDen), tailL, headL, ellL)) := by
    unfold fscAdapterTopoFn; dsimp only [TaRoundData.toFlat]
    rw [hcp1, hcp2]
  have h1 := fscAdapterTopoReg_cost ta
  have h2 := fscAdapterCntReg_cost (fscAdapterTopoFn ta.toFlat)
  rw [htopo_eq] at h2 ⊢
  set topo := sccTopo ((ta.n, ta.m), (tailL, headL))
  have hnc_le : topo.1 ≤ ta.n := sccTopo_numComps_le ((ta.n, ta.m), (tailL, headL))
  set rCnt := Countdown.output fscCompCntRem fscCompCntFlag fscCompCntStep
    ((ta.n, 0), (topo.2.1, List.replicate ta.n 0))
  set am := (List.range topo.1).foldl (fscArgmaxStep (topo.1, rCnt.2.2)) (0, 0)
  have hcnt_eq : fscAdapterCntFn (topo, ((ta.n, ta.m, ta.U, ta.ellDen), tailL, headL, ellL)) =
      ((ta.n, ta.m, ta.U, ta.ellDen, topo.1, am.1, am.2),
        (tailL, headL, ellL, rCnt.2.1, rCnt.2.2)) := rfl
  rw [hcnt_eq]
  change _ + (1 + if 20477 * ta.n < 20480 * am.1 then _ else _) ≤ _
  split_ifs with hgi
  · have hbf := fscBuildFSFlatReg_cost
      ((ta.n, ta.m, ta.U, ta.ellDen, am.2), (tailL, headL, ellL, rCnt.2.1))
    set built := fscBuildFSFlatFn
      ((ta.n, ta.m, ta.U, ta.ellDen, am.2), (tailL, headL, ellL, rCnt.2.1))
    have hlf := fscLiftOutReg_cost (giantFn built.1, built.2)
    have hn'_le : built.2.1.2.1 ≤ ta.n := by
      have h := (fscReidx_spec ta.n am.2 rCnt.2.1).1
      have hbn' : built.2.1.2.1 =
          (Countdown.output fscReidxRem fscReidxFlag fscReidxStep
            ((ta.n, 0, 0, am.2),
              (rCnt.2.1, List.replicate ta.n 0, List.replicate ta.n 0))).1.2.2.1 :=
        rfl
      rw [hbn', h]
      exact (Finset.card_le_univ _).trans_eq (Finset.card_fin ta.n)
    have hlf' : fscLiftOutReg.plan.cost (giantFn built.1, built.2) ≤
        3 * ta.n + 4 * built.2.1.2.1 + 20 := hlf
    have h2' : fscAdapterCntReg.plan.cost
        (topo, ((ta.n, ta.m, ta.U, ta.ellDen), tailL, headL, ellL)) ≤
        6 * ta.n + 4 * topo.1 + 20 := h2
    have hbf' : fscBuildFSFlatReg.plan.cost
        ((ta.n, ta.m, ta.U, ta.ellDen, am.2), (tailL, headL, ellL, rCnt.2.1)) ≤
        20 * ta.n + 20 * ta.m + 60 := hbf
    change (fscAdapterTopoReg.plan.cost ta.toFlat +
      fscAdapterCntReg.plan.cost (topo, ((ta.n, ta.m, ta.U, ta.ellDen), tailL, headL, ellL))) +
      (1 + (((1 + fscBuildFSFlatReg.plan.cost
        ((ta.n, ta.m, ta.U, ta.ellDen, am.2), (tailL, headL, ellL, rCnt.2.1))) +
        giantReg.plan.cost built.1) +
        fscLiftOutReg.plan.cost (giantFn built.1, built.2))) ≤ _
    omega
  · have hc1_c : fscCase1Reg.plan.cost ((ta.n, topo.1), (rCnt.2.1, rCnt.2.2)) ≤
        3 * ta.n + 4 * topo.1 + 20 := fscCase1Reg_cost ((ta.n, topo.1), (rCnt.2.1, rCnt.2.2))
    have h2' : fscAdapterCntReg.plan.cost
        (topo, ((ta.n, ta.m, ta.U, ta.ellDen), tailL, headL, ellL)) ≤
        6 * ta.n + 4 * topo.1 + 20 := h2
    change (fscAdapterTopoReg.plan.cost ta.toFlat +
      fscAdapterCntReg.plan.cost (topo, ((ta.n, ta.m, ta.U, ta.ellDen), tailL, headL, ellL))) +
      (1 + (1 + fscCase1Reg.plan.cost ((ta.n, topo.1), (rCnt.2.1, rCnt.2.2)))) ≤ _
    omega

/-- Pure-math soundness of `fscLiftOutFn` (Case 2): converts any balanced 3-way partition
`(A', B', S')` of the giant component `C = im(ι)` into a standard balanced `Output.cutSet`
with `3 * n ≤ 655360 * min |T| |Tᶜ|` and `|∂⁺ T| ≤ 218454 * |S'|`. -/
private theorem fscLiftOut_sound {n m n' : ℕ} (hn2 : 2 ≤ n) (cStar : ℕ)
    {G : FSDigraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (compL v2new : List ℕ) (ι : Fin n' ↪ Fin n)
    (hreach_iff : ∀ u v : Fin n, compL.getD u.val 0 = compL.getD v.val 0 ↔ Γ.Reachable u v)
    (hC_card : n' = (Finset.univ.filter fun v : Fin n => compL.getD v.val 0 = cStar).card)
    (hgiant_n' : 20480 * (n - n') < 3 * n) (hn'_le_n : n' ≤ n)
    (hι_comp : ∀ i : Fin n', compL.getD (ι i).val 0 = cStar)
    (hι_left : ∀ i : Fin n', v2new.getD (ι i).val 0 = i.val)
    (hι_right : ∀ v : Fin n, compL.getD v.val 0 = cStar →
      ∃ hlt : v2new.getD v.val 0 < n', ι ⟨v2new.getD v.val 0, hlt⟩ = v)
    (outC : Output)
    (hvalC : ∀ i : Fin n', outC.2.2.1.getD i.val (0, 0) = (0, 1) ∨
      outC.2.2.1.getD i.val (0, 0) = (1, 0) ∨ outC.2.2.1.getD i.val (0, 0) = (0, 0))
    (hnoEdge : ∀ a ∈ FarSetsRoundData.leftSet n' outC.2.2.1,
      ∀ b ∈ FarSetsRoundData.rightSet n' outC.2.2.1, ¬ (Γ.comap ι).Adj a b)
    (hA'_le : 327680 * (FarSetsRoundData.leftSet n' outC.2.2.1).card ≤ 327677 * n')
    (hB'_le : 327680 * (FarSetsRoundData.rightSet n' outC.2.2.1).card ≤ 327677 * n') :
    let y := fscLiftOutFn (outC, ((n, n', cStar), (compL, v2new)))
    let T := Output.cutSet (n := n) y
    y.1 = 1 ∧ y.2.2.1.length = n ∧
    3 * n ≤ 655360 * min T.card Tᶜ.card ∧
    ((G.outBoundary T).card : ℝ) ≤
      218454 * ((FarSetsRoundData.sepSet n' outC.2.2.1).card : ℝ) := by
  classical
  set partC := outC.2.2.1
  set A' := FarSetsRoundData.leftSet n' partC
  set B' := FarSetsRoundData.rightSet n' partC
  set S' := FarSetsRoundData.sepSet n' partC
  have hcnts := fscPartCnt_spec n' partC hvalC
  set cnts := (List.range n').foldl (fscPartCntStep (n', partC)) (0, 0, 0)
  have hdisjAB : Disjoint A' B' := Finset.disjoint_left.mpr fun i ha hb => by
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    rw [h1] at h2; cases h2
  have hdisjAS : Disjoint A' S' := Finset.disjoint_left.mpr fun i ha hs => by
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hs).2
    rw [h1] at h2; cases h2
  have hdisjBS : Disjoint B' S' := Finset.disjoint_left.mpr fun i hb hs => by
    have h1 := (Finset.mem_filter.mp hb).2
    have h2 := (Finset.mem_filter.mp hs).2
    rw [h1] at h2; cases h2
  have hpart_sum : A'.card + B'.card + S'.card = n' := by
    have hun : A' ∪ B' ∪ S' = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, A', B', S',
        FarSetsRoundData.leftSet, FarSetsRoundData.rightSet, FarSetsRoundData.sepSet,
        Finset.mem_filter, true_and]
      rcases hvalC i with h | h | h
      · exact Or.inr h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
    have hd1 : Disjoint (A' ∪ B') S' := Finset.disjoint_union_left.mpr ⟨hdisjAS, hdisjBS⟩
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hdisjAB,
      Finset.card_fin] at hc
    exact hc
  set y := fscLiftOutFn (outC, ((n, n', cStar), (compL, v2new)))
  set T := Output.cutSet (n := n) y
  have hy_flag : y.1 = 1 := rfl
  have hy_len : y.2.2.1.length = n := by unfold y fscLiftOutFn; simp
  by_cases hsmall : 655360 * S'.card < 3 * n
  · have hsmall_c : 655360 * cnts.2.2 < 3 * n := by rw [hcnts.2.2]; exact hsmall
    have hT_mem : ∀ v : Fin n, v ∈ T ↔
        if compL.getD v.val 0 = cStar then
          partC.getD (v2new.getD v.val 0) (0, 0) = (1, 0)
        else A'.card ≤ B'.card := fun v => by
      dsimp only [T, Output.cutSet, y]
      rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
      unfold fscLiftOutFn; dsimp only
      rw [fscGetD_map_range _ _ _ v.isLt]
      unfold fscLiftWord; dsimp only
      rw [if_pos (if_pos hsmall_c), hcnts.1, hcnts.2.1]
      by_cases hc : compL.getD v.val 0 = cStar
      · rw [if_pos hc, if_pos hc]
        rcases hq : partC.getD (v2new.getD v.val 0) (0, 0) with ⟨p1, p2⟩
        simp [Prod.mk.injEq]
      · rw [if_neg hc, if_neg hc]
        by_cases hab : A'.card ≤ B'.card <;> simp [hab, A', B']
    let C_set : Finset (Fin n) := Finset.univ.filter fun v => compL.getD v.val 0 = cStar
    have hC_card' : C_set.card = n' := hC_card.symm
    have hCc_card : C_setᶜ.card = n - n' := by
      have := Finset.card_compl C_set; rw [Fintype.card_fin, hC_card'] at this; exact this
    have hT_inter_C : (T ∩ C_set).card = A'.card := by
      refine Finset.card_bij (fun v hv => ⟨v2new.getD v.val 0,
          (hι_right v (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2).1⟩) ?_ ?_ ?_
      · intro v hv
        obtain ⟨hvT, hvC⟩ := Finset.mem_inter.mp hv
        have hvc := (Finset.mem_filter.mp hvC).2
        rw [hT_mem v, if_pos hvc] at hvT
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT⟩
      · intro v1 hv1 v2 hv2 heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv1).2).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv2).2).2
        have heqv : v2new.getD v1.val 0 = v2new.getD v2.val 0 := congrArg Fin.val heq
        have r1 := (hι_right v1 h1).2
        have r2 := (hι_right v2 h2).2
        rw [← r1, ← r2]; exact congrArg ι (Fin.ext heqv)
      · intro i hi
        have hic := hι_comp i
        have hiv := hι_left i
        refine ⟨ι i, Finset.mem_inter.mpr ⟨(hT_mem (ι i)).mpr ?_,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hic⟩⟩, Fin.ext hiv⟩
        rw [if_pos hic, hiv]; exact (Finset.mem_filter.mp hi).2
    have hT_card : T.card = A'.card + (if A'.card ≤ B'.card then n - n' else 0) := by
      have hdisj : Disjoint (T ∩ C_set) (T ∩ C_setᶜ) :=
        Finset.disjoint_left.mpr fun v h1 h2 =>
          (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
      have hun : (T ∩ C_set) ∪ (T ∩ C_setᶜ) = T := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      rw [← hun, Finset.card_union_of_disjoint hdisj, hT_inter_C]
      congr 1
      by_cases hab : A'.card ≤ B'.card
      · rw [if_pos hab]
        have heq : T ∩ C_setᶜ = C_setᶜ := by
          ext v; simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_filter,
            Finset.mem_univ, true_and, and_iff_right_iff_imp, C_set]
          intro hnc; rw [hT_mem v, if_neg hnc]; exact hab
        rw [heq, hCc_card]
      · rw [if_neg hab]
        apply Finset.card_eq_zero.mpr; ext v
        simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and, C_set]
        intro hvT hnc; rw [hT_mem v, if_neg hnc] at hvT; exact hab hvT
    have hTc_card : Tᶜ.card = n - T.card := by
      have := Finset.card_compl T; rw [Fintype.card_fin] at this; exact this
    have hbalT : 3 * n ≤ 655360 * min T.card Tᶜ.card := by
      rw [hTc_card, hT_card]
      split_ifs with hab
      · have hminA : 2 * A'.card ≤ n' := by omega
        omega
      · omega
    have hbnd_le : (G.outBoundary T).card ≤ S'.card := by
      have hsub : G.outBoundary T ⊆ S'.image ι := by
        intro v hv
        obtain ⟨hv_notT, e, hvt_inT, hhe_eq⟩ := Finset.mem_filter.mp hv
        have hadj : Γ.Adj (G.tail e) v := by rw [← hhe_eq]; exact hbi.adj_of_arc e
        have hsame : compL.getD (G.tail e).val 0 = compL.getD v.val 0 :=
          (hreach_iff _ _).mpr (SimpleGraph.Adj.reachable hadj)
        by_cases hvc : compL.getD v.val 0 = cStar
        · have htc : compL.getD (G.tail e).val 0 = cStar := hsame.trans hvc
          have htA' : partC.getD (v2new.getD (G.tail e).val 0) (0, 0) = (1, 0) := by
            rwa [hT_mem, if_pos htc] at hvt_inT
          have hvNotA' : partC.getD (v2new.getD v.val 0) (0, 0) ≠ (1, 0) := by
            intro h10; apply Finset.mem_compl.mp hv_notT
            rw [hT_mem, if_pos hvc]; exact h10
          obtain ⟨ht_lt, ht_eq⟩ := hι_right (G.tail e) htc
          obtain ⟨hv_lt, hv_eq⟩ := hι_right v hvc
          let i_t : Fin n' := ⟨v2new.getD (G.tail e).val 0, ht_lt⟩
          let i_v : Fin n' := ⟨v2new.getD v.val 0, hv_lt⟩
          have hadjC : (Γ.comap ι).Adj i_t i_v := by
            change Γ.Adj (ι i_t) (ι i_v)
            rw [ht_eq, hv_eq]; exact hadj
          have hi_t_mem : i_t ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htA'⟩
          have hi_v_S : i_v ∈ S' := by
            rcases hvalC i_v with h01 | h10 | h00
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01⟩
            · exact absurd h10 hvNotA'
            · exfalso
              exact hnoEdge i_t hi_t_mem i_v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h00⟩) hadjC
          exact Finset.mem_image.mpr ⟨i_v, hi_v_S, hv_eq⟩
        · exfalso
          have htc : compL.getD (G.tail e).val 0 ≠ cStar := by rw [hsame]; exact hvc
          rw [hT_mem, if_neg htc] at hvt_inT
          apply Finset.mem_compl.mp hv_notT
          rw [hT_mem, if_neg hvc]; exact hvt_inT
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    refine ⟨hy_flag, hy_len, hbalT, ?_⟩
    have hbndR : ((G.outBoundary T).card : ℝ) ≤ (S'.card : ℝ) := by exact_mod_cast hbnd_le
    have hS_nn : (0 : ℝ) ≤ (S'.card : ℝ) := Nat.cast_nonneg _
    linarith
  · have hbig_c : ¬ (655360 * cnts.2.2 < 3 * n) := by rw [hcnts.2.2]; exact hsmall
    have hT_eq : T = Finset.univ.filter fun v : Fin n => v.val < n / 2 := by
      ext v; dsimp only [T, Output.cutSet, y]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold fscLiftOutFn; dsimp only
      rw [fscGetD_map_range _ _ _ v.isLt]
      unfold fscLiftWord; dsimp only
      rw [if_neg (by rw [if_neg hbig_c]; decide)]
      split_ifs with hv <;> simp [hv]
    have hT_card : T.card = n / 2 := by
      rw [hT_eq]
      refine (Finset.card_bij (fun (v : Fin n) _ => v.val)
        (fun v hv => Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans
        (Finset.card_range _)
    have hTc_card : Tᶜ.card = n - n / 2 := by
      have := Finset.card_compl T; rw [Fintype.card_fin, hT_card] at this; exact this
    have hbalT : 3 * n ≤ 655360 * min T.card Tᶜ.card := by
      rw [hT_card, hTc_card]; omega
    have hbnd_le_n : (G.outBoundary T).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Finset.card_fin n)
    refine ⟨hy_flag, hy_len, hbalT, ?_⟩
    have hbndR : ((G.outBoundary T).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbnd_le_n
    have hbigR : 3 * (n : ℝ) ≤ 655360 * (S'.card : ℝ) := by
      exact_mod_cast (by omega : 3 * n ≤ 655360 * S'.card)
    linarith

/-- Pure-math soundness of `fscCase1Fn` (Case 1: no giant component): returns a balanced cut
with ZERO out-boundary (`|∂⁺ T| = 0`). -/
private theorem fscCase1_sound {n m : ℕ} (hn2 : 2 ≤ n) (numComps : ℕ)
    {G : FSDigraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (compL szArr : List ℕ)
    (hreach_iff : ∀ u v : Fin n, compL.getD u.val 0 = compL.getD v.val 0 ↔ Γ.Reachable u v)
    (hcnt_sp : ∀ c < numComps,
      szArr.getD c 0 = (Finset.univ.filter fun v : Fin n => compL.getD v.val 0 = c).card)
    (hsz_sum : (∑ c ∈ Finset.range numComps, szArr.getD c 0) = n)
    (hmax_all : ∀ c < numComps, 20480 * szArr.getD c 0 ≤ 20477 * n) :
    let y := fscCase1Fn ((n, numComps), (compL, szArr))
    let T := Output.cutSet (n := n) y
    y.1 = 1 ∧ y.2.2.1.length = n ∧
    3 * n ≤ 655360 * min T.card Tᶜ.card ∧
    (G.outBoundary T).card = 0 := by
  classical
  set gr := (List.range numComps).foldl (fscGreedyStep ((n, numComps), szArr)) (0, 0, 0)
  have hgr := fscGreedy_spec n numComps hn2 szArr hsz_sum
  set y := fscCase1Fn ((n, numComps), (compL, szArr))
  set T := Output.cutSet (n := n) y
  have hy_flag : y.1 = 1 := rfl
  have hy_len : y.2.2.1.length = n := by unfold y fscCase1Fn; simp
  have hT_mem : ∀ v : Fin n, v ∈ T ↔
      if 20480 * gr.2.2 ≤ 20477 * n then compL.getD v.val 0 ≤ gr.2.1
      else compL.getD v.val 0 = gr.2.1 := fun v => by
    dsimp only [T, Output.cutSet, y]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold fscCase1Fn; dsimp only
    rw [fscGetD_map_range _ _ _ v.isLt]
    unfold fscCase1CutWord; dsimp only
    by_cases hm : 20480 * gr.2.2 ≤ 20477 * n
    · rw [if_pos hm, if_pos hm]; by_cases h1 : compL.getD v.val 0 ≤ gr.2.1 <;> simp [gr]
    · rw [if_neg hm, if_neg hm]; by_cases h2 : compL.getD v.val 0 = gr.2.1 <;> simp [gr]
  have hbnd_zero : (G.outBoundary T).card = 0 := by
    apply Finset.card_eq_zero.mpr; ext v
    simp only [Finset.notMem_empty, iff_false]
    intro hv
    obtain ⟨hv_notT, e, htT, hhe⟩ := Finset.mem_filter.mp hv
    have hadj : Γ.Adj (G.tail e) v := by rw [← hhe]; exact hbi.adj_of_arc e
    have hsame : compL.getD (G.tail e).val 0 = compL.getD v.val 0 :=
      (hreach_iff _ _).mpr (SimpleGraph.Adj.reachable hadj)
    apply Finset.mem_compl.mp hv_notT
    rw [hT_mem v, ← hsame, ← hT_mem (G.tail e)]
    exact htT
  have hT_card : T.card =
      if 20480 * gr.2.2 ≤ 20477 * n then gr.2.2 else szArr.getD gr.2.1 0 := by
    split_ifs with hm
    · rw [hgr.2.2.1]
      rw [Finset.sum_congr rfl fun c hc => hcnt_sp c
        ((Finset.mem_range.mp hc).trans_le hgr.2.1)]
      have h1 := Finset.sum_card_fiberwise_eq_card_filter
        (s := (Finset.univ : Finset (Fin n))) (t := Finset.range (gr.2.1 + 1))
        (g := fun v : Fin n => compL.getD v.val 0)
      rw [h1]; apply congrArg Finset.card; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, hT_mem v,
        if_pos hm]
      omega
    · rw [hcnt_sp gr.2.1 hgr.2.1]; apply congrArg Finset.card; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT_mem v, if_neg hm]
  have hTc_card : Tᶜ.card = n - T.card := by
    have := Finset.card_compl T; rw [Fintype.card_fin] at this; exact this
  have hbal : 3 * n ≤ 655360 * min T.card Tᶜ.card := by
    rw [hTc_card, hT_card]
    have hlo : 3 * n ≤ 20480 * gr.2.2 := hgr.2.2.2.1
    have hprev : 20480 * ∑ c ∈ Finset.range gr.2.1, szArr.getD c 0 < 3 * n := hgr.2.2.2.2
    by_cases hm : 20480 * gr.2.2 ≤ 20477 * n
    · rw [if_pos hm]
      have hle_n : gr.2.2 ≤ n := by omega
      rcases le_total gr.2.2 (n - gr.2.2) with h | h
      · rw [Nat.min_eq_left h]; omega
      · rw [Nat.min_eq_right h]; omega
    · rw [if_neg hm]
      have hsum_eq : gr.2.2 =
          (∑ c ∈ Finset.range gr.2.1, szArr.getD c 0) + szArr.getD gr.2.1 0 := by
        rw [hgr.2.2.1, Finset.sum_range_succ]
      have hhi := hmax_all gr.2.1 hgr.2.1
      rcases le_total (szArr.getD gr.2.1 0) (n - szArr.getD gr.2.1 0) with h | h
      · rw [Nat.min_eq_left h]; omega
      · rw [Nat.min_eq_right h]; omega
  exact ⟨hy_flag, hy_len, hbal, hbnd_zero⟩

/-- Semantic specification of `fsAdapterFn`: on ANY valid `ta : TaRoundData` (`ta.kapNum = 2560`,
`ta.kapDen = 3`) with bidirected simple graph `Γ`, either:
- **Case 1 (no giant component):** returns a cut `T` with `3 * n ≤ 655360 * min |T| |Tᶜ|` and
  `|(ta.toDigraph.outBoundary T).card| = 0`; OR
- **Case 2 (unique giant component `C`):** builds a valid `dC : FarSetsRoundData` representing the
  **connected** induced subgraph `Γ.comap ι` (`n' = |C|`, `20480 * (n - n') < 3 * n`,
  `U' = max 40960 (2 * ta.U)`, `kappaNum = 40960`, `kappaDen = 3`, `piNum = 1`,
  `ellReal i = 2 * ta.ellReal (ι i)`), feeds `dC`'s `FSFlatIn` directly into `giantFn`, and if
  `giantFn` returns a valid `(1 - 3 / 327680)`-balanced 3-way partition `(A', B', S')` of
  `Γ.comap ι`
  with zero edges between `A'` and `B'`, returns a cut `T` with `T.length = n`,
  `3 * n ≤ 655360 * min |T| |Tᶜ|`, and `|(ta.toDigraph.outBoundary T).card| ≤ 218454 * |S'|`! -/
private theorem fsAdapter_spec (giantFn : FSFlatIn → Output)
    (ta : TaRoundData) (hta : ta.Valid)
    {Γ : SimpleGraph (Fin ta.n)} (hbi : IsBidirectedOf ta.toDigraph Γ) :
    let y := fsAdapterFn giantFn ta.toFlat
    let T := Output.cutSet (n := ta.n) y
    (y.1 = 1 ∧ y.2.2.1.length = ta.n ∧
      3 * ta.n ≤ 655360 * min T.card Tᶜ.card ∧
      (ta.toDigraph.outBoundary T).card = 0) ∨
    (∃ (dC : FarSetsRoundData) (hdC : dC.Valid) (ι : Fin dC.n ↪ Fin ta.n),
      20480 * (ta.n - dC.n) < 3 * ta.n ∧
      dC.n ≤ ta.n ∧ dC.m ≤ ta.m ∧
      dC.U = max 40960 (2 * ta.U) ∧
      dC.kappaNum = 40960 ∧ dC.kappaDen = 3 ∧ dC.ellDen = ta.ellDen ∧
      (∀ i : Fin dC.n, dC.piNum i = 1) ∧
      (∀ i : Fin dC.n, dC.ellNum i = 2 * ta.ellNum (ι i)) ∧
      (∀ i : Fin dC.n, dC.ellReal i = 2 * ta.ellReal (ι i)) ∧
      IsBidirectedOf dC.toDigraph (Γ.comap ι) ∧
      (Γ.comap ι).Connected ∧
      (let fsFlat : FSFlatIn :=
        ((dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen),
         (List.ofFn fun e => (dC.tail e).val, List.ofFn fun e => (dC.head e).val,
          List.ofFn dC.piNum, List.ofFn dC.ellNum))
       let outC := giantFn fsFlat
       let partC := outC.2.2.1
       let A' := FarSetsRoundData.leftSet dC.n partC
       let B' := FarSetsRoundData.rightSet dC.n partC
       let S' := FarSetsRoundData.sepSet dC.n partC
       (partC.length = dC.n →
        (∀ i : Fin dC.n, partC.getD i.val (0, 0) = (0, 1) ∨
          partC.getD i.val (0, 0) = (1, 0) ∨ partC.getD i.val (0, 0) = (0, 0)) →
        (∀ a ∈ A', ∀ b ∈ B', ¬ (Γ.comap ι).Adj a b) →
        (dC.toMeasure hdC).measure A' ≤ 1 - 1 / (8 * dC.kappaReal) →
        (dC.toMeasure hdC).measure B' ≤ 1 - 1 / (8 * dC.kappaReal) →
        y.1 = 1 ∧ y.2.2.1.length = ta.n ∧
        3 * ta.n ≤ 655360 * min T.card Tᶜ.card ∧
        ((ta.toDigraph.outBoundary T).card : ℝ) ≤ 218454 * (S'.card : ℝ)))) := by
  classical
  have hn2 : 2 ≤ ta.n := hta.n_ge_two
  set tailL := List.ofFn (fun e : Fin ta.m => (ta.tail e).val)
  set headL := List.ofFn (fun e : Fin ta.m => (ta.head e).val)
  set ellL := List.ofFn ta.ellNum
  have hcp1 : (List.range tailL.length).map (fscCopyWord tailL) = tailL := fscCopy_eq tailL
  have hcp2 : (List.range headL.length).map (fscCopyWord headL) = headL := fscCopy_eq headL
  let GB : BlockFlow.Digraph ta.n ta.m := ⟨ta.toDigraph.tail, ta.toDigraph.head⟩
  have hfg_spec : FlatGraphSpec GB ((ta.n, ta.m), (tailL, headL)) :=
    { n_eq := rfl, m_eq := rfl, tails_len := by simp [tailL], heads_len := by simp [headL],
      tail_eq := fun e => by
        rw [List.getD_eq_getElem _ _ (by simp [tailL, e.isLt])]
        simp [tailL, GB, TaRoundData.toDigraph],
      head_eq := fun e => by
        rw [List.getD_eq_getElem _ _ (by simp [headL, e.isLt])]
        simp [headL, GB, TaRoundData.toDigraph] }
  set topo := sccTopo ((ta.n, ta.m), (tailL, headL))
  have htopo := sccTopo_spec GB ((ta.n, ta.m), (tailL, headL)) hfg_spec
  have hreach_iff : ∀ u v : Fin ta.n,
      topo.2.1.getD u.val 0 = topo.2.1.getD v.val 0 ↔ Γ.Reachable u v := fun u v => by
    rw [htopo.equiv_iff u v]
    have h1 := bidirected_reachable_iff hbi u v
    have h2 := bidirected_reachable_iff hbi v u
    dsimp only [GB] at h1 h2 ⊢
    rw [h1, h2]
    exact ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
  have hnc_pos : 1 ≤ topo.1 := by
    have h0 : topo.2.1.getD 0 0 < topo.1 := htopo.comp_lt ⟨0, by omega⟩
    omega
  set rCnt := Countdown.output fscCompCntRem fscCompCntFlag fscCompCntStep
    ((ta.n, 0), (topo.2.1, List.replicate ta.n 0))
  have hrCnt_comp : rCnt.2.1 = topo.2.1 := by
    have hinv : ∀ k (s : FSCCompCntState),
        (Countdown.run fscCompCntFlag fscCompCntStep k s).2.1 = s.2.1 := by
      intro k; induction k with
      | zero => intro s; rfl
      | succ k ih =>
        intro s; change (Countdown.run fscCompCntFlag fscCompCntStep k (fscCompCntStep s)).2.1 = _
        exact (ih (fscCompCntStep s)).trans rfl
    exact hinv ta.n _
  have hcnt_sp := fscCompCnt_spec ta.n topo.1 topo.2.1 htopo.numComps_le htopo.comp_lt
  have hsz_pos : ∀ c < topo.1, 1 ≤ rCnt.2.2.getD c 0 := fun c hc => by
    rw [hcnt_sp.2 c hc]
    obtain ⟨v, hv⟩ := htopo.comp_nonempty c hc
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  have hsz_sum : (∑ c ∈ Finset.range topo.1, rCnt.2.2.getD c 0) = ta.n := by
    rw [Finset.sum_congr rfl fun c hc => hcnt_sp.2 c (Finset.mem_range.mp hc)]
    have h1 := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Fin ta.n))) (t := Finset.range topo.1)
      (g := fun v : Fin ta.n => topo.2.1.getD v.val 0)
    have hfilt : (Finset.univ.filter fun v : Fin ta.n =>
        topo.2.1.getD v.val 0 ∈ Finset.range topo.1) = Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, iff_true]
      exact htopo.comp_lt v
    rw [hfilt, Finset.card_fin] at h1
    simpa only [Finset.mem_univ, true_and] using h1
  set am := (List.range topo.1).foldl (fscArgmaxStep (topo.1, rCnt.2.2)) (0, 0)
  have ham_sp := fscArgmax_spec topo.1 hnc_pos rCnt.2.2 hsz_pos
  have hy_unfold : fsAdapterFn giantFn ta.toFlat =
      if 20477 * ta.n < 20480 * am.1 then
        let built := fscBuildFSFlatFn
          ((ta.n, ta.m, ta.U, ta.ellDen, am.2), (tailL, headL, ellL, rCnt.2.1))
        fscLiftOutFn (giantFn built.1, built.2)
      else
        fscCase1Fn ((ta.n, topo.1), (rCnt.2.1, rCnt.2.2)) := by
    unfold fsAdapterFn fscAdapterPrepFn; dsimp only [TaRoundData.toFlat]
    rw [hcp1, hcp2]
  by_cases hgiant : 20477 * ta.n < 20480 * am.1
  · right
    have hy_eq : fsAdapterFn giantFn ta.toFlat =
        let built := fscBuildFSFlatFn
          ((ta.n, ta.m, ta.U, ta.ellDen, am.2), (tailL, headL, ellL, topo.2.1))
        fscLiftOutFn (giantFn built.1, built.2) := by
      rw [hy_unfold, if_pos hgiant, hrCnt_comp]
    set cStar := am.2
    set rIdx := Countdown.output fscReidxRem fscReidxFlag fscReidxStep
      ((ta.n, 0, 0, cStar), (topo.2.1, List.replicate ta.n 0, List.replicate ta.n 0))
    have hrIdx_comp : rIdx.2.1 = topo.2.1 := by
      have hinv : ∀ k (s : FSCReidxState),
          (Countdown.run fscReidxFlag fscReidxStep k s).2.1 = s.2.1 := by
        intro k; induction k with
        | zero => intro s; rfl
        | succ k ih =>
          intro s
          change (Countdown.run fscReidxFlag fscReidxStep k (fscReidxStep s)).2.1 = _
          have hst : (fscReidxStep s).2.1 = s.2.1 := by
            unfold fscReidxStep; dsimp only; split_ifs <;> rfl
          exact (ih (fscReidxStep s)).trans hst
      exact hinv ta.n _
    have hreidx := fscReidx_spec ta.n cStar topo.2.1
    change rIdx.1.2.2.1 = _ ∧ rIdx.2.2.1.length = ta.n ∧ rIdx.2.2.2.length = ta.n ∧
      (∀ i < rIdx.1.2.2.1, rIdx.2.2.2.getD i 0 < ta.n) ∧
      (∀ i < rIdx.1.2.2.1, topo.2.1.getD (rIdx.2.2.2.getD i 0) 0 = cStar) ∧
      (∀ i < rIdx.1.2.2.1, rIdx.2.2.1.getD (rIdx.2.2.2.getD i 0) 0 = i) ∧
      (∀ v : Fin ta.n, topo.2.1.getD v.val 0 = cStar →
        rIdx.2.2.1.getD v.val 0 < rIdx.1.2.2.1 ∧
        rIdx.2.2.2.getD (rIdx.2.2.1.getD v.val 0) 0 = v.val) at hreidx
    set n' := rIdx.1.2.2.1
    set v2new := rIdx.2.2.1
    set new2v := rIdx.2.2.2
    have hn'_eq_max : n' = am.1 := by
      rw [hreidx.1, ← hcnt_sp.2 cStar ham_sp.1, ← ham_sp.2.1]
    have hn'_le_n : n' ≤ ta.n := by
      rw [hreidx.1]
      exact (Finset.card_le_univ _).trans_eq (Finset.card_fin ta.n)
    have hgiant_n' : 20480 * (ta.n - n') < 3 * ta.n := by omega
    have hn'_ge2 : 2 ≤ n' := (giantComp_clog_sq_bound hn2 hn'_le_n hgiant_n').1
    set rEdge := Countdown.output fscEdgeRem fscEdgeFlag fscEdgeStep
      ((ta.m, 0, 0, cStar), (tailL, headL, topo.2.1, v2new,
        List.replicate ta.m 0, List.replicate ta.m 0))
    have hrEdge_comp : rEdge.2.2.2.1 = topo.2.1 ∧ rEdge.2.2.2.2.1 = v2new := by
      have hinv : ∀ k (s : FSCEdgeState),
          (Countdown.run fscEdgeFlag fscEdgeStep k s).2.2.2.1 = s.2.2.2.1 ∧
          (Countdown.run fscEdgeFlag fscEdgeStep k s).2.2.2.2.1 = s.2.2.2.2.1 := by
        intro k; induction k with
        | zero => intro s; exact ⟨rfl, rfl⟩
        | succ k ih =>
          intro s
          change (Countdown.run fscEdgeFlag fscEdgeStep k (fscEdgeStep s)).2.2.2.1 = _ ∧ _
          have hst : (fscEdgeStep s).2.2.2.1 = s.2.2.2.1 ∧
              (fscEdgeStep s).2.2.2.2.1 = s.2.2.2.2.1 := by
            unfold fscEdgeStep; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
          exact ⟨(ih _).1.trans hst.1, (ih _).2.trans hst.2⟩
      exact hinv ta.m _
    have htail_get : ∀ e : Fin ta.m, tailL.getD e.val 0 = (ta.tail e).val := hfg_spec.tail_eq
    have hhead_get : ∀ e : Fin ta.m, headL.getD e.val 0 = (ta.head e).val := hfg_spec.head_eq
    have hv2n_lt : ∀ v : Fin ta.n, topo.2.1.getD v.val 0 = cStar → v2new.getD v.val 0 < n' :=
      fun v hv => (hreidx.2.2.2.2.2.2 v hv).1
    have hedge := fscEdge_spec cStar ta.tail ta.head tailL headL topo.2.1 v2new
      htail_get hhead_get hv2n_lt
    set m' := rEdge.1.2.2.1
    change m' ≤ ta.m ∧ rEdge.2.2.2.2.2.1.length = ta.m ∧ rEdge.2.2.2.2.2.2.length = ta.m ∧
      (∃ orig : Fin m' → Fin ta.m, Function.Injective orig ∧
        (∀ e' : Fin m',
          topo.2.1.getD (ta.tail (orig e')).val 0 = cStar ∧
          topo.2.1.getD (ta.head (orig e')).val 0 = cStar ∧
          rEdge.2.2.2.2.2.1.getD e'.val 0 = v2new.getD (ta.tail (orig e')).val 0 ∧
          rEdge.2.2.2.2.2.2.getD e'.val 0 = v2new.getD (ta.head (orig e')).val 0) ∧
        (∀ e : Fin ta.m, topo.2.1.getD (ta.tail e).val 0 = cStar →
          topo.2.1.getD (ta.head e).val 0 = cStar → ∃ e' : Fin m', orig e' = e)) at hedge
    obtain ⟨hm'_le, _, _, orig, horig_inj, horig_sp, horig_surj⟩ := hedge
    let ι : Fin n' ↪ Fin ta.n :=
      ⟨fun i => ⟨new2v.getD i.val 0, hreidx.2.2.2.1 i.val i.isLt⟩, fun i j hij => by
        have hv : new2v.getD i.val 0 = new2v.getD j.val 0 := congrArg Fin.val hij
        have h1 := hreidx.2.2.2.2.2.1 i.val i.isLt
        have h2 := hreidx.2.2.2.2.2.1 j.val j.isLt
        rw [hv] at h1; exact Fin.ext (h1.symm.trans h2)⟩
    let tailCfn : Fin m' → Fin n' := fun e' =>
      ⟨rEdge.2.2.2.2.2.1.getD e'.val 0, by
        rw [(horig_sp e').2.2.1]; exact hv2n_lt _ (horig_sp e').1⟩
    let headCfn : Fin m' → Fin n' := fun e' =>
      ⟨rEdge.2.2.2.2.2.2.getD e'.val 0, by
        rw [(horig_sp e').2.2.2]; exact hv2n_lt _ (horig_sp e').2.1⟩
    let dC : FarSetsRoundData :=
      { n := n', m := m', U := max 40960 (2 * ta.U),
        kappaNum := 40960, kappaDen := 3, ellDen := ta.ellDen,
        tail := tailCfn, head := headCfn,
        piNum := fun _ => 1, ellNum := fun i => 2 * ta.ellNum (ι i) }
    have hdC : dC.Valid :=
      { n_ge_two := hn'_ge2, U_pos := by dsimp only [dC]; omega,
        kappaDen_pos := by change 1 ≤ 3; decide,
        kappa_ge_one := by change 3 ≤ 40960; decide,
        kappaNum_le := le_max_left _ _,
        ellDen_pos := hta.ellDen_pos,
        ellDen_le := hta.ellDen_le.trans (le_trans (by omega) (le_max_right _ _)),
        piNum_pos := fun _ => le_rfl, piNum_le := fun _ => by dsimp only [dC]; omega,
        ellNum_le := fun i => by
          have hle := hta.ellNum_le (ι i)
          have h1 : 2 * ta.ellNum (ι i) ≤ dC.U :=
            (Nat.mul_le_mul_left 2 hle).trans (le_max_right _ _)
          exact h1.trans (Nat.le_self_pow (by decide : 2 ≠ 0) dC.U) }
    have hbiC : IsBidirectedOf dC.toDigraph (Γ.comap ι) := by
      refine ⟨fun e' => ?_, fun a b hab => ?_, fun e1 e2 ht hh => ?_⟩
      · have hιt : ι (tailCfn e') = ta.tail (orig e') := by
          apply Fin.ext
          change new2v.getD (rEdge.2.2.2.2.2.1.getD e'.val 0) 0 = (ta.tail (orig e')).val
          rw [(horig_sp e').2.2.1]
          exact (hreidx.2.2.2.2.2.2 _ (horig_sp e').1).2
        have hιh : ι (headCfn e') = ta.head (orig e') := by
          apply Fin.ext
          change new2v.getD (rEdge.2.2.2.2.2.2.getD e'.val 0) 0 = (ta.head (orig e')).val
          rw [(horig_sp e').2.2.2]
          exact (hreidx.2.2.2.2.2.2 _ (horig_sp e').2.1).2
        change Γ.Adj (ι (tailCfn e')) (ι (headCfn e'))
        rw [hιt, hιh]; exact hbi.adj_of_arc (orig e')
      · obtain ⟨e, ht, hh⟩ := hbi.exists_arc (ι a) (ι b) hab
        have ht' : ta.tail e = ι a := ht
        have hh' : ta.head e = ι b := hh
        have hca : topo.2.1.getD (ta.tail e).val 0 = cStar := by
          rw [ht']; exact hreidx.2.2.2.2.1 a.val a.isLt
        have hcb : topo.2.1.getD (ta.head e).val 0 = cStar := by
          rw [hh']; exact hreidx.2.2.2.2.1 b.val b.isLt
        obtain ⟨e', he'⟩ := horig_surj e hca hcb
        refine ⟨e', ?_, ?_⟩
        · apply Fin.ext
          change rEdge.2.2.2.2.2.1.getD e'.val 0 = a.val
          rw [(horig_sp e').2.2.1, he', ht']
          exact hreidx.2.2.2.2.2.1 a.val a.isLt
        · apply Fin.ext
          change rEdge.2.2.2.2.2.2.getD e'.val 0 = b.val
          rw [(horig_sp e').2.2.2, he', hh']
          exact hreidx.2.2.2.2.2.1 b.val b.isLt
      · have hιt : ∀ e' : Fin m', ι (tailCfn e') = ta.tail (orig e') := fun e' => by
          apply Fin.ext
          change new2v.getD (rEdge.2.2.2.2.2.1.getD e'.val 0) 0 = (ta.tail (orig e')).val
          rw [(horig_sp e').2.2.1]
          exact (hreidx.2.2.2.2.2.2 _ (horig_sp e').1).2
        have hιh : ∀ e' : Fin m', ι (headCfn e') = ta.head (orig e') := fun e' => by
          apply Fin.ext
          change new2v.getD (rEdge.2.2.2.2.2.2.getD e'.val 0) 0 = (ta.head (orig e')).val
          rw [(horig_sp e').2.2.2]
          exact (hreidx.2.2.2.2.2.2 _ (horig_sp e').2.1).2
        have ht' : ta.toDigraph.tail (orig e1) = ta.toDigraph.tail (orig e2) := by
          change ta.tail (orig e1) = ta.tail (orig e2)
          rw [← hιt e1, ← hιt e2]; exact congrArg ι ht
        have hh' : ta.toDigraph.head (orig e1) = ta.toDigraph.head (orig e2) := by
          change ta.head (orig e1) = ta.head (orig e2)
          rw [← hιh e1, ← hιh e2]; exact congrArg ι hh
        exact horig_inj (hbi.injective (orig e1) (orig e2) ht' hh')
    have hconnC : (Γ.comap ι).Connected := by
      have hne : Nonempty (Fin n') := ⟨⟨0, by omega⟩⟩
      refine ⟨fun a b => ?_⟩
      have hr : Γ.Reachable (ι a) (ι b) := by
        rw [← hreach_iff]
        have ha1 : topo.2.1.getD (ι a).val 0 = cStar := hreidx.2.2.2.2.1 a.val a.isLt
        have hb1 : topo.2.1.getD (ι b).val 0 = cStar := hreidx.2.2.2.2.1 b.val b.isLt
        rw [ha1, hb1]
      obtain ⟨w⟩ := hr
      have hwalk : ∀ {u v : Fin ta.n} (p : Γ.Walk u v) (hu : topo.2.1.getD u.val 0 = cStar),
          (Γ.comap ι).Reachable
            ⟨v2new.getD u.val 0, hv2n_lt u hu⟩
            ⟨v2new.getD v.val 0, hv2n_lt v (by
              have : Γ.Reachable u v := ⟨p⟩
              rw [← hreach_iff] at this; rw [← this]; exact hu)⟩ := by
        intro u v p hu
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy q ih =>
          have hy : topo.2.1.getD y.val 0 = cStar := by
            have := (hreach_iff x y).mpr (SimpleGraph.Adj.reachable hxy)
            rw [← this]; exact hu
          have hadj' : (Γ.comap ι).Adj ⟨v2new.getD x.val 0, hv2n_lt x hu⟩
              ⟨v2new.getD y.val 0, hv2n_lt y hy⟩ := by
            change Γ.Adj (ι ⟨v2new.getD x.val 0, hv2n_lt x hu⟩)
              (ι ⟨v2new.getD y.val 0, hv2n_lt y hy⟩)
            have hx_eq : ι ⟨v2new.getD x.val 0, hv2n_lt x hu⟩ = x :=
              Fin.ext (hreidx.2.2.2.2.2.2 x hu).2
            have hy_eq : ι ⟨v2new.getD y.val 0, hv2n_lt y hy⟩ = y :=
              Fin.ext (hreidx.2.2.2.2.2.2 y hy).2
            rw [hx_eq, hy_eq]; exact hxy
          exact (SimpleGraph.Adj.reachable hadj').trans (ih hy)
      have ha_c : topo.2.1.getD (ι a).val 0 = cStar := hreidx.2.2.2.2.1 a.val a.isLt
      have hreach' := hwalk w ha_c
      have ha_eq : (⟨v2new.getD (ι a).val 0, hv2n_lt (ι a) ha_c⟩ : Fin n') = a :=
        Fin.ext (hreidx.2.2.2.2.2.1 a.val a.isLt)
      have hb_eq : (⟨v2new.getD (ι b).val 0, hv2n_lt (ι b)
          (by have : Γ.Reachable (ι a) (ι b) := ⟨w⟩
              rw [← hreach_iff] at this; rw [← this]; exact ha_c)⟩ : Fin n') = b :=
        Fin.ext (hreidx.2.2.2.2.2.1 b.val b.isLt)
      rwa [ha_eq, hb_eq] at hreach'
    have hbuilt_eq : fscBuildFSFlatFn
        ((ta.n, ta.m, ta.U, ta.ellDen, cStar), (tailL, headL, ellL, topo.2.1)) =
        (((dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen),
          (List.ofFn fun e => (dC.tail e).val, List.ofFn fun e => (dC.head e).val,
           List.ofFn dC.piNum, List.ofFn dC.ellNum)),
         ((ta.n, dC.n, cStar), (topo.2.1, v2new))) := by
      unfold fscBuildFSFlatFn; dsimp only
      rw [hrIdx_comp, hrEdge_comp.1, hrEdge_comp.2, fsMax_eq]
      have h1 : (List.range m').map (fscTakeWord (m', rEdge.2.2.2.2.2.1)) =
          List.ofFn (fun e : Fin m' => (tailCfn e).val) := by
        apply List.ext_getElem (by simp)
        intro i hi _; rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        rfl
      have h2 : (List.range m').map (fscTakeWord (m', rEdge.2.2.2.2.2.2)) =
          List.ofFn (fun e : Fin m' => (headCfn e).val) := by
        apply List.ext_getElem (by simp)
        intro i hi _; rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        rfl
      have h3 : List.replicate n' 1 = List.ofFn (fun _ : Fin n' => (1 : ℕ)) := by
        apply List.ext_getElem (by simp)
        intro i hi _; rw [List.getElem_replicate, List.getElem_ofFn]
      have h4 : (List.range n').map (fscEllCWord (n', ellL, new2v)) =
          List.ofFn (fun i : Fin n' => 2 * ta.ellNum (ι i)) := by
        apply List.ext_getElem (by simp)
        intro i hi _; rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        have hlt : new2v.getD i 0 < ta.n := hreidx.2.2.2.1 i (by simpa using hi)
        unfold fscEllCWord
        change 2 * ellL.getD (new2v.getD i 0) 0 = 2 * ta.ellNum ⟨new2v.getD i 0, hlt⟩
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hlt)]
        dsimp only [ellL]; rw [List.getElem_ofFn]
      change (((n', m', max 40960 (2 * ta.U), 40960, 3, ta.ellDen),
          ((List.range m').map (fscTakeWord (m', rEdge.2.2.2.2.2.1)),
           (List.range m').map (fscTakeWord (m', rEdge.2.2.2.2.2.2)),
           List.replicate n' 1,
           (List.range n').map (fscEllCWord (n', ellL, new2v)))),
          ((ta.n, n', cStar), (topo.2.1, v2new))) = _
      rw [h1, h2, h3, h4]
    refine ⟨dC, hdC, ι, hgiant_n', hn'_le_n, hm'_le, rfl, rfl, rfl, rfl,
      fun _ => rfl, fun _ => rfl, fun i => ?_, hbiC, hconnC, ?_⟩
    · unfold FarSetsRoundData.ellReal TaRoundData.ellReal
      dsimp only [dC]; push_cast; ring
    · dsimp only
      intro _hlenC hvalC hnoEdge hbalA hbalB
      set fsFlat : FSFlatIn :=
        ((dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen),
         (List.ofFn fun e => (dC.tail e).val, List.ofFn fun e => (dC.head e).val,
          List.ofFn dC.piNum, List.ofFn dC.ellNum))
      set outC := giantFn fsFlat
      have hy_lift : fsAdapterFn giantFn ta.toFlat =
          fscLiftOutFn (outC, ((ta.n, dC.n, cStar), (topo.2.1, v2new))) := by
        rw [hy_eq, hbuilt_eq]
      have hmeas_card : ∀ X : Finset (Fin n'),
          (dC.toMeasure hdC).measure X = (X.card : ℝ) / (n' : ℝ) := fun X => by
        have hpiTot : dC.piTotal = n' := by
          change (∑ _ : Fin n', (1 : ℕ)) = n'; simp
        change (∑ v ∈ X, ((dC.piNum v : ℝ) / (dC.piTotal : ℝ))) = (X.card : ℝ) / (n' : ℝ)
        rw [hpiTot]
        have h1 : ∀ v : Fin n', ((dC.piNum v : ℝ) / (n' : ℝ)) = 1 / (n' : ℝ) := fun _ => by
          change ((1 : ℕ) : ℝ) / (n' : ℝ) = 1 / (n' : ℝ); simp
        rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (by omega : 0 < n')
      have hkapC : 1 - 1 / (8 * dC.kappaReal) = 327677 / 327680 := by
        unfold FarSetsRoundData.kappaReal
        change 1 - 1 / (8 * ((40960 : ℝ) / (3 : ℝ))) = _; norm_num
      rw [hmeas_card, hkapC] at hbalA hbalB
      have hA'_le : 327680 * (FarSetsRoundData.leftSet n' outC.2.2.1).card ≤ 327677 * n' := by
        have h1 : ((FarSetsRoundData.leftSet n' outC.2.2.1).card : ℝ) * 327680 ≤
            327677 * (n' : ℝ) := by
          rw [div_le_div_iff₀ hn'_pos (by norm_num)] at hbalA; linarith
        have h2 : ((327680 * (FarSetsRoundData.leftSet n' outC.2.2.1).card : ℕ) : ℝ) ≤
            ((327677 * n' : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h2
      have hB'_le : 327680 * (FarSetsRoundData.rightSet n' outC.2.2.1).card ≤ 327677 * n' := by
        have h1 : ((FarSetsRoundData.rightSet n' outC.2.2.1).card : ℝ) * 327680 ≤
            327677 * (n' : ℝ) := by
          rw [div_le_div_iff₀ hn'_pos (by norm_num)] at hbalB; linarith
        have h2 : ((327680 * (FarSetsRoundData.rightSet n' outC.2.2.1).card : ℕ) : ℝ) ≤
            ((327677 * n' : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h2
      have hres := fscLiftOut_sound hn2 cStar hbi topo.2.1 v2new ι hreach_iff hreidx.1
        hgiant_n' hn'_le_n
        (fun i => hreidx.2.2.2.2.1 i.val i.isLt)
        (fun i => hreidx.2.2.2.2.2.1 i.val i.isLt)
        (fun v hv => ⟨hv2n_lt v hv, Fin.ext (hreidx.2.2.2.2.2.2 v hv).2⟩)
        outC hvalC hnoEdge hA'_le hB'_le
      rw [hy_lift]
      exact hres
  · left
    have hy_eq : fsAdapterFn giantFn ta.toFlat =
        fscCase1Fn ((ta.n, topo.1), (topo.2.1, rCnt.2.2)) := by
      rw [hy_unfold, if_neg hgiant, hrCnt_comp]
    rw [hy_eq]
    exact fscCase1_sound hn2 topo.1 hbi topo.2.1 rCnt.2.2 hreach_iff hcnt_sp.2 hsz_sum
      (fun c hc => by
        have h1 : rCnt.2.2.getD c 0 ≤ am.1 := ham_sp.2.2 c hc
        have h2 : 20480 * am.1 ≤ 20477 * ta.n := by omega
        omega)

/-! ### 2.5 Mode 1 (Genuine `Õ(n + m)`) & Mode 2 (Almost-Linear `m^{1 + o(1)}`) Giant Runners -/

/-- Mode 1 giant-component `FarSets` runner: runs `fsDyadLoopReg` with
`M_cap := max 4 (2 * (Nat.clog 2 n')^2)` (covering ALL `M0 ≤ max 4 ((Nat.clog 2 n)^2)`!). -/
private def fscDyadGiantInitFn (env : FSGraphEnv) : FSDyadState :=
  let n := env.1.1
  let ln := Nat.clog 2 n
  let M_cap := fsMax 4 (2 * (ln * ln))
  let T_dyad := Nat.clog 2 M_cap + 1
  let M_lim := 4 * M_cap
  let initPart := (List.range n).map (fsSepPairWord n)
  ((T_dyad, 2, M_lim, 0, n), (initPart, env))

private noncomputable def fscDyadGiantInitReg : VerifiedRegion fscDyadGiantInitFn :=
  ((verified_moving_action (fun env : FSGraphEnv => (env.1.1, env)))
    |>.thenDo (ceilLogRegion.first FSGraphEnv)
    |>.thenDo (verified_moving_action (fun z : ℕ × FSGraphEnv =>
      let M_cap := fsMax 4 (2 * (z.1 * z.1))
      (M_cap, (M_cap, z.2))))
    |>.thenDo (ceilLogRegion.first (ℕ × FSGraphEnv))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × FSGraphEnv) =>
      (z.2.2.1.1, (z.1, z.2.1, z.2.2))))
    |>.thenDo (fsSepPairFillReg.first (ℕ × ℕ × FSGraphEnv))
    |>.thenDo (verified_moving_action (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ × FSGraphEnv) =>
      let n := z.1.1; let initPart := z.1.2
      let cl := z.2.1; let M_cap := z.2.2.1; let env := z.2.2.2
      (((cl + 1, 2, 4 * M_cap, 0, n), (initPart, env)) : FSDyadState)))).congr (fun _ => rfl)

def fsGiantFullFn (fsFlat : FSFlatIn) : Output :=
  let env := buildFSGraphEnv fsFlat
  fsDyadPostFn (Countdown.output fsDyadRem fsDyadFlag fsDyadStep (fscDyadGiantInitFn env))

noncomputable def fsGiantFullReg : VerifiedRegion fsGiantFullFn :=
  (buildFSGraphEnvRegion
    |>.thenDo fscDyadGiantInitReg
    |>.thenDo fsDyadLoopReg
    |>.thenDo fsDyadPostReg).congr (fun _ => rfl)

private theorem fsGiantFull_cost_sound (dC : FarSetsRoundData) (hdC : dC.Valid) :
    let fsFlat : FSFlatIn :=
      ((dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen),
       (List.ofFn fun e => (dC.tail e).val, List.ofFn fun e => (dC.head e).val,
        List.ofFn dC.piNum, List.ofFn dC.ellNum))
    let out := fsGiantFullFn fsFlat
    let part := out.2.2.1
    let M_cap := max 4 (2 * (Nat.clog 2 dC.n) ^ 2)
    fsGiantFullReg.plan.cost fsFlat ≤
      2400000 * (dC.n + dC.m + 1) * (Nat.clog 2 dC.R + 1) ^ 4 ∧
    part.length = dC.n ∧
    (∀ v : Fin dC.n, part.getD v.val (0, 0) = (0, 1) ∨
      part.getD v.val (0, 0) = (1, 0) ∨ part.getD v.val (0, 0) = (0, 0)) ∧
    (∀ {Γ : SimpleGraph (Fin dC.n)}, IsBidirectedOf dC.toDigraph Γ → Γ.Connected →
      let π := dC.toMeasure hdC
      let ℓ := dC.ellReal
      let κ := dC.kappaReal
      let A := FarSetsRoundData.leftSet dC.n part
      let B := FarSetsRoundData.rightSet dC.n part
      let S := FarSetsRoundData.sepSet dC.n part
      (∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v) ∧
      (∀ {k : ℕ} {f : Fin dC.n → Fin k → ℝ},
        IsCentred π f → (3 / 4 : ℝ) ≤ normSq π f →
        (∀ v : Fin dC.n, vecNormSq (f v) ≤ κ) →
        (∀ u v : Fin dC.n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) →
        (∀ {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj],
          IsInducedMinorFree H Γ → h ≤ M_cap → H.edgeFinset.card ≤ M_cap →
          π.measure A ≤ 1 - 1 / (8 * κ) ∧ π.measure B ≤ 1 - 1 / (8 * κ) ∧
          (S.card : ℝ) ≤
            288 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
              ∑ v : Fin dC.n, ℓ v) ∧
        (∀ {D : ℝ}, 1 ≤ D → HasHereditaryL1AvgDistortion Γ D →
          2 * Real.exp (2065 * D) < (M_cap : ℝ) / 32 →
          π.measure A ≤ 1 - 1 / (8 * κ) ∧ π.measure B ≤ 1 - 1 / (8 * κ) ∧
          (S.card : ℝ) ≤ 596736 * D * ∑ v : Fin dC.n, ℓ v))) := by
  set fsFlat : FSFlatIn :=
    ((dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen),
     (List.ofFn fun e => (dC.tail e).val, List.ofFn fun e => (dC.head e).val,
      List.ofFn dC.piNum, List.ofFn dC.ellNum))
  have hparse : parseFarSetsRound (Formalgo.Code.encode (Value := ℕ) dC.sections) = fsFlat :=
    parseFarSetsRound_eq dC
  have henv_sp : FSGraphEnvSpec dC (buildFSGraphEnv fsFlat) := by
    rw [← hparse]; exact buildFSGraphEnv_spec dC
  set env := buildFSGraphEnv fsFlat
  set ln := Nat.clog 2 dC.n
  set M_cap := max 4 (2 * ln ^ 2)
  have hM_cap_eq : fsMax 4 (2 * (ln * ln)) = M_cap := by
    rw [fsMax_eq]; dsimp only [M_cap]; rw [sq]
  set T_dyad := Nat.clog 2 M_cap + 1
  have h2T_le : 2 * 2 ^ T_dyad ≤ 8 * M_cap := by
    have h1 : 1 ≤ Nat.clog 2 M_cap := Nat.clog_pos (by decide) (by dsimp only [M_cap]; omega)
    have h2 : 2 ^ (Nat.clog 2 M_cap - 1) < M_cap :=
      Nat.pow_pred_clog_lt_self (by decide) (by dsimp only [M_cap]; omega)
    have h3 : 2 ^ T_dyad = 4 * 2 ^ (Nat.clog 2 M_cap - 1) := by
      dsimp only [T_dyad]
      have : Nat.clog 2 M_cap + 1 = (Nat.clog 2 M_cap - 1) + 2 := by omega
      rw [this, pow_add]; ring
    omega
  have hinit_eq : fscDyadGiantInitFn env =
      ((T_dyad, 2, 4 * M_cap, 0, dC.n), ((List.range dC.n).map (fsSepPairWord dC.n), env)) := by
    unfold fscDyadGiantInitFn; dsimp only; rw [henv_sp.n_eq, hM_cap_eq]
  have hfin_all := fsDyad_basic_run hdC henv_sp h2T_le
  set finSt := Countdown.run fsDyadFlag fsDyadStep T_dyad
    ((T_dyad, 2, 4 * M_cap, 0, dC.n), ((List.range dC.n).map (fsSepPairWord dC.n), env))
  have hout_eq : (fsGiantFullFn fsFlat).2.2.1 = finSt.2.1 := by
    change (fsDyadPostFn (Countdown.run fsDyadFlag fsDyadStep
      (fscDyadGiantInitFn env).1.1 (fscDyadGiantInitFn env))).2.2.1 = finSt.2.1
    rw [hinit_eq]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Genuine `O((n + m + 1) · (clog 2 dC.R + 1)^4)` cost bound
    set L := Nat.clog 2 dC.R + 1
    have hR4 : 4 ≤ dC.R := by unfold FarSetsRoundData.R; have := hdC.n_ge_two; omega
    have hL2 : 2 ≤ L := by
      have : 1 ≤ Nat.clog 2 dC.R := Nat.clog_pos (by decide) (by omega)
      omega
    have hL1 : 1 ≤ L := by omega
    have hL_sq : L ≤ L ^ 2 := by nlinarith
    have hL_cu : L ^ 2 ≤ L ^ 3 := by nlinarith
    have hL_4 : L ^ 3 ≤ L ^ 4 := by nlinarith
    have hcl_nm2 : Nat.clog 2 (dC.n + dC.m + 2) ≤ L := by
      have hle : dC.n + dC.m + 2 ≤ dC.R := by unfold FarSetsRoundData.R; omega
      exact le_trans (Nat.clog_mono_right 2 hle) (Nat.le_add_right _ _)
    have hcl_n : ln ≤ L := le_trans (Nat.clog_mono_right 2 (by omega)) hcl_nm2
    have hlog_2eD : (2 * dC.ellDen).log2 ≤ L := by
      have hle : 2 * dC.ellDen ≤ dC.R := by
        have := hdC.ellDen_le; unfold FarSetsRoundData.R; omega
      exact (fsLog2_le_clog _).trans (le_trans (Nat.clog_mono_right 2 hle) (Nat.le_add_right _ _))
    have hM_cap_le : M_cap ≤ 2 * L ^ 2 := by
      dsimp only [M_cap]
      have h1 : 4 ≤ 2 * L ^ 2 := by nlinarith
      have h2 : 2 * ln ^ 2 ≤ 2 * L ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hcl_n 2)
      exact max_le h1 h2
    have hcl_4M : ∀ M' : ℕ, M' ≤ 4 * M_cap → Nat.clog 2 (4 * M') ≤ 4 * L := fun M' hM' => by
      have h1 : 4 * M' ≤ 32 * L ^ 2 := by omega
      have h2 : 32 * L ^ 2 ≤ 2 ^ (4 * L) := by
        have hL2pow : ∀ t : ℕ, 2 ≤ t → 32 * t ^ 2 ≤ 2 ^ (4 * t) := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => decide
          | succ k hk ih =>
            have hstep : 2 ^ (4 * (k + 1)) = 16 * 2 ^ (4 * k) := by
              rw [show 4 * (k + 1) = 4 * k + 4 by omega, pow_add]; ring
            rw [hstep]; nlinarith
        exact hL2pow L hL2
      exact Nat.clog_le_of_le_pow (h1.trans h2)
    have hdyad_geom : ∀ (k : ℕ) (s : FSDyadState),
        s.2.2 = env → 1 ≤ s.1.2.1 → s.1.2.2.1 = 4 * M_cap →
        s.1.2.1 * 2 ^ k ≤ 8 * M_cap →
        Countdown.charge fsDyadFlag fsDyadStep fsDyadStepReg.plan.cost k s ≤
          15000 * (s.1.2.1 * (2 ^ k - 1)) * (dC.n + dC.m + 1) * L ^ 2 + 1 := by
      intro k; induction k with
      | zero => intro s _ _ _ _; simp [Countdown.charge]
      | succ k ih =>
        intro s hs_env hM1 hMlim hpow_le
        simp only [Countdown.charge, fsDyadFlag, ↓reduceIte]
        have hM_le_lim : s.1.2.1 ≤ 4 * M_cap := by
          have : 2 ≤ 2 ^ (k + 1) := by
            have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
            rw [pow_succ]; omega
          have : s.1.2.1 * 2 ≤ s.1.2.1 * 2 ^ (k + 1) := Nat.mul_le_mul_left _ this
          omega
        have hstep_c : fsDyadStepReg.plan.cost s + 2 ≤
            15000 * s.1.2.1 * (dC.n + dC.m + 1) * L ^ 2 := by
          rw [fsDyadStepReg_cost, hs_env]
          exact fsDyadRunOne_cost_bound hdC henv_sp hL2 hM1 hcl_nm2 hlog_2eD (hcl_4M _ hM_le_lim)
        have hnext_props : (fsDyadStep s).2.2 = env ∧ (fsDyadStep s).1.2.2.1 = 4 * M_cap ∧
            (fsDyadStep s).1.2.1 = min (2 * s.1.2.1) (4 * M_cap) := by
          unfold fsDyadStep; dsimp only
          have hp := (fsDyadRunOne_props (s.2.2, s.1.2.1)).1.trans hs_env
          rw [hMlim, fsMin_eq]; split_ifs <;> exact ⟨hp, rfl, rfl⟩
        have hM'_next_pos : 1 ≤ (fsDyadStep s).1.2.1 := by
          rw [hnext_props.2.2]; dsimp only [M_cap]; omega
        have hM'_le_2M : (fsDyadStep s).1.2.1 ≤ 2 * s.1.2.1 := by
          rw [hnext_props.2.2]; exact min_le_left _ _
        have hM'_pow : (fsDyadStep s).1.2.1 * 2 ^ k ≤ 8 * M_cap :=
          (Nat.mul_le_mul_right _ hM'_le_2M).trans
            (by rw [show 2 * s.1.2.1 * 2 ^ k = s.1.2.1 * 2 ^ (k + 1) by rw [pow_succ]; ring]
                exact hpow_le)
        have hih := ih (fsDyadStep s) hnext_props.1 hM'_next_pos hnext_props.2.1 hM'_pow
        have hgeom : s.1.2.1 + (fsDyadStep s).1.2.1 * (2 ^ k - 1) ≤
            s.1.2.1 * (2 ^ (k + 1) - 1) := by
          have h1 := Nat.mul_le_mul_right (2 ^ k - 1) hM'_le_2M
          have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          have h2 : s.1.2.1 + 2 * s.1.2.1 * (2 ^ k - 1) = s.1.2.1 * (2 ^ (k + 1) - 1) := by
            zify [h2k, (show 1 ≤ 2 ^ (k + 1) from Nat.one_le_pow _ 2 (by decide))]
            rw [pow_succ]; ring
          omega
        have hmul := Nat.mul_le_mul_right ((dC.n + dC.m + 1) * L ^ 2)
          (Nat.mul_le_mul_left 15000 hgeom)
        have hd1 : 15000 * (s.1.2.1 + (fsDyadStep s).1.2.1 * (2 ^ k - 1)) *
            ((dC.n + dC.m + 1) * L ^ 2) =
            15000 * s.1.2.1 * (dC.n + dC.m + 1) * L ^ 2 +
            15000 * ((fsDyadStep s).1.2.1 * (2 ^ k - 1)) * (dC.n + dC.m + 1) * L ^ 2 := by ring
        have hd2 : 15000 * (s.1.2.1 * (2 ^ (k + 1) - 1)) * ((dC.n + dC.m + 1) * L ^ 2) =
            15000 * (s.1.2.1 * (2 ^ (k + 1) - 1)) * (dC.n + dC.m + 1) * L ^ 2 := by ring
        omega
    have hbc := buildFSGraphEnvRegion_cost fsFlat
    dsimp only [fsFlat] at hbc
    have hic : fscDyadGiantInitReg.plan.cost env ≤ 3 * dC.n + 20 * L + 40 := by
      dsimp only [fscDyadGiantInitReg]
      simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
        VerifiedRegion.action_cost]
      change ((((((1 + (2 * env.1.1.log2 + 6)) + 1) +
        (2 * (fsMax 4 (2 * (Nat.clog 2 env.1.1 * Nat.clog 2 env.1.1))).log2 + 6)) + 1) +
        (3 * env.1.1 + 4)) + 1) ≤ _
      rw [henv_sp.n_eq, hM_cap_eq]
      have h1 : dC.n.log2 ≤ L := (fsLog2_le_clog dC.n).trans hcl_n
      have h2 : M_cap.log2 ≤ 4 * L :=
        (fsLog2_le_clog M_cap).trans
          (le_trans (Nat.clog_mono_right 2 (by omega : M_cap ≤ 4 * M_cap))
            (hcl_4M M_cap (by omega)))
      omega
    have hpost : fsDyadPostReg.plan.cost
        (Countdown.output fsDyadRem fsDyadFlag fsDyadStep (fscDyadGiantInitFn env)) = 6 := by
      dsimp only [fsDyadPostReg]
      simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
        VerifiedRegion.action_cost]
      change (1 + fsSepPairWork 0) + 1 = 6; rfl
    have hloop : fsDyadLoopReg.plan.cost (fscDyadGiantInitFn env) ≤
        240000 * (dC.n + dC.m + 1) * L ^ 4 + 1 := by
      change Countdown.charge fsDyadFlag fsDyadStep fsDyadStepReg.plan.cost
        (fscDyadGiantInitFn env).1.1 (fscDyadGiantInitFn env) ≤ _
      rw [hinit_eq]
      have hg := hdyad_geom T_dyad
        ((T_dyad, 2, 4 * M_cap, 0, dC.n), ((List.range dC.n).map (fsSepPairWord dC.n), env))
        rfl (by dsimp only; decide) rfl h2T_le
      have h1 : 2 * (2 ^ T_dyad - 1) ≤ 16 * L ^ 2 := by
        have ha : 2 * (2 ^ T_dyad - 1) ≤ 2 * 2 ^ T_dyad := Nat.mul_le_mul_left 2 (Nat.sub_le _ 1)
        have hb : 2 * 2 ^ T_dyad ≤ 8 * M_cap := h2T_le
        have hc : 8 * M_cap ≤ 16 * L ^ 2 := by
          have := Nat.mul_le_mul_left 8 hM_cap_le; omega
        omega
      have h2 : 15000 * (2 * (2 ^ T_dyad - 1)) * (dC.n + dC.m + 1) * L ^ 2 ≤
          240000 * (dC.n + dC.m + 1) * L ^ 4 := by
        calc _ ≤ 15000 * (16 * L ^ 2) * (dC.n + dC.m + 1) * L ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1))
          _ = 240000 * (dC.n + dC.m + 1) * L ^ 4 := by ring
      exact hg.trans (Nat.add_le_add_right h2 1)
    have hfull_eq : fsGiantFullReg.plan.cost fsFlat =
        buildFSGraphEnvRegion.plan.cost fsFlat + fscDyadGiantInitReg.plan.cost env +
        fsDyadLoopReg.plan.cost (fscDyadGiantInitFn env) +
        fsDyadPostReg.plan.cost
          (Countdown.output fsDyadRem fsDyadFlag fsDyadStep (fscDyadGiantInitFn env)) := by
      dsimp only [fsGiantFullReg]
      simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]; rfl
    rw [hfull_eq, hpost]
    set W := (dC.n + dC.m + 1) * L ^ 4
    have hS_W : dC.n + dC.m + 1 ≤ W :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow 4 L hL1)
    have hL_W : L ≤ W := by
      calc L = 1 * L := (Nat.one_mul L).symm
        _ ≤ (dC.n + dC.m + 1) * L ^ 4 := Nat.mul_le_mul (by omega) (by omega)
    have hbc' : buildFSGraphEnvRegion.plan.cost fsFlat ≤ 100 * W := by
      have h0 : buildFSGraphEnvRegion.plan.cost fsFlat ≤ 29 * dC.n + 19 * dC.m + 55 := hbc
      have : 29 * dC.n + 19 * dC.m + 55 ≤ 100 * (dC.n + dC.m + 1) := by omega
      omega
    have hic' : fscDyadGiantInitReg.plan.cost env ≤ 100 * W := by
      have : 3 * dC.n + 20 * L + 40 ≤ 43 * (dC.n + dC.m + 1) + 20 * L := by omega
      omega
    have hloop' : fsDyadLoopReg.plan.cost (fscDyadGiantInitFn env) ≤ 240000 * W + 1 := by
      simpa [W, Nat.mul_assoc] using hloop
    have h1_W : 1 ≤ W := le_trans (by omega) hS_W
    have hgoal : 2400000 * (dC.n + dC.m + 1) * L ^ 4 = 2400000 * W := by dsimp only [W]; ring
    rw [hgoal]; omega
  · rw [hout_eq]; exact hfin_all.2.1
  · rw [hout_eq]; exact hfin_all.2.2.1
  · intro Γ hbi hconn
    rw [hout_eq]
    refine ⟨hfin_all.2.2.2.1 hbi, fun hcent hnorm hbound hflip =>
      ⟨fun hfree hh he =>
        fsDyad_clause1_minorFree hdC henv_sp (by dsimp only [M_cap]; omega) le_rfl
          hfin_all.2.2.2.2.2.1 hfin_all.2.2.2.2.2.2 hbi hconn hcent hnorm hbound hflip
          hfree hh he,
       fun hD hL1 hD_cap =>
        fsDyad_clause2_L1AvgDistortion hdC henv_sp le_rfl
          hfin_all.2.2.2.2.2.1 hfin_all.2.2.2.2.2.2 hbi hconn hcent hnorm hbound hflip
          hD hL1 hD_cap⟩⟩

/-- Mode 2 giant-component `FarSets` runner: encodes `fsFlat` into
`Formalgo.Code.encode dC.sections`
in ONE `fillRows` call (`11 + 3 * m' + 3 * n'`) and invokes `farSetsRoundAlmostLinearReg`! -/
private def fscEncodeFSWord (fsFlat : FSFlatIn) (i : ℕ) : ℕ :=
  let n := fsFlat.1.1; let m := fsFlat.1.2.1; let U := fsFlat.1.2.2.1
  let kN := fsFlat.1.2.2.2.1; let kD := fsFlat.1.2.2.2.2.1; let eD := fsFlat.1.2.2.2.2.2
  let tailC := fsFlat.2.1; let headC := fsFlat.2.2.1
  let piC := fsFlat.2.2.2.1; let ellC := fsFlat.2.2.2.2
  if i = 0 then 3
  else if i = 1 then 1
  else if i = 2 then 6
  else if i = 3 then n
  else if i = 4 then m
  else if i = 5 then U
  else if i = 6 then kN
  else if i = 7 then kD
  else if i = 8 then eD
  else if i = 9 then m
  else if i < 10 + 3 * m then
    let j := i - 10; let e := j / 3; let r := j % 3
    if r = 0 then 2 else if r = 1 then tailC.getD e 0 else headC.getD e 0
  else if i = 10 + 3 * m then n
  else
    let j := i - (11 + 3 * m); let v := j / 3; let r := j % 3
    if r = 0 then 2 else if r = 1 then piC.getD v 0 else ellC.getD v 0

private def fscEncodeFSWork (fsFlat : FSFlatIn) : ℕ :=
  3 * (11 + 3 * fsFlat.1.2.1 + 3 * fsFlat.1.1) + 4
private instance : Growth fscEncodeFSWork := by unfold fscEncodeFSWork; infer_instance

private noncomputable def fscEncodeFSReg :
    VerifiedRegion (fun fsFlat : FSFlatIn =>
      (fsFlat,
        (List.range (11 + 3 * fsFlat.1.2.1 + 3 * fsFlat.1.1)).map (fscEncodeFSWord fsFlat))) :=
  verified_bounded(Algorithm.fillRows (fun fsFlat : FSFlatIn =>
      11 + 3 * fsFlat.1.2.1 + 3 * fsFlat.1.1) fscEncodeFSWord,
    fscEncodeFSWork,
    fill_cost (fun fsFlat : FSFlatIn => 11 + 3 * fsFlat.1.2.1 + 3 * fsFlat.1.1) fscEncodeFSWord)

private theorem fscEncodeFS_eq (dC : FarSetsRoundData) :
    let fsFlat : FSFlatIn :=
      ((dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen),
       (List.ofFn fun e => (dC.tail e).val, List.ofFn fun e => (dC.head e).val,
        List.ofFn dC.piNum, List.ofFn dC.ellNum))
    (List.range (11 + 3 * dC.m + 3 * dC.n)).map (fscEncodeFSWord fsFlat) =
      Formalgo.Code.encode (Value := ℕ) dC.sections := by
  set fsFlat : FSFlatIn :=
    ((dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen),
     (List.ofFn fun e => (dC.tail e).val, List.ofFn fun e => (dC.head e).val,
      List.ofFn dC.piNum, List.ofFn dC.ellNum))
  set sE := (List.ofFn fun e : Fin dC.m => [(dC.tail e).val, (dC.head e).val]).flatMap
    fun r => r.length :: r
  set sV := (List.ofFn fun v : Fin dC.n => [dC.piNum v, dC.ellNum v]).flatMap
    fun r => r.length :: r
  have hlenE : sE.length = 3 * dC.m :=
    fs_flatMap_pair_len (fun e => (dC.tail e).val) (fun e => (dC.head e).val)
  have hlenV : sV.length = 3 * dC.n := fs_flatMap_pair_len dC.piNum dC.ellNum
  have hraw : Formalgo.Code.encode (Value := ℕ) dC.sections =
      [3, 1, 6, dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen, dC.m] ++
      sE ++ [dC.n] ++ sV := by
    rw [fs_code_encode_sections]; unfold FarSetsRoundData.sections
    simp only [List.length_cons, List.length_nil, List.length_ofFn,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.append_assoc]
    rfl
  rw [hraw]
  have hpair_0 : ∀ {k : ℕ} (f g : Fin k → ℕ) (j : ℕ) (hj : j < 3 * k),
      ((List.ofFn fun i : Fin k => [f i, g i]).flatMap fun r => r.length :: r).getD j 0 =
        if j % 3 = 0 then 2
        else if j % 3 = 1 then f ⟨j / 3, by omega⟩ else g ⟨j / 3, by omega⟩ := by
    intro k; induction k with
    | zero => intro _ _ j hj; omega
    | succ k ih =>
      intro f g j hj
      rw [List.ofFn_succ, List.flatMap_cons]
      simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append]
      match j with
      | 0 => simp
      | 1 => simp
      | 2 => simp
      | j + 3 =>
        have hj' : j < 3 * k := by omega
        have h1 : (j + 3) % 3 = j % 3 := by omega
        have h2 : (j + 3) / 3 = j / 3 + 1 := by omega
        change ((List.ofFn fun i : Fin k => [f i.succ, g i.succ]).flatMap
          fun r => r.length :: r).getD j 0 = _
        rw [ih (fun i => f i.succ) (fun i => g i.succ) j hj']
        simp only [h1]
        by_cases h0 : j % 3 = 0
        · simp [h0]
        · by_cases h1' : j % 3 = 1
          · simp only [h1', ↓reduceIte]
            apply congrArg f; apply Fin.ext; simp [h2]
          · simp only [h0, h1', ↓reduceIte]
            apply congrArg g; apply Fin.ext; simp [h2]
  have hi_lt : ∀ {i : ℕ}, i < ((List.range (11 + 3 * dC.m + 3 * dC.n)).map
      (fscEncodeFSWord fsFlat)).length → i < 11 + 3 * dC.m + 3 * dC.n := by
    intro i hi; simpa using hi
  apply List.ext_getElem (by simp [hlenE, hlenV]; omega)
  intro i hi1 hi2
  have hi_bd := hi_lt hi1
  rw [List.getElem_map, List.getElem_range]
  have hgetD_rhs :
      ([3, 1, 6, dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen, dC.m] ++
        sE ++ [dC.n] ++ sV)[i]'hi2 =
      ([3, 1, 6, dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen, dC.m] ++
        sE ++ [dC.n] ++ sV).getD i 0 := (List.getD_eq_getElem _ _ hi2).symm
  rw [hgetD_rhs]
  unfold fscEncodeFSWord; dsimp only [fsFlat]
  by_cases h0 : i = 0; · subst h0; rfl
  by_cases h1 : i = 1; · subst h1; rfl
  by_cases h2 : i = 2; · subst h2; rfl
  by_cases h3 : i = 3; · subst h3; rfl
  by_cases h4 : i = 4; · subst h4; rfl
  by_cases h5 : i = 5; · subst h5; rfl
  by_cases h6 : i = 6; · subst h6; rfl
  by_cases h7 : i = 7; · subst h7; rfl
  by_cases h8 : i = 8; · subst h8; rfl
  by_cases h9 : i = 9; · subst h9; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]
  by_cases hE : i < 10 + 3 * dC.m
  · rw [if_pos hE]
    have hidx : ([3, 1, 6, dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen, dC.m] ++
        sE ++ [dC.n] ++ sV).getD i 0 = sE.getD (i - 10) 0 := by
      rw [List.append_assoc, List.append_assoc,
        List.getD_eq_getElem _ _ (by simp [hlenE, hlenV]; omega),
        List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil]
      rw [List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
    rw [hidx, hpair_0 _ _ (i - 10) (by omega)]
    have he_lt : (i - 10) / 3 < dC.m := by omega
    by_cases hr0 : (i - 10) % 3 = 0
    · simp [hr0]
    · by_cases hr1 : (i - 10) % 3 = 1
      · simp only [hr1, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by simp [he_lt]), List.getElem_ofFn]
      · simp only [hr1, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by simp [he_lt]), List.getElem_ofFn]
  · rw [if_neg hE]
    by_cases h10 : i = 10 + 3 * dC.m
    · rw [if_pos h10, h10]
      rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp [hlenE, hlenV]; omega),
        List.getElem_append_right (by simp [hlenE]; omega)]
      have hlenP : ([3, 1, 6, dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen, dC.m] ++
          sE).length = 10 + 3 * dC.m := by simp [hlenE]; omega
      rw [← List.getD_eq_getElem _ 0 (by simp [hlenE]; omega), hlenP, Nat.sub_self]; rfl
    · rw [if_neg h10]
      have hidx : ([3, 1, 6, dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen, dC.m] ++
          sE ++ [dC.n] ++ sV).getD i 0 = sV.getD (i - (11 + 3 * dC.m)) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hlenE, hlenV]; omega),
          List.getElem_append_right (by simp [hlenE]; omega)]
        simp only [List.length_append, List.length_cons, List.length_nil, hlenE]
        rw [← List.getD_eq_getElem _ _ (by omega)]
        congr 1; omega
      rw [hidx, hpair_0 _ _ (i - (11 + 3 * dC.m)) (by omega)]
      have hv_lt : (i - (11 + 3 * dC.m)) / 3 < dC.n := by omega
      by_cases hr0 : (i - (11 + 3 * dC.m)) % 3 = 0
      · simp [hr0]
      · by_cases hr1 : (i - (11 + 3 * dC.m)) % 3 = 1
        · simp only [hr1, ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by simp [hv_lt]), List.getElem_ofFn]
        · simp only [hr1, ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by simp [hv_lt]), List.getElem_ofFn]

def fsGiantAlmostLinearFn (fsFlat : FSFlatIn) : Output :=
  let raw := (List.range (11 + 3 * fsFlat.1.2.1 + 3 * fsFlat.1.1)).map (fscEncodeFSWord fsFlat)
  farSetsRoundAlmostLinearFn (raw, [])

noncomputable def fsGiantAlmostLinearReg : VerifiedRegion fsGiantAlmostLinearFn :=
  (fscEncodeFSReg
    |>.thenDo (verified_moving_action (fun z : FSFlatIn × List ℕ => (((0 : ℕ), (0 : ℕ)), z.2)))
    |>.thenDo (fscReplicateReg.first (List ℕ))
    |>.thenDo (verified_moving_action (fun z : List ℕ × List ℕ => (z.2, z.1)))
    |>.thenDo farSetsRoundAlmostLinearReg).congr (fun _ => rfl)

private theorem fsGiantAlmostLinear_cost_sound (dC : FarSetsRoundData) (hdC : dC.Valid) :
    let fsFlat : FSFlatIn :=
      ((dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen),
       (List.ofFn fun e => (dC.tail e).val, List.ofFn fun e => (dC.head e).val,
        List.ofFn dC.piNum, List.ofFn dC.ellNum))
    fsGiantAlmostLinearReg.plan.cost fsFlat ≤
      200050 * (dC.n + dC.m + 1) * (Nat.clog 2 dC.R + 1) ^ 2 *
        2 ^ (Nat.sqrt (Nat.clog 2 dC.n) + 2) ∧
    FarSetsRoundInput.acceptsAlmostLinear ⟨dC, hdC⟩ (fsGiantAlmostLinearFn fsFlat) := by
  set fsFlat : FSFlatIn :=
    ((dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen),
     (List.ofFn fun e => (dC.tail e).val, List.ofFn fun e => (dC.head e).val,
      List.ofFn dC.piNum, List.ofFn dC.ellNum))
  have henc := fscEncodeFS_eq dC
  constructor
  · dsimp only [fsGiantAlmostLinearReg]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.action_cost]
    change (((fscEncodeFSWork fsFlat + 1) + fscReplicateReg.plan.cost (0, 0)) + 1) +
      farSetsRoundAlmostLinearReg.plan.cost
        ((List.range (11 + 3 * dC.m + 3 * dC.n)).map (fscEncodeFSWord fsFlat), []) ≤ _
    rw [henc]
    have hc := farSetsRoundAlmostLinear_cost ⟨dC, hdC⟩ []
    have hr0 := fscReplicateReg_cost (0, 0)
    have hlog_eq : logScale (⟨dC, hdC⟩ : FarSetsRoundInput) = Nat.clog 2 dC.R + 1 := rfl
    have hsz_eq : PublicInput.size (⟨dC, hdC⟩ : FarSetsRoundInput) = dC.n + dC.m + 1 := rfl
    rw [hlog_eq, hsz_eq] at hc
    simp only [List.length_nil, Nat.add_zero] at hc
    set L := Nat.clog 2 dC.R + 1
    set P := 2 ^ (Nat.sqrt (Nat.clog 2 dC.n) + 2)
    have hL1 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
    have hP4 : 4 ≤ P :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h1 : dC.n + dC.m + 1 + 1 ≤ 2 * (dC.n + dC.m + 1) := by omega
    have hc2 : 100000 * (dC.n + dC.m + 1 + 1) * L ^ 2 * P ≤
        200000 * (dC.n + dC.m + 1) * L ^ 2 * P := by
      calc _ ≤ 100000 * (2 * (dC.n + dC.m + 1)) * L ^ 2 * P :=
            Nat.mul_le_mul_right P (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1))
        _ = 200000 * (dC.n + dC.m + 1) * L ^ 2 * P := by ring
    set W := (dC.n + dC.m + 1) * L ^ 2 * P
    have hW : dC.n + dC.m + 1 ≤ W :=
      calc dC.n + dC.m + 1 = (dC.n + dC.m + 1) * 1 * 1 := by ring
        _ ≤ (dC.n + dC.m + 1) * L ^ 2 * P :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hL1) (by omega)
    have henc_c : fscEncodeFSWork fsFlat ≤ 40 * W := by
      dsimp only [fscEncodeFSWork, fsFlat]; omega
    have hhc2 : farSetsRoundAlmostLinearReg.plan.cost
        (Formalgo.Code.encode (Value := ℕ) dC.sections, []) ≤ 200000 * W := by
      have hc' : farSetsRoundAlmostLinearReg.plan.cost
          (Formalgo.Code.encode (Value := ℕ) dC.sections, []) ≤
          100000 * (dC.n + dC.m + 1 + 1) * L ^ 2 * P := hc
      exact (hc'.trans hc2).trans_eq (by dsimp only [W]; simp only [Nat.mul_assoc])
    have hgoal_eq : 200050 * (dC.n + dC.m + 1) * L ^ 2 * P = 200050 * W := by
      dsimp only [W]; simp only [Nat.mul_assoc]
    rw [hgoal_eq]
    have h1_W : 1 ≤ W := le_trans (by omega) hW
    have hr0' : fscReplicateReg.plan.cost (0, 0) ≤ 5 := hr0
    have htail : (((40 * W + 1) + 5) + 1) + 200000 * W ≤ 200050 * W := by
      generalize h1_W' : W = w at h1_W ⊢
      omega
    exact le_trans
      (Nat.add_le_add
        (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right henc_c 1) hr0') 1) hhc2)
      htail
  · unfold fsGiantAlmostLinearFn; dsimp only [fsFlat]
    rw [henc]
    exact farSetsRoundAlmostLinear_sound ⟨dC, hdC⟩ []

/-! ## Section 3: Genuine `Õ(n + m)` End-to-End `tSpectralFarSetsCut` & Corollaries -/

/-! ### 3.1 Adapter Wrapped with Mode 1 (`fsGiantFullReg`) -/

/-- Deterministic Stage 3 runner for genuine `Õ(n + m)` `tSpectralFarSetsCut`:
runs `fsAdapterFn fsGiantFullFn` on `p.1` (ignoring random bits `p.2`). -/
def fsAdapterFullFn (p : TaRoundFlat × List ℕ) : Output :=
  fsAdapterFn fsGiantFullFn p.1

/-- Compiled `VerifiedRegion` for `fsAdapterFullFn`. -/
noncomputable def fsAdapterFullReg : VerifiedRegion fsAdapterFullFn :=
  ((verified_moving_action (fun p : TaRoundFlat × List ℕ => p.1))
    |>.thenDo (fsAdapterRegion fsGiantFullReg)).congr (fun _ => rfl)

/-- Helper: `dC.R` on the giant component satisfies
`Nat.clog 2 dC.R + 1 ≤ 3 * (Nat.clog 2 ta.R + 1)`. -/
private theorem fscGiant_clog_R_le (ta : TaRoundData) (dC : FarSetsRoundData)
    (hn : dC.n ≤ ta.n) (hm : dC.m ≤ ta.m) (hU : dC.U = max 40960 (2 * ta.U)) :
    Nat.clog 2 dC.R + 1 ≤ 3 * (Nat.clog 2 ta.R + 1) := by
  have htaR_ge : 128 ≤ ta.R := by unfold TaRoundData.R; omega
  have hdCR_le : dC.R ≤ 1024 * ta.R := by
    unfold FarSetsRoundData.R TaRoundData.R
    rw [hU]
    have hmax : max 40960 (2 * ta.U) ≤ 40960 + 2 * ta.U := max_le (by omega) (by omega)
    omega
  have hcl_ta : 7 ≤ Nat.clog 2 ta.R := by
    have h1 : 2 ^ 6 < ta.R := by omega
    have h2 := Nat.le_pow_clog (by decide : 1 < 2) ta.R
    by_contra hlt
    have hle6 : Nat.clog 2 ta.R ≤ 6 := by omega
    have hpow : 2 ^ Nat.clog 2 ta.R ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hle6
    omega
  have hcl_dC : Nat.clog 2 dC.R ≤ Nat.clog 2 ta.R + 10 := by
    have h1 : dC.R ≤ 2 ^ (Nat.clog 2 ta.R + 10) := by
      calc dC.R ≤ 1024 * ta.R := hdCR_le
        _ ≤ 1024 * 2 ^ Nat.clog 2 ta.R := Nat.mul_le_mul_left 1024 (Nat.le_pow_clog (by decide) _)
        _ = 2 ^ (Nat.clog 2 ta.R + 10) := by rw [pow_add]; ring
    exact Nat.clog_le_of_le_pow h1
  omega

/-- Helper: in `fsAdapterRegion_cost`, when `20477 * ta.n < 20480 * am.1` holds on valid `ta`,
the built `FSFlatIn` corresponds to a valid `dC : FarSetsRoundData` with `dC.n ≤ ta.n`,
`dC.m ≤ ta.m`, `dC.U = max 40960 (2 * ta.U)`. -/
private theorem fscAdapter_giant_cost_bridge {giantFn : FSFlatIn → Output}
    (giantReg : VerifiedRegion giantFn)
    (ta : TaRoundData) (hta : ta.Valid) (B : ℕ)
    (hgiant_cost : ∀ (dC : FarSetsRoundData), dC.Valid →
      dC.n ≤ ta.n → dC.m ≤ ta.m → dC.U = max 40960 (2 * ta.U) →
      giantReg.plan.cost
        ((dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen),
         (List.ofFn fun e => (dC.tail e).val, List.ofFn fun e => (dC.head e).val,
          List.ofFn dC.piNum, List.ofFn dC.ellNum)) ≤ B) :
    (fsAdapterRegion giantReg).plan.cost ta.toFlat ≤
      200 * ta.n + 150 * ta.m + 400 + B := by
  have hbase := fsAdapterRegion_cost giantReg ta
  dsimp only at hbase
  set tailL := List.ofFn (fun e : Fin ta.m => (ta.tail e).val)
  set headL := List.ofFn (fun e : Fin ta.m => (ta.head e).val)
  set ellL := List.ofFn ta.ellNum
  set topo := sccTopo ((ta.n, ta.m), (tailL, headL))
  set rCnt := Countdown.output fscCompCntRem fscCompCntFlag fscCompCntStep
    ((ta.n, 0), (topo.2.1, List.replicate ta.n 0))
  set am := (List.range topo.1).foldl (fscArgmaxStep (topo.1, rCnt.2.2)) (0, 0)
  by_cases hgi : 20477 * ta.n < 20480 * am.1
  · rw [if_pos hgi] at hbase
    have hbi := hta.isBidirected
    have hn2 : 2 ≤ ta.n := hta.n_ge_two
    let GB : BlockFlow.Digraph ta.n ta.m := ⟨ta.toDigraph.tail, ta.toDigraph.head⟩
    have hfg_spec : FlatGraphSpec GB ((ta.n, ta.m), (tailL, headL)) :=
      { n_eq := rfl, m_eq := rfl, tails_len := by simp [tailL], heads_len := by simp [headL],
        tail_eq := fun e => by
          rw [List.getD_eq_getElem _ _ (by simp [tailL, e.isLt])]
          simp [tailL, GB, TaRoundData.toDigraph],
        head_eq := fun e => by
          rw [List.getD_eq_getElem _ _ (by simp [headL, e.isLt])]
          simp [headL, GB, TaRoundData.toDigraph] }
    have htopo : SccTopoSpec GB topo := sccTopo_spec GB _ hfg_spec
    have hnc_pos : 1 ≤ topo.1 := by
      have h0 : topo.2.1.getD 0 0 < topo.1 := htopo.comp_lt ⟨0, by omega⟩
      omega
    have hrCnt_comp : rCnt.2.1 = topo.2.1 := by
      have hinv : ∀ k (s : FSCCompCntState),
          (Countdown.run fscCompCntFlag fscCompCntStep k s).2.1 = s.2.1 := by
        intro k; induction k with
        | zero => intro s; rfl
        | succ k ih =>
          intro s; change (Countdown.run fscCompCntFlag fscCompCntStep k (fscCompCntStep s)).2.1 = _
          exact (ih (fscCompCntStep s)).trans rfl
      exact hinv ta.n _
    have hcnt_sp := fscCompCnt_spec ta.n topo.1 topo.2.1 htopo.numComps_le htopo.comp_lt
    have hsz_pos : ∀ c < topo.1, 1 ≤ rCnt.2.2.getD c 0 := fun c hc => by
      rw [hcnt_sp.2 c hc]
      obtain ⟨v, hv⟩ := htopo.comp_nonempty c hc
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have ham_sp := fscArgmax_spec topo.1 hnc_pos rCnt.2.2 hsz_pos
    set cStar := am.2
    set rIdx := Countdown.output fscReidxRem fscReidxFlag fscReidxStep
      ((ta.n, 0, 0, cStar), (topo.2.1, List.replicate ta.n 0, List.replicate ta.n 0))
    set n' := rIdx.1.2.2.1
    set v2new := rIdx.2.2.1
    set new2v := rIdx.2.2.2
    have hreidx := fscReidx_spec ta.n cStar topo.2.1
    change n' = (Finset.univ.filter fun v : Fin ta.n => topo.2.1.getD v.val 0 = cStar).card ∧
      v2new.length = ta.n ∧ new2v.length = ta.n ∧
      (∀ i < n', new2v.getD i 0 < ta.n) ∧
      (∀ i < n', topo.2.1.getD (new2v.getD i 0) 0 = cStar) ∧
      (∀ i < n', v2new.getD (new2v.getD i 0) 0 = i) ∧
      (∀ v : Fin ta.n, topo.2.1.getD v.val 0 = cStar →
        v2new.getD v.val 0 < n' ∧ new2v.getD (v2new.getD v.val 0) 0 = v.val) at hreidx
    have hn'_eq_max : n' = am.1 := by
      rw [hreidx.1, ← hcnt_sp.2 cStar ham_sp.1, ← ham_sp.2.1]
    have hn'_le_n : n' ≤ ta.n := by
      rw [hreidx.1]; exact (Finset.card_le_univ _).trans_eq (Finset.card_fin ta.n)
    have hn'_ge2 : 2 ≤ n' := by omega
    set rEdge := Countdown.output fscEdgeRem fscEdgeFlag fscEdgeStep
      ((ta.m, 0, 0, cStar),
        (tailL, headL, topo.2.1, v2new, List.replicate ta.m 0, List.replicate ta.m 0))
    have htail_get : ∀ e : Fin ta.m, tailL.getD e.val 0 = (ta.tail e).val := fun e => by
      rw [List.getD_eq_getElem _ _ (by simp [tailL, e.isLt])]; simp [tailL]
    have hhead_get : ∀ e : Fin ta.m, headL.getD e.val 0 = (ta.head e).val := fun e => by
      rw [List.getD_eq_getElem _ _ (by simp [headL, e.isLt])]; simp [headL]
    have hv2n_lt : ∀ v : Fin ta.n, topo.2.1.getD v.val 0 = cStar → v2new.getD v.val 0 < n' :=
      fun v hv => (hreidx.2.2.2.2.2.2 v hv).1
    have hedge := fscEdge_spec cStar ta.tail ta.head tailL headL topo.2.1 v2new
      htail_get hhead_get hv2n_lt
    set m' := rEdge.1.2.2.1
    change m' ≤ ta.m ∧ rEdge.2.2.2.2.2.1.length = ta.m ∧ rEdge.2.2.2.2.2.2.length = ta.m ∧
      (∃ orig : Fin m' → Fin ta.m, Function.Injective orig ∧
        (∀ e' : Fin m',
          topo.2.1.getD (ta.tail (orig e')).val 0 = cStar ∧
          topo.2.1.getD (ta.head (orig e')).val 0 = cStar ∧
          rEdge.2.2.2.2.2.1.getD e'.val 0 = v2new.getD (ta.tail (orig e')).val 0 ∧
          rEdge.2.2.2.2.2.2.getD e'.val 0 = v2new.getD (ta.head (orig e')).val 0) ∧
        (∀ e : Fin ta.m, topo.2.1.getD (ta.tail e).val 0 = cStar →
          topo.2.1.getD (ta.head e).val 0 = cStar → ∃ e' : Fin m', orig e' = e)) at hedge
    obtain ⟨hm'_le, _, _, orig, _, horig_sp, _⟩ := hedge
    let ι : Fin n' ↪ Fin ta.n :=
      { toFun := fun i => ⟨new2v.getD i.val 0, hreidx.2.2.2.1 i.val i.isLt⟩
        inj' := fun i j heq => by
          have h1 := hreidx.2.2.2.2.2.1 i.val i.isLt
          have h2 := hreidx.2.2.2.2.2.1 j.val j.isLt
          have hv : new2v.getD i.val 0 = new2v.getD j.val 0 := congrArg Fin.val heq
          rw [hv] at h1; exact Fin.ext (h1.symm.trans h2) }
    let tailCfn : Fin m' → Fin n' := fun e' =>
      ⟨rEdge.2.2.2.2.2.1.getD e'.val 0, by
        rw [(horig_sp e').2.2.1]; exact hv2n_lt _ (horig_sp e').1⟩
    let headCfn : Fin m' → Fin n' := fun e' =>
      ⟨rEdge.2.2.2.2.2.2.getD e'.val 0, by
        rw [(horig_sp e').2.2.2]; exact hv2n_lt _ (horig_sp e').2.1⟩
    let dC : FarSetsRoundData :=
      { n := n', m := m', U := max 40960 (2 * ta.U), kappaNum := 40960, kappaDen := 3,
        ellDen := ta.ellDen, tail := tailCfn, head := headCfn, piNum := fun _ => 1,
        ellNum := fun i => 2 * ta.ellNum (ι i) }
    have hdC : dC.Valid :=
      { n_ge_two := hn'_ge2, U_pos := by dsimp only [dC]; omega,
        kappaDen_pos := by change 1 ≤ 3; decide,
        kappa_ge_one := by change 3 ≤ 40960; decide,
        kappaNum_le := le_max_left _ _,
        ellDen_pos := hta.ellDen_pos,
        ellDen_le := hta.ellDen_le.trans (le_trans (by omega) (le_max_right _ _)),
        piNum_pos := fun _ => le_rfl, piNum_le := fun _ => by dsimp only [dC]; omega,
        ellNum_le := fun i => by
          have hle := hta.ellNum_le (ι i)
          have h1 : 2 * ta.ellNum (ι i) ≤ dC.U :=
            (Nat.mul_le_mul_left 2 hle).trans (le_max_right _ _)
          exact h1.trans (Nat.le_self_pow (by decide : 2 ≠ 0) dC.U) }
    have hrIdx_comp : rIdx.2.1 = topo.2.1 := by
      have hinv : ∀ k (s : FSCReidxState),
          (Countdown.run fscReidxFlag fscReidxStep k s).2.1 = s.2.1 := by
        intro k; induction k with
        | zero => intro s; rfl
        | succ k ih =>
          intro s; change (Countdown.run fscReidxFlag fscReidxStep k (fscReidxStep s)).2.1 = _
          have hst : (fscReidxStep s).2.1 = s.2.1 := by
            unfold fscReidxStep; dsimp only; split_ifs <;> rfl
          exact (ih _).trans hst
      exact hinv ta.n _
    have hbuilt1 : (fscBuildFSFlatFn ((ta.n, ta.m, ta.U, ta.ellDen, cStar),
        (tailL, headL, ellL, rCnt.2.1))).1 =
        ((dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen),
         (List.ofFn fun e => (dC.tail e).val, List.ofFn fun e => (dC.head e).val,
          List.ofFn dC.piNum, List.ofFn dC.ellNum)) := by
      rw [hrCnt_comp]
      have h1 : (List.range m').map (fscTakeWord (m', rEdge.2.2.2.2.2.1)) =
          List.ofFn (fun e : Fin m' => (tailCfn e).val) := by
        apply List.ext_getElem (by simp)
        intro i hi _; rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]; rfl
      have h2 : (List.range m').map (fscTakeWord (m', rEdge.2.2.2.2.2.2)) =
          List.ofFn (fun e : Fin m' => (headCfn e).val) := by
        apply List.ext_getElem (by simp)
        intro i hi _; rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]; rfl
      have h3 : List.replicate n' 1 = List.ofFn (fun _ : Fin n' => (1 : ℕ)) := by
        apply List.ext_getElem (by simp)
        intro i hi _; rw [List.getElem_replicate, List.getElem_ofFn]
      have h4 : (List.range n').map (fscEllCWord (n', ellL, new2v)) =
          List.ofFn (fun i : Fin n' => 2 * ta.ellNum (ι i)) := by
        apply List.ext_getElem (by simp)
        intro i hi _; rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        have hlt : new2v.getD i 0 < ta.n := hreidx.2.2.2.1 i (by simpa using hi)
        unfold fscEllCWord
        change 2 * ellL.getD (new2v.getD i 0) 0 = 2 * ta.ellNum ⟨new2v.getD i 0, hlt⟩
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hlt)]
        dsimp only [ellL]; rw [List.getElem_ofFn]
      have hfsM : fsMax 40960 (2 * ta.U) = max 40960 (2 * ta.U) := by
        unfold fsMax; split_ifs <;> omega
      dsimp only [fscBuildFSFlatFn, fscReidxStageFn, fscEdgeStageFn, fscPackStageFn]
      rw [hrIdx_comp, hfsM]
      change ((n', m', max 40960 (2 * ta.U), 40960, 3, ta.ellDen),
          ((List.range m').map (fscTakeWord (m', rEdge.2.2.2.2.2.1)),
           (List.range m').map (fscTakeWord (m', rEdge.2.2.2.2.2.2)),
           List.replicate n' 1,
           (List.range n').map (fscEllCWord (n', ellL, new2v)))) = _
      rw [h1, h2, h3, h4]
    rw [hbuilt1] at hbase
    have hgc := hgiant_cost dC hdC hn'_le_n hm'_le rfl
    omega
  · rw [if_neg hgi] at hbase; omega

/-- Genuine `Õ(n + m)` cost bound for `fsAdapterFullReg` on EVERY valid `ta : TaRoundData`. -/
private theorem fsAdapterFullReg_cost (ta : TaRoundData) (hta : ta.Valid) (xs : List ℕ) :
    fsAdapterFullReg.plan.cost (ta.toFlat, xs) ≤
      200000000 * (ta.n + ta.m + 1) * (ta.k + 1) * (Nat.clog 2 ta.R + 1) ^ 4 := by
  dsimp only [fsAdapterFullReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  set L := Nat.clog 2 ta.R + 1
  have hL1 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L (by omega)
  have hgiant : ∀ (dC : FarSetsRoundData), dC.Valid →
      dC.n ≤ ta.n → dC.m ≤ ta.m → dC.U = max 40960 (2 * ta.U) →
      fsGiantFullReg.plan.cost
        ((dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen),
         (List.ofFn fun e => (dC.tail e).val, List.ofFn fun e => (dC.head e).val,
          List.ofFn dC.piNum, List.ofFn dC.ellNum)) ≤
        195000000 * (ta.n + ta.m + 1) * L ^ 4 := by
    intro dC hdC hn hm hU
    have hc := (fsGiantFull_cost_sound dC hdC).1
    have hcl := fscGiant_clog_R_le ta dC hn hm hU
    have hpow : (Nat.clog 2 dC.R + 1) ^ 4 ≤ 81 * L ^ 4 := by
      calc (Nat.clog 2 dC.R + 1) ^ 4 ≤ (3 * L) ^ 4 := Nat.pow_le_pow_left hcl 4
        _ = 81 * L ^ 4 := by rw [Nat.mul_pow]
    have hnm : dC.n + dC.m + 1 ≤ ta.n + ta.m + 1 := by omega
    calc fsGiantFullReg.plan.cost _
        ≤ 2400000 * (dC.n + dC.m + 1) * (Nat.clog 2 dC.R + 1) ^ 4 := hc
      _ ≤ 2400000 * (ta.n + ta.m + 1) * (81 * L ^ 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hnm) hpow
      _ = 194400000 * (ta.n + ta.m + 1) * L ^ 4 := by ring
      _ ≤ 195000000 * (ta.n + ta.m + 1) * L ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 194400000 ≤ 195000000))
  have had := fscAdapter_giant_cost_bridge fsGiantFullReg ta hta _ hgiant
  set W := (ta.n + ta.m + 1) * L ^ 4
  have hnmW : ta.n + ta.m + 1 ≤ W := Nat.le_mul_of_pos_right _ hL1
  have h1W : 1 ≤ W := le_trans (by omega) hnmW
  have hW_le : W ≤ (ta.n + ta.m + 1) * (ta.k + 1) * L ^ 4 := by
    dsimp only [W]
    calc (ta.n + ta.m + 1) * L ^ 4
        = (ta.n + ta.m + 1) * 1 * L ^ 4 := by ring
      _ ≤ (ta.n + ta.m + 1) * (ta.k + 1) * L ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have had' : (fsAdapterRegion fsGiantFullReg).plan.cost ta.toFlat ≤
      200 * ta.n + 150 * ta.m + 400 + 195000000 * W := by
    simpa only [W, Nat.mul_assoc] using had
  have htot : 1 + (fsAdapterRegion fsGiantFullReg).plan.cost ta.toFlat ≤ 200000000 * W := by
    have h1 : 200 * ta.n + 150 * ta.m + 400 ≤ 1000 * W := by
      have h0 : 200 * ta.n + 150 * ta.m + 400 ≤ 1000 * (ta.n + ta.m + 1) := by omega
      exact h0.trans (Nat.mul_le_mul_left 1000 hnmW)
    have h2 : 1 + (1000 * W + 195000000 * W) ≤ 200000000 * W := by
      generalize W = w at h1W ⊢; omega
    exact le_trans (Nat.add_le_add_left (had'.trans (Nat.add_le_add_right h1 _)) 1) h2
  exact (htot.trans (Nat.mul_le_mul_left 200000000 hW_le)).trans_eq
    (by simp only [Nat.mul_assoc])

/-- Unconditional flag & cut-list length of `fsAdapterFn` for ANY `giantFn`. -/
private theorem fsAdapterFn_flag_len (giantFn : FSFlatIn → Output) (ta : TaRoundData) :
    (fsAdapterFn giantFn ta.toFlat).1 = 1 ∧
    (fsAdapterFn giantFn ta.toFlat).2.2.1.length = ta.n := by
  unfold fsAdapterFn
  dsimp only [fscAdapterPrepFn, fscAdapterTopoFn, fscAdapterCntFn, TaRoundData.toFlat]
  split_ifs
  · unfold fscLiftOutFn
    exact ⟨rfl, by simp [fscBuildFSFlatFn]⟩
  · unfold fscCase1Fn; exact ⟨rfl, by simp⟩

/-- End-to-end deterministic soundness of `fsAdapterFullFn` on ANY valid `ta : TaRoundData`
with `ta.kappaReal = 2560 / 3` and bidirected simple graph `Γ` (**ZERO `Γ.Connected`!**). -/
private theorem fsAdapterFull_sound (ta : TaRoundData) (hta : ta.Valid)
    (hkap : ta.kappaReal = 2560 / 3)
    {Γ : SimpleGraph (Fin ta.n)} (hbi : IsBidirectedOf ta.toDigraph Γ) :
    let y := fsAdapterFn fsGiantFullFn ta.toFlat
    let T := Output.cutSet (n := ta.n) y
    y.1 = 1 ∧ y.2.2.1.length = ta.n ∧
    (∀ {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj],
      IsInducedMinorFree H Γ →
      h ≤ max 4 ((Nat.clog 2 ta.n) ^ 2) →
      H.edgeFinset.card ≤ max 4 ((Nat.clog 2 ta.n) ^ 2) →
      3 * ta.n ≤ 655360 * min T.card Tᶜ.card ∧
      ((ta.toDigraph.outBoundary T).card : ℝ) ≤
        180000000 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
          ∑ v : Fin ta.n, ta.ellReal v) ∧
    (∀ {D : ℝ}, 1 ≤ D → HasHereditaryL1AvgDistortion Γ D →
      2 * Real.exp (2065 * D) < (max 4 ((Nat.clog 2 ta.n) ^ 2) : ℝ) / 32 →
      3 * ta.n ≤ 655360 * min T.card Tᶜ.card ∧
      ((ta.toDigraph.outBoundary T).card : ℝ) ≤
        400000000000 * D * ∑ v : Fin ta.n, ta.ellReal v) := by
  classical
  have hsum_nn : 0 ≤ ∑ v : Fin ta.n, ta.ellReal v :=
    Finset.sum_nonneg fun v _ => by unfold TaRoundData.ellReal; positivity
  have hfl := fsAdapterFn_flag_len fsGiantFullFn ta
  rcases fsAdapter_spec fsGiantFullFn ta hta hbi with
    ⟨hf, hlen, hbal, hzero⟩ |
    ⟨dC, hdC, ι, hgiant, hn'_le, _, _, hkapN, hkapD, _, hpiC, _, hellC, hbiC, hconnC, hcase2⟩
  · refine ⟨hf, hlen, ?_, ?_⟩
    · intro h H _ _ _ _
      refine ⟨hbal, ?_⟩
      rw [hzero, Nat.cast_zero]
      have hlog : 0 ≤ Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) :=
        Real.log_nonneg (by
          have : (2 : ℝ) ≤ max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          linarith)
      positivity
    · intro D hD _ _; exact ⟨hbal, by rw [hzero, Nat.cast_zero]; positivity⟩
  · obtain ⟨_, hlenC, hvalC, hgs⟩ := fsGiantFull_cost_sound dC hdC
    obtain ⟨hnoE, hclauses⟩ := hgs hbiC hconnC
    -- Shift `ta.toEmbedding` onto the giant component `Γ.comap ι`.
    have hπC_eq : dC.toMeasure hdC = unifProbMeasure dC.n (by have := hdC.n_ge_two; omega) := by
      cases h1 : dC.toMeasure hdC with
      | mk w1 p1 s1 =>
        have hw : w1 = (unifProbMeasure dC.n (by have := hdC.n_ge_two; omega)).weight := by
          funext i
          have hi : w1 i = (dC.toMeasure hdC).weight i :=
            congrArg (fun μ : ProbMeasure dC.n => μ.weight i) h1.symm
          rw [hi]; unfold FarSetsRoundData.toMeasure unifProbMeasure; dsimp only
          simp [FarSetsRoundData.piTotal, hpiC]
        cases hw; rfl
    have hdC_kap : dC.kappaReal = 16 * (2560 / 3) := by
      unfold FarSetsRoundData.kappaReal; rw [hkapN, hkapD]; norm_num
    have hf_lipΓ : ∀ u v : Fin ta.n, Γ.Adj u v →
        Real.sqrt (sqDist ta.toEmbedding u v) ≤ (ta.ellReal u + ta.ellReal v) / 2 := by
      intro u v huv
      obtain ⟨e, ht, hh⟩ := hbi.exists_arc u v huv
      have h : Real.sqrt (sqDist ta.toEmbedding (ta.toDigraph.tail e) (ta.toDigraph.head e)) ≤
          (ta.ellReal (ta.toDigraph.tail e) + ta.ellReal (ta.toDigraph.head e)) / 2 := hta.ell_lip e
      rwa [ht, hh] at h
    have hgiantR : 8 * (2560 / 3 : ℝ) * ((ta.n : ℝ) - (dC.n : ℝ)) < (ta.n : ℝ) := by
      have h1 : (20480 : ℝ) * ((ta.n - dC.n : ℕ) : ℝ) < 3 * (ta.n : ℝ) := by exact_mod_cast hgiant
      rw [Nat.cast_sub hn'_le] at h1; linarith
    obtain ⟨f', hf'_cent, hf'_norm, hf'_bnd, hf'_lip⟩ :=
      giantComp_embedding_shift hta.n_ge_two (by have := hdC.n_ge_two; omega) ι
        (by norm_num : (1 : ℝ) ≤ 2560 / 3) hgiantR hta.embed_centred
        hta.embed_norm_lo (fun v => by rw [← hkap]; exact hta.embed_kappa v) hf_lipΓ
    rw [← hπC_eq] at hf'_cent hf'_norm
    rw [← hdC_kap] at hf'_bnd
    have hf'_lipC : ∀ i j : Fin dC.n, (Γ.comap ι).Adj i j →
        Real.sqrt (sqDist f' i j) ≤ (dC.ellReal i + dC.ellReal j) / 2 := fun i j hij => by
      rw [hellC i, hellC j]; linarith [hf'_lip i j hij]
    obtain ⟨hcl1, hcl2⟩ := hclauses hf'_cent hf'_norm hf'_bnd hf'_lipC
    have hsumC_le : (∑ i : Fin dC.n, dC.ellReal i) ≤ 2 * ∑ v : Fin ta.n, ta.ellReal v := by
      calc ∑ i : Fin dC.n, dC.ellReal i
          = ∑ i : Fin dC.n, 2 * ta.ellReal (ι i) := Finset.sum_congr rfl fun i _ => hellC i
        _ = 2 * ∑ i : Fin dC.n, ta.ellReal (ι i) := (Finset.mul_sum _ _ _).symm
        _ = 2 * ∑ v ∈ Finset.univ.image ι, ta.ellReal v := by
            rw [Finset.sum_image (fun i _ j _ h => ι.injective h)]
        _ ≤ 2 * ∑ v : Fin ta.n, ta.ellReal v :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun v _ _ => by unfold TaRoundData.ellReal; positivity)
              (by norm_num)
    have hMcap_ge := (giantComp_clog_sq_bound hta.n_ge_two hn'_le hgiant).2.2.1
    refine ⟨hfl.1, hfl.2, ?_, ?_⟩
    · intro h H _ hfree hh he
      obtain ⟨hA_le, hB_le, hS'⟩ := hcl1 (hfree.comap ι) (hh.trans hMcap_ge) (he.trans hMcap_ge)
      obtain ⟨_, _, hbal, hbnd_le⟩ := hcase2 hlenC hvalC hnoE hA_le hB_le
      have hlog_nn : 0 ≤ Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) :=
        Real.log_nonneg (by
          have : (2 : ℝ) ≤ max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          linarith)
      refine ⟨hbal, ?_⟩
      calc ((ta.toDigraph.outBoundary _).card : ℝ)
          ≤ 218454 * _ := hbnd_le
        _ ≤ 218454 * (288 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
              ∑ i : Fin dC.n, dC.ellReal i) := by
            exact mul_le_mul_of_nonneg_left hS' (by norm_num)
        _ ≤ 218454 * (288 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
              (2 * ∑ v : Fin ta.n, ta.ellReal v)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsumC_le (by positivity)) (by norm_num)
        _ = 125829504 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
              ∑ v : Fin ta.n, ta.ellReal v := by ring
        _ ≤ 180000000 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
              ∑ v : Fin ta.n, ta.ellReal v :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num) hlog_nn) hsum_nn
    · intro D hD hL1 hD_cap
      have hD_cap' : 2 * Real.exp (2065 * D) <
          ((max 4 (2 * (Nat.clog 2 dC.n) ^ 2) : ℕ) : ℝ) / 32 := by
        have hleR : ((max 4 ((Nat.clog 2 ta.n) ^ 2) : ℕ) : ℝ) ≤
            ((max 4 (2 * (Nat.clog 2 dC.n) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hMcap_ge
        have hD_cap0 : 2 * Real.exp (2065 * D) <
            ((max 4 ((Nat.clog 2 ta.n) ^ 2) : ℕ) : ℝ) / 32 := by
          simpa only [Nat.cast_max, Nat.cast_ofNat, Nat.cast_pow] using hD_cap
        linarith
      obtain ⟨hA_le, hB_le, hS'⟩ :=
        hcl2 hD (inducedSubgraph_hasHereditaryL1AvgDistortion ι hL1) hD_cap'
      obtain ⟨_, _, hbal, hbnd_le⟩ := hcase2 hlenC hvalC hnoE hA_le hB_le
      refine ⟨hbal, ?_⟩
      calc ((ta.toDigraph.outBoundary _).card : ℝ)
          ≤ 218454 * _ := hbnd_le
        _ ≤ 218454 * (596736 * D * ∑ i : Fin dC.n, dC.ellReal i) :=
            mul_le_mul_of_nonneg_left hS' (by norm_num)
        _ ≤ 218454 * (596736 * D * (2 * ∑ v : Fin ta.n, ta.ellReal v)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsumC_le (by positivity)) (by norm_num)
        _ = 260718732288 * D * ∑ v : Fin ta.n, ta.ellReal v := by ring
        _ ≤ 400000000000 * D * ∑ v : Fin ta.n, ta.ellReal v :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num) (by linarith)) hsum_nn

/-! ### 3.2 Shared Generic 3-Stage Risk Bridge (`fscFull_risk_of_stage3`) -/

/-- Generic 3-stage adaptive Monte Carlo risk theorem for `stFullRunFn`, parameterized by
ANY Stage 3 predicate `Good : TaRoundData → Output → Prop` and ANY end-to-end acceptance
predicate `Accepts : UnifiedVertexCutInput → Output → Prop` (used by BOTH genuine `Õ(n + m)`
`tSpectralFarSetsCut` AND almost-linear `tSpectralFarSetsCutAlmostLinear`!). -/
private theorem fscFull_risk_of_stage3 (a : ℕ) (P : StParams)
    (solveRun : DirectedSpectralFlat × List ℕ → Output)
    (dcRun : DualCertFlat × List ℕ → DualCertOut)
    (taRun : TaRoundFlat × List ℕ → Output)
    (Good : TaRoundData → Output → Prop)
    (Accepts : UnifiedVertexCutInput → Output → Prop)
    (hAccepts_vac : ∀ (x : UnifiedVertexCutInput) (y : Output),
      (¬ ∃ Γ : SimpleGraph (Fin x.1.n), IsBidirectedOf x.1.toDigraph Γ) → Accepts x y)
    (hSolve_met : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      inputMetric (solveRun (DirectedSpectralData.toFlat xS.1, xs)) ≤
        P.C_ms * (inputMetric (DirectedSpectralData.toFlat xS.1) +
          inputMetric xs + PublicInput.R xS + 2) ^ P.d_ms)
    (hSolve_dim : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      Output.embedDim (solveRun (DirectedSpectralData.toFlat xS.1, xs)) ≤
        P.C_ks * (xS.1.U / xS.1.eps + 1) ^ P.d_ks * (logScale xS) ^ P.d_ks)
    (hSolve_risk : ∀ (xS : SpectralSolveInput) (N : ℕ),
      P.C_ts * PublicInput.size xS * (logScale xS) ^ P.d_ts ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R xS : ℝ) ^ (a + 2) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := solveRun (DirectedSpectralData.toFlat xS.1, bs.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ SpectralSolveInput.accepts xS y)
    (hDc_sound : ∀ (dc : DualCertData) (hdc : dc.Valid) (xs : List ℕ),
      (dcRun (dc.toFlat, xs)).1.1 = 1 → dc.Accepts hdc (dcRun (dc.toFlat, xs)))
    (hDc_met : ∀ (dc : DualCertData) (_ : dc.Valid) (xs : List ℕ),
      inputMetric (dcRun (dc.toFlat, xs)) ≤ P.C_md * (dc.R + 2) ^ P.d_md)
    (hDc_risk : ∀ (dc : DualCertData) (_ : dc.Valid) (N : ℕ),
      P.C_td * (dc.d.n + dc.d.m + 1) * (Nat.clog 2 dc.R + 1) ^ P.d_td ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (dc.R : ℝ) ^ (a + 2) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            (dcRun (dc.toFlat, bs.map fun b => if b then 1 else 0)).1.1 = 1)
    (hTa_risk : ∀ (ta : TaRoundData) (_hta : ta.Valid) (_hkap : ta.kappaReal = 2560 / 3) (N : ℕ),
      P.C_tt * (ta.n + ta.m + 1) * (ta.k + 1) * (Nat.clog 2 ta.R + 1) ^ P.d_tt ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (ta.R : ℝ) ^ (a + 2) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            Good ta (taRun (ta.toFlat, bs.map fun b => if b then 1 else 0)))
    (hCombine : ∀ (u : UnifiedVertexCutData) (hu : u.Valid)
      (ta : TaRoundData) (_hta : ta.Valid) (_htan : ta.n = u.n) (htam : ta.m = u.m)
      (_hth : ∀ e : Fin ta.m, (ta.tail e).val = (u.tail (e.cast htam)).val ∧
        (ta.head e).val = (u.head (e.cast htam)).val)
      (_hkap : ta.kappaReal = 2560 / 3) (_hdel : ta.deltaReal = u.δEff)
      (_hsum_ell : (∑ v : Fin ta.n, ta.ellReal v) ≤
        Real.sqrt (6 * (u.toInvDegCutData.targetGamma
          (UnifiedVertexCutData.toInvDegCutData_valid hu) + u.δEff)) *
          Real.sqrt ((u.m : ℝ) + (u.n : ℝ)) + u.δEff)
      (y : Output), Good ta y → y.1 = 1 ∧ Accepts ⟨u, hu⟩ y)
    (u : UnifiedVertexCutData) (hu : u.Valid) (N : ℕ)
    (hL123_le : (stCapNums P (u.n, u.m, u.U)).L1 +
      (stCapNums P (u.n, u.m, u.U)).L2 + (stCapNums P (u.n, u.m, u.U)).L3 ≤ N)
    (hRu_le_RS : u.R ≤ (cutToSpectral u.toInvDegCutData).R)
    (hL1_eq : (stCapNums P (u.n, u.m, u.U)).L1 =
      P.C_ts * PublicInput.size (⟨cutToSpectral u.toInvDegCutData,
        cutToSpectral_valid (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩ : SpectralSolveInput) *
        (logScale (⟨cutToSpectral u.toInvDegCutData,
          cutToSpectral_valid
            (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩ : SpectralSolveInput)) ^ P.d_ts)
    (hk_ge : P.C_ks * ((⟨cutToSpectral u.toInvDegCutData,
        cutToSpectral_valid
          (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩ : SpectralSolveInput).1.U /
      (⟨cutToSpectral u.toInvDegCutData,
        cutToSpectral_valid
          (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩ :
        SpectralSolveInput).1.eps + 1) ^ P.d_ks *
      (logScale (⟨cutToSpectral u.toInvDegCutData,
        cutToSpectral_valid
          (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩ : SpectralSolveInput)) ^ P.d_ks ≤
      (stCapNums P (u.n, u.m, u.U)).k_cap)
    (hM_ge : ∀ xs : List ℕ,
      P.C_ms * (inputMetric (DirectedSpectralData.toFlat (⟨cutToSpectral u.toInvDegCutData,
        cutToSpectral_valid
          (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩ : SpectralSolveInput).1) +
        inputMetric (dcSliceBits 0 (stCapNums P (u.n, u.m, u.U)).L1 xs) +
        PublicInput.R (⟨cutToSpectral u.toInvDegCutData,
          cutToSpectral_valid
            (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩ : SpectralSolveInput) + 2) ^ P.d_ms ≤
      (stCapNums P (u.n, u.m, u.U)).M_cap) :
    ∃ bad : List Bool → Prop,
      (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R (⟨u, hu⟩ : UnifiedVertexCutInput) : ℝ) ^ a ∧
      ∀ bs : List Bool, bs.length = N → ¬ bad bs →
        let y := stFullRunFn P solveRun dcRun taRun
          (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (⟨u, hu⟩ : UnifiedVertexCutInput)),
            bs.map fun b => if b then 1 else 0)
        y.1 = 1 ∧ Accepts ⟨u, hu⟩ y := by
  classical
  set d := u.toInvDegCutData
  set hd := UnifiedVertexCutData.toInvDegCutData_valid hu
  let xS : SpectralSolveInput :=
    ⟨cutToSpectral u.toInvDegCutData,
      cutToSpectral_valid (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩
  set cn := stCapNums P (u.n, u.m, u.U)
  have hDphi_out : ∀ out : DualCertOut, out.1.2 ≤ inputMetric out := fun out => by
    have hfold : ∀ (L : List ℕ) (acc : ℕ), out.1.2 ∈ L → out.1.2 ≤ L.foldr max acc := by
      intro L; induction L with
      | nil => intro _ h; cases h
      | cons a t ih =>
        intro acc h; simp only [List.foldr_cons]
        rcases List.mem_cons.mp h with rfl | ht
        · exact le_max_left _ _
        · exact (ih acc ht).trans (le_max_right _ _)
    unfold inputMetric
    exact hfold _ _ (by
      change out.1.2 ∈ ([out.1.1] ++ [out.1.2]) ++
        (Formalgo.Code.encode (Value := ℕ) out.2.1 ++ Formalgo.Code.encode (Value := ℕ) out.2.2)
      simp)
  have hR_ge8 : 8 ≤ u.R := by
    have : 2 ≤ u.n := hu.n_ge_two; have : 1 ≤ u.U := hu.U_pos
    unfold UnifiedVertexCutData.R; omega
  have hR_pos : (0 : ℝ) < (u.R : ℝ) := by exact_mod_cast (by omega : 0 < u.R)
  have h3_div : 1 / (u.R : ℝ) ^ (a + 2) + 1 / (u.R : ℝ) ^ (a + 2) + 1 / (u.R : ℝ) ^ (a + 2) ≤
      1 / (u.R : ℝ) ^ a := by
    have hsq : (3 : ℝ) ≤ (u.R : ℝ) ^ 2 := by
      have h8 : (8 : ℝ) ≤ (u.R : ℝ) := by exact_mod_cast hR_ge8
      nlinarith
    have hpow_pos : (0 : ℝ) < (u.R : ℝ) ^ a := pow_pos hR_pos a
    have hpow2 : (u.R : ℝ) ^ (a + 2) = (u.R : ℝ) ^ a * (u.R : ℝ) ^ 2 := pow_add _ a 2
    rw [hpow2]
    have hsum : 1 / ((u.R : ℝ) ^ a * (u.R : ℝ) ^ 2) +
        1 / ((u.R : ℝ) ^ a * (u.R : ℝ) ^ 2) + 1 / ((u.R : ℝ) ^ a * (u.R : ℝ) ^ 2) =
        3 / ((u.R : ℝ) ^ a * (u.R : ℝ) ^ 2) := by ring
    rw [hsum, div_le_div_iff₀ (mul_pos hpow_pos (pow_pos hR_pos 2)) hpow_pos]
    nlinarith
  by_cases hbi_ex : ∃ Γ : SimpleGraph (Fin u.n), IsBidirectedOf u.toDigraph Γ
  · obtain ⟨Γ, hbiΓ⟩ := hbi_ex
    have hbi_eq : stBiCheckKeepFn u.toFlat = (1, u.toFlat) :=
      Prod.ext (stBiCheckKeepFn_complete u hbiΓ) rfl
    obtain ⟨bad1, hfrac1, hok1⟩ := hSolve_risk xS cn.L1 (le_of_eq hL1_eq.symm)
    have hfrac1' : (tapeFraction cn.L1 bad1 : ℝ) ≤ 1 / (u.R : ℝ) ^ (a + 2) :=
      hfrac1.trans (one_div_le_one_div_of_le (pow_pos hR_pos _)
        (pow_le_pow_left₀ (le_of_lt hR_pos) (by exact_mod_cast hRu_le_RS) _))
    let y1Of : List Bool → Output := fun bs1 =>
      solveRun (DirectedSpectralData.toFlat (cutToSpectral u.toInvDegCutData),
        bs1.map fun b => if b then 1 else 0)
    have hstage1 : ∀ bs1 : List Bool, bs1.length = cn.L1 → ¬ bad1 bs1 →
        let y1 := y1Of bs1
        let I := dvBuildRoundCore d y1
        y1.1 = 1 ∧ SpectralSolveInput.accepts xS y1 ∧
        I.Valid ∧ I.k ≤ cn.k_cap ∧ I.embedDen ≤ cn.M_cap ∧ I.embedMax ≤ cn.M_cap ∧
        I.R ≤ cn.R_I ∧
        (∀ xs2 xs3 : List ℕ,
          stVerifyAndRunFn dcRun taRun
            (DirectedCutData.toFlat d, y1, stCapsFn P (u.n, u.m, u.U), xs2, xs3) =
          stStage23Fn dcRun taRun (I.toFlat, cn.D_phi_cap, xs2, xs3)) := by
      intro bs1 hlen1 hnb1
      have ⟨hf1, hacc1⟩ := hok1 bs1 hlen1 hnb1
      have hxs1_eq : (bs1.map fun b => if b then 1 else 0) =
          dcSliceBits 0 (stCapNums P (u.n, u.m, u.U)).L1 (bs1.map fun b => if b then 1 else 0) := by
        have hlen1' : bs1.length = (stCapNums P (u.n, u.m, u.U)).L1 := hlen1
        have h1 := stSliceBits_of_bools 0 (stCapNums P (u.n, u.m, u.U)).L1 bs1 (by omega)
        rw [List.drop_zero, List.take_of_length_le (by omega)] at h1
        exact h1.symm
      have hmet1 : inputMetric (y1Of bs1) ≤ (stCapNums P (u.n, u.m, u.U)).M_cap := by
        have h1 := hSolve_met ⟨cutToSpectral u.toInvDegCutData,
          cutToSpectral_valid (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩
          (bs1.map fun b => if b then 1 else 0)
        have hM' := hM_ge (bs1.map fun b => if b then 1 else 0)
        rw [← hxs1_eq] at hM'
        exact h1.trans hM'
      have hdim1 : Output.embedDim (y1Of bs1) ≤ (stCapNums P (u.n, u.m, u.U)).k_cap :=
        (hSolve_dim ⟨cutToSpectral u.toInvDegCutData,
          cutToSpectral_valid (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩
          (bs1.map fun b => if b then 1 else 0)).trans hk_ge
      have hred := stStage1_reduce P dcRun taRun ⟨u, hu⟩ (y1Of bs1) hf1 hacc1 hmet1 hdim1
      exact ⟨hf1, hacc1, hred⟩
    have hstage2 : ∀ bs1 : List Bool, bs1.length = cn.L1 → ¬ bad1 bs1 →
        ∃ bad2 : List Bool → Prop,
          (tapeFraction cn.L2 bad2 : ℝ) ≤ 1 / (u.R : ℝ) ^ (a + 2) ∧
          ∀ bs2 : List Bool, bs2.length = cn.L2 → ¬ bad2 bs2 →
            let I := dvBuildRoundCore d (y1Of bs1)
            let built := stBuildDualCertFn I.toFlat
            let out2 := dcRun (built.2, bs2.map fun b => if b then 1 else 0)
            stDcGatePred ((built.1, out2), (cn.D_phi_cap, [])) ∧
            ∃ (ta : TaRoundData) (hta : ta.Valid) (htan : ta.n = u.n) (htam : ta.m = u.m),
              ta.k = I.k ∧
              (∀ e : Fin ta.m, (ta.tail e).val = (u.tail (e.cast htam)).val ∧
                (ta.head e).val = (u.head (e.cast htam)).val) ∧
              stBuildTaFlatFn (built.1, out2) = ta.toFlat ∧
              ta.kappaReal = 2560 / 3 ∧ ta.deltaReal = u.δEff ∧
              u.R ≤ ta.R ∧ ta.R ≤ cn.U_ta_cap ∧
              (∑ v : Fin ta.n, ta.ellReal v) ≤
                Real.sqrt (6 * (d.targetGamma hd + u.δEff)) * Real.sqrt ((u.m : ℝ) + (u.n : ℝ)) +
                  u.δEff := by
      intro bs1 hlen1 hnb1
      obtain ⟨_, hacc1, hI, hkI, hDI, hEI, hRI, _⟩ := hstage1 bs1 hlen1 hnb1
      set I := dvBuildRoundCore d (y1Of bs1)
      obtain ⟨wVal, hdc, hbuilt2, hbuilt1_w, hell_eq, hwMax, _, _, _, hRdc_ge, hRdc_le⟩ :=
        stBuildDualCert_spec P u hu I hI rfl hkI hDI hEI hRI rfl rfl
      let dc : DualCertData := ⟨I.d,
        I.embedDen * (roundComputeNorm I.toFlat).1.2.2.2.2.1 *
          (I.embedDen * (roundComputeNorm I.toFlat).1.2.2.2.2.1),
        wVal, I.deltaNum, I.deltaDen⟩
      have hneed2 : P.C_td * (dc.d.n + dc.d.m + 1) * (Nat.clog 2 dc.R + 1) ^ P.d_td ≤ cn.L2 := by
        change P.C_td * (u.n + u.m + 1) * (Nat.clog 2 dc.R + 1) ^ P.d_td ≤
          P.C_td * (u.n + u.m + 1) * (Nat.clog 2 cn.R_dc_cap + 1) ^ P.d_td
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.add_le_add_right (Nat.clog_mono_right 2 hRdc_le) 1) P.d_td)
      obtain ⟨bad2, hfrac2, hok2⟩ := hDc_risk dc hdc cn.L2 hneed2
      have hfrac2' : (tapeFraction cn.L2 bad2 : ℝ) ≤ 1 / (u.R : ℝ) ^ (a + 2) :=
        hfrac2.trans (one_div_le_one_div_of_le (pow_pos hR_pos _)
          (pow_le_pow_left₀ (le_of_lt hR_pos) (by exact_mod_cast hRdc_ge) _))
      refine ⟨bad2, hfrac2', fun bs2 hlen2 hnb2 => ?_⟩
      have hf2 : (dcRun (dc.toFlat, bs2.map fun b => if b then 1 else 0)).1.1 = 1 :=
        hok2 bs2 hlen2 hnb2
      have hacc2 := hDc_sound dc hdc (bs2.map fun b => if b then 1 else 0) hf2
      have hmet2 : inputMetric (dcRun (dc.toFlat, bs2.map fun b => if b then 1 else 0)) ≤
          cn.D_phi_cap := by
        refine (hDc_met dc hdc (bs2.map fun b => if b then 1 else 0)).trans ?_
        change P.C_md * (dc.R + 2) ^ P.d_md ≤ P.C_md * (cn.R_dc_cap + 2) ^ P.d_md
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hRdc_le 2) P.d_md)
      have hgate2 : stDcGatePred
          (((stBuildDualCertFn I.toFlat).1, dcRun (dc.toFlat, bs2.map fun b => if b then 1 else 0)),
            (cn.D_phi_cap, [])) :=
        ⟨hf2, hacc2.1, (hDphi_out _).trans hmet2, hacc2.2.1, hacc2.2.2.1⟩
      obtain ⟨ta, hta, htan, htam, htak, hth, hta_flat, hkap, hdel, htaR_ge, htaR_le, hsum_ell0⟩ :=
        stBuildTaFlat_spec P u hu
          (fun e => Γ.ne_of_adj (hbiΓ.adj_of_arc e))
          (fun e => hbiΓ.exists_arc (u.head e) (u.tail e) (hbiΓ.adj_of_arc e).symm)
          hbiΓ.injective I hI rfl hkI hDI hEI hRI
          rfl rfl rfl rfl wVal hdc hbuilt1_w hell_eq hwMax _ hgate2 hacc2 hmet2
      have hcost_fT := stEmbedCost_roundScaled_le u hu (y1Of bs1) hacc1 hI
      have hsum_ell : (∑ v : Fin ta.n, ta.ellReal v) ≤
          Real.sqrt (6 * (d.targetGamma hd + u.δEff)) * Real.sqrt ((u.m : ℝ) + (u.n : ℝ)) +
            u.δEff := by
        have hle_in : 2 * (2 * embedCost d.toDigraph (d.toCapacities hd) (roundScaledEmbed I) +
            u.δEff) ≤ 6 * (d.targetGamma hd + u.δEff) := by linarith
        have hsq_le := Real.sqrt_le_sqrt hle_in
        have hmul := mul_le_mul_of_nonneg_right hsq_le (Real.sqrt_nonneg ((u.m : ℝ) + (u.n : ℝ)))
        change (∑ v : Fin ta.n, ta.ellReal v) ≤
          Real.sqrt (2 * (2 * embedCost d.toDigraph (d.toCapacities hd) (roundScaledEmbed I) +
            u.δEff)) *
            Real.sqrt ((u.m : ℝ) + (u.n : ℝ)) + u.δEff at hsum_ell0
        linarith
      dsimp only; rw [hbuilt2]
      exact ⟨hgate2, ta, hta, htan, htam, htak, hth, hta_flat, hkap, hdel,
        htaR_ge, htaR_le, hsum_ell⟩
    let bad2Of : List Bool → List Bool → Prop := fun bs1 =>
      if h : bs1.length = cn.L1 ∧ ¬ bad1 bs1 then Classical.choose (hstage2 bs1 h.1 h.2)
      else fun _ => False
    have hbad2_frac : ∀ bs1 : List Bool, bs1.length = cn.L1 → ¬ bad1 bs1 →
        (tapeFraction cn.L2 (bad2Of bs1) : ℝ) ≤ 1 / (u.R : ℝ) ^ (a + 2) := by
      intro bs1 h1 h2
      dsimp only [bad2Of]; rw [dif_pos ⟨h1, h2⟩]
      exact (Classical.choose_spec (hstage2 bs1 h1 h2)).1
    have hstage3 : ∀ bs1 bs2 : List Bool, bs1.length = cn.L1 → bs2.length = cn.L2 →
        ¬ bad1 bs1 → ¬ bad2Of bs1 bs2 →
        ∃ bad3 : List Bool → Prop,
          (tapeFraction cn.L3 bad3 : ℝ) ≤ 1 / (u.R : ℝ) ^ (a + 2) ∧
          ∀ bs3 : List Bool, bs3.length = cn.L3 → ¬ bad3 bs3 →
            let I := dvBuildRoundCore d (y1Of bs1)
            let built := stBuildDualCertFn I.toFlat
            let out2 := dcRun (built.2, bs2.map fun b => if b then 1 else 0)
            let y := stStage23Fn dcRun taRun
              (I.toFlat, cn.D_phi_cap, bs2.map fun b => if b then 1 else 0,
                bs3.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ Accepts ⟨u, hu⟩ y := by
      intro bs1 bs2 hlen1 hlen2 hnb1 hnb2
      have hnb2' : ¬ Classical.choose (hstage2 bs1 hlen1 hnb1) bs2 := by
        dsimp only [bad2Of] at hnb2; rwa [dif_pos ⟨hlen1, hnb1⟩] at hnb2
      obtain ⟨hgate2, ta, hta, htan, htam, htak, hth, hta_flat, hkap, hdel, htaR_ge,
        htaR_le, hsum_ell⟩ :=
        (Classical.choose_spec (hstage2 bs1 hlen1 hnb1)).2 bs2 hlen2 hnb2'
      obtain ⟨_, _, _, hkI, _, _, _, _⟩ := hstage1 bs1 hlen1 hnb1
      have hneed3 : P.C_tt * (ta.n + ta.m + 1) * (ta.k + 1) *
          (Nat.clog 2 ta.R + 1) ^ P.d_tt ≤ cn.L3 := by
        have hL3_eq : cn.L3 = P.C_tt * (u.n + u.m + 1) * (cn.k_cap + 1) *
            (Nat.clog 2 cn.U_ta_cap + 1) ^ P.d_tt := rfl
        rw [hL3_eq, htan, htam]
        have hk_le : ta.k + 1 ≤ cn.k_cap + 1 := by omega
        have hcl_le : Nat.clog 2 ta.R + 1 ≤ Nat.clog 2 cn.U_ta_cap + 1 :=
          Nat.add_le_add_right (Nat.clog_mono_right 2 htaR_le) 1
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hk_le) (Nat.pow_le_pow_left hcl_le P.d_tt)
      obtain ⟨bad3, hfrac3, hok3⟩ := hTa_risk ta hta hkap cn.L3 hneed3
      have hfrac3' : (tapeFraction cn.L3 bad3 : ℝ) ≤ 1 / (u.R : ℝ) ^ (a + 2) :=
        hfrac3.trans (one_div_le_one_div_of_le (pow_pos hR_pos _)
          (pow_le_pow_left₀ (le_of_lt hR_pos) (by exact_mod_cast htaR_ge) _))
      refine ⟨bad3, hfrac3', fun bs3 hlen3 hnb3 => ?_⟩
      have hgood := hok3 bs3 hlen3 hnb3
      have hy_eq : stStage23Fn dcRun taRun
          ((dvBuildRoundCore d (y1Of bs1)).toFlat, cn.D_phi_cap,
            bs2.map fun b => if b then 1 else 0, bs3.map fun b => if b then 1 else 0) =
          taRun (ta.toFlat, bs3.map fun b => if b then 1 else 0) := by
        unfold stStage23Fn; dsimp only
        have hgate2' : stDcGatePred
            (((stBuildDualCertFn (dvBuildRoundCore d (y1Of bs1)).toFlat).1,
              dcRun ((stBuildDualCertFn (dvBuildRoundCore d (y1Of bs1)).toFlat).2,
                bs2.map fun b => if b then 1 else 0)),
              (cn.D_phi_cap, bs3.map fun b => if b then 1 else 0)) := hgate2
        rw [if_pos hgate2', hta_flat]
      dsimp only; rw [hy_eq]
      exact hCombine u hu ta hta htan htam hth hkap hdel hsum_ell _ hgood
    let bad3Of : List Bool → List Bool → List Bool → Prop := fun bs1 bs2 =>
      if h : bs1.length = cn.L1 ∧ bs2.length = cn.L2 ∧ ¬ bad1 bs1 ∧ ¬ bad2Of bs1 bs2 then
        Classical.choose (hstage3 bs1 bs2 h.1 h.2.1 h.2.2.1 h.2.2.2)
      else fun _ => False
    have hbad3_frac : ∀ bs1 bs2 : List Bool, bs1.length = cn.L1 → bs2.length = cn.L2 →
        ¬ bad1 bs1 → ¬ bad2Of bs1 bs2 →
        (tapeFraction cn.L3 (bad3Of bs1 bs2) : ℝ) ≤ 1 / (u.R : ℝ) ^ (a + 2) := by
      intro bs1 bs2 h1 h2 h3 h4
      dsimp only [bad3Of]; rw [dif_pos ⟨h1, h2, h3, h4⟩]
      exact (Classical.choose_spec (hstage3 bs1 bs2 h1 h2 h3 h4)).1
    let badAll : List Bool → Prop := fun bs =>
      bad1 (bs.take cn.L1) ∨
      bad2Of (bs.take cn.L1) ((bs.drop cn.L1).take cn.L2) ∨
      bad3Of (bs.take cn.L1) ((bs.drop cn.L1).take cn.L2) ((bs.drop (cn.L1 + cn.L2)).take cn.L3)
    have hfrac_all : (tapeFraction N badAll : ℝ) ≤ 1 / (u.R : ℝ) ^ a :=
      (stThreeStage_tapeFraction_le cn.L1 cn.L2 cn.L3 N hL123_le bad1 bad2Of bad3Of
        (by positivity) (by positivity) hfrac1' hbad2_frac hbad3_frac).trans h3_div
    refine ⟨badAll, hfrac_all, fun bs hlen hnb => ?_⟩
    set bs1 := bs.take cn.L1
    set bs2 := (bs.drop cn.L1).take cn.L2
    set bs3 := (bs.drop (cn.L1 + cn.L2)).take cn.L3
    have hlen1 : bs1.length = cn.L1 := by simp [bs1]; omega
    have hlen2 : bs2.length = cn.L2 := by simp [bs2]; omega
    have hlen3 : bs3.length = cn.L3 := by simp [bs3]; omega
    have hnb1 : ¬ bad1 bs1 := fun h => hnb (Or.inl h)
    have hnb2 : ¬ bad2Of bs1 bs2 := fun h => hnb (Or.inr (Or.inl h))
    have hnb3 : ¬ bad3Of bs1 bs2 bs3 := fun h => hnb (Or.inr (Or.inr h))
    have hnb3' : ¬ Classical.choose (hstage3 bs1 bs2 hlen1 hlen2 hnb1 hnb2) bs3 := by
      dsimp only [bad3Of] at hnb3; rwa [dif_pos ⟨hlen1, hlen2, hnb1, hnb2⟩] at hnb3
    have hres3 := (Classical.choose_spec (hstage3 bs1 bs2 hlen1 hlen2 hnb1 hnb2)).2 bs3 hlen3 hnb3'
    have hparse : parseUnifiedVertexCut
        (Formalgo.Code.encode (Value := ℕ)
          (PublicInput.encode (⟨u, hu⟩ : UnifiedVertexCutInput))) = u.toFlat :=
      parseUnifiedVertexCut_eq u
    have hinv : (unifiedBuildInvDegKeepFn u.toFlat).1 = DirectedCutData.toFlat d :=
      congrArg Prod.fst (unifiedBuildInvDegKeepFn_eq u)
    have hspec : cutToSpectralFlat (DirectedCutData.toFlat d) =
        DirectedSpectralData.toFlat (cutToSpectral d) := cutToSpectralFlat_eq_toFlat d
    have hcaps := stCapsFn_eq_nums P (u.n, u.m, u.U)
    have hs1 : dcSliceBits 0 cn.L1 (bs.map fun b => if b then 1 else 0) =
        bs1.map fun b => if b then 1 else 0 := by
      have := stSliceBits_of_bools 0 cn.L1 bs (by omega)
      simpa only [List.drop_zero, bs1] using this
    have hs2 : dcSliceBits cn.L1 cn.L2 (bs.map fun b => if b then 1 else 0) =
        bs2.map fun b => if b then 1 else 0 := stSliceBits_of_bools cn.L1 cn.L2 bs (by omega)
    have hs3 : dcSliceBits (cn.L1 + cn.L2) cn.L3 (bs.map fun b => if b then 1 else 0) =
        bs3.map fun b => if b then 1 else 0 :=
      stSliceBits_of_bools (cn.L1 + cn.L2) cn.L3 bs (by omega)
    have hred1 := (hstage1 bs1 hlen1 hnb1).2.2.2.2.2.2.2
    have hy_eq : stFullRunFn P solveRun dcRun taRun
        (Formalgo.Code.encode (Value := ℕ)
          (PublicInput.encode (⟨u, hu⟩ : UnifiedVertexCutInput)),
          bs.map fun b => if b then 1 else 0) =
        stStage23Fn dcRun taRun
          ((dvBuildRoundCore d (y1Of bs1)).toFlat, cn.D_phi_cap,
            bs2.map fun b => if b then 1 else 0, bs3.map fun b => if b then 1 else 0) := by
      unfold stFullRunFn; dsimp only
      rw [hparse, hbi_eq]
      have hbi_t : stIsBiPred ((1, u.toFlat), bs.map fun b => if b then 1 else 0) := rfl
      rw [if_pos hbi_t]
      unfold stBiBranchFn; dsimp only
      rw [hinv, hspec]
      dsimp only [UnifiedVertexCutData.toFlat]
      have hL1 : (stCapsFn P (u.n, u.m, u.U)).1.1 = cn.L1 := by rw [hcaps]
      have hL2 : (stCapsFn P (u.n, u.m, u.U)).2.1 = cn.L2 := by rw [hcaps]
      have hL3 : (stCapsFn P (u.n, u.m, u.U)).2.2.2 = cn.L3 := by rw [hcaps]
      rw [hL1, hL2, hL3, hs1, hs2, hs3]
      exact hred1 _ _
    dsimp only; rw [hy_eq]; exact hres3
  · refine ⟨fun _ => False, by simp [tapeFraction], fun bs _ _ => ?_⟩
    have hparse : parseUnifiedVertexCut
        (Formalgo.Code.encode (Value := ℕ)
          (PublicInput.encode (⟨u, hu⟩ : UnifiedVertexCutInput))) = u.toFlat :=
      parseUnifiedVertexCut_eq u
    have hnotbi : ¬ stIsBiPred (stBiCheckKeepFn u.toFlat, bs.map fun b => if b then 1 else 0) := by
      intro hok
      obtain ⟨hnoloop, hinj, hsym⟩ := stBiCheckKeepFn_sound u hok
      let Γ0 : SimpleGraph (Fin u.n) :=
        { Adj := fun v w => v ≠ w ∧
            ((∃ e : Fin u.m, u.tail e = v ∧ u.head e = w) ∨
             (∃ e : Fin u.m, u.tail e = w ∧ u.head e = v))
          symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
          loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
      have hbi0 : IsBidirectedOf u.toDigraph Γ0 :=
        { adj_of_arc := fun e => ⟨hnoloop e, Or.inl ⟨e, rfl, rfl⟩⟩
          exists_arc := fun a b hab => by
            rcases hab with ⟨_, ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩⟩
            · exact ⟨e, h1, h2⟩
            · obtain ⟨e', he1, he2⟩ := hsym e
              exact ⟨e', he1.trans h2, he2.trans h1⟩
          injective := hinj }
      exact hbi_ex ⟨Γ0, hbi0⟩
    dsimp only; unfold stFullRunFn; dsimp only
    rw [hparse, if_neg hnotbi]
    exact ⟨rfl, hAccepts_vac ⟨u, hu⟩ _ hbi_ex⟩

/-! ### 3.3 Acceptance Predicate, Core Region, `tSpectralFarSetsCut`, and Corollaries -/

/-- Acceptance predicate for the genuine `Õ(n + m)` Word-RAM `FarSets` spectral cut algorithm
`tSpectralFarSetsCut` (**ZERO `Γ.Connected` hypothesis!**). -/
def FarSetsCutAccepts (x : UnifiedVertexCutInput) (y : Output) : Prop :=
  let u := x.1
  let G := u.toDigraph
  let d := u.toInvDegCutData
  let hd := UnifiedVertexCutData.toInvDegCutData_valid x.2
  let S := Output.cutSet (n := u.n) y
  let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
  let L_ub := Real.sqrt (6 * (d.targetGamma hd + u.δEff)) * Real.sqrt ((u.m : ℝ) + (u.n : ℝ)) +
    u.δEff
  ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
    y.2.2.1.length = u.n ∧
    (∀ {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj],
      IsInducedMinorFree H Γ →
      h ≤ max 4 ((Nat.clog 2 u.n) ^ 2) →
      H.edgeFinset.card ≤ max 4 ((Nat.clog 2 u.n) ^ 2) →
      let B := 180000000 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) * L_ub
      3 * u.n ≤ 655360 * min S.card Sᶜ.card ∧
      ((G.outBoundary S).card : ℝ) ≤ B ∧
      HasComponentSeparator Γ π B (1 - 3 / 655360)) ∧
    (∀ {D : ℝ}, 1 ≤ D → HasHereditaryL1AvgDistortion Γ D →
      2 * Real.exp (2065 * D) < (max 4 ((Nat.clog 2 u.n) ^ 2) : ℝ) / 32 →
      let B := 400000000000 * D * L_ub
      3 * u.n ≤ 655360 * min S.card Sᶜ.card ∧
      ((G.outBoundary S).card : ℝ) ≤ B ∧
      HasComponentSeparator Γ π B (1 - 3 / 655360))

/-- Helper transferring `IsBidirectedOf`, `outBoundary`, and `cutSet` along `(htan, htam, hth)`. -/
private theorem fscTransfer_ta_to_u {u : UnifiedVertexCutData} {ta : TaRoundData}
    (htan : ta.n = u.n) (htam : ta.m = u.m)
    (hth : ∀ e : Fin ta.m, (ta.tail e).val = (u.tail (e.cast htam)).val ∧
      (ta.head e).val = (u.head (e.cast htam)).val)
    {Γ : SimpleGraph (Fin u.n)} (hbi : IsBidirectedOf u.toDigraph Γ) :
    let eV : Fin ta.n ≃ Fin u.n := finCongr htan
    let Γta : SimpleGraph (Fin ta.n) := Γ.comap eV
    IsBidirectedOf ta.toDigraph Γta ∧
    (∀ y : Output,
      (Output.cutSet (n := ta.n) y).card = (Output.cutSet (n := u.n) y).card ∧
      (Output.cutSet (n := ta.n) y)ᶜ.card = (Output.cutSet (n := u.n) y)ᶜ.card ∧
      (ta.toDigraph.outBoundary (Output.cutSet (n := ta.n) y)).card =
        (u.toDigraph.outBoundary (Output.cutSet (n := u.n) y)).card) := by
  classical
  let eV : Fin ta.n ≃ Fin u.n := finCongr htan
  let Γta : SimpleGraph (Fin ta.n) := Γ.comap eV
  have ht_eq : ∀ e : Fin ta.m, eV (ta.tail e) = u.tail (e.cast htam) :=
    fun e => Fin.ext (hth e).1
  have hh_eq : ∀ e : Fin ta.m, eV (ta.head e) = u.head (e.cast htam) :=
    fun e => Fin.ext (hth e).2
  have hbi_ta : IsBidirectedOf ta.toDigraph Γta :=
    { adj_of_arc := fun e => by
        change Γ.Adj (eV (ta.tail e)) (eV (ta.head e))
        rw [ht_eq e, hh_eq e]; exact hbi.adj_of_arc (e.cast htam)
      exists_arc := fun a b hab => by
        obtain ⟨eu, h1, h2⟩ := hbi.exists_arc (eV a) (eV b) hab
        refine ⟨eu.cast htam.symm, eV.injective ?_, eV.injective ?_⟩
        · change eV (ta.tail (eu.cast htam.symm)) = eV a
          rw [ht_eq, Fin.cast_cast, Fin.cast_eq_self]; exact h1
        · change eV (ta.head (eu.cast htam.symm)) = eV b
          rw [hh_eq, Fin.cast_cast, Fin.cast_eq_self]; exact h2
      injective := fun e1 e2 ht hh => by
        have h1 : u.toDigraph.tail (e1.cast htam) = u.toDigraph.tail (e2.cast htam) := by
          change u.tail (e1.cast htam) = u.tail (e2.cast htam)
          rw [← ht_eq, ← ht_eq]; exact congrArg eV ht
        have h2 : u.toDigraph.head (e1.cast htam) = u.toDigraph.head (e2.cast htam) := by
          change u.head (e1.cast htam) = u.head (e2.cast htam)
          rw [← hh_eq, ← hh_eq]; exact congrArg eV hh
        have heq := hbi.injective _ _ h1 h2
        exact Fin.ext (by simpa using congrArg Fin.val heq) }
  refine ⟨hbi_ta, fun y => ?_⟩
  have hmem : ∀ v : Fin ta.n,
      v ∈ Output.cutSet (n := ta.n) y ↔ eV v ∈ Output.cutSet (n := u.n) y := fun v => by
    unfold Output.cutSet; simp [eV]
  have hS : (Output.cutSet (n := ta.n) y).card = (Output.cutSet (n := u.n) y).card :=
    Finset.card_bij (fun v _ => eV v) (fun v hv => (hmem v).mp hv)
      (fun _ _ _ _ h => eV.injective h)
      (fun w hw => ⟨eV.symm w, (hmem _).mpr (by simpa using hw), by simp⟩)
  have hSc : (Output.cutSet (n := ta.n) y)ᶜ.card = (Output.cutSet (n := u.n) y)ᶜ.card := by
    have h1 := Finset.card_compl (Output.cutSet (n := ta.n) y)
    have h2 := Finset.card_compl (Output.cutSet (n := u.n) y)
    rw [Fintype.card_fin] at h1 h2; omega
  have hbnd : (ta.toDigraph.outBoundary (Output.cutSet (n := ta.n) y)).card =
      (u.toDigraph.outBoundary (Output.cutSet (n := u.n) y)).card := by
    refine Finset.card_bij (fun v _ => eV v) ?_ (fun _ _ _ _ h => eV.injective h) ?_
    · intro v hv
      obtain ⟨hvc, e, htS, hhv⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr fun h =>
        (Finset.mem_compl.mp hvc) ((hmem v).mpr h), e.cast htam, ?_, ?_⟩
      · change u.tail (e.cast htam) ∈ Output.cutSet (n := u.n) y
        rw [← ht_eq e]; exact (hmem _).mp htS
      · change u.head (e.cast htam) = eV v
        rw [← hh_eq e]; exact congrArg eV hhv
    · intro w hw
      obtain ⟨hwc, eu, htS, hhw⟩ := Finset.mem_filter.mp hw
      refine ⟨eV.symm w, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr fun h =>
        (Finset.mem_compl.mp hwc) (by simpa using (hmem _).mp h), eu.cast htam.symm, ?_, ?_⟩,
        by simp⟩
      · rw [hmem]; change eV (ta.tail (eu.cast htam.symm)) ∈ Output.cutSet (n := u.n) y
        rw [ht_eq, Fin.cast_cast, Fin.cast_eq_self]; exact htS
      · apply eV.injective; change eV (ta.head (eu.cast htam.symm)) = eV (eV.symm w)
        rw [hh_eq, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply]; exact hhw
  exact ⟨hS, hSc, hbnd⟩

/-- Reusable compiled genuine `Õ(n + m)` Word-RAM core region for `tSpectralFarSetsCut`
(directly composable by `MasterUnifiedCut.lean`!). -/
theorem spectralFarSetsCoreRegion (a : ℕ) :
    ∃ (runFn : List ℕ × List ℕ → Output) (reg : VerifiedRegion runFn)
      (C_tape d_tape C_cost d_cost : ℕ),
      (∀ (x : UnifiedVertexCutInput) (xs : List ℕ),
        reg.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
          C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) ∧
      (∀ (x : UnifiedVertexCutInput) (N : ℕ),
        C_tape * PublicInput.size x * (logScale x) ^ d_tape ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              let y := runFn (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
                bs.map fun b => if b then 1 else 0)
              y.1 = 1 ∧ FarSetsCutAccepts x y) := by
  classical
  obtain ⟨solveRun, solveReg, C_ts, d_ts, C_cs, d_cs, C_ms, d_ms, C_ks, d_ks, hSolve⟩ :=
    spectralSolveCoreRegion (a + 2)
  obtain ⟨dcRun, dcReg, C_td, d_td, C_cd, d_cd, C_md, d_md, hDc⟩ :=
    dualCertSolverRegion (a + 2)
  let P : StParams :=
    { C_ts := C_ts, d_ts := d_ts, C_ms := C_ms, d_ms := d_ms, C_ks := C_ks, d_ks := d_ks,
      C_td := C_td, d_td := d_td, C_md := C_md, d_md := d_md, C_tt := 0, d_tt := 0 }
  obtain ⟨C_L1, C_k, C_Rdc, d_Rdc, C_logRdc, C_L2, C_Uta, d_Uta, C_logRta, C_L3,
    _, _, _, _, _, _, _, _, _, _, hpb⟩ := stCaps_poly_bounds P
  obtain ⟨C_cost, d_cost, hcost⟩ := stFull_cost_bound P C_cs d_cs C_cd d_cd 200000000 4
    solveReg dcReg fsAdapterFullReg
    (fun xS xs => (hSolve xS).2.1 xs)
    (fun dc hdc xs hf => (hDc dc hdc).1 xs hf)
    (fun dc hdc xs => (hDc dc hdc).2.2.1 xs)
    (fun dc hdc xs => (hDc dc hdc).2.2.2.1 xs)
    (fun ta hta xs => fsAdapterFullReg_cost ta hta xs)
  let d_tape := max P.d_ts (max P.d_td (P.d_ks + P.d_tt))
  let C_tape := C_L1 + C_L2 + C_L3
  refine ⟨stFullRunFn P solveRun dcRun fsAdapterFullFn,
    stFullRegionImpl P solveReg dcReg fsAdapterFullReg,
    C_tape, d_tape, C_cost, d_cost, hcost, fun x N hN => ?_⟩
  obtain ⟨_, hRu_le_RS, _, hL1_eq, hL1_le, hk_ge, _, hM_ge, _, _, hL2_le, _, _, hL3_le⟩ := hpb x
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hL123_le : (stCapNums P (x.1.n, x.1.m, x.1.U)).L1 +
      (stCapNums P (x.1.n, x.1.m, x.1.U)).L2 + (stCapNums P (x.1.n, x.1.m, x.1.U)).L3 ≤ N := by
    have h1 : (stCapNums P (x.1.n, x.1.m, x.1.U)).L1 ≤
        C_L1 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape :=
      hL1_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_left _ _)))
    have h2 : (stCapNums P (x.1.n, x.1.m, x.1.U)).L2 ≤
        C_L2 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape :=
      hL2_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1
        ((le_max_left _ _).trans (le_max_right _ _))))
    have h3 : (stCapNums P (x.1.n, x.1.m, x.1.U)).L3 ≤
        C_L3 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape :=
      hL3_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1
        ((le_max_right _ _).trans (le_max_right _ _))))
    have hdist : C_tape * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape =
        C_L1 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape +
        C_L2 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape +
        C_L3 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape := by dsimp only [C_tape]; ring
    change C_tape * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape ≤ N at hN
    omega
  exact fscFull_risk_of_stage3 a P solveRun dcRun fsAdapterFullFn
    (fun ta y => y = fsAdapterFn fsGiantFullFn ta.toFlat) FarSetsCutAccepts
    (fun x' _ hno Γ hbi => (hno ⟨Γ, hbi⟩).elim)
    (fun xS xs => (hSolve xS).2.2.1 xs)
    (fun xS xs => (hSolve xS).2.2.2.1 xs)
    (fun xS N' hN' => (hSolve xS).2.2.2.2 N' hN')
    (fun dc hdc xs hf => (hDc dc hdc).1 xs hf)
    (fun dc hdc xs => (hDc dc hdc).2.2.2.1 xs)
    (fun dc hdc N' hN' => (hDc dc hdc).2.2.2.2 N' hN')
    (fun _ _ _ _ _ => ⟨fun _ => False, by simp [tapeFraction], fun _ _ _ => rfl⟩)
    (fun u hu ta hta htan htam hth hkap _ hsum_ell y hy_eq => by
      subst hy_eq
      refine ⟨(fsAdapterFn_flag_len fsGiantFullFn ta).1, ?_⟩
      intro Γ hbi
      obtain ⟨hbi_ta, hcards⟩ := fscTransfer_ta_to_u htan htam hth hbi
      obtain ⟨_, hlen, hcl1, hcl2⟩ := fsAdapterFull_sound ta hta hkap hbi_ta
      obtain ⟨hScard, hSccard, hbnd_eq⟩ := hcards (fsAdapterFn fsGiantFullFn ta.toFlat)
      rw [htan] at hlen
      have hn2 : 2 ≤ u.n := hu.n_ge_two
      refine ⟨hlen, ?_, ?_⟩
      · intro h H _ hfree hh he
        have hfree_ta : IsInducedMinorFree H (Γ.comap (finCongr htan).toEmbedding) :=
          hfree.comap (finCongr htan).toEmbedding
        obtain ⟨hbal, h1⟩ := hcl1 H hfree_ta (by rw [htan]; exact hh) (by rw [htan]; exact he)
        rw [hScard, hSccard] at hbal; rw [htan] at hbal; rw [hbnd_eq] at h1
        have hlog_nn : 0 ≤ Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) :=
          Real.log_nonneg (by
            have : (2 : ℝ) ≤ max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) :=
              le_trans (le_max_right _ _) (le_max_right _ _)
            linarith)
        have hbnd : ((u.toDigraph.outBoundary _).card : ℝ) ≤ _ :=
          h1.trans (mul_le_mul_of_nonneg_left hsum_ell (by positivity))
        exact ⟨hbal, hbnd, outBoundary_to_componentSep_655360 hn2 hbi _ hbal hbnd⟩
      · intro D hD hL1 hD_cap
        have hL1_ta : HasHereditaryL1AvgDistortion (Γ.comap (finCongr htan).toEmbedding) D :=
          inducedSubgraph_hasHereditaryL1AvgDistortion (finCongr htan).toEmbedding hL1
        obtain ⟨hbal, h1⟩ := hcl2 hD hL1_ta (by rw [htan]; exact hD_cap)
        rw [hScard, hSccard] at hbal; rw [htan] at hbal; rw [hbnd_eq] at h1
        have hbnd : ((u.toDigraph.outBoundary _).card : ℝ) ≤ _ :=
          h1.trans (mul_le_mul_of_nonneg_left hsum_ell (by positivity))
        exact ⟨hbal, hbnd, outBoundary_to_componentSep_655360 hn2 hbi _ hbal hbnd⟩)
    x.1 x.2 N hL123_le hRu_le_RS hL1_eq hk_ge hM_ge

/-- **Compiled Genuine `Õ(n + m)` End-to-End Word-RAM `FarSets` Spectral Cut Algorithm
(`tSpectralFarSetsCut`):**
parameter-free on `UnifiedVertexCutInput`, ZERO `Γ.Connected` hypothesis, ZERO `√(log m)` factor! -/
theorem tSpectralFarSetsCut (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput FarSetsCutAccepts a := by
  obtain ⟨_, reg, C_tape, d_tape, C_cost, d_cost, hcost, hrisk⟩ := spectralFarSetsCoreRegion a
  refine solvesNearLinearMC_of_region reg C_tape d_tape C_cost d_cost 20 2 1
    (fun x => by change 1 ≤ x.1.n + x.1.m + 1; omega)
    (fun x => by change 2 ≤ 2 * (2 + x.1.n + x.1.m + x.1.U); omega)
    (fun x => by
      change x.1.n + x.1.m + 1 ≤ (2 * (2 + x.1.n + x.1.m + x.1.U) + 2) ^ 1
      rw [pow_one]; omega)
    (fun x => by
      have hlen := stUnified_encode_len_eq x.1
      have hlog1 : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ (by unfold logScale; omega)
      change (Formalgo.Code.encode (Value := ℕ) x.1.sections).length ≤ _
      rw [hlen]
      calc 8 + 3 * x.1.m ≤ 20 * (PublicInput.size x + 1) * 1 := by
            change 8 + 3 * x.1.m ≤ 20 * ((x.1.n + x.1.m + 1) + 1) * 1; omega
        _ ≤ 20 * (PublicInput.size x + 1) * (logScale x) ^ 2 := Nat.mul_le_mul_left _ hlog1)
    (fun x => stUnified_encode_metric_le x)
    hcost hrisk

/-! ### 3.4 Universal `n · δEff` Linearization Helper & End-to-End `Õ(n + m)` Corollaries -/

/-- Universal `n · δEff` linearization helper: if `0 ≤ A`, `1 ≤ u.n`, `0 ≤ γ ≤ γ_ub`, `1 ≤ γ_ub`,
`0 ≤ δEff`, and `((G.outBoundary S).card : ℝ) ≤ K * (√(6 * (γ + δEff)) * √(m + n) + δEff)`,
then `((G.outBoundary S).card : ℝ) ≤ 5 * K * √γ_ub * √(2m + n) + n * δEff` (with coefficient `1`
on `n * δEff` — ZERO `K` factor on `n * δEff`!). -/
private theorem fscOutBoundary_linearize {n m : ℕ} (G : DSDigraph n m) (S : Finset (Fin n))
    (hn1 : 1 ≤ n) {K γ γ_ub δEff : ℝ}
    (hK : 0 ≤ K) (hγ_ub : 1 ≤ γ_ub) (hγ_le : γ ≤ γ_ub) (hδ_nn : 0 ≤ δEff)
    (hbnd : ((G.outBoundary S).card : ℝ) ≤
      K * (Real.sqrt (6 * (γ + δEff)) * Real.sqrt ((m : ℝ) + (n : ℝ)) + δEff)) :
    ((G.outBoundary S).card : ℝ) ≤
      5 * K * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) + (n : ℝ) * δEff := by
  have hsq1 : (1 : ℝ) ≤ Real.sqrt γ_ub := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hγ_ub
  have hsq2 : (1 : ℝ) ≤ Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith)
  have hmain_nn : 0 ≤ 5 * K * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by positivity
  by_cases hδ1 : 1 ≤ δEff
  · have hcard : ((G.outBoundary S).card : ℝ) ≤ (n : ℝ) := by
      have hle : (G.outBoundary S).card ≤ n :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      exact_mod_cast hle
    have hmul : (n : ℝ) ≤ (n : ℝ) * δEff := le_mul_of_one_le_right (Nat.cast_nonneg n) hδ1
    linarith
  · push Not at hδ1
    have hsum_le : 6 * (γ + δEff) ≤ 12 * γ_ub := by linarith
    have hsq_le : Real.sqrt (6 * (γ + δEff)) ≤ 4 * Real.sqrt γ_ub := by
      calc Real.sqrt (6 * (γ + δEff))
          ≤ Real.sqrt (16 * γ_ub) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt (4 ^ 2 * γ_ub) := by norm_num
        _ = 4 * Real.sqrt γ_ub := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hmn_le : Real.sqrt ((m : ℝ) + (n : ℝ)) ≤ Real.sqrt (2 * (m : ℝ) + (n : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hprod1 : Real.sqrt (6 * (γ + δEff)) * Real.sqrt ((m : ℝ) + (n : ℝ)) ≤
        4 * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by
      calc _ ≤ (4 * Real.sqrt γ_ub) * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) :=
            mul_le_mul hsq_le hmn_le (Real.sqrt_nonneg _) (by positivity)
        _ = 4 * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by ring
    have hprod2 : δEff ≤ Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by nlinarith
    have hall : K * (Real.sqrt (6 * (γ + δEff)) * Real.sqrt ((m : ℝ) + (n : ℝ)) + δEff) ≤
        5 * K * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by
      calc _ ≤ K * (4 * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) +
              Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) hK
        _ = 5 * K * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by ring
    have hnd_nn : 0 ≤ (n : ℝ) * δEff := mul_nonneg (Nat.cast_nonneg n) hδ_nn
    linarith

/-- Helper: for any `4 ≤ u.n` and bidirected `Γ`, `u.toInvDegCutData.targetGamma` is at most
`2 * gammaKappa G π (vertexCostCapacities G (fun v => ((deg Γ v : ℝ) + 1)⁻¹) _) (5 / 3)`. -/
private theorem fscTargetGamma_le_two_invDeg (u : UnifiedVertexCutData) (hu : u.Valid)
    (hn4 : 4 ≤ u.n) {Γ : SimpleGraph (Fin u.n)} (hbi : IsBidirectedOf u.toDigraph Γ) :
    let d := u.toInvDegCutData
    let hd := UnifiedVertexCutData.toInvDegCutData_valid hu
    let π := unifProbMeasure u.n (by have := hu.n_ge_two; omega)
    d.targetGamma hd ≤
      2 * gammaKappa u.toDigraph π
        (vertexCostCapacities u.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
          (fun v => by positivity)) (5 / 3) := by
  intro d hd π
  rw [stInvDeg_targetGamma_eq_vertexCost u hu]
  exact stGammaKappa_vertexCost_le_mul u.toDigraph π
    (stInvDeg_cV_pos u hu) (fun v => by positivity) (by norm_num : (0 : ℝ) < 2)
    (stInvDeg_cV_bounds u hu hbi).2.1 (stExists_balanced_five_thirds hn4 π fun _ => rfl)

/-- Helper: `1 < Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))`. -/
private theorem fscLog4M_gt_one {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] :
    (1 : ℝ) < Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) := by
  have hge8 : (8 : ℝ) ≤ 4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) := by
    have : (2 : ℝ) ≤ max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have he : Real.exp 1 < 8 := by have := Real.exp_one_lt_d9; linarith
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le he hge8)

/-- **(Genuine `Õ(n + m)` Corollary 1 — Arbitrary `H`-Induced-Minor-Free Graphs):**
For EVERY finite simple graph `H : SimpleGraph (Fin h)` with `IsInducedMinorFree H Γ`,
`h ≤ max 4 ((Nat.clog 2 u.n)^2)`, and `H.edgeFinset.card ≤ max 4 ((Nat.clog 2 u.n)^2)`
(**ZERO `Γ.Connected`, ZERO `4 ≤ u.n`, ZERO `√(log m)`!**), `tSpectralFarSetsCut` returns a
`(3 / 655360)`-balanced vertex separator of size
`O(√(h + |E(H)| + 1) · log²(4 · max(h, |E(H)|, 2)) · √(2m + n) + n · δEff)`. -/
theorem tSpectralFarSetsCut_inducedMinorFree (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj],
            IsInducedMinorFree H Γ →
            h ≤ max 4 ((Nat.clog 2 u.n) ^ 2) →
            H.edgeFinset.card ≤ max 4 ((Nat.clog 2 u.n) ^ 2) →
            let B := (6 : ℝ) * 10 ^ 14 *
                Real.sqrt ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) *
                (Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))) ^ 2 *
                Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 655360 * min S.card Sᶜ.card ∧
            ((G.outBoundary S).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 655360)) a := by
  refine (tSpectralFarSetsCut a).mono fun x y hacc => ?_
  dsimp only
  intro Γ hbi h H _ hfree hh he
  obtain ⟨hlen, hcl1, _⟩ := hacc Γ hbi
  obtain ⟨hbal, hcut1, _⟩ := hcl1 H hfree hh he
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  have hlog1 := fscLog4M_gt_one H
  set logM := Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
  set M_edge := (h : ℝ) + (H.edgeFinset.card : ℝ) + 1
  have hM1 : (1 : ℝ) ≤ M_edge := by
    dsimp only [M_edge]
    have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    have he0 : (0 : ℝ) ≤ (H.edgeFinset.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hB : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ) ≤
      (6 : ℝ) * 10 ^ 14 * Real.sqrt M_edge * logM ^ 2 *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) + (x.1.n : ℝ) * x.1.δEff := by
    by_cases hn4 : 4 ≤ x.1.n
    · have hgam : x.1.toInvDegCutData.targetGamma
          (UnifiedVertexCutData.toInvDegCutData_valid x.2) ≤
          (620000 * logM * Real.sqrt M_edge) ^ 2 := by
        rw [stInvDeg_targetGamma_eq_vertexCost x.1 x.2]
        have h1 := inducedMinorFree_gamma_balanced_le hbi hfree
          (unifProbMeasure x.1.n (by omega)) (stUnif_le_quarter hn4)
          (stInvDeg_cV_pos x.1 x.2) (by norm_num : (0 : ℝ) < 2)
          (stInvDeg_cV_bounds x.1 x.2 hbi).2.2
        have h2 : 80000 * (1536 * logM) ^ 2 * M_edge * 2 ≤
            (620000 * logM * Real.sqrt M_edge) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
          have : 0 ≤ logM ^ 2 * M_edge := by positivity
          nlinarith
        exact h1.trans h2
      have hγ_ub_ge1 : (1 : ℝ) ≤ (620000 * logM * Real.sqrt M_edge) ^ 2 := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt M_edge := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
        have : (1 : ℝ) ≤ 620000 * logM * Real.sqrt M_edge := by nlinarith
        nlinarith
      have hlin := fscOutBoundary_linearize x.1.toDigraph (Output.cutSet (n := x.1.n) y)
        (by omega) (by positivity) hγ_ub_ge1 hgam
        (by unfold UnifiedVertexCutData.δEff; positivity) hcut1
      rw [Real.sqrt_sq (by positivity)] at hlin
      have hcoef : 5 * (180000000 * logM) * (620000 * logM * Real.sqrt M_edge) ≤
          (6 : ℝ) * 10 ^ 14 * Real.sqrt M_edge * logM ^ 2 := by
        have hnum : (5 : ℝ) * 180000000 * 620000 ≤ (6 : ℝ) * 10 ^ 14 := by norm_num
        have hnn : 0 ≤ Real.sqrt M_edge * logM ^ 2 := by positivity
        calc 5 * (180000000 * logM) * (620000 * logM * Real.sqrt M_edge)
            = ((5 : ℝ) * 180000000 * 620000) * (Real.sqrt M_edge * logM ^ 2) := by ring
          _ ≤ ((6 : ℝ) * 10 ^ 14) * (Real.sqrt M_edge * logM ^ 2) :=
              mul_le_mul_of_nonneg_right hnum hnn
          _ = (6 : ℝ) * 10 ^ 14 * Real.sqrt M_edge * logM ^ 2 := by ring
      have hmul := mul_le_mul_of_nonneg_right hcoef
        (Real.sqrt_nonneg (2 * (x.1.m : ℝ) + (x.1.n : ℝ)))
      linarith
    · have hcard : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ) ≤ 3 := by
        have : (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card ≤ x.1.n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin x.1.n)
        exact_mod_cast (by omega : (x.1.toDigraph.outBoundary _).card ≤ 3)
      have hsqM : (1 : ℝ) ≤ Real.sqrt M_edge := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
      have hsqN : (1 : ℝ) ≤ Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by
          have h2 : (2 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast hn2
          have hm0 : (0 : ℝ) ≤ (x.1.m : ℝ) := Nat.cast_nonneg _
          linarith)
      have hlog_sq : (1 : ℝ) ≤ logM ^ 2 := by nlinarith
      have hprod : (1 : ℝ) ≤
          Real.sqrt M_edge * logM ^ 2 * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt M_edge * logM ^ 2 := by nlinarith
        nlinarith
      have hnd : 0 ≤ (x.1.n : ℝ) * x.1.δEff := by unfold UnifiedVertexCutData.δEff; positivity
      have h3 : (3 : ℝ) ≤ (6 : ℝ) * 10 ^ 14 * (Real.sqrt M_edge * logM ^ 2 *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ))) := by
        have hnum : (3 : ℝ) ≤ (6 : ℝ) * 10 ^ 14 := by norm_num
        exact hnum.trans (le_mul_of_one_le_right (by positivity) hprod)
      linarith
  exact ⟨hlen, hbal, hB, outBoundary_to_componentSep_655360 hn2 hbi _ hbal hB⟩

/-- **(Genuine `Õ(n + m)` Corollary 2 — Generic Hereditary `L₁` Average Distortion):**
For EVERY `D ≥ 1` with `HasHereditaryL1AvgDistortion Γ D` and
`2 * Real.exp (2065 * D) < (max 4 ((Nat.clog 2 u.n)^2) : ℝ) / 32` (**ZERO `Γ.Connected`,
ZERO `4 ≤ u.n`, ZERO `√(log m)`!**), `tSpectralFarSetsCut` returns a `(3 / 655360)`-balanced
vertex separator of size `O(D · √(max γ_{5/3}(G, π, (deg+1)⁻¹) 1 · (2m + n)) + n · δEff)`. -/
theorem tSpectralFarSetsCut_L1AvgDistortion (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {D : ℝ}, 1 ≤ D → HasHereditaryL1AvgDistortion Γ D →
            2 * Real.exp (2065 * D) < (max 4 ((Nat.clog 2 u.n) ^ 2) : ℝ) / 32 →
            let γ := gammaKappa G π
              (vertexCostCapacities G (fun v => ((deg Γ v : ℝ) + 1)⁻¹) (fun _ => by positivity))
              (5 / 3)
            let B := (3 : ℝ) * 10 ^ 12 * D * Real.sqrt (max γ 1) *
                Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 655360 * min S.card Sᶜ.card ∧
            ((G.outBoundary S).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 655360)) a := by
  refine (tSpectralFarSetsCut a).mono fun x y hacc => ?_
  dsimp only
  intro Γ hbi D hD hL1 hD_cap
  obtain ⟨hlen, _, hcl2⟩ := hacc Γ hbi
  obtain ⟨hbal, hcut2, _⟩ := hcl2 hD hL1 hD_cap
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  set π := unifProbMeasure x.1.n (by omega)
  set γ := gammaKappa x.1.toDigraph π
    (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
      (fun _ => by positivity)) (5 / 3)
  have hB : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ) ≤
      (3 : ℝ) * 10 ^ 12 * D * Real.sqrt (max γ 1) *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) + (x.1.n : ℝ) * x.1.δEff := by
    by_cases hn4 : 4 ≤ x.1.n
    · have hγ_le : x.1.toInvDegCutData.targetGamma
          (UnifiedVertexCutData.toInvDegCutData_valid x.2) ≤ 2 * max γ 1 :=
        (fscTargetGamma_le_two_invDeg x.1 x.2 hn4 hbi).trans
          (mul_le_mul_of_nonneg_left (le_max_left γ 1) (by norm_num))
      have hγ_ub : (1 : ℝ) ≤ 2 * max γ 1 := by linarith [le_max_right γ 1]
      have hlin := fscOutBoundary_linearize x.1.toDigraph (Output.cutSet (n := x.1.n) y)
        (by omega) (by positivity) hγ_ub hγ_le
        (by unfold UnifiedVertexCutData.δEff; positivity) hcut2
      have hsq2 : Real.sqrt (2 * max γ 1) ≤ (3 / 2 : ℝ) * Real.sqrt (max γ 1) := by
        rw [Real.sqrt_mul (by norm_num)]
        have h2 : Real.sqrt 2 ≤ 3 / 2 := by
          calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 3 / 2 := Real.sqrt_sq (by norm_num)
        exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      have hcoef : 5 * (400000000000 * D) * Real.sqrt (2 * max γ 1) ≤
          (3 : ℝ) * 10 ^ 12 * D * Real.sqrt (max γ 1) := by
        have hnum : (5 : ℝ) * 400000000000 * (3 / 2 : ℝ) ≤ (3 : ℝ) * 10 ^ 12 := by norm_num
        calc 5 * (400000000000 * D) * Real.sqrt (2 * max γ 1)
            ≤ 5 * (400000000000 * D) * ((3 / 2 : ℝ) * Real.sqrt (max γ 1)) :=
              mul_le_mul_of_nonneg_left hsq2 (by linarith)
          _ = ((5 : ℝ) * 400000000000 * (3 / 2 : ℝ)) * (D * Real.sqrt (max γ 1)) := by ring
          _ ≤ ((3 : ℝ) * 10 ^ 12) * (D * Real.sqrt (max γ 1)) :=
              mul_le_mul_of_nonneg_right hnum (by positivity)
          _ = (3 : ℝ) * 10 ^ 12 * D * Real.sqrt (max γ 1) := by ring
      have hmul := mul_le_mul_of_nonneg_right hcoef
        (Real.sqrt_nonneg (2 * (x.1.m : ℝ) + (x.1.n : ℝ)))
      linarith
    · have hcard : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ) ≤ 3 := by
        have : (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card ≤ x.1.n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin x.1.n)
        exact_mod_cast (by omega : (x.1.toDigraph.outBoundary _).card ≤ 3)
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (max γ 1) := by
        have h1 : Real.sqrt 1 ≤ Real.sqrt (max γ 1) := Real.sqrt_le_sqrt (le_max_right γ 1)
        rwa [Real.sqrt_one] at h1
      have hsq2 : (1 : ℝ) ≤ Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by
          have h2 : (2 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast hn2
          have hm0 : (0 : ℝ) ≤ (x.1.m : ℝ) := Nat.cast_nonneg _
          linarith)
      have hnd : 0 ≤ (x.1.n : ℝ) * x.1.δEff := by unfold UnifiedVertexCutData.δEff; positivity
      have hprod : (1 : ℝ) ≤
          D * Real.sqrt (max γ 1) * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
        have h1 : (1 : ℝ) ≤ D * Real.sqrt (max γ 1) := by nlinarith
        nlinarith
      have h3 : (3 : ℝ) ≤ (3 : ℝ) * 10 ^ 12 * (D * Real.sqrt (max γ 1) *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ))) := by
        have hnum : (3 : ℝ) ≤ (3 : ℝ) * 10 ^ 12 := by norm_num
        exact hnum.trans (le_mul_of_one_le_right (by positivity) hprod)
      linarith
  exact ⟨hlen, hbal, hB, outBoundary_to_componentSep_655360 hn2 hbi _ hbal hB⟩

/-- **(Genuine `Õ(n + m)` Corollary 3 — Generic Hereditary Line (`ℝ`) Average Distortion):**
Direct specialization of `tSpectralFarSetsCut_L1AvgDistortion` via
`HasHereditaryLineAvgDistortion.toL1`. -/
theorem tSpectralFarSetsCut_lineAvgDistortion (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {D : ℝ}, 1 ≤ D → HasHereditaryLineAvgDistortion Γ D →
            2 * Real.exp (2065 * D) < (max 4 ((Nat.clog 2 u.n) ^ 2) : ℝ) / 32 →
            let γ := gammaKappa G π
              (vertexCostCapacities G (fun v => ((deg Γ v : ℝ) + 1)⁻¹) (fun _ => by positivity))
              (5 / 3)
            let B := (3 : ℝ) * 10 ^ 12 * D * Real.sqrt (max γ 1) *
                Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 655360 * min S.card Sᶜ.card ∧
            ((G.outBoundary S).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 655360)) a :=
  (tSpectralFarSetsCut_L1AvgDistortion a).mono fun _ _ hacc Γ hbi _ hD hline hcap =>
    hacc Γ hbi hD hline.toL1 hcap

/-- **(Genuine `Õ(n + m)` Corollary 4 — Hereditary Line Average Distortion + Spread `Δ₀`):**
When `Γ` has hereditary line average distortion `D ≥ 1` AND hereditary spread `Δ₀ > 0`
(so `γ_{5/3} ≤ 4 D² / Δ₀²` by `gamma_balanced_le_of_lineAvgDistortion`), `tSpectralFarSetsCut`
returns a `(3 / 655360)`-balanced separator of size
`O(D · max (D / Δ₀) 1 · √(2m + n) + n · δEff)` (i.e. `O(D² · √(2m + n) + n · δEff)` for
`Δ₀ = Ω(1)`, ZERO `√(log m)`!). -/
theorem tSpectralFarSetsCut_lineAvgDistortion_spread (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {D Δ₀ : ℝ}, 1 ≤ D → 0 < Δ₀ → HasHereditaryLineAvgDistortion Γ D →
            2 * Real.exp (2065 * D) < (max 4 ((Nat.clog 2 u.n) ^ 2) : ℝ) / 32 →
            (∀ (k : ℕ) (ι : Fin k ↪ Fin u.n) (μ : ProbMeasure k),
              (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
              (Γ.comap ι).Connected →
              let c' : Fin k → ℝ := fun i => ((deg Γ (ι i) : ℝ) + 1)⁻¹ * μ i / π (ι i)
              ∃ ℓ : Fin k → ℝ, (∀ i, 0 ≤ ℓ i) ∧
                (∑ i : Fin k, c' i * (ℓ i) ^ 2 ≤ 1) ∧
                Δ₀ ≤ avgVertexDist (Γ.comap ι) μ ℓ) →
            let B := (6 : ℝ) * 10 ^ 12 * D * max (D / Δ₀) 1 *
                Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 655360 * min S.card Sᶜ.card ∧
            ((G.outBoundary S).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 655360)) a := by
  refine (tSpectralFarSetsCut_lineAvgDistortion a).mono fun x y hacc => ?_
  dsimp only
  intro Γ hbi D Δ₀ hD hΔ₀ hline hcap hspread
  obtain ⟨hlen, hbal, hcut, _⟩ := hacc Γ hbi hD hline hcap
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  set π := unifProbMeasure x.1.n (by omega)
  have hpi2 : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := fun v => by
    unfold π unifProbMeasure; dsimp only
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
  have hγ_le : gammaKappa x.1.toDigraph π
      (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
        (fun _ => by positivity)) (5 / 3) ≤ 4 * D ^ 2 / Δ₀ ^ 2 := by
    refine gamma_balanced_le_of_lineAvgDistortion hbi π hpi2 (fun _ => by positivity)
      hΔ₀ (by linarith) fun k ι μ hμ hconn => ?_
    obtain ⟨ℓ, hℓ, hbud, havg⟩ := hspread k ι μ hμ hconn
    obtain ⟨g, hLip, hspr⟩ := hline k ι μ ℓ hconn hℓ
    exact ⟨ℓ, g, hℓ, hbud, havg, hLip, hspr⟩
  have hmax_le : max (gammaKappa x.1.toDigraph π
      (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
        (fun _ => by positivity)) (5 / 3)) 1 ≤ (2 * max (D / Δ₀) 1) ^ 2 := by
    refine max_le (hγ_le.trans ?_) ?_
    · have h1 : 4 * D ^ 2 / Δ₀ ^ 2 = (2 * (D / Δ₀)) ^ 2 := by ring
      rw [h1]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) 2
    · have : (1 : ℝ) ≤ 2 * max (D / Δ₀) 1 := by linarith [le_max_right (D / Δ₀) 1]
      nlinarith
  have hsq_le : Real.sqrt (max (gammaKappa x.1.toDigraph π
      (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
        (fun _ => by positivity)) (5 / 3)) 1) ≤ 2 * max (D / Δ₀) 1 :=
    (Real.sqrt_le_sqrt hmax_le).trans_eq (Real.sqrt_sq (by linarith [le_max_right (D / Δ₀) 1]))
  have hB : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ) ≤
      (6 : ℝ) * 10 ^ 12 * D * max (D / Δ₀) 1 *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) + (x.1.n : ℝ) * x.1.δEff := by
    have hmul : (3 : ℝ) * 10 ^ 12 * D *
        Real.sqrt (max (gammaKappa x.1.toDigraph π
          (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
            (fun _ => by positivity)) (5 / 3)) 1) *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) ≤
        (6 : ℝ) * 10 ^ 12 * D * max (D / Δ₀) 1 *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ (3 : ℝ) * 10 ^ 12 * D))
        (Real.sqrt_nonneg (2 * (x.1.m : ℝ) + (x.1.n : ℝ)))
      exact h1.trans_eq (by ring)
    exact hcut.trans (add_le_add_left hmul _)
  exact ⟨hlen, hbal, hB, outBoundary_to_componentSep_655360 hn2 hbi _ hbal hB⟩

/-! ## Section 4: Unrestricted Almost-Linear `m^{1 + o(1)}` `tSpectralFarSetsCutAlmostLinear`

Composes:
- **Branch A (`fsAdapterAlmostLinearReg`)**: Giant-component adapter + `fsGiantAlmostLinearReg`
  (calls `farSetsRoundAlmostLinearReg`, covering `|V(H)|, |E(H)| ≤ 2^{√(log n)}` and
  `2 exp(2065 D) < 2^{√(log n)} / 32`),
- **Branch B (`taFlatToRoundCoreReg |> roundCoreRegion_dualLen (a + 2)`)**: Oblivious dual-length
  sign projection on the uniform-capacity graph (`|∂⁺| ≤ O((√(log n) + 1) · ∑ ℓ + n δ)`),
- **Selector (`fscEvalAndFlipCutReg` + `fscPickBetterCutReg`)**: Evaluates balance and flips to
  the smaller of `|∂⁺ S|, |∂⁺ Sᶜ|` in `O(n + m)` time, returning the smaller balanced cut!

Result: **ZERO size cap on `H`, ZERO cap on `D`, ZERO `Γ.Connected`, ZERO `4 ≤ n`, ZERO `√(log m)`**
in `C · size · (logScale)^d · 2^{√(log n) + 2}` Word-RAM time! -/

/-! ### 4.1 Branch A: Almost-Linear Giant-Component Adapter -/

/-- Branch A: giant-component reduction composed with Mode 2 (`fsGiantAlmostLinearFn`). -/
def fsAdapterAlmostLinearFn (taF : TaRoundFlat) : Output :=
  fsAdapterFn fsGiantAlmostLinearFn taF

/-- Compiled `VerifiedRegion` for Branch A (`fsAdapterAlmostLinearFn`). -/
noncomputable def fsAdapterAlmostLinearReg : VerifiedRegion fsAdapterAlmostLinearFn :=
  fsAdapterRegion fsGiantAlmostLinearReg

/-- Almost-linear cost bound for `fsAdapterAlmostLinearReg` on EVERY valid `ta : TaRoundData`. -/
private theorem fsAdapterAlmostLinearReg_cost (ta : TaRoundData) (hta : ta.Valid) :
    fsAdapterAlmostLinearReg.plan.cost ta.toFlat ≤
      2000000 * (ta.n + ta.m + 1) * (Nat.clog 2 ta.R + 1) ^ 2 *
        2 ^ (Nat.sqrt (Nat.clog 2 ta.n) + 2) := by
  set L := Nat.clog 2 ta.R + 1
  set P := 2 ^ (Nat.sqrt (Nat.clog 2 ta.n) + 2)
  have hL1 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have hgiant : ∀ (dC : FarSetsRoundData), dC.Valid →
      dC.n ≤ ta.n → dC.m ≤ ta.m → dC.U = max 40960 (2 * ta.U) →
      fsGiantAlmostLinearReg.plan.cost
        ((dC.n, dC.m, dC.U, dC.kappaNum, dC.kappaDen, dC.ellDen),
         (List.ofFn fun e => (dC.tail e).val, List.ofFn fun e => (dC.head e).val,
          List.ofFn dC.piNum, List.ofFn dC.ellNum)) ≤
        1900000 * (ta.n + ta.m + 1) * L ^ 2 * P := by
    intro dC hdC hn hm hU
    have hc := (fsGiantAlmostLinear_cost_sound dC hdC).1
    have hcl := fscGiant_clog_R_le ta dC hn hm hU
    have hpow : (Nat.clog 2 dC.R + 1) ^ 2 ≤ 9 * L ^ 2 := by
      calc (Nat.clog 2 dC.R + 1) ^ 2 ≤ (3 * L) ^ 2 := Nat.pow_le_pow_left hcl 2
        _ = 9 * L ^ 2 := by rw [Nat.mul_pow]
    have hP_le : 2 ^ (Nat.sqrt (Nat.clog 2 dC.n) + 2) ≤ P :=
      Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_right (Nat.sqrt_le_sqrt (Nat.clog_mono_right 2 hn)) 2)
    have hnm : dC.n + dC.m + 1 ≤ ta.n + ta.m + 1 := by omega
    calc fsGiantAlmostLinearReg.plan.cost _
        ≤ 200050 * (dC.n + dC.m + 1) * (Nat.clog 2 dC.R + 1) ^ 2 *
            2 ^ (Nat.sqrt (Nat.clog 2 dC.n) + 2) := hc
      _ ≤ 200050 * (ta.n + ta.m + 1) * (9 * L ^ 2) * P :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hnm) hpow) hP_le
      _ = 1800450 * (ta.n + ta.m + 1) * L ^ 2 * P := by ring
      _ ≤ 1900000 * (ta.n + ta.m + 1) * L ^ 2 * P :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (by omega : 1800450 ≤ 1900000)))
  have had := fscAdapter_giant_cost_bridge fsGiantAlmostLinearReg ta hta _ hgiant
  set W := (ta.n + ta.m + 1) * L ^ 2 * P
  have hnmW : ta.n + ta.m + 1 ≤ W := by
    dsimp only [W]
    calc ta.n + ta.m + 1 = (ta.n + ta.m + 1) * 1 * 1 := by ring
      _ ≤ (ta.n + ta.m + 1) * L ^ 2 * P :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hL1) hP1
  have h1W : 1 ≤ W := le_trans (by omega) hnmW
  have had' : (fsAdapterRegion fsGiantAlmostLinearReg).plan.cost ta.toFlat ≤
      200 * ta.n + 150 * ta.m + 400 + 1900000 * W := by
    simpa only [W, Nat.mul_assoc] using had
  have h1 : 200 * ta.n + 150 * ta.m + 400 ≤ 1000 * W := by
    have h0 : 200 * ta.n + 150 * ta.m + 400 ≤ 1000 * (ta.n + ta.m + 1) := by omega
    exact h0.trans (Nat.mul_le_mul_left 1000 hnmW)
  have h2 : 1000 * W + 1900000 * W ≤ 2000000 * W := by
    generalize W = w at h1W ⊢; omega
  exact (had'.trans (Nat.add_le_add_right h1 _)).trans
    (h2.trans_eq (by dsimp only [W]; simp only [Nat.mul_assoc]))

/-- Deterministic soundness of Branch A (`fsAdapterAlmostLinearFn`) on ANY valid `ta`
(`ta.kappaReal = 2560 / 3`) and bidirected `Γ` (**ZERO `Γ.Connected`!**). -/
private theorem fsAdapterAlmostLinear_sound (ta : TaRoundData) (hta : ta.Valid)
    (hkap : ta.kappaReal = 2560 / 3)
    {Γ : SimpleGraph (Fin ta.n)} (hbi : IsBidirectedOf ta.toDigraph Γ) :
    let y := fsAdapterAlmostLinearFn ta.toFlat
    let T := Output.cutSet (n := ta.n) y
    y.1 = 1 ∧ y.2.2.1.length = ta.n ∧
    (∀ {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj],
      IsInducedMinorFree H Γ →
      h ≤ 2 ^ Nat.sqrt (Nat.clog 2 ta.n) →
      H.edgeFinset.card ≤ 2 ^ Nat.sqrt (Nat.clog 2 ta.n) →
      3 * ta.n ≤ 655360 * min T.card Tᶜ.card ∧
      ((ta.toDigraph.outBoundary T).card : ℝ) ≤
        180000000 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
          ∑ v : Fin ta.n, ta.ellReal v) ∧
    (∀ {D : ℝ}, 1 ≤ D → HasHereditaryL1AvgDistortion Γ D →
      2 * Real.exp (2065 * D) < ((2 ^ Nat.sqrt (Nat.clog 2 ta.n) : ℕ) : ℝ) / 32 →
      3 * ta.n ≤ 655360 * min T.card Tᶜ.card ∧
      ((ta.toDigraph.outBoundary T).card : ℝ) ≤
        400000000000 * D * ∑ v : Fin ta.n, ta.ellReal v) := by
  classical
  unfold fsAdapterAlmostLinearFn
  have hsum_nn : 0 ≤ ∑ v : Fin ta.n, ta.ellReal v :=
    Finset.sum_nonneg fun v _ => by unfold TaRoundData.ellReal; positivity
  have hfl := fsAdapterFn_flag_len fsGiantAlmostLinearFn ta
  rcases fsAdapter_spec fsGiantAlmostLinearFn ta hta hbi with
    ⟨hf, hlen, hbal, hzero⟩ |
    ⟨dC, hdC, ι, hgiant, hn'_le, _, _, hkapN, hkapD, _, hpiC, _, hellC, hbiC, hconnC, hcase2⟩
  · refine ⟨hf, hlen, ?_, ?_⟩
    · intro h H _ _ _ _
      refine ⟨hbal, ?_⟩
      rw [hzero, Nat.cast_zero]
      have hlog : 0 ≤ Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) :=
        Real.log_nonneg (by
          have : (2 : ℝ) ≤ max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          linarith)
      positivity
    · intro D hD _ _; exact ⟨hbal, by rw [hzero, Nat.cast_zero]; positivity⟩
  · have hgs_all := (fsGiantAlmostLinear_cost_sound dC hdC).2
    unfold FarSetsRoundInput.acceptsAlmostLinear at hgs_all
    dsimp only at hgs_all
    obtain ⟨hlenC, hvalC, hgs⟩ := hgs_all
    obtain ⟨hnoE, hclauses⟩ := hgs hbiC hconnC
    have hπC_eq : dC.toMeasure hdC = unifProbMeasure dC.n (by have := hdC.n_ge_two; omega) := by
      cases h1 : dC.toMeasure hdC with
      | mk w1 p1 s1 =>
        have hw : w1 = (unifProbMeasure dC.n (by have := hdC.n_ge_two; omega)).weight := by
          funext i
          have hi : w1 i = (dC.toMeasure hdC).weight i :=
            congrArg (fun μ : ProbMeasure dC.n => μ.weight i) h1.symm
          rw [hi]; unfold FarSetsRoundData.toMeasure unifProbMeasure; dsimp only
          simp [FarSetsRoundData.piTotal, hpiC]
        cases hw; rfl
    have hdC_kap : dC.kappaReal = 16 * (2560 / 3) := by
      unfold FarSetsRoundData.kappaReal; rw [hkapN, hkapD]; norm_num
    have hf_lipΓ : ∀ u v : Fin ta.n, Γ.Adj u v →
        Real.sqrt (sqDist ta.toEmbedding u v) ≤ (ta.ellReal u + ta.ellReal v) / 2 := by
      intro u v huv
      obtain ⟨e, ht, hh⟩ := hbi.exists_arc u v huv
      have h : Real.sqrt (sqDist ta.toEmbedding (ta.toDigraph.tail e) (ta.toDigraph.head e)) ≤
          (ta.ellReal (ta.toDigraph.tail e) + ta.ellReal (ta.toDigraph.head e)) / 2 := hta.ell_lip e
      rwa [ht, hh] at h
    have hgiantR : 8 * (2560 / 3 : ℝ) * ((ta.n : ℝ) - (dC.n : ℝ)) < (ta.n : ℝ) := by
      have h1 : (20480 : ℝ) * ((ta.n - dC.n : ℕ) : ℝ) < 3 * (ta.n : ℝ) := by exact_mod_cast hgiant
      rw [Nat.cast_sub hn'_le] at h1; linarith
    obtain ⟨f', hf'_cent, hf'_norm, hf'_bnd, hf'_lip⟩ :=
      giantComp_embedding_shift hta.n_ge_two (by have := hdC.n_ge_two; omega) ι
        (by norm_num : (1 : ℝ) ≤ 2560 / 3) hgiantR hta.embed_centred
        hta.embed_norm_lo (fun v => by rw [← hkap]; exact hta.embed_kappa v) hf_lipΓ
    rw [← hπC_eq] at hf'_cent hf'_norm
    rw [← hdC_kap] at hf'_bnd
    have hf'_lipC : ∀ i j : Fin dC.n, (Γ.comap ι).Adj i j →
        Real.sqrt (sqDist f' i j) ≤ (dC.ellReal i + dC.ellReal j) / 2 := fun i j hij => by
      rw [hellC i, hellC j]; linarith [hf'_lip i j hij]
    obtain ⟨hcl1, hcl2⟩ := hclauses hf'_cent hf'_norm hf'_bnd hf'_lipC
    have hsumC_le : (∑ i : Fin dC.n, dC.ellReal i) ≤ 2 * ∑ v : Fin ta.n, ta.ellReal v := by
      calc ∑ i : Fin dC.n, dC.ellReal i
          = ∑ i : Fin dC.n, 2 * ta.ellReal (ι i) := Finset.sum_congr rfl fun i _ => hellC i
        _ = 2 * ∑ i : Fin dC.n, ta.ellReal (ι i) := (Finset.mul_sum _ _ _).symm
        _ = 2 * ∑ v ∈ Finset.univ.image ι, ta.ellReal v := by
            rw [Finset.sum_image (fun i _ j _ h => ι.injective h)]
        _ ≤ 2 * ∑ v : Fin ta.n, ta.ellReal v :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun v _ _ => by unfold TaRoundData.ellReal; positivity)
              (by norm_num)
    have hMcap_ge := (giantComp_clog_sq_bound hta.n_ge_two hn'_le hgiant).2.2.2
    refine ⟨hfl.1, hfl.2, ?_, ?_⟩
    · intro h H _ hfree hh he
      obtain ⟨hA_le, hB_le, hS'⟩ := hcl1 (hfree.comap ι) (hh.trans hMcap_ge) (he.trans hMcap_ge)
      obtain ⟨_, _, hbal, hbnd_le⟩ := hcase2 hlenC hvalC hnoE hA_le hB_le
      have hlog_nn : 0 ≤ Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) :=
        Real.log_nonneg (by
          have : (2 : ℝ) ≤ max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          linarith)
      refine ⟨hbal, ?_⟩
      calc ((ta.toDigraph.outBoundary _).card : ℝ)
          ≤ 218454 * _ := hbnd_le
        _ ≤ 218454 * (288 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
              ∑ i : Fin dC.n, dC.ellReal i) :=
            mul_le_mul_of_nonneg_left hS' (by norm_num)
        _ ≤ 218454 * (288 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
              (2 * ∑ v : Fin ta.n, ta.ellReal v)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsumC_le (by positivity)) (by norm_num)
        _ = 125829504 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
              ∑ v : Fin ta.n, ta.ellReal v := by ring
        _ ≤ 180000000 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
              ∑ v : Fin ta.n, ta.ellReal v :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num) hlog_nn) hsum_nn
    · intro D hD hL1 hD_cap
      have hD_cap' : 2 * Real.exp (2065 * D) <
          ((max 4 (2 ^ (Nat.sqrt (Nat.clog 2 dC.n) + 1)) : ℕ) : ℝ) / 32 := by
        have hleR : ((2 ^ Nat.sqrt (Nat.clog 2 ta.n) : ℕ) : ℝ) ≤
            ((max 4 (2 ^ (Nat.sqrt (Nat.clog 2 dC.n) + 1)) : ℕ) : ℝ) := by
          exact_mod_cast hMcap_ge
        linarith
      obtain ⟨hA_le, hB_le, hS'⟩ :=
        hcl2 hD (inducedSubgraph_hasHereditaryL1AvgDistortion ι hL1) hD_cap'
      obtain ⟨_, _, hbal, hbnd_le⟩ := hcase2 hlenC hvalC hnoE hA_le hB_le
      refine ⟨hbal, ?_⟩
      calc ((ta.toDigraph.outBoundary _).card : ℝ)
          ≤ 218454 * _ := hbnd_le
        _ ≤ 218454 * (596736 * D * ∑ i : Fin dC.n, dC.ellReal i) :=
            mul_le_mul_of_nonneg_left hS' (by norm_num)
        _ ≤ 218454 * (596736 * D * (2 * ∑ v : Fin ta.n, ta.ellReal v)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsumC_le (by positivity)) (by norm_num)
        _ = 260718732288 * D * ∑ v : Fin ta.n, ta.ellReal v := by ring
        _ ≤ 400000000000 * D * ∑ v : Fin ta.n, ta.ellReal v :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num) (by linarith)) hsum_nn

/-! ### 4.2 Branch B Adapter: `TaRoundFlat` → Uniform-Capacity `RoundCoreFlat` -/

/-- Build uniform-capacity `RoundCoreFlat` from `TaRoundFlat` in `O(n + m)` time:
`I.d.U = n * U`, `piNum = 1`, `cVNum = U`, `cENum = 0`, `kapNum = 4 * kapNum`,
`kapDen = 3 * kapDen`, preserving `tail, head, embedPos, embedNeg, deltaNum, deltaDen`. -/
private def taFlatToRoundCoreFn (taF : TaRoundFlat) : RoundCoreFlat :=
  let n := taF.1.1.1; let m := taF.1.1.2.1; let k := taF.1.1.2.2.1
  let U := taF.1.1.2.2.2.1; let eD := taF.1.1.2.2.2.2
  let kN := taF.1.2.2.1; let kD := taF.1.2.2.2.1
  let dN := taF.1.2.2.2.2.1; let dD := taF.1.2.2.2.2.2
  let tailL := taF.2.1; let headL := taF.2.2.1
  let ePos := taF.2.2.2.2.1; let eNeg := taF.2.2.2.2.2
  (((n, m, n * U, k, eD), (4 * kN, 3 * kD, dN, dD)),
   (tailL, headL, List.replicate n 1, List.replicate n U, List.replicate m 0, ePos, eNeg))

private noncomputable def taFlatToRoundCoreReg : VerifiedRegion taFlatToRoundCoreFn :=
  ((verified_moving_action (fun taF : TaRoundFlat => ((taF.1.1.1, (1 : ℕ)), taF)))
    |>.thenDo (fscReplicateReg.first TaRoundFlat)
    |>.thenDo (verified_moving_action (fun z : List ℕ × TaRoundFlat =>
        ((z.2.1.1.1, z.2.1.1.2.2.2.1), (z.1, z.2))))
    |>.thenDo (fscReplicateReg.first (List ℕ × TaRoundFlat))
    |>.thenDo (verified_moving_action (fun z : List ℕ × (List ℕ × TaRoundFlat) =>
        ((z.2.2.1.1.2.1, (0 : ℕ)), (z.2.1, z.1, z.2.2))))
    |>.thenDo (fscReplicateReg.first (List ℕ × List ℕ × TaRoundFlat))
    |>.thenDo (verified_moving_action
        (fun z : List ℕ × (List ℕ × List ℕ × TaRoundFlat) =>
          let taF := z.2.2.2
          let n := taF.1.1.1; let m := taF.1.1.2.1; let k := taF.1.1.2.2.1
          let U := taF.1.1.2.2.2.1; let eD := taF.1.1.2.2.2.2
          let kN := taF.1.2.2.1; let kD := taF.1.2.2.2.1
          let dN := taF.1.2.2.2.2.1; let dD := taF.1.2.2.2.2.2
          ((((n, m, n * U, k, eD), (4 * kN, 3 * kD, dN, dD)),
            (taF.2.1, taF.2.2.1, z.2.1, z.2.2.1, z.1,
              taF.2.2.2.2.1, taF.2.2.2.2.2)) : RoundCoreFlat))))
    |>.congr (fun _ => rfl)

private theorem taFlatToRoundCoreReg_cost (taF : TaRoundFlat) :
    taFlatToRoundCoreReg.plan.cost taF ≤ 6 * taF.1.1.1 + 3 * taF.1.1.2.1 + 20 := by
  dsimp only [taFlatToRoundCoreReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have h1 := fscReplicateReg_cost (taF.1.1.1, 1)
  have h2 := fscReplicateReg_cost (taF.1.1.1, taF.1.1.2.2.2.1)
  have h3 := fscReplicateReg_cost (taF.1.1.2.1, 0)
  omega

/-- Explicit `RoundCoreData` corresponding to `taFlatToRoundCoreFn ta.toFlat`:
definitionally preserves `n`, `m`, `k`, and `toDigraph`! -/
private def taToRoundCoreData (ta : TaRoundData) : RoundCoreData :=
  { d :=
      { n := ta.n, m := ta.m, U := ta.n * ta.U, delta := 1,
        kappaNum := 0, kappaDen := 1,
        tail := ta.tail, head := ta.head,
        piNum := fun _ => 1, cVNum := fun _ => ta.U, cENum := fun _ => 0 },
    k := ta.k, embedDen := ta.embedDen,
    embedPos := ta.embedPos, embedNeg := ta.embedNeg,
    kapNum := 4 * ta.kapNum, kapDen := 3 * ta.kapDen,
    deltaNum := ta.deltaNum, deltaDen := ta.deltaDen }

/-- Mathematical specification of `taFlatToRoundCoreFn` on any valid `ta : TaRoundData`:
`taToRoundCoreData ta` is valid with uniform measure, exact `vertexCapacities`,
`kappaReal = (4 / 3) * ta.kappaReal`, `deltaReal = ta.deltaReal`,
`ta.R ≤ rc.R ≤ 12 * ta.R ^ 2`, and `(2 * ta.ellReal)`-Lipschitz normalized embedding! -/
private theorem taFlatToRoundCore_spec (ta : TaRoundData) (hta : ta.Valid) :
    let rc := taToRoundCoreData ta
    ∃ (hrc : rc.Valid),
      rc.toFlat = taFlatToRoundCoreFn ta.toFlat ∧
      (∀ v : Fin ta.n, (rc.d.toMeasure hrc.d_valid) v = 1 / (ta.n : ℝ)) ∧
      rc.d.toCapacities hrc.d_valid =
        vertexCapacities ta.toDigraph (rc.d.toMeasure hrc.d_valid) ∧
      rc.kappaReal = (4 / 3 : ℝ) * ta.kappaReal ∧
      rc.deltaReal = ta.deltaReal ∧
      ta.R ≤ rc.R ∧ rc.R ≤ 12 * ta.R ^ 2 ∧
      (∀ {Γ : SimpleGraph (Fin ta.n)}, IsBidirectedOf ta.toDigraph Γ →
        ∀ u v : Fin ta.n, Γ.Adj u v →
          Real.sqrt (sqDist (normalizeEmbed (rc.d.toMeasure hrc.d_valid) rc.toEmbedding) u v) ≤
            (2 * ta.ellReal u + 2 * ta.ellReal v) / 2) := by
  have hn2 : 2 ≤ ta.n := hta.n_ge_two
  have hU1 : 1 ≤ ta.U := hta.U_pos
  set rc := taToRoundCoreData ta
  have hU_sq : ta.U ≤ (ta.n * ta.U) ^ 2 := by
    have h1 : ta.U ≤ ta.n * ta.U := Nat.le_mul_of_pos_left ta.U (by omega)
    exact h1.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hdc : rc.d.Valid :=
    { n_ge_two := hn2, U_pos := Nat.mul_pos (by omega) hU1,
      delta_pos := le_rfl, delta_le := by dsimp only [rc, taToRoundCoreData]; nlinarith,
      kappaDen_pos := le_rfl, kappaNum_le := Nat.zero_le _,
      kappaDen_le := by dsimp only [rc, taToRoundCoreData]; nlinarith,
      kappa_ge_one := fun h => absurd rfl h,
      pi_pos := fun _ => le_rfl,
      pi_le := fun _ => by dsimp only [rc, taToRoundCoreData]; nlinarith,
      cV_le := fun _ => hU_sq,
      cE_le := fun _ => Nat.zero_le _,
      arc_finite := fun _ => Or.inl (by dsimp only [rc, taToRoundCoreData]; omega),
      kappa_feasible := fun h => absurd rfl h }
  have hmeas : rc.d.toMeasure hdc = unifProbMeasure ta.n (by omega) := by
    cases h1 : rc.d.toMeasure hdc with
    | mk w1 p1 s1 =>
      have hw : w1 = (unifProbMeasure ta.n (by omega)).weight := by
        funext v
        have hv : w1 v = (rc.d.toMeasure hdc).weight v :=
          congrArg (fun μ : ProbMeasure ta.n => μ.weight v) h1.symm
        rw [hv]; unfold DirectedCutData.toMeasure DirectedSpectralData.toMeasure
          DirectedCutData.toSpectralData unifProbMeasure; dsimp only [rc, taToRoundCoreData]
        simp [DirectedSpectralData.piTotal]
      cases hw; rfl
  have hemb_eq : rc.toEmbedding = ta.toEmbedding := rfl
  have hnorm_lo : (3 / 4 : ℝ) ≤ normSq (rc.d.toMeasure hdc) rc.toEmbedding := by
    rw [hmeas, hemb_eq]; exact hta.embed_norm_lo
  have hnorm_pos : 0 < normSq (rc.d.toMeasure hdc) rc.toEmbedding := by linarith
  have hkap_eq : rc.kappaReal = (4 / 3 : ℝ) * ta.kappaReal := by
    unfold RoundCoreData.kappaReal TaRoundData.kappaReal; dsimp only [rc, taToRoundCoreData]
    push_cast; ring
  have hrc : rc.Valid :=
    { d_valid := hdc, k_pos := hta.k_pos, embedDen_pos := hta.embedDen_pos,
      kapDen_pos := by have := hta.kapDen_pos; dsimp only [rc, taToRoundCoreData]; omega,
      kapDen_le_kapNum := by
        have := hta.kapDen_le_kapNum; dsimp only [rc, taToRoundCoreData]; omega,
      deltaNum_pos := hta.deltaNum_pos, deltaDen_pos := hta.deltaDen_pos,
      centred_int := fun j => by
        change ∑ v : Fin ta.n, (1 : ℤ) * ((ta.embedPos v j : ℤ) - (ta.embedNeg v j : ℤ)) = 0
        simp only [one_mul]
        exact TaRoundData.Valid.centred_int ta hta j,
      nonzero := hnorm_pos,
      balanced := fun v => by
        rw [hkap_eq, div_le_iff₀ hnorm_pos]
        have hbv : vecNormSq (rc.toEmbedding v) ≤ ta.kappaReal := hta.embed_kappa v
        have hkn : 0 ≤ ta.kappaReal := le_trans zero_le_one hta.kappaReal_ge_one
        nlinarith }
  have hflat : rc.toFlat = taFlatToRoundCoreFn ta.toFlat := by
    unfold RoundCoreData.toFlat taFlatToRoundCoreFn TaRoundData.toFlat
    dsimp only [rc, taToRoundCoreData]
    have h1 : List.ofFn (fun _ : Fin ta.n => (1 : ℕ)) = List.replicate ta.n 1 := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    have h2 : List.ofFn (fun _ : Fin ta.n => ta.U) = List.replicate ta.n ta.U := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    have h3 : List.ofFn (fun _ : Fin ta.m => (0 : ℕ)) = List.replicate ta.m 0 := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    rw [h1, h2, h3]; rfl
  have hcap : rc.d.toCapacities hdc = vertexCapacities ta.toDigraph (rc.d.toMeasure hdc) := by
    have hV : (rc.d.toCapacities hdc).cV =
        (vertexCapacities ta.toDigraph (rc.d.toMeasure hdc)).cV := by
      funext v
      unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
        DirectedCutData.toSpectralData vertexCapacities
      rw [hmeas]; dsimp only [rc, taToRoundCoreData, unifProbMeasure]
      rw [if_neg (by omega : ta.U ≠ 0)]
      congr 1
      have hU_ne : (ta.U : ℝ) ≠ 0 := by exact_mod_cast (by omega : ta.U ≠ 0)
      push_cast; field_simp [hU_ne]
    have hE : (rc.d.toCapacities hdc).cE =
        (vertexCapacities ta.toDigraph (rc.d.toMeasure hdc)).cE := by
      funext e
      unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
        DirectedCutData.toSpectralData vertexCapacities
      dsimp only [rc, taToRoundCoreData]; rw [if_pos rfl]
    cases h1 : rc.d.toCapacities hdc
    cases h2 : vertexCapacities ta.toDigraph (rc.d.toMeasure hdc)
    simp only [h1, h2] at hV hE; subst hV; subst hE; rfl
  have hembMax_le : rc.embedMax ≤ ta.U := by
    unfold RoundCoreData.embedMax
    refine Finset.sup_le fun v _ => Finset.sup_le fun j _ =>
      max_le (hta.embedPos_le v j) (hta.embedNeg_le v j)
  have hR_ge : ta.R ≤ rc.R := by
    have hnu : ta.U ≤ ta.n * ta.U := Nat.le_mul_of_pos_left ta.U (by omega)
    change 128 + 2 * (2 + ta.n + ta.m + ta.k + ta.U) ≤
      128 + 2 * (2 + ta.n + ta.m + ta.n * ta.U) + 2 * ta.k + ta.embedDen +
        4 * ta.kapNum + 3 * ta.kapDen + ta.deltaNum + ta.deltaDen + rc.embedMax
    omega
  have hR_le : rc.R ≤ 12 * ta.R ^ 2 := by
    have htaR_ge : 128 ≤ ta.R := by unfold TaRoundData.R; omega
    have hn_le : ta.n ≤ ta.R := by unfold TaRoundData.R; omega
    have hm_le : ta.m ≤ ta.R := by unfold TaRoundData.R; omega
    have hk_le : ta.k ≤ ta.R := by unfold TaRoundData.R; omega
    have hU_le : ta.U ≤ ta.R := by unfold TaRoundData.R; omega
    have hnu : ta.n * ta.U ≤ ta.R ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hn_le hU_le
    have hR_sq : ta.R ≤ ta.R ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) ta.R
    have hR17 : 18 * ta.R + 200 ≤ 10 * ta.R ^ 2 := by nlinarith
    have heD := hta.embedDen_le
    have hkN := hta.kapNum_le
    have hkD := hta.kapDen_le
    have hdN := hta.deltaNum_le
    have hdD := hta.deltaDen_le
    change 128 + 2 * (2 + ta.n + ta.m + ta.n * ta.U) + 2 * ta.k + ta.embedDen +
      4 * ta.kapNum + 3 * ta.kapDen + ta.deltaNum + ta.deltaDen + rc.embedMax ≤ 12 * ta.R ^ 2
    omega
  refine ⟨hrc, hflat, fun v => by rw [hmeas]; rfl, hcap, hkap_eq, rfl, hR_ge, hR_le, ?_⟩
  intro Γ hbi u v huv
  have hsd := sqDist_normalizeEmbed (rc.d.toMeasure hdc) hnorm_pos u v
  have hsq_nn : 0 ≤ sqDist rc.toEmbedding u v := sqDist_nonneg rc.toEmbedding u v
  change Real.sqrt (sqDist (normalizeEmbed (rc.d.toMeasure hdc) rc.toEmbedding) u v) ≤ _
  rw [hsd, Real.sqrt_div hsq_nn]
  have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt (normSq (rc.d.toMeasure hdc) rc.toEmbedding) := by
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (normSq (rc.d.toMeasure hdc) rc.toEmbedding) :=
          Real.sqrt_le_sqrt (by linarith)
  have hlip : Real.sqrt (sqDist rc.toEmbedding u v) ≤
      (ta.ellReal u + ta.ellReal v) / 2 := by
    obtain ⟨e, ht, hh⟩ := hbi.exists_arc u v huv
    have h : Real.sqrt (sqDist ta.toEmbedding (ta.toDigraph.tail e) (ta.toDigraph.head e)) ≤
        (ta.ellReal (ta.toDigraph.tail e) + ta.ellReal (ta.toDigraph.head e)) / 2 := hta.ell_lip e
    change Real.sqrt (sqDist ta.toEmbedding u v) ≤ _
    rwa [ht, hh] at h
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hnorm_pos)]
  have hnn : 0 ≤ (ta.ellReal u + ta.ellReal v) / 2 := by
    unfold TaRoundData.ellReal; positivity
  nlinarith

/-! ### 4.3 `O(n + m)` Balanced-Cut Evaluator, Flipper, and Selector -/

/-- Count vertices in `S = {v < n | cutL.getD v (0,0) = (1,0)}`. -/
private def fscCountSStep (z : ℕ × List (ℕ × ℕ)) (acc v : ℕ) : ℕ :=
  let p := z.2.getD v (0, 0)
  if p.1 = 1 ∧ p.2 = 0 then acc + 1 else acc

private def fscCountSWork (z : (ℕ × List (ℕ × ℕ)) × ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth fscCountSWork := by unfold fscCountSWork; infer_instance

private noncomputable def fscCountSReg :
    VerifiedRegion (fun z : (ℕ × List (ℕ × ℕ)) × ℕ =>
      (z.1, (List.range z.1.1).foldl (fscCountSStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun z : ℕ × List (ℕ × ℕ) => z.1) fscCountSStep,
    fscCountSWork, foldPlan_cost (fun z : ℕ × List (ℕ × ℕ) => z.1) fscCountSStep)

private theorem fscCountS_spec (n : ℕ) (cutL : List (ℕ × ℕ)) :
    (List.range n).foldl (fscCountSStep (n, cutL)) 0 =
      (Finset.univ.filter fun v : Fin n => cutL.getD v.val (0, 0) = (1, 0)).card := by
  have hinv : ∀ k ≤ n, (List.range k).foldl (fscCountSStep (n, cutL)) 0 =
      (Finset.univ.filter fun v : Fin n => v.val < k ∧ cutL.getD v.val (0, 0) = (1, 0)).card := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      unfold fscCountSStep; dsimp only
      by_cases hp : (cutL.getD k (0, 0)).1 = 1 ∧ (cutL.getD k (0, 0)).2 = 0
      · rw [if_pos hp]
        have hpeq : cutL.getD k (0, 0) = (1, 0) := Prod.ext hp.1 hp.2
        have hfilt : (Finset.univ.filter fun v : Fin n =>
            v.val < k + 1 ∧ cutL.getD v.val (0, 0) = (1, 0)) =
            insert ⟨k, by omega⟩ (Finset.univ.filter fun v : Fin n =>
              v.val < k ∧ cutL.getD v.val (0, 0) = (1, 0)) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hv, hcv⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
            · exact Or.inr ⟨hlt, hcv⟩
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | ⟨hlt, hcv⟩)
            · exact ⟨Nat.lt_succ_self k, hpeq⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, hcv⟩
        rw [hfilt, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg hp]
        have hfilt : (Finset.univ.filter fun v : Fin n =>
            v.val < k + 1 ∧ cutL.getD v.val (0, 0) = (1, 0)) =
            (Finset.univ.filter fun v : Fin n =>
              v.val < k ∧ cutL.getD v.val (0, 0) = (1, 0)) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hv, hcv⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
            · exact ⟨hlt, hcv⟩
            · exfalso; apply hp; rw [← heq, hcv]; exact ⟨rfl, rfl⟩
          · rintro ⟨hlt, hcv⟩; exact ⟨Nat.lt_succ_of_lt hlt, hcv⟩
        rw [hfilt]
  have h := hinv n le_rfl
  have hall : (Finset.univ.filter fun v : Fin n => v.val < n ∧ cutL.getD v.val (0, 0) = (1, 0)) =
      Finset.univ.filter fun v : Fin n => cutL.getD v.val (0, 0) = (1, 0) := by ext v; simp
  rwa [hall] at h

/-- Mark out-boundaries of BOTH `S` and `Sᶜ` in a single `m`-step `Countdown`:
state `((rem, e), (tailL, headL, cutL, bndS, bndSc))`. -/
private abbrev FSCBndState :=
  (ℕ × ℕ) × (List ℕ × List ℕ × List (ℕ × ℕ) × List ℕ × List ℕ)

private def fscBndRem (s : FSCBndState) : ℕ := s.1.1
private def fscBndFlag (_s : FSCBndState) : ℕ := 0

private def fscBndStep (s : FSCBndState) : FSCBndState :=
  let rem := s.1.1; let e := s.1.2
  let tailL := s.2.1; let headL := s.2.2.1; let cutL := s.2.2.2.1
  let bndS := s.2.2.2.2.1; let bndSc := s.2.2.2.2.2
  let u := tailL.getD e 0; let v := headL.getD e 0
  let pu := cutL.getD u (0, 0); let pv := cutL.getD v (0, 0)
  let uIn := if pu.1 = 1 ∧ pu.2 = 0 then 1 else 0
  let vIn := if pv.1 = 1 ∧ pv.2 = 0 then 1 else 0
  let bndS' := if uIn = 1 ∧ vIn = 0 then bndS.set v 1 else bndS
  let bndSc' := if uIn = 0 ∧ vIn = 1 then bndSc.set v 1 else bndSc
  ((rem - 1, e + 1), (tailL, headL, cutL, bndS', bndSc'))

private noncomputable def fscBndStepReg : VerifiedRegion fscBndStep :=
  verified_action(fscBndStep)

private noncomputable def fscBndProbe :
    CheckedProbe (Countdown.more fscBndRem fscBndFlag) :=
  compile_checked_probe(Countdown.more fscBndRem fscBndFlag)

private def fscBndBound :
    IterationBound (Kernel.call fscBndStep fscBndStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2 ∧
    SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧
    SizeOK (m + k) s.2.2.2.2.1 ∧ SizeOK (m + k) s.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h12.widen (by omega), h21, h221, h2221,
      h22221.widen (by omega), h22222.widen (by omega)⟩
  step := by
    intro m k s y j ⟨hm, hrem, he, ht, hh, hc, hb1, hb2⟩ hrun
    rcases hrun with ⟨rfl, _⟩
    have hrv := SizeOK.nat_iff.mp hrem
    have hev := SizeOK.nat_iff.mp he
    have h2pow : 2 ≤ 2 ^ (m + k + 1) :=
      (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
    unfold fscBndStep; dsimp only
    refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), ht, hh, hc, ?_, ?_⟩
    · split_ifs <;> first
        | exact fscSizeOK_set (hb1.widen (by omega)) _ 1 (by omega)
        | exact hb1.widen (by omega)
    · split_ifs <;> first
        | exact fscSizeOK_set (hb2.widen (by omega)) _ 1 (by omega)
        | exact hb2.widen (by omega)
  fits := by
    intro m k s _ ⟨_, hrem, he, ht, hh, hc, hb1, hb2⟩
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), he.widen (by omega)⟩,
       SizeOK.pair_iff.mpr ⟨ht.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hh.widen (by omega),
           SizeOK.pair_iff.mpr ⟨hc.widen (by omega),
             SizeOK.pair_iff.mpr ⟨hb1.widen (by omega), hb2.widen (by omega)⟩⟩⟩⟩⟩

private instance : Growth fscBndRem := by unfold fscBndRem; infer_instance

private noncomputable def fscBndLoopReg :
    VerifiedRegion (Countdown.output fscBndRem fscBndFlag fscBndStep) :=
  VerifiedRegion.countdown fscBndRem fscBndFlag fscBndStep fscBndStepReg
    fscBndProbe (fun _ _ => rfl) fscBndBound

private theorem fscBnd_spec {n m : ℕ} (G : FSDigraph n m) (cutL : List (ℕ × ℕ)) :
    let tailL := List.ofFn (fun e : Fin m => (G.tail e).val)
    let headL := List.ofFn (fun e : Fin m => (G.head e).val)
    let S : Finset (Fin n) := Finset.univ.filter fun v => cutL.getD v.val (0, 0) = (1, 0)
    let out := Countdown.output fscBndRem fscBndFlag fscBndStep
      ((m, 0), (tailL, headL, cutL, List.replicate n 0, List.replicate n 0))
    out.2.2.2.2.1.length = n ∧ out.2.2.2.2.2.length = n ∧
    (∀ v : Fin n, out.2.2.2.2.1.getD v.val 0 = if v ∈ G.outBoundary S then 1 else 0) ∧
    (∀ v : Fin n, out.2.2.2.2.2.getD v.val 0 = if v ∈ G.outBoundary Sᶜ then 1 else 0) := by
  set tailL := List.ofFn (fun e : Fin m => (G.tail e).val)
  set headL := List.ofFn (fun e : Fin m => (G.head e).val)
  set S : Finset (Fin n) := Finset.univ.filter fun v => cutL.getD v.val (0, 0) = (1, 0)
  set s0 : FSCBndState := ((m, 0), (tailL, headL, cutL, List.replicate n 0, List.replicate n 0))
  have hinv : ∀ k ≤ m,
      let s := Countdown.run fscBndFlag fscBndStep k s0
      s.1 = (m - k, k) ∧ s.2.1 = tailL ∧ s.2.2.1 = headL ∧ s.2.2.2.1 = cutL ∧
      s.2.2.2.2.1.length = n ∧ s.2.2.2.2.2.length = n ∧
      (∀ v : Fin n, s.2.2.2.2.1.getD v.val 0 =
        if v ∉ S ∧ ∃ e : Fin m, e.val < k ∧ G.tail e ∈ S ∧ G.head e = v then 1 else 0) ∧
      (∀ v : Fin n, s.2.2.2.2.2.getD v.val 0 =
        if v ∈ S ∧ ∃ e : Fin m, e.val < k ∧ G.tail e ∉ S ∧ G.head e = v then 1 else 0) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨by simp [Countdown.run, s0], rfl, rfl, rfl, by simp [Countdown.run, s0],
        by simp [Countdown.run, s0], fun v => ?_, fun v => ?_⟩
      · simp only [Countdown.run, s0, Nat.not_lt_zero, false_and, exists_false,
          and_false, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_replicate]
      · simp only [Countdown.run, s0, Nat.not_lt_zero, false_and, exists_false,
          and_false, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_replicate]
    | succ k ih =>
      intro hk
      obtain ⟨h1, ht, hh, hc, hl1, hl2, hb1, hb2⟩ := ih (by omega)
      have hrun_eq : Countdown.run fscBndFlag fscBndStep (k + 1) s0 =
          fscBndStep (Countdown.run fscBndFlag fscBndStep k s0) :=
        fscCountdown_run_succ fscBndStep k s0
      dsimp only; rw [hrun_eq]
      set s := Countdown.run fscBndFlag fscBndStep k s0
      unfold fscBndStep; rw [h1, ht, hh, hc]; dsimp only
      let ek : Fin m := ⟨k, by omega⟩
      have htk : tailL.getD k 0 = (G.tail ek).val := by
        rw [List.getD_eq_getElem _ _ (by simp [tailL]; omega)]; simp [tailL, ek]
      have hhk : headL.getD k 0 = (G.head ek).val := by
        rw [List.getD_eq_getElem _ _ (by simp [headL]; omega)]; simp [headL, ek]
      rw [htk, hhk]
      have hmem_iff : ∀ w : Fin n,
          ((cutL.getD w.val (0, 0)).1 = 1 ∧ (cutL.getD w.val (0, 0)).2 = 0) ↔ w ∈ S := fun w => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
      refine ⟨Prod.ext (by omega) rfl, rfl, rfl, rfl,
        by split_ifs <;> simp [hl1], by split_ifs <;> simp [hl2], fun v => ?_, fun v => ?_⟩
      · have hu_iff : (if (cutL.getD (G.tail ek).val (0, 0)).1 = 1 ∧
            (cutL.getD (G.tail ek).val (0, 0)).2 = 0 then (1 : ℕ) else 0) = 1 ↔ G.tail ek ∈ S := by
          split_ifs with h
          · exact iff_of_true rfl ((hmem_iff _).mp h)
          · exact iff_of_false (by decide) (mt (hmem_iff _).mpr h)
        have hv_iff : (if (cutL.getD (G.head ek).val (0, 0)).1 = 1 ∧
            (cutL.getD (G.head ek).val (0, 0)).2 = 0 then (1 : ℕ) else 0) = 0 ↔ G.head ek ∉ S := by
          split_ifs with h
          · exact iff_of_false (by decide) (not_not.mpr ((hmem_iff _).mp h))
          · exact iff_of_true rfl (mt (hmem_iff _).mpr h)
        by_cases hcond : G.tail ek ∈ S ∧ G.head ek ∉ S
        · rw [if_pos ⟨hu_iff.mpr hcond.1, hv_iff.mpr hcond.2⟩,
            fscGetD_set _ _ _ v.val (by omega)]
          by_cases hveq : v.val = (G.head ek).val
          · have hhe : G.head ek = v := Fin.ext hveq.symm
            rw [if_pos hveq, if_pos ⟨hhe ▸ hcond.2, ek, Nat.lt_succ_self k, hcond.1, hhe⟩]
          · rw [if_neg hveq, hb1 v]
            refine if_congr ⟨?_, ?_⟩ rfl rfl
            · rintro ⟨hvns, e, he, hte, hhe⟩; exact ⟨hvns, e, Nat.lt_succ_of_lt he, hte, hhe⟩
            · rintro ⟨hvns, e, he, hte, hhe⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | heq
              · exact ⟨hvns, e, hlt, hte, hhe⟩
              · exfalso; apply hveq; have : e = ek := Fin.ext heq; rw [← this, hhe]
        · rw [if_neg (fun h => hcond ⟨hu_iff.mp h.1, hv_iff.mp h.2⟩), hb1 v]
          refine if_congr ⟨?_, ?_⟩ rfl rfl
          · rintro ⟨hvns, e, he, hte, hhe⟩; exact ⟨hvns, e, Nat.lt_succ_of_lt he, hte, hhe⟩
          · rintro ⟨hvns, e, he, hte, hhe⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | heq
            · exact ⟨hvns, e, hlt, hte, hhe⟩
            · exfalso; apply hcond; have : e = ek := Fin.ext heq
              rw [← this]; exact ⟨hte, hhe ▸ hvns⟩
      · have hu_iff : (if (cutL.getD (G.tail ek).val (0, 0)).1 = 1 ∧
            (cutL.getD (G.tail ek).val (0, 0)).2 = 0 then (1 : ℕ) else 0) = 0 ↔ G.tail ek ∉ S := by
          split_ifs with h
          · exact iff_of_false (by decide) (not_not.mpr ((hmem_iff _).mp h))
          · exact iff_of_true rfl (mt (hmem_iff _).mpr h)
        have hv_iff : (if (cutL.getD (G.head ek).val (0, 0)).1 = 1 ∧
            (cutL.getD (G.head ek).val (0, 0)).2 = 0 then (1 : ℕ) else 0) = 1 ↔ G.head ek ∈ S := by
          split_ifs with h
          · exact iff_of_true rfl ((hmem_iff _).mp h)
          · exact iff_of_false (by decide) (mt (hmem_iff _).mpr h)
        by_cases hcond : G.tail ek ∉ S ∧ G.head ek ∈ S
        · rw [if_pos ⟨hu_iff.mpr hcond.1, hv_iff.mpr hcond.2⟩,
            fscGetD_set _ _ _ v.val (by omega)]
          by_cases hveq : v.val = (G.head ek).val
          · have hhe : G.head ek = v := Fin.ext hveq.symm
            rw [if_pos hveq, if_pos ⟨hhe ▸ hcond.2, ek, Nat.lt_succ_self k, hcond.1, hhe⟩]
          · rw [if_neg hveq, hb2 v]
            refine if_congr ⟨?_, ?_⟩ rfl rfl
            · rintro ⟨hvs, e, he, hte, hhe⟩; exact ⟨hvs, e, Nat.lt_succ_of_lt he, hte, hhe⟩
            · rintro ⟨hvs, e, he, hte, hhe⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | heq
              · exact ⟨hvs, e, hlt, hte, hhe⟩
              · exfalso; apply hveq; have : e = ek := Fin.ext heq; rw [← this, hhe]
        · rw [if_neg (fun h => hcond ⟨hu_iff.mp h.1, hv_iff.mp h.2⟩), hb2 v]
          refine if_congr ⟨?_, ?_⟩ rfl rfl
          · rintro ⟨hvs, e, he, hte, hhe⟩; exact ⟨hvs, e, Nat.lt_succ_of_lt he, hte, hhe⟩
          · rintro ⟨hvs, e, he, hte, hhe⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | heq
            · exact ⟨hvs, e, hlt, hte, hhe⟩
            · exfalso; apply hcond; have : e = ek := Fin.ext heq
              rw [← this]; exact ⟨hte, hhe ▸ hvs⟩
  have hfin := hinv m le_rfl
  refine ⟨hfin.2.2.2.2.1, hfin.2.2.2.2.2.1, fun v => ?_, fun v => ?_⟩
  · change (Countdown.run fscBndFlag fscBndStep m s0).2.2.2.2.1.getD v.val 0 = _
    rw [hfin.2.2.2.2.2.2.1 v]
    refine if_congr ?_ rfl rfl
    simp [Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outBoundary, Finset.mem_compl]
  · change (Countdown.run fscBndFlag fscBndStep m s0).2.2.2.2.2.getD v.val 0 = _
    rw [hfin.2.2.2.2.2.2.2 v]
    refine if_congr ?_ rfl rfl
    simp [Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outBoundary, Finset.mem_compl]

/-- Sum both `bndS` and `bndSc` in one `n`-step `foldPlan`. -/
private def fscSumBndStep (z : ℕ × List ℕ × List ℕ) (acc : ℕ × ℕ) (v : ℕ) : ℕ × ℕ :=
  (acc.1 + z.2.1.getD v 0, acc.2 + z.2.2.getD v 0)

private def fscSumBndWork (z : (ℕ × List ℕ × List ℕ) × (ℕ × ℕ)) : ℕ := 4 * z.1.1 + 3
private instance : Growth fscSumBndWork := by unfold fscSumBndWork; infer_instance

private noncomputable def fscSumBndReg :
    VerifiedRegion (fun z : (ℕ × List ℕ × List ℕ) × (ℕ × ℕ) =>
      (z.1, (List.range z.1.1).foldl (fscSumBndStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun z : ℕ × List ℕ × List ℕ => z.1) fscSumBndStep,
    fscSumBndWork, foldPlan_cost (fun z : ℕ × List ℕ × List ℕ => z.1) fscSumBndStep)

private theorem fscSumBnd_spec (n : ℕ) (aL bL : List ℕ) (A B : Finset (Fin n))
    (ha : ∀ v : Fin n, aL.getD v.val 0 = if v ∈ A then 1 else 0)
    (hb : ∀ v : Fin n, bL.getD v.val 0 = if v ∈ B then 1 else 0) :
    let res := (List.range n).foldl (fscSumBndStep (n, aL, bL)) (0, 0)
    res.1 = A.card ∧ res.2 = B.card := by
  have hinv : ∀ k ≤ n,
      let r := (List.range k).foldl (fscSumBndStep (n, aL, bL)) (0, 0)
      r.1 = (Finset.univ.filter fun v : Fin n => v.val < k ∧ v ∈ A).card ∧
      r.2 = (Finset.univ.filter fun v : Fin n => v.val < k ∧ v ∈ B).card := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold fscSumBndStep; dsimp only
      have hstep : ∀ (L : List ℕ) (X : Finset (Fin n))
          (hX : ∀ v : Fin n, L.getD v.val 0 = if v ∈ X then 1 else 0) (acc : ℕ),
          acc = (Finset.univ.filter fun v : Fin n => v.val < k ∧ v ∈ X).card →
          acc + L.getD k 0 = (Finset.univ.filter fun v : Fin n => v.val < k + 1 ∧ v ∈ X).card := by
        intro L X hX acc hacc
        have hLk := hX ⟨k, by omega⟩; dsimp only at hLk
        rw [hLk, hacc]
        by_cases hkX : (⟨k, by omega⟩ : Fin n) ∈ X
        · rw [if_pos hkX]
          have hfilt : (Finset.univ.filter fun v : Fin n => v.val < k + 1 ∧ v ∈ X) =
              insert ⟨k, by omega⟩ (Finset.univ.filter fun v : Fin n => v.val < k ∧ v ∈ X) := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hv, hvX⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
              · exact Or.inr ⟨hlt, hvX⟩
              · exact Or.inl (Fin.ext heq)
            · rintro (rfl | ⟨hlt, hvX⟩)
              · exact ⟨Nat.lt_succ_self k, hkX⟩
              · exact ⟨Nat.lt_succ_of_lt hlt, hvX⟩
          rw [hfilt, Finset.card_insert_of_notMem (by simp)]
        · rw [if_neg hkX, Nat.add_zero]
          congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hvX⟩; exact ⟨Nat.lt_succ_of_lt hlt, hvX⟩
          · rintro ⟨hv, hvX⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
            · exact ⟨hlt, hvX⟩
            · exfalso; apply hkX; exact (Fin.ext heq : v = ⟨k, by omega⟩) ▸ hvX
      exact ⟨hstep aL A ha _ h1, hstep bL B hb _ h2⟩
  have hfin := hinv n le_rfl
  have hall : ∀ X : Finset (Fin n),
      (Finset.univ.filter fun v : Fin n => v.val < n ∧ v ∈ X) = X := fun X => by
    ext v; simp
  simpa only [hall] using hfin

/-- Flip `cutL` to its complement `Sᶜ` if `flag = 1`, else copy `cutL` (length `n`). -/
private def fscFlipCutWord (z : (ℕ × ℕ) × List (ℕ × ℕ)) (v : ℕ) : ℕ × ℕ :=
  let p := z.2.getD v (0, 0)
  if z.1.2 = 1 then (if p.1 = 1 ∧ p.2 = 0 then (0, 1) else (1, 0))
  else (if p.1 = 1 ∧ p.2 = 0 then (1, 0) else (0, 1))

private def fscFlipCutWork (z : (ℕ × ℕ) × List (ℕ × ℕ)) : ℕ := 3 * z.1.1 + 4
private instance : Growth fscFlipCutWork := by unfold fscFlipCutWork; infer_instance

private noncomputable def fscFlipCutReg :
    VerifiedRegion (fun z : (ℕ × ℕ) × List (ℕ × ℕ) =>
      (z, (List.range z.1.1).map (fscFlipCutWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : (ℕ × ℕ) × List (ℕ × ℕ) => z.1.1) fscFlipCutWord,
    fscFlipCutWork, fill_cost (fun z : (ℕ × ℕ) × List (ℕ × ℕ) => z.1.1) fscFlipCutWord)

/-- Input to `fscEvalAndFlipCutFn`: `((n, m), (tailL, headL), y)`.
Output: `((balOk, bndBest), cutOut)` where `balOk = 1` iff `y` is valid and
`(9 / 671088640)`-balanced,
`bndBest = min(|∂⁺ S|, |∂⁺ Sᶜ|)`, and `cutOut` realizes `|∂⁺ cutOut| = bndBest` with length `n`! -/
private abbrev FSCEvalIn := (ℕ × ℕ) × (List ℕ × List ℕ) × Output
private abbrev FSCEvalOut := (ℕ × ℕ) × List (ℕ × ℕ)

private def fscEvalStage1Fn (z : FSCEvalIn) :
    ((ℕ × ℕ × ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × List ℕ × List ℕ) :=
  let n := z.1.1; let m := z.1.2
  let tailL := z.2.1.1; let headL := z.2.1.2
  let y := z.2.2; let cutL := y.2.2.1
  let sCard := (List.range n).foldl (fscCountSStep (n, cutL)) 0
  let balOk := if y.1 = 1 ∧ cutL.length = n ∧
      9 * n ≤ 671088640 * fsMin sCard (n - sCard) then 1 else 0
  let rBnd := Countdown.output fscBndRem fscBndFlag fscBndStep
    ((m, 0), (tailL, headL, cutL, List.replicate n 0, List.replicate n 0))
  (((n, balOk, sCard), rBnd.2.2.2.1), ((n, m), rBnd.2.2.2.2.1, rBnd.2.2.2.2.2))

private noncomputable def fscEvalStage1Reg : VerifiedRegion fscEvalStage1Fn :=
  ((verified_moving_action (fun z : FSCEvalIn =>
      (((z.1.1, z.2.2.2.2.1), (0 : ℕ)), ((z.1.2, z.2.2.1), (z.2.1.1, z.2.1.2)))))
    |>.thenDo (fscCountSReg.first ((ℕ × ℕ) × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
        (fun w : ((ℕ × List (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × (List ℕ × List ℕ)) =>
          ((w.1.1.1, (0 : ℕ)), ((w.1.1.1, w.2.1.1, w.2.1.2, w.1.2), (w.2.2.1, w.2.2.2, w.1.1.2)))))
    |>.thenDo (fscReplicateReg.first ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List (ℕ × ℕ))))
    |>.thenDo (verified_moving_action
        (fun w : List ℕ × ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List (ℕ × ℕ))) =>
          ((w.2.1.1, (0 : ℕ)), (w.2.1, (w.2.2.1, w.2.2.2.1, w.2.2.2.2, w.1)))))
    |>.thenDo (fscReplicateReg.first ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List (ℕ × ℕ) × List ℕ)))
    |>.thenDo (verified_moving_action
        (fun w : List ℕ × ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List (ℕ × ℕ) × List ℕ)) =>
          ((((w.2.1.2.1, (0 : ℕ)), (w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2, w.1)) :
              FSCBndState), w.2.1)))
    |>.thenDo (fscBndLoopReg.first (ℕ × ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun w : FSCBndState × (ℕ × ℕ × ℕ × ℕ) =>
        let n := w.2.1; let m := w.2.2.1; let yFlag := w.2.2.2.1; let sCard := w.2.2.2.2
        let cutL := w.1.2.2.2.1
        let balOk := if yFlag = 1 ∧ cutL.length = n ∧
            9 * n ≤ 671088640 * fsMin sCard (n - sCard) then 1 else 0
        (((n, balOk, sCard), cutL), ((n, m), w.1.2.2.2.2.1, w.1.2.2.2.2.2)))))
    |>.congr (fun z => by
      unfold fscEvalStage1Fn; dsimp only
      have hcut_pres : ∀ k (s : FSCBndState),
          (Countdown.run fscBndFlag fscBndStep k s).2.2.2.1 = s.2.2.2.1 := by
        intro k; induction k with
        | zero => intro s; rfl
        | succ k ih =>
          intro s; change (Countdown.run fscBndFlag fscBndStep k (fscBndStep s)).2.2.2.1 = _
          exact (ih (fscBndStep s)).trans rfl
      have hcp : (Countdown.output fscBndRem fscBndFlag fscBndStep
          ((z.1.2, 0), (z.2.1.1, z.2.1.2, z.2.2.2.2.1,
            List.replicate z.1.1 0, List.replicate z.1.1 0))).2.2.2.1 = z.2.2.2.2.1 :=
        hcut_pres z.1.2 _
      change (((z.1.1, _, _), _), _) = _
      rw [hcp])

private theorem fscEvalStage1Reg_cost (z : FSCEvalIn) :
    fscEvalStage1Reg.plan.cost z ≤ 12 * z.1.1 + 9 * z.1.2 + 30 := by
  dsimp only [fscEvalStage1Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have h1 := fscReplicateReg_cost (z.1.1, 0)
  have h2 := fscCountdown_charge_const_one fscBndFlag fscBndStep (fun _ => 1)
    (fun _ => le_rfl) z.1.2
    ((z.1.2, 0), (z.2.1.1, z.2.1.2, z.2.2.2.2.1, List.replicate z.1.1 0, List.replicate z.1.1 0))
  change (((((((1 + fscCountSWork ((z.1.1, z.2.2.2.2.1), 0)) + 1) +
    fscReplicateReg.plan.cost (z.1.1, 0)) + 1) +
    fscReplicateReg.plan.cost (z.1.1, 0)) + 1) +
    Countdown.charge fscBndFlag fscBndStep (fun _ => 1) z.1.2 _) + 1 ≤ _
  dsimp only [fscCountSWork]; omega

private def fscEvalAndFlipCutFn (z : FSCEvalIn) : FSCEvalOut :=
  let s1 := fscEvalStage1Fn z
  let n := s1.1.1.1; let balOk := s1.1.1.2.1; let cutL := s1.1.2
  let sums := (List.range n).foldl (fscSumBndStep (n, s1.2.2.1, s1.2.2.2)) (0, 0)
  let flipFlag := if sums.2 < sums.1 then 1 else 0
  let bndBest := if sums.2 < sums.1 then sums.2 else sums.1
  let cutOut := (List.range n).map (fscFlipCutWord ((n, flipFlag), cutL))
  ((balOk, bndBest), cutOut)

private noncomputable def fscEvalAndFlipCutReg : VerifiedRegion fscEvalAndFlipCutFn :=
  (fscEvalStage1Reg
    |>.thenDo (verified_moving_action
        (fun s1 : ((ℕ × ℕ × ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × List ℕ × List ℕ) =>
          (((s1.1.1.1, s1.2.2.1, s1.2.2.2), ((0 : ℕ), (0 : ℕ))),
            (s1.1.1.1, s1.1.1.2.1, s1.1.2))))
    |>.thenDo (fscSumBndReg.first (ℕ × ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
        (fun w : ((ℕ × List ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × List (ℕ × ℕ)) =>
          let sums := w.1.2; let n := w.2.1; let balOk := w.2.2.1; let cutL := w.2.2.2
          let flipFlag := if sums.2 < sums.1 then 1 else 0
          let bndBest := if sums.2 < sums.1 then sums.2 else sums.1
          (((n, flipFlag), cutL), (balOk, bndBest))))
    |>.thenDo (fscFlipCutReg.first (ℕ × ℕ))
    |>.thenDo (verified_moving_action
        (fun w : (((ℕ × ℕ) × List (ℕ × ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          ((w.2, w.1.2) : FSCEvalOut))))
    |>.congr (fun _ => rfl)

private theorem fscEvalAndFlipCutReg_cost (z : FSCEvalIn) :
    fscEvalAndFlipCutReg.plan.cost z ≤ 20 * z.1.1 + 9 * z.1.2 + 50 := by
  dsimp only [fscEvalAndFlipCutReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have h1 := fscEvalStage1Reg_cost z
  have hn_eq : (fscEvalStage1Fn z).1.1.1 = z.1.1 := rfl
  change ((((fscEvalStage1Reg.plan.cost z + 1) +
    fscSumBndWork (((fscEvalStage1Fn z).1.1.1, _, _), (0, 0))) + 1) +
    fscFlipCutWork (((fscEvalStage1Fn z).1.1.1, _), _)) + 1 ≤ _
  dsimp only [fscSumBndWork, fscFlipCutWork]; rw [hn_eq]; omega

/-- Exact specification of `fscEvalAndFlipCutFn` on `(G, y)`. -/
private theorem fscEvalAndFlipCut_spec {n m : ℕ} (G : FSDigraph n m) (y : Output) :
    let tailL := List.ofFn (fun e : Fin m => (G.tail e).val)
    let headL := List.ofFn (fun e : Fin m => (G.head e).val)
    let res := fscEvalAndFlipCutFn ((n, m), (tailL, headL), y)
    let S := Output.cutSet (n := n) y
    let T := Output.cutSet (n := n) ((1, 1, res.2, []) : Output)
    res.2.length = n ∧
    (res.1.1 = 1 ↔ y.1 = 1 ∧ y.2.2.1.length = n ∧ 9 * n ≤ 671088640 * min S.card Sᶜ.card) ∧
    min T.card Tᶜ.card = min S.card Sᶜ.card ∧
    res.1.2 = min (G.outBoundary S).card (G.outBoundary Sᶜ).card ∧
    (G.outBoundary T).card = res.1.2 := by
  set tailL := List.ofFn (fun e : Fin m => (G.tail e).val)
  set headL := List.ofFn (fun e : Fin m => (G.head e).val)
  set S := Output.cutSet (n := n) y
  have hcnt : (List.range n).foldl (fscCountSStep (n, y.2.2.1)) 0 = S.card :=
    fscCountS_spec n y.2.2.1
  have hSc : Sᶜ.card = n - S.card := by
    have := Finset.card_compl S; rw [Fintype.card_fin] at this; exact this
  have hmin_eq : fsMin S.card (n - S.card) = min S.card Sᶜ.card := by
    rw [hSc]; unfold fsMin; split_ifs <;> omega
  have hbnd := fscBnd_spec G y.2.2.1
  set rBnd := Countdown.output fscBndRem fscBndFlag fscBndStep
    ((m, 0), (tailL, headL, y.2.2.1, List.replicate n 0, List.replicate n 0))
  have hcut_eq : rBnd.2.2.2.1 = y.2.2.1 := by
    have hinv : ∀ k (s : FSCBndState),
        (Countdown.run fscBndFlag fscBndStep k s).2.2.2.1 = s.2.2.2.1 := by
      intro k; induction k with
      | zero => intro s; rfl
      | succ k ih =>
        intro s; change (Countdown.run fscBndFlag fscBndStep k (fscBndStep s)).2.2.2.1 = _
        exact (ih (fscBndStep s)).trans rfl
    exact hinv m _
  have hsums := fscSumBnd_spec n rBnd.2.2.2.2.1 rBnd.2.2.2.2.2
    (G.outBoundary S) (G.outBoundary Sᶜ) hbnd.2.2.1 hbnd.2.2.2
  set sums := (List.range n).foldl (fscSumBndStep (n, rBnd.2.2.2.2.1, rBnd.2.2.2.2.2)) (0, 0)
  have hsum1 : sums.1 = (G.outBoundary S).card := hsums.1
  have hsum2 : sums.2 = (G.outBoundary Sᶜ).card := hsums.2
  have hres_len : (fscEvalAndFlipCutFn ((n, m), (tailL, headL), y)).2.length = n := by
    unfold fscEvalAndFlipCutFn fscEvalStage1Fn; simp
  have hbal_iff : (fscEvalAndFlipCutFn ((n, m), (tailL, headL), y)).1.1 = 1 ↔
      y.1 = 1 ∧ y.2.2.1.length = n ∧ 9 * n ≤ 671088640 * min S.card Sᶜ.card := by
    unfold fscEvalAndFlipCutFn fscEvalStage1Fn; dsimp only
    rw [hcnt, hmin_eq]; split_ifs with h <;> simp [h]
  have hbnd_eq : (fscEvalAndFlipCutFn ((n, m), (tailL, headL), y)).1.2 =
      min (G.outBoundary S).card (G.outBoundary Sᶜ).card := by
    unfold fscEvalAndFlipCutFn fscEvalStage1Fn; dsimp only
    change (if sums.2 < sums.1 then sums.2 else sums.1) = _
    rw [hsum1, hsum2]; split_ifs <;> omega
  have hT_eq : Output.cutSet (n := n)
      ((1, 1, (fscEvalAndFlipCutFn ((n, m), (tailL, headL), y)).2, []) : Output) =
      if (G.outBoundary Sᶜ).card < (G.outBoundary S).card then Sᶜ else S := by
    ext v
    unfold Output.cutSet fscEvalAndFlipCutFn fscEvalStage1Fn; dsimp only
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [fscGetD_map_range _ _ _ v.isLt]
    unfold fscFlipCutWord; dsimp only
    rw [hcut_eq]
    change ((if (if sums.2 < sums.1 then (1 : ℕ) else 0) = 1 then
        if (y.2.2.1.getD v.val (0, 0)).1 = 1 ∧ (y.2.2.1.getD v.val (0, 0)).2 = 0
        then (0, 1) else (1, 0)
      else if (y.2.2.1.getD v.val (0, 0)).1 = 1 ∧ (y.2.2.1.getD v.val (0, 0)).2 = 0
        then (1, 0) else (0, 1)) =
      (1, 0)) ↔ _
    rw [hsum1, hsum2]
    have hmemS : ((y.2.2.1.getD v.val (0, 0)).1 = 1 ∧
        (y.2.2.1.getD v.val (0, 0)).2 = 0) ↔ v ∈ S := by
      simp [S, Output.cutSet, Prod.ext_iff]
    split_ifs with hlt h1 h2 <;> simp_all
  refine ⟨hres_len, hbal_iff, ?_, hbnd_eq, ?_⟩
  · rw [hT_eq]
    split_ifs
    · rw [compl_compl, Nat.min_comm]
    · rfl
  · rw [hT_eq, hbnd_eq]
    split_ifs with hlt <;> omega

/-- Aliasing-free cut selector via `fillRows`: picks `cutA[i]` if `pickA = 1`, else `cutB[i]`. -/
private def fscPickCutWord (z : (ℕ × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ))) (i : ℕ) : ℕ × ℕ :=
  if z.1.2 = 1 then z.2.1.getD i (0, 0) else z.2.2.getD i (0, 0)

private def fscPickCutWork (z : (ℕ × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ))) : ℕ := 3 * z.1.1 + 4
private instance : Growth fscPickCutWork := by unfold fscPickCutWork; infer_instance

private noncomputable def fscPickCutReg :
    VerifiedRegion (fun z : (ℕ × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      (z, (List.range z.1.1).map (fscPickCutWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : (ℕ × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ)) => z.1.1)
      fscPickCutWord,
    fscPickCutWork,
    fill_cost (fun z : (ℕ × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ)) => z.1.1) fscPickCutWord)

private theorem fscPickCut_eq (n pickA : ℕ) (cutA cutB : List (ℕ × ℕ))
    (hA : cutA.length = n) (hB : cutB.length = n) :
    (List.range n).map (fscPickCutWord ((n, pickA), (cutA, cutB))) =
      if pickA = 1 then cutA else cutB := by
  by_cases hp : pickA = 1
  · rw [if_pos hp]
    apply List.ext_getElem (by simp [hA])
    intro i hi _; rw [List.getElem_map, List.getElem_range]
    unfold fscPickCutWord; dsimp only; rw [if_pos hp]
    exact List.getD_eq_getElem _ _ (by simp at hi; omega)
  · rw [if_neg hp]
    apply List.ext_getElem (by simp [hB])
    intro i hi _; rw [List.getElem_map, List.getElem_range]
    unfold fscPickCutWord; dsimp only; rw [if_neg hp]
    exact List.getD_eq_getElem _ _ (by simp at hi; omega)

/-- Combined Stage 3 almost-linear runner: runs Branch A (`fsAdapterAlmostLinearFn`) AND
Branch B (`taFlatToRoundCoreFn |> baseRun`), evaluates & flips both via `fscEvalAndFlipCutFn`,
and returns the smaller `(9 / 671088640)`-balanced cut! -/
private def fsALCombinedFn (baseRun : RoundCoreFlat × List ℕ → Output)
    (p : TaRoundFlat × List ℕ) : Output :=
  let taF := p.1; let xs := p.2
  let n := taF.1.1.1; let m := taF.1.1.2.1
  let tailL := taF.2.1; let headL := taF.2.2.1
  let yA := fsAdapterAlmostLinearFn taF
  let yB := baseRun (taFlatToRoundCoreFn taF, xs)
  let eA := fscEvalAndFlipCutFn ((n, m), (tailL, headL), yA)
  let eB := fscEvalAndFlipCutFn ((n, m), (tailL, headL), yB)
  let cutOut :=
    if eA.1.1 = 1 ∧ (eB.1.1 = 0 ∨ eA.1.2 ≤ eB.1.2) then eA.2 else eB.2
  (1, 1, cutOut, [])

private def fscEmptyPairWord (_n _i : ℕ) : ℕ × ℕ := (0, 0)
private def fscEmptyPairWork (n : ℕ) : ℕ := 3 * n + 4
private instance : Growth fscEmptyPairWork := by unfold fscEmptyPairWork; infer_instance

private noncomputable def fscEmptyPairReg :
    VerifiedRegion (fun n : ℕ => (n, (List.range n).map (fscEmptyPairWord n))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) fscEmptyPairWord,
    fscEmptyPairWork, fill_cost (fun n : ℕ => n) fscEmptyPairWord)

/-- Stage 4.3a: Duplicate `(tailL, headL)` into 3 independent copies so Branch A, Branch B,
Eval A, and Eval B each own disjoint live arrays (zero aliasing, `O(m)` time). -/
private abbrev FSCALDupOut :=
  TaRoundFlat × TaRoundFlat × ((ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ)) × List ℕ

private def fscALDupFn (p : TaRoundFlat × List ℕ) : FSCALDupOut :=
  let taF := p.1; let xs := p.2
  let tailL := taF.2.1; let headL := taF.2.2.1
  let taA : TaRoundFlat := (taF.1, (tailL, headL, taF.2.2.2.1, [], []))
  let taB : TaRoundFlat := (taF.1, (tailL, headL, [], taF.2.2.2.2.1, taF.2.2.2.2.2))
  (taA, taB, ((taF.1.1.1, taF.1.1.2.1), (tailL, headL), (tailL, headL)), xs)

private noncomputable def fscALDupReg : VerifiedRegion fscALDupFn :=
  let T1 := TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ
  let rDup1 : VerifiedRegion (fun p : TaRoundFlat × List ℕ =>
      let taF := p.1
      ((taF.2.1, taF.2.1, taF.2.1, taF.2.1),
        (taF.1, taF.2.2.1, taF.2.2.2.1, taF.2.2.2.2.1, taF.2.2.2.2.2, p.2))) :=
    ((verified_moving_action (fun p : TaRoundFlat × List ℕ =>
        (p.1.2.1, ((p.1.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2.1, p.1.2.2.2.2.2, p.2) : T1))))
      |>.thenDo (fscCopyKeepReg.first T1)
      |>.thenDo (verified_moving_action (fun z : (List ℕ × List ℕ) × T1 => (z.1.1, (z.1.2, z.2))))
      |>.thenDo (fscCopyKeepReg.first (List ℕ × T1))
      |>.thenDo (verified_moving_action (fun z : (List ℕ × List ℕ) × (List ℕ × T1) =>
          (z.1.1, (z.1.2, z.2.1, z.2.2))))
      |>.thenDo (fscCopyKeepReg.first (List ℕ × List ℕ × T1))
      |>.thenDo (verified_moving_action (fun z : (List ℕ × List ℕ) × (List ℕ × List ℕ × T1) =>
          ((z.1.1, z.1.2, z.2.1, z.2.2.1), z.2.2.2))))
      |>.congr (fun p => by dsimp only; rw [fscCopy_eq p.1.2.1])
  let T2 := (List ℕ × List ℕ × List ℕ × List ℕ) × TaRoundMeta × List ℕ × List ℕ × List ℕ × List ℕ
  let rDup2 : VerifiedRegion (fun q : (List ℕ × List ℕ × List ℕ × List ℕ) × T1 =>
      let headL := q.2.2.1
      ((headL, headL, headL, headL),
        ((q.1, q.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2) : T2))) :=
    ((verified_moving_action (fun q : (List ℕ × List ℕ × List ℕ × List ℕ) × T1 =>
        (q.2.2.1, ((q.1, q.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2) : T2))))
      |>.thenDo (fscCopyKeepReg.first T2)
      |>.thenDo (verified_moving_action (fun z : (List ℕ × List ℕ) × T2 => (z.1.1, (z.1.2, z.2))))
      |>.thenDo (fscCopyKeepReg.first (List ℕ × T2))
      |>.thenDo (verified_moving_action (fun z : (List ℕ × List ℕ) × (List ℕ × T2) =>
          (z.1.1, (z.1.2, z.2.1, z.2.2))))
      |>.thenDo (fscCopyKeepReg.first (List ℕ × List ℕ × T2))
      |>.thenDo (verified_moving_action (fun z : (List ℕ × List ℕ) × (List ℕ × List ℕ × T2) =>
          ((z.1.1, z.1.2, z.2.1, z.2.2.1), z.2.2.2))))
      |>.congr (fun q => by dsimp only; rw [fscCopy_eq q.2.2.1])
  let T3 := (List ℕ × List ℕ × List ℕ × List ℕ) × T2
  let rEmpty : VerifiedRegion (fun q : T3 =>
      let hs := q.1; let ts := q.2.1; let hdr := q.2.2.1
      let ellL := q.2.2.2.1; let eP := q.2.2.2.2.1; let eN := q.2.2.2.2.2.1; let xs := q.2.2.2.2.2.2
      ((((hdr, (ts.1, hs.1, ellL, [], [])) : TaRoundFlat),
        ((hdr, (ts.2.1, hs.2.1, [], eP, eN)) : TaRoundFlat),
        ((hdr.1.1, hdr.1.2.1), (ts.2.2.1, hs.2.2.1), (ts.2.2.2, hs.2.2.2)), xs) : FSCALDupOut)) :=
    ((verified_moving_action (fun q : T3 => (((0 : ℕ), (0 : ℕ)), q)))
      |>.thenDo (fscReplicateReg.first T3)
      |>.thenDo (verified_moving_action (fun z : List ℕ × T3 => (((0 : ℕ), (0 : ℕ)), z)))
      |>.thenDo (fscReplicateReg.first (List ℕ × T3))
      |>.thenDo (verified_moving_action (fun z : List ℕ × List ℕ × T3 => (((0 : ℕ), (0 : ℕ)), z)))
      |>.thenDo (fscReplicateReg.first (List ℕ × List ℕ × T3))
      |>.thenDo (verified_moving_action (fun z : List ℕ × List ℕ × List ℕ × T3 =>
          let e3 := z.1; let e2 := z.2.1; let e1 := z.2.2.1; let q := z.2.2.2
          let hs := q.1; let ts := q.2.1; let hdr := q.2.2.1
          let ellL := q.2.2.2.1; let eP := q.2.2.2.2.1
          let eN := q.2.2.2.2.2.1; let xs := q.2.2.2.2.2.2
          ((((hdr, (ts.1, hs.1, ellL, e1, e2)) : TaRoundFlat),
            ((hdr, (ts.2.1, hs.2.1, e3, eP, eN)) : TaRoundFlat),
            ((hdr.1.1, hdr.1.2.1), (ts.2.2.1, hs.2.2.1), (ts.2.2.2, hs.2.2.2)), xs) :
            FSCALDupOut))))
      |>.congr (fun _ => rfl)
  (rDup1 |>.thenDo rDup2 |>.thenDo rEmpty).congr (fun _ => rfl)

private theorem fscALDupReg_cost (p : TaRoundFlat × List ℕ) :
    fscALDupReg.plan.cost p ≤ 9 * p.1.2.1.length + 9 * p.1.2.2.1.length + 60 := by
  dsimp only [fscALDupReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hr := fscReplicateReg_cost (0, 0)
  change (((((((1 + (3 * p.1.2.1.length + 4)) + 1) + (3 * p.1.2.1.length + 4)) + 1) +
      (3 * p.1.2.1.length + 4)) + 1) +
    ((((((1 + (3 * p.1.2.2.1.length + 4)) + 1) + (3 * p.1.2.2.1.length + 4)) + 1) +
      (3 * p.1.2.2.1.length + 4)) + 1)) +
    ((((((1 + fscReplicateReg.plan.cost (0, 0)) + 1) + fscReplicateReg.plan.cost (0, 0)) + 1) +
      fscReplicateReg.plan.cost (0, 0)) + 1) ≤ _
  omega

private noncomputable def fsALCombinedReg {baseRun : RoundCoreFlat × List ℕ → Output}
    (baseReg : VerifiedRegion baseRun) : VerifiedRegion (fsALCombinedFn baseRun) :=
  let rBranchA : VerifiedRegion (fun d : FSCALDupOut =>
      (fsAdapterAlmostLinearFn d.1, (d.2.1, d.2.2.1, d.2.2.2))) :=
    fsAdapterAlmostLinearReg.first _
  let rBranchB : VerifiedRegion (fun z : Output × (TaRoundFlat ×
        ((ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ)) × List ℕ) =>
      (baseRun (taFlatToRoundCoreFn z.2.1, z.2.2.2), (z.1, z.2.2.1))) :=
    ((verified_moving_action (fun z : Output × (TaRoundFlat ×
        ((ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ)) × List ℕ) =>
        (z.2.1, (z.2.2.2, z.1, z.2.2.1))))
      |>.thenDo (taFlatToRoundCoreReg.first _)
      |>.thenDo (verified_moving_action
          (fun w : RoundCoreFlat × (List ℕ × Output ×
            ((ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ))) =>
            ((w.1, w.2.1), (w.2.2.1, w.2.2.2))))
      |>.thenDo (baseReg.first _)).congr (fun _ => rfl)
  let rSelect : VerifiedRegion (fun w : Output × (Output ×
        ((ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ))) =>
      let g := w.2.2; let n := g.1.1; let m := g.1.2
      let eA := fscEvalAndFlipCutFn ((n, m), g.2.1, w.2.1)
      let eB := fscEvalAndFlipCutFn ((n, m), g.2.2, w.1)
      let cutOut := if eA.1.1 = 1 ∧ (eB.1.1 = 0 ∨ eA.1.2 ≤ eB.1.2) then eA.2 else eB.2
      ((1, 1, cutOut, []) : Output)) :=
    ((verified_moving_action (fun w : Output × (Output ×
        ((ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ))) =>
        ((((w.2.2.1, w.2.2.2.1, w.2.1) : FSCEvalIn), (w.1, (w.2.2.1, w.2.2.2.2))))))
      |>.thenDo (fscEvalAndFlipCutReg.first _)
      |>.thenDo (verified_moving_action
          (fun u : FSCEvalOut × (Output × ((ℕ × ℕ) × (List ℕ × List ℕ))) =>
          ((((u.2.2.1, u.2.2.2, u.2.1) : FSCEvalIn), (u.2.2.1.1, u.1)))))
      |>.thenDo (fscEvalAndFlipCutReg.first _)
      |>.thenDo (verified_moving_action (fun u : FSCEvalOut × (ℕ × FSCEvalOut) =>
          let n := u.2.1; let eA := u.2.2; let eB := u.1
          let pickA := if eA.1.1 = 1 ∧ (eB.1.1 = 0 ∨ eA.1.2 ≤ eB.1.2) then 1 else 0
          (((n, pickA), (eA.2, eB.2)), (0 : ℕ))))
      |>.thenDo (fscPickCutReg.first ℕ)
      |>.thenDo (verified_moving_action
          (fun u : (((ℕ × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ))) × List (ℕ × ℕ)) × ℕ => (u.2, u.1.2)))
      |>.thenDo (fscEmptyPairReg.first _)
      |>.thenDo (verified_moving_action (fun u : (ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) =>
          (((1 : ℕ), (1 : ℕ), u.2, u.1.2) : Output))))
      |>.congr (fun w => by
        dsimp only
        have hlenA : (fscEvalAndFlipCutFn (w.2.2.1, w.2.2.2.1, w.2.1)).2.length = w.2.2.1.1 := by
          unfold fscEvalAndFlipCutFn fscEvalStage1Fn; simp
        have hlenB : (fscEvalAndFlipCutFn (w.2.2.1, w.2.2.2.2, w.1)).2.length = w.2.2.1.1 := by
          unfold fscEvalAndFlipCutFn fscEvalStage1Fn; simp
        have hp := fscPickCut_eq w.2.2.1.1
          (if (fscEvalAndFlipCutFn (w.2.2.1, w.2.2.2.1, w.2.1)).1.1 = 1 ∧
              ((fscEvalAndFlipCutFn (w.2.2.1, w.2.2.2.2, w.1)).1.1 = 0 ∨
               (fscEvalAndFlipCutFn (w.2.2.1, w.2.2.2.1, w.2.1)).1.2 ≤
               (fscEvalAndFlipCutFn (w.2.2.1, w.2.2.2.2, w.1)).1.2) then 1 else 0)
          (fscEvalAndFlipCutFn (w.2.2.1, w.2.2.2.1, w.2.1)).2
          (fscEvalAndFlipCutFn (w.2.2.1, w.2.2.2.2, w.1)).2 hlenA hlenB
        have h0 : (List.range 0).map (fscEmptyPairWord 0) = [] := rfl
        rw [hp, h0]; split_ifs <;> simp_all)
  (fscALDupReg |>.thenDo rBranchA |>.thenDo rBranchB |>.thenDo rSelect).congr (fun p => by
    unfold fsALCombinedFn; dsimp only [fscALDupFn]
    have hA_eq : fsAdapterAlmostLinearFn (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, [], []) =
        fsAdapterAlmostLinearFn p.1 := rfl
    have hB_eq : taFlatToRoundCoreFn (p.1.1, p.1.2.1, p.1.2.2.1, [], p.1.2.2.2.2.1, p.1.2.2.2.2.2) =
        taFlatToRoundCoreFn p.1 := rfl
    rw [hA_eq, hB_eq])

/-- Cost bound for `fsALCombinedReg` on any valid `ta : TaRoundData`. -/
private theorem fsALCombinedReg_cost {baseRun : RoundCoreFlat × List ℕ → Output}
    (baseReg : VerifiedRegion baseRun) (C_cb d_cb : ℕ)
    (hbase_cost : ∀ (I : RoundCoreData) (_ : I.Valid) (xs : List ℕ),
      baseReg.plan.cost (I.toFlat, xs) ≤
        C_cb * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cb)
    (ta : TaRoundData) (hta : ta.Valid) (xs : List ℕ) :
    (fsALCombinedReg baseReg).plan.cost (ta.toFlat, xs) ≤
      (2000200 + C_cb * 6 ^ d_cb) * (ta.n + ta.m + 1) * (ta.k + 1) *
        (Nat.clog 2 ta.R + 1) ^ (max 2 d_cb) *
        2 ^ (Nat.sqrt (Nat.clog 2 ta.n) + 2) := by
  set rc := taToRoundCoreData ta
  obtain ⟨hrc, hrc_flat, _, _, _, _, _, hrc_R_le, _⟩ := taFlatToRoundCore_spec ta hta
  set L := Nat.clog 2 ta.R + 1
  set P := 2 ^ (Nat.sqrt (Nat.clog 2 ta.n) + 2)
  set dM := max 2 d_cb
  have hL1 : 1 ≤ L := by omega
  have hL2 : 1 ≤ L ^ dM := Nat.one_le_pow dM L hL1
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have hcl_rc : Nat.clog 2 rc.R + 1 ≤ 6 * L := by
    have htaR_ge : 128 ≤ ta.R := by unfold TaRoundData.R; omega
    have h1 : rc.R ≤ 16 * ta.R ^ 2 := hrc_R_le.trans (Nat.mul_le_mul_right _ (by decide))
    have h2 : rc.R ≤ 2 ^ (2 * Nat.clog 2 ta.R + 4) := by
      have hpow := Nat.le_pow_clog (by decide : 1 < 2) ta.R
      calc rc.R ≤ 16 * ta.R ^ 2 := h1
        _ ≤ 16 * (2 ^ Nat.clog 2 ta.R) ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hpow 2)
        _ = 2 ^ (2 * Nat.clog 2 ta.R + 4) := by rw [pow_add, ← pow_mul, Nat.mul_comm 2]; ring
    have h3 : Nat.clog 2 rc.R ≤ 2 * Nat.clog 2 ta.R + 4 := Nat.clog_le_of_le_pow h2
    omega
  have hbc : baseReg.plan.cost (taFlatToRoundCoreFn ta.toFlat, xs) ≤
      (C_cb * 6 ^ d_cb) * (ta.n + ta.m + 1) * (ta.k + 1) * L ^ dM * P := by
    rw [← hrc_flat]
    have h0 := hbase_cost rc hrc xs
    change baseReg.plan.cost (rc.toFlat, xs) ≤
      C_cb * (ta.n + ta.m + 1) * (ta.k + 1) * (Nat.clog 2 rc.R + 1) ^ d_cb at h0
    have hpow : (Nat.clog 2 rc.R + 1) ^ d_cb ≤ 6 ^ d_cb * L ^ dM := by
      calc (Nat.clog 2 rc.R + 1) ^ d_cb ≤ (6 * L) ^ d_cb := Nat.pow_le_pow_left hcl_rc d_cb
        _ = 6 ^ d_cb * L ^ d_cb := Nat.mul_pow 6 L d_cb
        _ ≤ 6 ^ d_cb * L ^ dM :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (le_max_right 2 d_cb))
    calc baseReg.plan.cost (rc.toFlat, xs)
        ≤ C_cb * (ta.n + ta.m + 1) * (ta.k + 1) * (6 ^ d_cb * L ^ dM) :=
          h0.trans (Nat.mul_le_mul_left _ hpow)
      _ = (C_cb * 6 ^ d_cb) * (ta.n + ta.m + 1) * (ta.k + 1) * L ^ dM * 1 := by ring
      _ ≤ (C_cb * 6 ^ d_cb) * (ta.n + ta.m + 1) * (ta.k + 1) * L ^ dM * P :=
          Nat.mul_le_mul_left _ hP1
  have hac : fsAdapterAlmostLinearReg.plan.cost ta.toFlat ≤
      2000000 * (ta.n + ta.m + 1) * (ta.k + 1) * L ^ dM * P := by
    have h0 := fsAdapterAlmostLinearReg_cost ta hta
    have hk1 : 1 ≤ ta.k + 1 := by omega
    have hLp : L ^ 2 ≤ L ^ dM := Nat.pow_le_pow_right hL1 (le_max_left 2 d_cb)
    calc fsAdapterAlmostLinearReg.plan.cost ta.toFlat
        ≤ 2000000 * (ta.n + ta.m + 1) * L ^ 2 * P := h0
      _ = 2000000 * (ta.n + ta.m + 1) * 1 * L ^ 2 * P := by ring
      _ ≤ 2000000 * (ta.n + ta.m + 1) * (ta.k + 1) * L ^ dM * P :=
          Nat.mul_le_mul_right P (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk1) hLp)
  have hdup := fscALDupReg_cost (ta.toFlat, xs)
  have hdup' : fscALDupReg.plan.cost (ta.toFlat, xs) ≤ 18 * ta.m + 60 := by
    have h1 : ta.toFlat.2.1.length = ta.m := by simp [TaRoundData.toFlat]
    have h2 : ta.toFlat.2.2.1.length = ta.m := by simp [TaRoundData.toFlat]
    rw [h1, h2] at hdup; omega
  have htaA_cost : fsAdapterAlmostLinearReg.plan.cost
      (ta.toFlat.1, ta.toFlat.2.1, ta.toFlat.2.2.1, ta.toFlat.2.2.2.1, [], []) =
      fsAdapterAlmostLinearReg.plan.cost ta.toFlat := rfl
  have htaB_conv : taFlatToRoundCoreReg.plan.cost
      (ta.toFlat.1, ta.toFlat.2.1, ta.toFlat.2.2.1, [], ta.toFlat.2.2.2.2.1, ta.toFlat.2.2.2.2.2) ≤
      6 * ta.n + 3 * ta.m + 20 := by
    have h := taFlatToRoundCoreReg_cost
      (ta.toFlat.1, ta.toFlat.2.1, ta.toFlat.2.2.1, [], ta.toFlat.2.2.2.2.1, ta.toFlat.2.2.2.2.2)
    simpa [TaRoundData.toFlat] using h
  have htaB_eq : taFlatToRoundCoreFn
      (ta.toFlat.1, ta.toFlat.2.1, ta.toFlat.2.2.1, [], ta.toFlat.2.2.2.2.1, ta.toFlat.2.2.2.2.2) =
      taFlatToRoundCoreFn ta.toFlat := rfl
  have hevA : fscEvalAndFlipCutReg.plan.cost
      ((ta.n, ta.m), (ta.toFlat.2.1, ta.toFlat.2.2.1), fsAdapterAlmostLinearFn ta.toFlat) ≤
      20 * ta.n + 9 * ta.m + 50 :=
    fscEvalAndFlipCutReg_cost
      ((ta.n, ta.m), (ta.toFlat.2.1, ta.toFlat.2.2.1), fsAdapterAlmostLinearFn ta.toFlat)
  have hevB : fscEvalAndFlipCutReg.plan.cost
      ((ta.n, ta.m), (ta.toFlat.2.1, ta.toFlat.2.2.1),
        baseRun (taFlatToRoundCoreFn ta.toFlat, xs)) ≤
      20 * ta.n + 9 * ta.m + 50 :=
    fscEvalAndFlipCutReg_cost
      ((ta.n, ta.m), (ta.toFlat.2.1, ta.toFlat.2.2.1),
        baseRun (taFlatToRoundCoreFn ta.toFlat, xs))
  have htaA_eq : fsAdapterAlmostLinearFn
      (ta.toFlat.1, ta.toFlat.2.1, ta.toFlat.2.2.1, ta.toFlat.2.2.2.1, [], []) =
      fsAdapterAlmostLinearFn ta.toFlat := rfl
  have hpick_cost : ∀ z : (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ),
      fscPickCutReg.plan.cost z = 3 * z.1.1 + 4 := fun _ => rfl
  have hempty_cost : fscEmptyPairReg.plan.cost 0 = 4 := rfl
  have hfull : (fsALCombinedReg baseReg).plan.cost (ta.toFlat, xs) =
      fscALDupReg.plan.cost (ta.toFlat, xs) +
      fsAdapterAlmostLinearReg.plan.cost ta.toFlat +
      (((1 + taFlatToRoundCoreReg.plan.cost
        (ta.toFlat.1, ta.toFlat.2.1, ta.toFlat.2.2.1, [],
          ta.toFlat.2.2.2.2.1, ta.toFlat.2.2.2.2.2)) + 1) +
        baseReg.plan.cost (taFlatToRoundCoreFn ta.toFlat, xs)) +
      ((((((((1 + fscEvalAndFlipCutReg.plan.cost
            ((ta.n, ta.m), (ta.toFlat.2.1, ta.toFlat.2.2.1),
              fsAdapterAlmostLinearFn ta.toFlat)) + 1) +
          fscEvalAndFlipCutReg.plan.cost
            ((ta.n, ta.m), (ta.toFlat.2.1, ta.toFlat.2.2.1),
              baseRun (taFlatToRoundCoreFn ta.toFlat, xs))) + 1) +
        (3 * ta.n + 4)) + 1) + 4) + 1) := by
    dsimp only [fsALCombinedReg]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.action_cost, hpick_cost, hempty_cost]
    dsimp only [fscALDupFn]
    rw [htaA_cost, htaA_eq, htaB_eq]
    rfl
  rw [hfull]
  set W := (ta.n + ta.m + 1) * (ta.k + 1) * L ^ dM * P
  have hnmW : ta.n + ta.m + 1 ≤ W := by
    dsimp only [W]
    calc ta.n + ta.m + 1 = (ta.n + ta.m + 1) * 1 * 1 * 1 := by ring
      _ ≤ (ta.n + ta.m + 1) * (ta.k + 1) * L ^ dM * P :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hL2) hP1
  have h1W : 1 ≤ W := le_trans (by omega) hnmW
  have hA' : fsAdapterAlmostLinearReg.plan.cost ta.toFlat ≤ 2000000 * W := by
    simpa only [W, Nat.mul_assoc] using hac
  have hB' : baseReg.plan.cost (taFlatToRoundCoreFn ta.toFlat, xs) ≤ (C_cb * 6 ^ d_cb) * W := by
    simpa only [W, Nat.mul_assoc] using hbc
  have hmisc_nm : fscALDupReg.plan.cost (ta.toFlat, xs) +
      ((1 + taFlatToRoundCoreReg.plan.cost
        (ta.toFlat.1, ta.toFlat.2.1, ta.toFlat.2.2.1, [],
          ta.toFlat.2.2.2.2.1, ta.toFlat.2.2.2.2.2)) + 1) +
      ((((((((1 + fscEvalAndFlipCutReg.plan.cost
            ((ta.n, ta.m), (ta.toFlat.2.1, ta.toFlat.2.2.1),
              fsAdapterAlmostLinearFn ta.toFlat)) + 1) +
          fscEvalAndFlipCutReg.plan.cost
            ((ta.n, ta.m), (ta.toFlat.2.1, ta.toFlat.2.2.1),
              baseRun (taFlatToRoundCoreFn ta.toFlat, xs))) + 1) +
        (3 * ta.n + 4)) + 1) + 4) + 1) ≤ 200 * (ta.n + ta.m + 1) := by
    have hn2 : 2 ≤ ta.n := hta.n_ge_two; omega
  have hmisc : _ ≤ 200 * W := hmisc_nm.trans (Nat.mul_le_mul_left 200 hnmW)
  have hgoal_eq : (2000200 + C_cb * 6 ^ d_cb) * (ta.n + ta.m + 1) * (ta.k + 1) * L ^ dM * P =
      (2000200 + C_cb * 6 ^ d_cb) * W := by dsimp only [W]; simp only [Nat.mul_assoc]
  rw [hgoal_eq]
  have hsum_eq : 2000000 * W + (C_cb * 6 ^ d_cb) * W + 200 * W =
      (2000200 + C_cb * 6 ^ d_cb) * W := by ring
  omega

/-- Stage 3 Monte Carlo risk & combined Branch A + Branch B guarantee for `fsALCombinedFn`! -/
private theorem fsALCombined_risk (a : ℕ)
    (baseRun : RoundCoreFlat × List ℕ → Output) (C_tb d_tb : ℕ)
    (hbase_risk : ∀ (I : RoundCoreData) (hI : I.Valid) {Γ : SimpleGraph (Fin I.d.n)},
      IsBidirectedOf I.d.toDigraph Γ →
      (∀ v : Fin I.d.n, (I.d.toMeasure hI.d_valid) v = 1 / (I.d.n : ℝ)) →
      I.d.toCapacities hI.d_valid = vertexCapacities I.d.toDigraph (I.d.toMeasure hI.d_valid) →
      ∀ {ℓ : Fin I.d.n → ℝ}, (∀ v, 0 ≤ ℓ v) →
      (∀ u v, Γ.Adj u v →
        Real.sqrt (sqDist (normalizeEmbed (I.d.toMeasure hI.d_valid) I.toEmbedding) u v) ≤
          (ℓ u + ℓ v) / 2) →
      ∀ N : ℕ, C_tb * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tb ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ (a + 2) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := baseRun (I.toFlat, bs.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ I.AcceptsDualLenCut hI (∑ v, ℓ v) y.2.2.1)
    (ta : TaRoundData) (hta : ta.Valid) (hkap : ta.kappaReal = 2560 / 3) (N : ℕ)
    (hN : (C_tb * 6 ^ d_tb) * (ta.n + ta.m + 1) * (ta.k + 1) * (Nat.clog 2 ta.R + 1) ^ d_tb ≤ N) :
    ∃ bad : List Bool → Prop,
      (tapeFraction N bad : ℝ) ≤ 1 / (ta.R : ℝ) ^ (a + 2) ∧
      ∀ bs : List Bool, bs.length = N → ¬ bad bs →
        let y := fsALCombinedFn baseRun (ta.toFlat, bs.map fun b => if b then 1 else 0)
        let T := Output.cutSet (n := ta.n) y
        y.1 = 1 ∧ y.2.2.1.length = ta.n ∧
        9 * ta.n ≤ 671088640 * min T.card Tᶜ.card ∧
        ((ta.toDigraph.outBoundary T).card : ℝ) ≤
          64 * dualSignEdgeFactor ta.m (10240 / 9) * (∑ v : Fin ta.n, ta.ellReal v) +
            32 * (ta.n : ℝ) * ta.deltaReal ∧
        (∀ {Γ : SimpleGraph (Fin ta.n)}, IsBidirectedOf ta.toDigraph Γ →
          (∀ {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj],
            IsInducedMinorFree H Γ →
            h ≤ 2 ^ Nat.sqrt (Nat.clog 2 ta.n) →
            H.edgeFinset.card ≤ 2 ^ Nat.sqrt (Nat.clog 2 ta.n) →
            ((ta.toDigraph.outBoundary T).card : ℝ) ≤
              180000000 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
                ∑ v : Fin ta.n, ta.ellReal v) ∧
          (∀ {D : ℝ}, 1 ≤ D → HasHereditaryL1AvgDistortion Γ D →
            2 * Real.exp (2065 * D) < ((2 ^ Nat.sqrt (Nat.clog 2 ta.n) : ℕ) : ℝ) / 32 →
            ((ta.toDigraph.outBoundary T).card : ℝ) ≤
              400000000000 * D * ∑ v : Fin ta.n, ta.ellReal v)) := by
  classical
  set rc := taToRoundCoreData ta
  obtain ⟨hrc, hrc_flat, hrc_meas, hrc_cap, hrc_kap, hrc_del, hrc_R_ge, hrc_R_le, hrc_lip⟩ :=
    taFlatToRoundCore_spec ta hta
  have htaR_pos : (0 : ℝ) < (ta.R : ℝ) := by unfold TaRoundData.R; positivity
  have hcl_rc : Nat.clog 2 rc.R + 1 ≤ 6 * (Nat.clog 2 ta.R + 1) := by
    have htaR_ge : 128 ≤ ta.R := by unfold TaRoundData.R; omega
    have h1 : rc.R ≤ 16 * ta.R ^ 2 := hrc_R_le.trans (Nat.mul_le_mul_right _ (by decide))
    have h2 : rc.R ≤ 2 ^ (2 * Nat.clog 2 ta.R + 4) := by
      have hpow := Nat.le_pow_clog (by decide : 1 < 2) ta.R
      calc rc.R ≤ 16 * ta.R ^ 2 := h1
        _ ≤ 16 * (2 ^ Nat.clog 2 ta.R) ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hpow 2)
        _ = 2 ^ (2 * Nat.clog 2 ta.R + 4) := by rw [pow_add, ← pow_mul, Nat.mul_comm 2]; ring
    have h3 : Nat.clog 2 rc.R ≤ 2 * Nat.clog 2 ta.R + 4 := Nat.clog_le_of_le_pow h2
    omega
  have hneed : C_tb * (rc.d.n + rc.d.m + 1) * (rc.k + 1) * (Nat.clog 2 rc.R + 1) ^ d_tb ≤ N := by
    change C_tb * (ta.n + ta.m + 1) * (ta.k + 1) * (Nat.clog 2 rc.R + 1) ^ d_tb ≤ N
    have hpow : (Nat.clog 2 rc.R + 1) ^ d_tb ≤ 6 ^ d_tb * (Nat.clog 2 ta.R + 1) ^ d_tb := by
      calc (Nat.clog 2 rc.R + 1) ^ d_tb ≤ (6 * (Nat.clog 2 ta.R + 1)) ^ d_tb :=
            Nat.pow_le_pow_left hcl_rc d_tb
        _ = 6 ^ d_tb * (Nat.clog 2 ta.R + 1) ^ d_tb := Nat.mul_pow 6 _ d_tb
    have hmul : C_tb * (ta.n + ta.m + 1) * (ta.k + 1) * (Nat.clog 2 rc.R + 1) ^ d_tb ≤
        (C_tb * 6 ^ d_tb) * (ta.n + ta.m + 1) * (ta.k + 1) * (Nat.clog 2 ta.R + 1) ^ d_tb := by
      calc _ ≤ C_tb * (ta.n + ta.m + 1) * (ta.k + 1) *
              (6 ^ d_tb * (Nat.clog 2 ta.R + 1) ^ d_tb) := Nat.mul_le_mul_left _ hpow
        _ = _ := by ring
    exact hmul.trans hN
  let ℓ2 : Fin ta.n → ℝ := fun v => 2 * ta.ellReal v
  have hℓ2_nn : ∀ v : Fin ta.n, 0 ≤ ℓ2 v := fun v => by
    dsimp only [ℓ2]; unfold TaRoundData.ellReal; positivity
  obtain ⟨bad, hfrac, hok⟩ := hbase_risk rc hrc hta.isBidirected hrc_meas hrc_cap
    hℓ2_nn (hrc_lip hta.isBidirected) N hneed
  have hfrac' : (tapeFraction N bad : ℝ) ≤ 1 / (ta.R : ℝ) ^ (a + 2) :=
    hfrac.trans (one_div_le_one_div_of_le (pow_pos htaR_pos _)
      (pow_le_pow_left₀ (le_of_lt htaR_pos) (by exact_mod_cast hrc_R_ge) _))
  refine ⟨bad, hfrac', fun bs hlen hnb => ?_⟩
  obtain ⟨hyB_flag, hyB_len, hyB_bal, hyB_exp⟩ := hok bs hlen hnb
  set xs := bs.map fun b => if b then (1 : ℕ) else 0
  set yA := fsAdapterAlmostLinearFn ta.toFlat
  set yB := baseRun (taFlatToRoundCoreFn ta.toFlat, xs)
  have hyB_eq : yB = baseRun (rc.toFlat, xs) := by dsimp only [yB]; rw [hrc_flat]
  rw [← hyB_eq] at hyB_flag hyB_len hyB_bal hyB_exp
  set tailL := List.ofFn (fun e : Fin ta.m => (ta.tail e).val)
  set headL := List.ofFn (fun e : Fin ta.m => (ta.head e).val)
  set eA := fscEvalAndFlipCutFn ((ta.n, ta.m), (tailL, headL), yA)
  set eB := fscEvalAndFlipCutFn ((ta.n, ta.m), (tailL, headL), yB)
  have hevA := fscEvalAndFlipCut_spec ta.toDigraph yA
  have hevB := fscEvalAndFlipCut_spec ta.toDigraph yB
  have hkap_val : rc.kappaReal = 10240 / 9 := by rw [hrc_kap, hkap]; norm_num
  have hn_pos : (0 : ℝ) < (ta.n : ℝ) := by
    exact_mod_cast (by have := hta.n_ge_two; omega : 0 < ta.n)
  have hmeas_rc : ∀ X : Finset (Fin rc.d.n),
      (rc.d.toMeasure hrc.d_valid).measure X = (X.card : ℝ) / (ta.n : ℝ) := fun X => by
    change ∑ v ∈ X, (rc.d.toMeasure hrc.d_valid).weight v = (X.card : ℝ) / (ta.n : ℝ)
    rw [Finset.sum_congr rfl (fun v _ => by exact hrc_meas v), Finset.sum_const, nsmul_eq_mul,
      mul_one_div]
  set SB : Finset (Fin rc.d.n) := Output.cutSet (n := rc.d.n) yB
  have hbalB_nat : 9 * ta.n ≤ 671088640 * min SB.card SBᶜ.card := by
    have h1 : (1 : ℝ) / (65536 * (10240 / 9 : ℝ)) ≤
        min ((SB.card : ℝ) / (ta.n : ℝ)) ((SBᶜ.card : ℝ) / (ta.n : ℝ)) := by
      have h2 : 1 / (65536 * rc.kappaReal) ≤
          min ((rc.d.toMeasure hrc.d_valid).measure SB)
              ((rc.d.toMeasure hrc.d_valid).measure SBᶜ) := hyB_bal
      rw [hkap_val, hmeas_rc SB, hmeas_rc SBᶜ] at h2; exact h2
    have hmin_div : min ((SB.card : ℝ) / (ta.n : ℝ)) ((SBᶜ.card : ℝ) / (ta.n : ℝ)) =
        ((min SB.card SBᶜ.card : ℕ) : ℝ) / (ta.n : ℝ) := by
      rcases le_total SB.card SBᶜ.card with h | h
      · rw [Nat.min_eq_left h,
          min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt hn_pos))]
      · rw [Nat.min_eq_right h,
          min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt hn_pos))]
    rw [hmin_div, le_div_iff₀ hn_pos] at h1
    have h2 : (9 : ℝ) * (ta.n : ℝ) ≤ 671088640 * ((min SB.card SBᶜ.card : ℕ) : ℝ) := by linarith
    exact_mod_cast h2
  have heB_ok : eB.1.1 = 1 := hevB.2.1.mpr ⟨hyB_flag, hyB_len, hbalB_nat⟩
  have hsum_ℓ2 : ∑ v : Fin ta.n, ℓ2 v = 2 * ∑ v : Fin ta.n, ta.ellReal v := by
    dsimp only [ℓ2]; rw [← Finset.mul_sum]
  have heB_bnd : (eB.1.2 : ℝ) ≤
      64 * dualSignEdgeFactor ta.m (10240 / 9) * (∑ v : Fin ta.n, ta.ellReal v) +
        32 * (ta.n : ℝ) * ta.deltaReal := by
    have hmin_le_half : min ((SB.card : ℝ) / (ta.n : ℝ)) ((SBᶜ.card : ℝ) / (ta.n : ℝ)) ≤ 1 / 2 := by
      have hadd : (SB.card : ℝ) / (ta.n : ℝ) + (SBᶜ.card : ℝ) / (ta.n : ℝ) = 1 := by
        rw [← add_div, ← Nat.cast_add, Finset.card_add_card_compl, Fintype.card_fin]
        change ((ta.n : ℕ) : ℝ) / (ta.n : ℝ) = 1
        exact div_self (ne_of_gt hn_pos)
      have h1 := min_le_left ((SB.card : ℝ) / (ta.n : ℝ)) ((SBᶜ.card : ℝ) / (ta.n : ℝ))
      have h2 := min_le_right ((SB.card : ℝ) / (ta.n : ℝ)) ((SBᶜ.card : ℝ) / (ta.n : ℝ))
      linarith
    have hmin_pos : 0 < min ((SB.card : ℝ) / (ta.n : ℝ)) ((SBᶜ.card : ℝ) / (ta.n : ℝ)) := by
      have h1 : (0 : ℝ) < 1 / (65536 * (10240 / 9 : ℝ)) := by positivity
      have h2 : 1 / (65536 * rc.kappaReal) ≤
          min ((rc.d.toMeasure hrc.d_valid).measure SB)
              ((rc.d.toMeasure hrc.d_valid).measure SBᶜ) := hyB_bal
      rw [hkap_val, hmeas_rc SB, hmeas_rc SBᶜ] at h2
      exact lt_of_lt_of_le h1 h2
    have hexp' : min (((rc.d.toDigraph.outBoundary SB).card : ℝ) / (ta.n : ℝ))
        (((rc.d.toDigraph.outBoundary SBᶜ).card : ℝ) / (ta.n : ℝ)) /
        min ((SB.card : ℝ) / (ta.n : ℝ)) ((SBᶜ.card : ℝ) / (ta.n : ℝ)) ≤
        64 * (dualSignEdgeFactor ta.m (10240 / 9) * (2 * ∑ v : Fin ta.n, ta.ellReal v) /
          (ta.n : ℝ)) + 64 * ta.deltaReal := by
      have h0 : min ((rc.d.toMeasure hrc.d_valid).measure (rc.d.toDigraph.outBoundary SB))
            ((rc.d.toMeasure hrc.d_valid).measure (rc.d.toDigraph.outBoundary SBᶜ)) /
          min ((rc.d.toMeasure hrc.d_valid).measure SB)
            ((rc.d.toMeasure hrc.d_valid).measure SBᶜ) ≤
          64 * (dualSignEdgeFactor ta.m rc.kappaReal *
            (∑ v : Fin ta.n, ℓ2 v) / (ta.n : ℝ)) + 64 * rc.deltaReal :=
        hyB_exp
      rw [hkap_val, hrc_del, hsum_ℓ2,
        hmeas_rc (rc.d.toDigraph.outBoundary SB), hmeas_rc (rc.d.toDigraph.outBoundary SBᶜ),
        hmeas_rc SB, hmeas_rc SBᶜ] at h0
      exact h0
    rw [div_le_iff₀ hmin_pos] at hexp'
    have hnum_nn : 0 ≤ 64 * (dualSignEdgeFactor ta.m (10240 / 9) *
        (2 * ∑ v : Fin ta.n, ta.ellReal v) / (ta.n : ℝ)) + 64 * ta.deltaReal := by
      have h1 := dualSignEdgeFactor_nonneg ta.m (10240 / 9)
      have h2 : 0 ≤ ∑ v : Fin ta.n, ta.ellReal v :=
        Finset.sum_nonneg fun v _ => by unfold TaRoundData.ellReal; positivity
      have h3 : 0 ≤ ta.deltaReal := by unfold TaRoundData.deltaReal; positivity
      positivity
    have hle1 := hexp'.trans (mul_le_mul_of_nonneg_left hmin_le_half hnum_nn)
    have hmin_out : min (((rc.d.toDigraph.outBoundary SB).card : ℝ) / (ta.n : ℝ))
        (((rc.d.toDigraph.outBoundary SBᶜ).card : ℝ) / (ta.n : ℝ)) =
        ((min (rc.d.toDigraph.outBoundary SB).card (rc.d.toDigraph.outBoundary SBᶜ).card : ℕ) : ℝ) /
          (ta.n : ℝ) := by
      rcases le_total (rc.d.toDigraph.outBoundary SB).card
          (rc.d.toDigraph.outBoundary SBᶜ).card with h | h
      · rw [Nat.min_eq_left h,
          min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt hn_pos))]
      · rw [Nat.min_eq_right h,
          min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt hn_pos))]
    rw [hmin_out, div_le_iff₀ hn_pos] at hle1
    have hrhs : (64 * (dualSignEdgeFactor ta.m (10240 / 9) * (2 * ∑ v : Fin ta.n, ta.ellReal v) /
          (ta.n : ℝ)) + 64 * ta.deltaReal) * (1 / 2) * (ta.n : ℝ) =
        64 * dualSignEdgeFactor ta.m (10240 / 9) * (∑ v : Fin ta.n, ta.ellReal v) +
          32 * (ta.n : ℝ) * ta.deltaReal := by
      field_simp [ne_of_gt hn_pos]; ring
    rw [hrhs] at hle1
    have hcast : (eB.1.2 : ℝ) =
        ((min (rc.d.toDigraph.outBoundary SB).card
          (rc.d.toDigraph.outBoundary SBᶜ).card : ℕ) : ℝ) := by
      exact_mod_cast hevB.2.2.2.1
    rw [hcast]; exact hle1
  have hy_unfold : fsALCombinedFn baseRun (ta.toFlat, xs) =
      (1, 1, if eA.1.1 = 1 ∧ (eB.1.1 = 0 ∨ eA.1.2 ≤ eB.1.2) then eA.2 else eB.2, []) := rfl
  set y := fsALCombinedFn baseRun (ta.toFlat, xs)
  set T := Output.cutSet (n := ta.n) y
  have hpick : y.1 = 1 ∧ y.2.2.1.length = ta.n ∧
      9 * ta.n ≤ 671088640 * min T.card Tᶜ.card ∧
      (ta.toDigraph.outBoundary T).card ≤ eB.1.2 ∧
      (eA.1.1 = 1 → (ta.toDigraph.outBoundary T).card ≤ eA.1.2) := by
    by_cases hA : eA.1.1 = 1 ∧ (eB.1.1 = 0 ∨ eA.1.2 ≤ eB.1.2)
    · have hy_eq : y = (1, 1, eA.2, []) := by rw [hy_unfold, if_pos hA]
      have hbalA := (hevA.2.1.mp hA.1).2.2
      have hT_bal : 9 * ta.n ≤ 671088640 * min T.card Tᶜ.card := by
        have hcut : T = Output.cutSet (n := ta.n) (1, 1, eA.2, []) := by dsimp only [T]; rw [hy_eq]
        have hevA_bal : min (Output.cutSet (n := ta.n) (1, 1, eA.2, [])).card
            (Output.cutSet (n := ta.n) (1, 1, eA.2, []))ᶜ.card =
            min (Output.cutSet (n := ta.n) yA).card (Output.cutSet (n := ta.n) yA)ᶜ.card :=
          hevA.2.2.1
        rw [hcut, hevA_bal]; exact hbalA
      have hT_bnd : (ta.toDigraph.outBoundary T).card = eA.1.2 := by
        have hcut : T = Output.cutSet (n := ta.n) (1, 1, eA.2, []) := by dsimp only [T]; rw [hy_eq]
        rw [hcut]; exact hevA.2.2.2.2
      have hleB : eA.1.2 ≤ eB.1.2 := by
        rcases hA.2 with h0 | hle
        · omega
        · exact hle
      refine ⟨by rw [hy_eq], by rw [hy_eq]; exact hevA.1, hT_bal,
        by rw [hT_bnd]; exact hleB, fun _ => by rw [hT_bnd]⟩
    · have hy_eq : y = (1, 1, eB.2, []) := by rw [hy_unfold, if_neg hA]
      have hT_bal : 9 * ta.n ≤ 671088640 * min T.card Tᶜ.card := by
        have hcut : T = Output.cutSet (n := ta.n) (1, 1, eB.2, []) := by dsimp only [T]; rw [hy_eq]
        have hevB_bal : min (Output.cutSet (n := ta.n) (1, 1, eB.2, [])).card
            (Output.cutSet (n := ta.n) (1, 1, eB.2, []))ᶜ.card =
            min SB.card SBᶜ.card :=
          hevB.2.2.1
        rw [hcut, hevB_bal]; exact hbalB_nat
      have hT_bnd : (ta.toDigraph.outBoundary T).card = eB.1.2 := by
        have hcut : T = Output.cutSet (n := ta.n) (1, 1, eB.2, []) := by dsimp only [T]; rw [hy_eq]
        rw [hcut]; exact hevB.2.2.2.2
      refine ⟨by rw [hy_eq], by rw [hy_eq]; exact hevB.1, hT_bal, by rw [hT_bnd], fun hAok => ?_⟩
      have hleA : eB.1.2 ≤ eA.1.2 := by
        by_contra hlt; apply hA; exact ⟨hAok, Or.inr (by omega)⟩
      rw [hT_bnd]; exact hleA
  refine ⟨hpick.1, hpick.2.1, hpick.2.2.1,
    (by exact_mod_cast hpick.2.2.2.1 :
      ((ta.toDigraph.outBoundary T).card : ℝ) ≤ (eB.1.2 : ℝ)).trans heB_bnd,
    fun hbi => ?_⟩
  obtain ⟨hfA, hlenA, hcl1A, hcl2A⟩ := fsAdapterAlmostLinear_sound ta hta hkap hbi
  have heA_bnd_eq : eA.1.2 = min (ta.toDigraph.outBoundary (Output.cutSet (n := ta.n) yA)).card
      (ta.toDigraph.outBoundary (Output.cutSet (n := ta.n) yA)ᶜ).card := hevA.2.2.2.1
  constructor
  · intro h H _ hfree hh he
    obtain ⟨hbalA, hbndA⟩ := hcl1A H hfree hh he
    have hbalA' : 3 * ta.n ≤ 655360 *
        min (Output.cutSet (n := ta.n) yA).card (Output.cutSet (n := ta.n) yA)ᶜ.card := hbalA
    have hbalA9 : 9 * ta.n ≤ 671088640 *
        min (Output.cutSet (n := ta.n) yA).card (Output.cutSet (n := ta.n) yA)ᶜ.card := by omega
    have heA_ok : eA.1.1 = 1 := hevA.2.1.mpr ⟨hfA, hlenA, hbalA9⟩
    have hle1 : (ta.toDigraph.outBoundary T).card ≤
        (ta.toDigraph.outBoundary (Output.cutSet (n := ta.n) yA)).card :=
      (hpick.2.2.2.2 heA_ok).trans (by rw [heA_bnd_eq]; exact Nat.min_le_left _ _)
    exact (by exact_mod_cast hle1 : ((ta.toDigraph.outBoundary T).card : ℝ) ≤ _).trans hbndA
  · intro D hD hL1 hD_cap
    obtain ⟨hbalA, hbndA⟩ := hcl2A hD hL1 hD_cap
    have hbalA' : 3 * ta.n ≤ 655360 *
        min (Output.cutSet (n := ta.n) yA).card (Output.cutSet (n := ta.n) yA)ᶜ.card := hbalA
    have hbalA9 : 9 * ta.n ≤ 671088640 *
        min (Output.cutSet (n := ta.n) yA).card (Output.cutSet (n := ta.n) yA)ᶜ.card := by omega
    have heA_ok : eA.1.1 = 1 := hevA.2.1.mpr ⟨hfA, hlenA, hbalA9⟩
    have hle1 : (ta.toDigraph.outBoundary T).card ≤
        (ta.toDigraph.outBoundary (Output.cutSet (n := ta.n) yA)).card :=
      (hpick.2.2.2.2 heA_ok).trans (by rw [heA_bnd_eq]; exact Nat.min_le_left _ _)
    exact (by exact_mod_cast hle1 : ((ta.toDigraph.outBoundary T).card : ℝ) ≤ _).trans hbndA

/-! ### 4.4 Almost-Linear End-to-End Cost Composition (`stFull_cost_bound_almostLinear`) -/

private def fscTrivTaFn (_ : TaRoundFlat × List ℕ) : Output := (1, 1, [], [])

private noncomputable def fscTrivTaReg : VerifiedRegion fscTrivTaFn :=
  ((verified_moving_action (fun _ : TaRoundFlat × List ℕ => ((0 : ℕ), (0 : ℕ))))
    |>.thenDo (fscEmptyPairReg.first ℕ)
    |>.thenDo (verified_moving_action (fun z : (ℕ × List (ℕ × ℕ)) × ℕ => (z.2, z.1.2)))
    |>.thenDo (fscEmptyPairReg.first (List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) => (((1 : ℕ), (1 : ℕ), z.2, z.1.2) : Output))))
    |>.congr (fun _ => rfl)

private theorem fscTrivTaReg_cost (p : TaRoundFlat × List ℕ) :
    fscTrivTaReg.plan.cost p ≤ 15 := by
  dsimp only [fscTrivTaReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((1 + fscEmptyPairWork 0) + 1) + fscEmptyPairWork 0) + 1) ≤ 15
  unfold fscEmptyPairWork; omega

/-- Pointwise cost-comparison lemma: swapping `taReg` for `fscTrivTaReg` inside `stFullRegionImpl`
changes the Word-RAM step count ONLY in the unique all-gates-pass leaf, where it adds at most
`taReg.plan.cost (ta.toFlat, xs3)` for a verified `ta : TaRoundData` with `ta.n = u.n`,
`ta.m = u.m`, `ta.k ≤ cn.k_cap`, and `ta.R ≤ cn.U_ta_cap`. -/
private theorem stFull_cost_bound_almostLinear (P : StParams)
    (C_cs d_cs C_cd d_cd C_cta d_cta : ℕ)
    {solveRun : DirectedSpectralFlat × List ℕ → Output} (solveReg : VerifiedRegion solveRun)
    {dcRun : DualCertFlat × List ℕ → DualCertOut} (dcReg : VerifiedRegion dcRun)
    {taRun : TaRoundFlat × List ℕ → Output} (taReg : VerifiedRegion taRun)
    (hsolve_cost : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      solveReg.plan.cost (DirectedSpectralData.toFlat xS.1, xs) ≤
        C_cs * (PublicInput.size xS + xs.length + 1) * (logScale xS) ^ d_cs)
    (hdc_sound : ∀ (dc : DualCertData) (hdc : dc.Valid) (xs : List ℕ),
      (dcRun (dc.toFlat, xs)).1.1 = 1 → dc.Accepts hdc (dcRun (dc.toFlat, xs)))
    (hdc_cost : ∀ (dc : DualCertData) (_ : dc.Valid) (xs : List ℕ),
      dcReg.plan.cost (dc.toFlat, xs) ≤
        C_cd * (dc.d.n + dc.d.m + xs.length + 1) * (Nat.clog 2 dc.R + 1) ^ d_cd)
    (hdc_met : ∀ (dc : DualCertData) (_ : dc.Valid) (xs : List ℕ),
      inputMetric (dcRun (dc.toFlat, xs)) ≤ P.C_md * (dc.R + 2) ^ P.d_md)
    (hta_cost : ∀ (ta : TaRoundData) (_ : ta.Valid) (xs : List ℕ),
      taReg.plan.cost (ta.toFlat, xs) ≤
        C_cta * (ta.n + ta.m + 1) * (ta.k + 1) * (Nat.clog 2 ta.R + 1) ^ d_cta *
          2 ^ (Nat.sqrt (Nat.clog 2 ta.n) + 2)) :
    ∃ (C_cost d_cost : ℕ), ∀ (x : UnifiedVertexCutInput) (xs : List ℕ),
      (stFullRegionImpl P solveReg dcReg taReg).plan.cost
        (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
        C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost *
          2 ^ (Nat.sqrt (Nat.clog 2 x.1.n) + 2) := by
  obtain ⟨C_0, d_0, hcost0⟩ := stFull_cost_bound P C_cs d_cs C_cd d_cd 15 0
    solveReg dcReg fscTrivTaReg hsolve_cost hdc_sound hdc_cost hdc_met
    (fun ta _ xs => (fscTrivTaReg_cost (ta.toFlat, xs)).trans (by
      have h1 : 1 ≤ (ta.n + ta.m + 1) * (ta.k + 1) * (Nat.clog 2 ta.R + 1) ^ 0 := by
        simp only [pow_zero, mul_one]; exact Nat.mul_pos (by omega) (by omega)
      calc 15 = 15 * 1 := by ring
        _ ≤ 15 * ((ta.n + ta.m + 1) * (ta.k + 1) * (Nat.clog 2 ta.R + 1) ^ 0) :=
            Nat.mul_le_mul_left 15 h1
        _ = 15 * (ta.n + ta.m + 1) * (ta.k + 1) * (Nat.clog 2 ta.R + 1) ^ 0 := by ring))
  obtain ⟨_, C_k, _, _, _, _, _, _, C_logRta, _, _, _, _, _, _, _, _, _, _, _, hpb⟩ :=
    stCaps_poly_bounds P
  let d_extra := P.d_ks + d_cta
  let C_extra := C_cta * (C_k + 1) * C_logRta ^ d_cta
  let d_cost := max d_0 d_extra
  let C_cost := C_0 + C_extra
  refine ⟨C_cost, d_cost, fun x xs => ?_⟩
  set u := x.1
  have hu := x.2
  set P2 := 2 ^ (Nat.sqrt (Nat.clog 2 u.n) + 2)
  have hP2_pos : 1 ≤ P2 := Nat.one_le_pow _ _ (by decide)
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have h0_le : (stFullRegionImpl P solveReg dcReg fscTrivTaReg).plan.cost
        (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
      C_0 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost * P2 :=
    (hcost0 x xs).trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_left _ _))).trans
        (Nat.le_mul_of_pos_right _ hP2_pos))
  have hdiff : (stFullRegionImpl P solveReg dcReg taReg).plan.cost
        (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
      (stFullRegionImpl P solveReg dcReg fscTrivTaReg).plan.cost
        (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) +
        C_extra * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost * P2 := by
    have hparse_eq : parseUnifiedVertexCut
        (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)) = u.toFlat :=
      parseUnifiedVertexCut_eq u
    dsimp only [stFullRegionImpl]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.action_cost, VerifiedRegion.branch_cost]
    rw [hparse_eq]
    by_cases hbi : stIsBiPred (stBiCheckKeepFn u.toFlat, xs)
    · rw [if_pos hbi, if_pos hbi]
      have hbi_eq : stBiCheckKeepFn u.toFlat = (1, u.toFlat) := Prod.ext hbi rfl
      rw [hbi_eq]
      obtain ⟨hbi_noloop, hbi_inj, hbi_sym⟩ := stBiCheckKeepFn_sound u hbi
      obtain ⟨_, _, _, _, _, _, hk_cap_le, _, _, _, _, _, hlogRta_le, _⟩ := hpb x
      set d := u.toInvDegCutData
      set cn := stCapNums P (u.n, u.m, u.U)
      have hcaps_eq := stCapsFn_eq_nums P (u.n, u.m, u.U)
      set caps := stCapsFn P (u.n, u.m, u.U)
      set xs1 := dcSliceBits 0 caps.1.1 xs
      set xs2 := dcSliceBits caps.1.1 caps.2.1 xs
      set xs3 := dcSliceBits (caps.1.1 + caps.2.1) caps.2.2.2 xs
      set ySolve := solveRun (cutToSpectralFlat (DirectedCutData.toFlat d), xs1)
      have hcaps1 : caps.1.1 = cn.L1 ∧ caps.1.2.1 = cn.k_cap ∧ caps.1.2.2 = cn.M_cap ∧
          caps.2.1 = cn.L2 ∧ caps.2.2.1 = cn.D_phi_cap ∧ caps.2.2.2 = cn.L3 := by
        rw [hcaps_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hvr : (stVerifyAndRunRegion dcReg taReg).plan.cost
            (DirectedCutData.toFlat d, ySolve, caps, xs2, xs3) ≤
          (stVerifyAndRunRegion dcReg fscTrivTaReg).plan.cost
            (DirectedCutData.toFlat d, ySolve, caps, xs2, xs3) +
            C_extra * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost * P2 := by
        dsimp only [stVerifyAndRunRegion]
        simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
          VerifiedRegion.action_cost, VerifiedRegion.branch_cost]
        set zIn : StVerIn := (DirectedCutData.toFlat d, ySolve, caps, xs2, xs3)
        set sPre : StPreState :=
          ((ySolve.1, ySolve.2.1, (ySolve.2.2.1.getD 1 (0, 0)).1, ySolve.2.2.2.length), zIn)
        by_cases hpre : stPreCheckPred sPre
        · rw [if_pos hpre, if_pos hpre]
          set uExt := stExtractFn sPre
          by_cases hem : stEMaxPred uExt
          · rw [if_pos hem, if_pos hem]
            set wChk := stCentNormFn uExt
            by_cases hfin : stFinalPred wChk
            · rw [if_pos hfin, if_pos hfin]
              have hvs := stVerifier_sound P u hu ySolve xs2 xs3 hpre hem hfin
              set I := dvBuildRoundCore d ySolve
              obtain ⟨hI, hflatI, hkI, hDI, hEI, hRI⟩ := hvs
              have hs23_eq : (stAssembleRoundFlat wChk, wChk.2.2.2.1.2.2.1,
                  wChk.2.2.2.2.1, wChk.2.2.2.2.2) = (I.toFlat, cn.D_phi_cap, xs2, xs3) :=
                Prod.ext hflatI (Prod.ext hcaps1.2.2.2.2.1 (Prod.ext rfl rfl))
              have hs23 : (stStage23Region dcReg taReg).plan.cost
                    (I.toFlat, cn.D_phi_cap, xs2, xs3) ≤
                  (stStage23Region dcReg fscTrivTaReg).plan.cost
                    (I.toFlat, cn.D_phi_cap, xs2, xs3) +
                    C_extra * (PublicInput.size x + xs.length + 1) *
                      (logScale x) ^ d_cost * P2 := by
                dsimp only [stStage23Region]
                simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
                  VerifiedRegion.first_cost, VerifiedRegion.action_cost, VerifiedRegion.branch_cost]
                set built := stBuildDualCertFn I.toFlat
                set out := dcRun (built.2, xs2)
                set gIn : StDcGateIn := ((built.1, out), (cn.D_phi_cap, xs3))
                by_cases hgate : stDcGatePred gIn
                · rw [if_pos hgate, if_pos hgate]
                  obtain ⟨wVal, hdc, hbuilt2, hbuilt1_w, hell_eq, hwVal_le, _, _, _, _, hRdc_le⟩ :=
                    stBuildDualCert_spec P u hu I hI rfl hkI hDI hEI hRI rfl rfl
                  set norm := roundComputeNorm I.toFlat
                  let dc : DualCertData :=
                    { d := I.d,
                      D_ell := I.embedDen * norm.1.2.2.2.2.1 * (I.embedDen * norm.1.2.2.2.2.1),
                      ellNum := wVal, deltaNum := I.deltaNum, deltaDen := I.deltaDen }
                  have hacc_dc : dc.Accepts hdc out := by
                    have hf1 : out.1.1 = 1 := hgate.1
                    have heq : out = dcRun (dc.toFlat, xs2) := by dsimp only [out]; rw [hbuilt2]
                    rw [heq] at hf1 ⊢; exact hdc_sound dc hdc xs2 hf1
                  have hmet_out : inputMetric out ≤ cn.D_phi_cap := by
                    have heq : out = dcRun (dc.toFlat, xs2) := by dsimp only [out]; rw [hbuilt2]
                    rw [heq]
                    refine (hdc_met dc hdc xs2).trans ?_
                    have hDphi_eq : cn.D_phi_cap = P.C_md * (cn.R_dc_cap + 2) ^ P.d_md := rfl
                    rw [hDphi_eq]
                    have hRdc_le' : dc.R ≤ cn.R_dc_cap := hRdc_le
                    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) P.d_md)
                  have hgate0 :
                      stDcGatePred (((stBuildDualCertFn I.toFlat).1, out), cn.D_phi_cap, []) :=
                    hgate
                  obtain ⟨ta, hta, htan, htam, htak, _, hta_flat, _, _, _, htaR_le, _⟩ :=
                    stBuildTaFlat_spec P u hu hbi_noloop hbi_sym hbi_inj I hI rfl hkI hDI hEI hRI
                      rfl rfl rfl rfl wVal hdc hbuilt1_w hell_eq hwVal_le out
                      hgate0 hacc_dc hmet_out
                  have hta_c : taReg.plan.cost (stBuildTaFlatFn (built.1, out), xs3) ≤
                      C_extra * (PublicInput.size x + xs.length + 1) *
                        (logScale x) ^ d_cost * P2 := by
                    rw [hta_flat]
                    have h1 := hta_cost ta hta xs3
                    have htk : ta.k + 1 ≤ (C_k + 1) * (logScale x) ^ P.d_ks := by
                      rw [htak]
                      have h1p : 1 ≤ (logScale x) ^ P.d_ks := Nat.one_le_pow _ _ hlog1
                      have h2 := hkI.trans hk_cap_le
                      have hdist : (C_k + 1) * (logScale x) ^ P.d_ks =
                          C_k * (logScale x) ^ P.d_ks + (logScale x) ^ P.d_ks := by ring
                      omega
                    have hcl : Nat.clog 2 ta.R + 1 ≤ C_logRta * logScale x :=
                      (Nat.add_le_add_right (Nat.clog_mono_right 2 htaR_le) 1).trans hlogRta_le
                    have hnmS : u.n + u.m + 1 ≤ PublicInput.size x + xs.length + 1 := by
                      change u.n + u.m + 1 ≤ (u.n + u.m + 1) + xs.length + 1; omega
                    rw [htan, htam] at h1
                    calc taReg.plan.cost (ta.toFlat, xs3)
                        ≤ C_cta * (u.n + u.m + 1) * ((C_k + 1) * (logScale x) ^ P.d_ks) *
                            (C_logRta * logScale x) ^ d_cta * P2 :=
                          h1.trans (Nat.mul_le_mul_right P2 (Nat.mul_le_mul
                            (Nat.mul_le_mul_left _ htk) (Nat.pow_le_pow_left hcl d_cta)))
                      _ = C_extra * (u.n + u.m + 1) * (logScale x) ^ d_extra * P2 := by
                          dsimp only [C_extra, d_extra]; rw [mul_pow, pow_add]; ring
                      _ ≤ C_extra * (PublicInput.size x + xs.length + 1) *
                            (logScale x) ^ d_cost * P2 :=
                          Nat.mul_le_mul_right P2 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hnmS)
                            (Nat.pow_le_pow_right hlog1 (le_max_right _ _)))
                  omega
                · rw [if_neg hgate, if_neg hgate]; omega
              rw [hs23_eq]; omega
            · rw [if_neg hfin, if_neg hfin]; omega
          · rw [if_neg hem, if_neg hem]; omega
        · rw [if_neg hpre, if_neg hpre]; omega
      dsimp only [stBiBranchRegion]
      simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
        VerifiedRegion.action_cost]
      rw [unifiedBuildInvDegKeepFn_eq u]
      dsimp only
      have hvr' : (stVerifyAndRunRegion dcReg taReg).plan.cost
            (DirectedCutData.toFlat d, ySolve, caps, xs2, xs3) ≤
          (stVerifyAndRunRegion dcReg fscTrivTaReg).plan.cost
            (DirectedCutData.toFlat d, ySolve, caps, xs2, xs3) +
            C_extra * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost * P2 := hvr
      have huf : (u.toFlat.1.1, u.toFlat.1.2.1, u.toFlat.1.2.2.1) = (u.n, u.m, u.U) := rfl
      rw [huf]
      dsimp only [d, caps, xs1, xs2, xs3, ySolve] at hvr'
      omega
    · rw [if_neg hbi, if_neg hbi]; omega
  calc (stFullRegionImpl P solveReg dcReg taReg).plan.cost
        (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs)
      ≤ C_0 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost * P2 +
          C_extra * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost * P2 :=
        hdiff.trans (Nat.add_le_add_right h0_le _)
    _ = C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost * P2 := by
        dsimp only [C_cost]; ring

/-! ### 4.5 Almost-Linear (`m^{1 + o(1)}`) Monte Carlo Word-RAM Solvability -/

/-- Uniform almost-linear (`m^{1 + o(1)}`) Monte Carlo portable-IR solvability on
`UnifiedVertexCutInput`: halting time `C_time * size * (logScale)^d_time * 2^(√(clog 2 n) + 2)`
and Monte Carlo failure probability `≤ R⁻ᵃ`. -/
def SolvesAlmostLinearMC (accepts : UnifiedVertexCutInput → Output → Prop) (a : ℕ) : Prop :=
  ∃ (C_time d_time : ℕ) (bits : Budget)
    (bad : Trial UnifiedVertexCutInput bits.eval → Prop)
    (run : List ℕ × List ℕ → Output) (pSol : Formalgo.Lib.IR.Prog)
    (solBudget : List ℕ × List ℕ → ℕ),
    Nonempty (MachineKit.Portable.Certificate pSol ⟨fun z y => y = run z⟩ solBudget) ∧
    (∀ x : UnifiedVertexCutInput,
      bits.eval x ≤ C_time * PublicInput.size x * (logScale x) ^ d_time *
        2 ^ (Nat.sqrt (Nat.clog 2 x.1.n) + 2)) ∧
    (∀ x : UnifiedVertexCutInput,
      failureProbability bad x ≤ 1 / (PublicInput.R x : ℚ) ^ a) ∧
    (∀ t : Trial UnifiedVertexCutInput bits.eval, ¬ bad t →
      let y := run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode t.input),
        (List.ofFn t.bits).map Fin.val)
      y.1 = 1 ∧ accepts t.input y) ∧
    (∀ t : Trial UnifiedVertexCutInput bits.eval,
      solBudget (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode t.input),
        (List.ofFn t.bits).map Fin.val) ≤
        C_time * PublicInput.size t.input * (logScale t.input) ^ d_time *
          2 ^ (Nat.sqrt (Nat.clog 2 t.input.1.n) + 2))

/-- Post-composition monotonicity for `SolvesAlmostLinearMC`. -/
theorem SolvesAlmostLinearMC.mono {accepts accepts' : UnifiedVertexCutInput → Output → Prop} {a : ℕ}
    (himp : ∀ x y, accepts x y → accepts' x y)
    (h : SolvesAlmostLinearMC accepts a) :
    SolvesAlmostLinearMC accepts' a := by
  obtain ⟨C_time, d_time, bits, bad, run, pSol, solBudget, hcert, hle, hfail, hsol, hhalt⟩ := h
  refine ⟨C_time, d_time, bits, bad, run, pSol, solBudget, hcert, hle, hfail,
    fun t hnb => ?_, hhalt⟩
  obtain ⟨hflag, hacc⟩ := hsol t hnb
  exact ⟨hflag, himp t.input _ hacc⟩

/-- General Monte Carlo almost-linear Word-RAM compilation theorem: lifts any compiled
`VerifiedRegion run` on `UnifiedVertexCutInput` with `m^{1 + o(1)}` cost and risk `≤ R⁻ᵃ` to
`SolvesAlmostLinearMC accepts a`. -/
theorem solvesAlmostLinearMC_of_region
    {accepts : UnifiedVertexCutInput → Output → Prop} {a : ℕ}
    {run : List ℕ × List ℕ → Output}
    (R_reg : VerifiedRegion run)
    (C_tape d_tape C_cost d_cost C_enc d_enc C_sz : ℕ)
    (hsize_pos : ∀ x : UnifiedVertexCutInput, 1 ≤ PublicInput.size x)
    (hR_two : ∀ x : UnifiedVertexCutInput, 2 ≤ PublicInput.R x)
    (hsize_le_R : ∀ x : UnifiedVertexCutInput, PublicInput.size x ≤ (PublicInput.R x + 2) ^ C_sz)
    (henc_len : ∀ x : UnifiedVertexCutInput,
      (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
        C_enc * (PublicInput.size x + 1) * (logScale x) ^ d_enc)
    (henc_met : ∀ x : UnifiedVertexCutInput,
      inputMetric (PublicInput.encode x) ≤
        C_enc * (PublicInput.R x + PublicInput.size x + 2) ^ d_enc)
    (hcost : ∀ (x : UnifiedVertexCutInput) (xs : List ℕ),
      R_reg.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
        C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost *
          2 ^ (Nat.sqrt (Nat.clog 2 x.1.n) + 2))
    (hrisk : ∀ (x : UnifiedVertexCutInput) (N : ℕ),
      C_tape * PublicInput.size x * (logScale x) ^ d_tape ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
              bs.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ accepts x y) :
    SolvesAlmostLinearMC accepts a := by
  classical
  let C_b : ℕ := max 1 C_tape
  let bits : Budget := ⟨C_b, d_tape⟩
  have hbits_ge : ∀ x : UnifiedVertexCutInput,
      C_tape * PublicInput.size x * (logScale x) ^ d_tape ≤ bits.eval x :=
    fun x => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 C_tape))
  let C_ld : ℕ := 3
  let badBool (x : UnifiedVertexCutInput) : List Bool → Prop :=
    Classical.choose (hrisk x (bits.eval x) (hbits_ge x))
  let goodTape (x : UnifiedVertexCutInput) (fs : List (Fin 2)) : Prop :=
    ¬ badBool x (fs.map fun c => decide (c.val = 1))
  let bad : Trial UnifiedVertexCutInput bits.eval → Prop :=
    fun t => ¬ goodTape t.input (List.ofFn t.bits)
  let d_time : ℕ := max d_enc (d_cost + d_tape)
  let C_time : ℕ := C_b + C_ld * (2 * C_enc + C_b + C_cost * (C_b + 2) + 2) + 2
  have fin2_rt : ∀ c : Fin 2, (if decide (c.val = 1) then (1 : ℕ) else 0) = c.val := by
    intro c; fin_cases c <;> decide
  have fin2_bt : ∀ b : Bool, decide ((if b then (1 : Fin 2) else 0).val = 1) = b := by
    intro b; cases b <;> decide
  have hcert : MachineKit.Portable.Certificate R_reg.code.program ⟨fun z y => y = run z⟩
      (MachineKit.Control.total R_reg.plan.cost) := by
    letI := R_reg.growth
    exact R_reg.code.certificate R_reg.plan.correct
  refine ⟨C_time, d_time, bits, bad, run, R_reg.code.program,
    MachineKit.Control.total R_reg.plan.cost, ⟨hcert⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold Budget.eval
    have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
    have hP2 : 1 ≤ 2 ^ (Nat.sqrt (Nat.clog 2 x.1.n) + 2) := Nat.one_le_pow _ _ (by decide)
    have hC : C_b ≤ C_time := by dsimp only [C_time]; omega
    have hd : d_tape ≤ d_time := le_trans (Nat.le_add_left _ _) (le_max_right _ _)
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ hC)
      (Nat.pow_le_pow_right hlog1 hd)).trans (Nat.le_mul_of_pos_right _ hP2)
  · intro x
    have hspec := Classical.choose_spec (hrisk x (bits.eval x) (hbits_ge x))
    have heq_pred :
        (fun bs : List Bool => ¬ goodTape x (bs.map fun b => if b then (1 : Fin 2) else 0)) =
          badBool x := by
      funext bs; dsimp only [goodTape]; rw [List.map_map]
      have hrt : (List.map ((fun c : Fin 2 => decide (c.val = 1)) ∘
          fun b : Bool => if b then (1 : Fin 2) else 0) bs) = bs := by
        induction bs with
        | nil => rfl
        | cons b t ih => simp only [List.map_cons, Function.comp, fin2_bt, ih]
      rw [hrt, not_not]
    exact BlockFlow.Word.Program.CoreExitMag.failureProbability_le_of_tapeFraction
      (goodTape x) x a (by rw [heq_pred]; exact ENNReal.ofReal_le_ofReal hspec.1)
  · intro t hnb
    have hgood : goodTape t.input (List.ofFn t.bits) := by
      dsimp only [bad] at hnb; exact not_not.mp hnb
    have hspec := Classical.choose_spec (hrisk t.input (bits.eval t.input) (hbits_ge t.input))
    let bs : List Bool := (List.ofFn t.bits).map fun c => decide (c.val = 1)
    have hbs_len : bs.length = bits.eval t.input := by simp [bs]
    have hmap : bs.map (fun b => if b then (1 : ℕ) else 0) = (List.ofFn t.bits).map Fin.val := by
      dsimp only [bs]; rw [List.map_map]; congr 1; funext c; exact fin2_rt c
    have hok := hspec.2 bs hbs_len hgood
    rwa [hmap] at hok
  · intro t
    set x := t.input
    set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    set xs := (List.ofFn t.bits).map Fin.val
    have htot : MachineKit.Control.total R_reg.plan.cost (raw, xs) ≤
        C_ld * (raw.length + xs.length + R_reg.plan.cost (raw, xs) + 1) := by
      unfold MachineKit.Control.total MachineKit.Control.words
      have hlen : (Formalgo.Code.encode (Value := ℕ) (raw, xs)).length =
          raw.length + xs.length + 2 := by
        change (Formalgo.Code.encode (Value := ℕ) raw ++
          Formalgo.Code.encode (Value := ℕ) xs).length = _
        rw [BlockFlow.Word.Program.CoreRawLoader.code_list_nat,
          BlockFlow.Word.Program.CoreRawLoader.code_list_nat]
        simp; omega
      rw [hlen]; dsimp only [C_ld]; omega
    refine htot.trans ?_
    set P2 := 2 ^ (Nat.sqrt (Nat.clog 2 x.1.n) + 2)
    have hP2 : 1 ≤ P2 := Nat.one_le_pow _ _ (by decide)
    have hxs : xs.length = bits.eval x := by simp [xs, x]
    have hS1 : 1 ≤ PublicInput.size x := hsize_pos x
    have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
    have hraw : raw.length ≤ 2 * C_enc * PublicInput.size x * (logScale x) ^ d_time * P2 := by
      refine (henc_len x).trans ?_
      have h1 : PublicInput.size x + 1 ≤ 2 * PublicInput.size x := by omega
      have h2 : (logScale x) ^ d_enc ≤ (logScale x) ^ d_time :=
        Nat.pow_le_pow_right hlog1 (le_max_left _ _)
      calc C_enc * (PublicInput.size x + 1) * (logScale x) ^ d_enc
          ≤ C_enc * (2 * PublicInput.size x) * (logScale x) ^ d_time :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
        _ = 2 * C_enc * PublicInput.size x * (logScale x) ^ d_time := by ring
        _ ≤ 2 * C_enc * PublicInput.size x * (logScale x) ^ d_time * P2 :=
            Nat.le_mul_of_pos_right _ hP2
    have hxs_le : xs.length ≤ C_b * PublicInput.size x * (logScale x) ^ d_time * P2 := by
      rw [hxs]; unfold Budget.eval
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1
        (le_trans (Nat.le_add_left _ _) (le_max_right _ _)))).trans (Nat.le_mul_of_pos_right _ hP2)
    have hcost_le : R_reg.plan.cost (raw, xs) ≤
        C_cost * (C_b + 2) * PublicInput.size x * (logScale x) ^ d_time * P2 := by
      refine (hcost x xs).trans ?_
      rw [hxs]
      have hlogt : 1 ≤ (logScale x) ^ d_tape := Nat.one_le_pow _ _ hlog1
      have hsum : PublicInput.size x + bits.eval x + 1 ≤
          (C_b + 2) * PublicInput.size x * (logScale x) ^ d_tape := by
        unfold Budget.eval; dsimp only [bits]
        have hS : PublicInput.size x ≤ PublicInput.size x * (logScale x) ^ d_tape :=
          Nat.le_mul_of_pos_right _ hlogt
        have h1 : 1 ≤ PublicInput.size x * (logScale x) ^ d_tape := Nat.mul_pos hS1 hlogt
        have hdist : (C_b + 2) * PublicInput.size x * (logScale x) ^ d_tape =
            C_b * PublicInput.size x * (logScale x) ^ d_tape +
            PublicInput.size x * (logScale x) ^ d_tape +
            PublicInput.size x * (logScale x) ^ d_tape := by ring
        omega
      have hd : (logScale x) ^ (d_tape + d_cost) ≤ (logScale x) ^ d_time :=
        Nat.pow_le_pow_right hlog1 (by dsimp only [d_time]; omega)
      calc C_cost * (PublicInput.size x + bits.eval x + 1) * (logScale x) ^ d_cost * P2
          ≤ C_cost * ((C_b + 2) * PublicInput.size x * (logScale x) ^ d_tape) *
              (logScale x) ^ d_cost * P2 :=
            Nat.mul_le_mul_right P2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum))
        _ = C_cost * (C_b + 2) * PublicInput.size x * (logScale x) ^ (d_tape + d_cost) * P2 := by
            rw [pow_add]; ring
        _ ≤ C_cost * (C_b + 2) * PublicInput.size x * (logScale x) ^ d_time * P2 :=
            Nat.mul_le_mul_right P2 (Nat.mul_le_mul_left _ hd)
    have h1_le : 1 ≤ PublicInput.size x * (logScale x) ^ d_time * P2 :=
      Nat.mul_pos (Nat.mul_pos hS1 (Nat.one_le_pow _ _ hlog1)) hP2
    have hsum_all : raw.length + xs.length + R_reg.plan.cost (raw, xs) + 1 ≤
        (2 * C_enc + C_b + C_cost * (C_b + 2) + 2) *
          PublicInput.size x * (logScale x) ^ d_time * P2 := by
      have hdist : (2 * C_enc + C_b + C_cost * (C_b + 2) + 2) *
            PublicInput.size x * (logScale x) ^ d_time * P2 =
          2 * C_enc * PublicInput.size x * (logScale x) ^ d_time * P2 +
          C_b * PublicInput.size x * (logScale x) ^ d_time * P2 +
          C_cost * (C_b + 2) * PublicInput.size x * (logScale x) ^ d_time * P2 +
          2 * (PublicInput.size x * (logScale x) ^ d_time * P2) := by ring
      omega
    calc C_ld * (raw.length + xs.length + R_reg.plan.cost (raw, xs) + 1)
        ≤ C_ld * ((2 * C_enc + C_b + C_cost * (C_b + 2) + 2) *
            PublicInput.size x * (logScale x) ^ d_time * P2) := Nat.mul_le_mul_left _ hsum_all
      _ = (C_ld * (2 * C_enc + C_b + C_cost * (C_b + 2) + 2)) *
            PublicInput.size x * (logScale x) ^ d_time * P2 := by ring
      _ ≤ C_time * PublicInput.size x * (logScale x) ^ d_time * P2 :=
          Nat.mul_le_mul_right P2 (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (by dsimp only [C_time]; omega)))

/-! ### 4.6 `tSpectralFarSetsCutAlmostLinear` & All 4 UNRESTRICTED Corollaries -/

/-- Acceptance predicate for the combined almost-linear (`m^{1 + o(1)}`) `FarSets` + dual-length
sign-projection algorithm: simultaneously captures Branch B (unconditional `dualSignEdgeFactor`)
and Branch A (`2^{√(log n)}`-capped `FarSets`) on the SAME balanced cut! -/
def FarSetsAlmostLinearAccepts (x : UnifiedVertexCutInput) (y : Output) : Prop :=
  let u := x.1
  let d := u.toInvDegCutData
  let hd := UnifiedVertexCutData.toInvDegCutData_valid x.2
  let G := u.toDigraph
  let S := Output.cutSet (n := u.n) y
  let L_ub := Real.sqrt (6 * (d.targetGamma hd + u.δEff)) *
    Real.sqrt ((u.m : ℝ) + (u.n : ℝ)) + u.δEff
  ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
    y.2.2.1.length = u.n ∧
    9 * u.n ≤ 671088640 * min S.card Sᶜ.card ∧
    ((G.outBoundary S).card : ℝ) ≤
      64 * dualSignEdgeFactor u.m (10240 / 9) * L_ub + 32 * (u.n : ℝ) * u.δEff ∧
    (∀ {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj],
      IsInducedMinorFree H Γ →
      h ≤ 2 ^ Nat.sqrt (Nat.clog 2 u.n) →
      H.edgeFinset.card ≤ 2 ^ Nat.sqrt (Nat.clog 2 u.n) →
      ((G.outBoundary S).card : ℝ) ≤
        180000000 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) * L_ub) ∧
    (∀ {D : ℝ}, 1 ≤ D → HasHereditaryL1AvgDistortion Γ D →
      2 * Real.exp (2065 * D) < (2 ^ Nat.sqrt (Nat.clog 2 u.n) : ℝ) / 32 →
      ((G.outBoundary S).card : ℝ) ≤ 400000000000 * D * L_ub)

/-- **Reusable Compiled Almost-Linear (`m^{1 + o(1)}`) Core Region
(`spectralFarSetsAlmostLinearCoreRegion`)**. -/
theorem spectralFarSetsAlmostLinearCoreRegion (a : ℕ) :
    ∃ (run : List ℕ × List ℕ → Output) (reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost : ℕ),
      (∀ (x : UnifiedVertexCutInput) (xs : List ℕ),
        reg.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
          C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost *
            2 ^ (Nat.sqrt (Nat.clog 2 x.1.n) + 2)) ∧
      (∀ (x : UnifiedVertexCutInput) (N : ℕ),
        C_tape * PublicInput.size x * (logScale x) ^ d_tape ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              let y := run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
                bs.map fun b => if b then 1 else 0)
              y.1 = 1 ∧ FarSetsAlmostLinearAccepts x y) := by
  obtain ⟨solveRun, solveReg, C_ts, d_ts, C_cs, d_cs, C_ms, d_ms, C_ks, d_ks, hSolve⟩ :=
    spectralSolveCoreRegion (a + 2)
  obtain ⟨dcRun, dcReg, C_td, d_td, C_cd, d_cd, C_md, d_md, hDc⟩ :=
    dualCertSolverRegion (a + 2)
  obtain ⟨baseRun, baseReg, C_tb, d_tb, C_cb, d_cb, hBase⟩ :=
    roundCoreRegion_dualLen (a + 2)
  let P : StParams :=
    { C_ts := C_ts, d_ts := d_ts, C_ms := C_ms, d_ms := d_ms, C_ks := C_ks, d_ks := d_ks,
      C_td := C_td, d_td := d_td, C_md := C_md, d_md := d_md,
      C_tt := C_tb * 6 ^ d_tb, d_tt := d_tb }
  let taRegAL := fsALCombinedReg baseReg
  let C_al := 2000200 + C_cb * 6 ^ d_cb
  let d_al := max 2 d_cb
  obtain ⟨C_cost, d_cost, hcost⟩ := stFull_cost_bound_almostLinear P C_cs d_cs C_cd d_cd C_al d_al
    solveReg dcReg taRegAL
    (fun xS xs => (hSolve xS).2.1 xs)
    (fun dc hdc xs hf => (hDc dc hdc).1 xs hf)
    (fun dc hdc xs => (hDc dc hdc).2.2.1 xs)
    (fun dc hdc xs => (hDc dc hdc).2.2.2.1 xs)
    (fun ta hta xs => fsALCombinedReg_cost baseReg C_cb d_cb
      (fun I hI xs' => (hBase I hI).2.1 xs') ta hta xs)
  obtain ⟨C_L1, _, _, _, _, C_L2, _, _, _, C_L3, _, _, _, _, _, _, _, _, _, _, hpb⟩ :=
    stCaps_poly_bounds P
  let d_tape := max P.d_ts (max P.d_td (P.d_ks + P.d_tt))
  let C_tape := C_L1 + C_L2 + C_L3
  refine ⟨stFullRunFn P solveRun dcRun (fsALCombinedFn baseRun),
    stFullRegionImpl P solveReg dcReg taRegAL, C_tape, d_tape, C_cost, d_cost, hcost,
    fun x N hN => ?_⟩
  obtain ⟨_, hRu_le_RS, _, hL1_eq, hL1_le, hk_ge, _, hM_ge, _, _, hL2_le, _, _, hL3_le⟩ := hpb x
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hL123_le : (stCapNums P (x.1.n, x.1.m, x.1.U)).L1 +
      (stCapNums P (x.1.n, x.1.m, x.1.U)).L2 + (stCapNums P (x.1.n, x.1.m, x.1.U)).L3 ≤ N := by
    have h1 : (stCapNums P (x.1.n, x.1.m, x.1.U)).L1 ≤
        C_L1 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape :=
      hL1_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_left _ _)))
    have h2 : (stCapNums P (x.1.n, x.1.m, x.1.U)).L2 ≤
        C_L2 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape :=
      hL2_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1
        ((le_max_left _ _).trans (le_max_right _ _))))
    have h3 : (stCapNums P (x.1.n, x.1.m, x.1.U)).L3 ≤
        C_L3 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape :=
      hL3_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1
        ((le_max_right _ _).trans (le_max_right _ _))))
    have hdist : C_tape * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape =
        C_L1 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape +
        C_L2 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape +
        C_L3 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape := by dsimp only [C_tape]; ring
    change C_tape * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape ≤ N at hN
    omega
  exact fscFull_risk_of_stage3 a P solveRun dcRun (fsALCombinedFn baseRun)
    (fun ta y =>
      y.1 = 1 ∧ y.2.2.1.length = ta.n ∧
      9 * ta.n ≤ 671088640 *
        min (Output.cutSet (n := ta.n) y).card (Output.cutSet (n := ta.n) y)ᶜ.card ∧
      ((ta.toDigraph.outBoundary (Output.cutSet (n := ta.n) y)).card : ℝ) ≤
        64 * dualSignEdgeFactor ta.m (10240 / 9) * (∑ v : Fin ta.n, ta.ellReal v) +
          32 * (ta.n : ℝ) * ta.deltaReal ∧
      (∀ {Γ : SimpleGraph (Fin ta.n)}, IsBidirectedOf ta.toDigraph Γ →
        (∀ {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj],
          IsInducedMinorFree H Γ →
          h ≤ 2 ^ Nat.sqrt (Nat.clog 2 ta.n) →
          H.edgeFinset.card ≤ 2 ^ Nat.sqrt (Nat.clog 2 ta.n) →
          ((ta.toDigraph.outBoundary (Output.cutSet (n := ta.n) y)).card : ℝ) ≤
            180000000 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
              (∑ v : Fin ta.n, ta.ellReal v)) ∧
        (∀ {D : ℝ}, 1 ≤ D → HasHereditaryL1AvgDistortion Γ D →
          2 * Real.exp (2065 * D) < ((2 ^ Nat.sqrt (Nat.clog 2 ta.n) : ℕ) : ℝ) / 32 →
          ((ta.toDigraph.outBoundary (Output.cutSet (n := ta.n) y)).card : ℝ) ≤
            400000000000 * D * (∑ v : Fin ta.n, ta.ellReal v))))
    FarSetsAlmostLinearAccepts
    (fun x' _ hno Γ hbi => (hno ⟨Γ, hbi⟩).elim)
    (fun xS xs => (hSolve xS).2.2.1 xs)
    (fun xS xs => (hSolve xS).2.2.2.1 xs)
    (fun xS N' hN' => (hSolve xS).2.2.2.2 N' hN')
    (fun dc hdc xs hf => (hDc dc hdc).1 xs hf)
    (fun dc hdc xs => (hDc dc hdc).2.2.2.1 xs)
    (fun dc hdc N' hN' => (hDc dc hdc).2.2.2.2 N' hN')
    (fun ta hta hkap N' hN' =>
      fsALCombined_risk a baseRun C_tb d_tb
        (fun I hI => (hBase I hI).2.2) ta hta hkap N' hN')
    (fun u hu ta hta htan htam hth _ hdel hsum_ell y hy => by
      obtain ⟨hflag, hlen, hbal, hbndB, hA⟩ := hy
      refine ⟨hflag, fun Γ hbi => ?_⟩
      obtain ⟨hbi_ta, hcards⟩ := fscTransfer_ta_to_u htan htam hth hbi
      obtain ⟨hScard, hSccard, hbnd_eq⟩ := hcards y
      obtain ⟨hcl1, hcl2⟩ := hA hbi_ta
      rw [hScard, hSccard] at hbal; rw [htan] at hlen hbal
      have htan_r : (ta.n : ℝ) = (u.n : ℝ) := congrArg Nat.cast htan
      rw [hbnd_eq, htam, htan_r, hdel] at hbndB
      have hB_le : ((u.toDigraph.outBoundary (Output.cutSet (n := u.n) y)).card : ℝ) ≤
          64 * dualSignEdgeFactor u.m (10240 / 9) *
            (Real.sqrt (6 * (u.toInvDegCutData.targetGamma
                (UnifiedVertexCutData.toInvDegCutData_valid hu) + u.δEff)) *
              Real.sqrt ((u.m : ℝ) + (u.n : ℝ)) + u.δEff) +
            32 * (u.n : ℝ) * u.δEff := by
        have hmul := mul_le_mul_of_nonneg_left hsum_ell
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) (dualSignEdgeFactor_nonneg u.m (10240 / 9)))
        linarith
      refine ⟨hlen, hbal, hB_le, ?_, ?_⟩
      · intro h H _ hfree hh he
        have hfree_ta : IsInducedMinorFree H (Γ.comap (finCongr htan).toEmbedding) :=
          hfree.comap (finCongr htan).toEmbedding
        have h1 := hcl1 H hfree_ta (by rw [htan]; exact hh) (by rw [htan]; exact he)
        rw [hbnd_eq] at h1
        have hlog_nn := le_of_lt (lt_trans zero_lt_one (fscLog4M_gt_one H))
        exact h1.trans (mul_le_mul_of_nonneg_left hsum_ell (by positivity))
      · intro D hD hL1 hD_cap
        have hL1_ta : HasHereditaryL1AvgDistortion (Γ.comap (finCongr htan).toEmbedding) D :=
          inducedSubgraph_hasHereditaryL1AvgDistortion (finCongr htan).toEmbedding hL1
        have hD_cap' : 2 * Real.exp (2065 * D) <
            ((2 ^ Nat.sqrt (Nat.clog 2 ta.n) : ℕ) : ℝ) / 32 := by
          rw [htan]; push_cast; exact hD_cap
        have h1 := hcl2 hD hL1_ta hD_cap'
        rw [hbnd_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hsum_ell (by positivity)))
    x.1 x.2 N hL123_le hRu_le_RS hL1_eq hk_ge hM_ge

/-- **Compiled Unconditional Unrestricted Almost-Linear (`m^{1 + o(1)}`) End-to-End Word-RAM
`FarSets` Spectral Cut Algorithm (`tSpectralFarSetsCutAlmostLinear`):**
parameter-free on `UnifiedVertexCutInput`, ZERO size cap on `H` or `D`, ZERO `Γ.Connected`,
ZERO `√(log m)`! -/
theorem tSpectralFarSetsCutAlmostLinear (a : ℕ) :
    SolvesAlmostLinearMC FarSetsAlmostLinearAccepts a := by
  obtain ⟨_, reg, C_tape, d_tape, C_cost, d_cost, hcost, hrisk⟩ :=
    spectralFarSetsAlmostLinearCoreRegion a
  refine solvesAlmostLinearMC_of_region reg C_tape d_tape C_cost d_cost 20 2 1
    (fun x => by change 1 ≤ x.1.n + x.1.m + 1; omega)
    (fun x => by change 2 ≤ 2 * (2 + x.1.n + x.1.m + x.1.U); omega)
    (fun x => by
      change x.1.n + x.1.m + 1 ≤ (2 * (2 + x.1.n + x.1.m + x.1.U) + 2) ^ 1
      rw [pow_one]; omega)
    (fun x => by
      have hlen := stUnified_encode_len_eq x.1
      have hlog1 : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ (by unfold logScale; omega)
      change (Formalgo.Code.encode (Value := ℕ) x.1.sections).length ≤ _
      rw [hlen]
      calc 8 + 3 * x.1.m ≤ 20 * (PublicInput.size x + 1) * 1 := by
            change 8 + 3 * x.1.m ≤ 20 * ((x.1.n + x.1.m + 1) + 1) * 1; omega
        _ ≤ 20 * (PublicInput.size x + 1) * (logScale x) ^ 2 := Nat.mul_le_mul_left _ hlog1)
    (fun x => stUnified_encode_metric_le x)
    hcost hrisk

/-- Helper: on any bidirected simple graph (`2 ≤ n`), `dualSignEdgeFactor m (10240 / 9)` is at
most `76 + 2 * Nat.sqrt (Nat.clog 2 n)`. -/
private theorem fscDualSignFactor_le_sqrt_clog {n m : ℕ} (hn2 : 2 ≤ n)
    {G : DSDigraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ) :
    dualSignEdgeFactor m (10240 / 9) ≤ 76 + 2 * (Nat.sqrt (Nat.clog 2 n) : ℝ) := by
  have hm_le : m ≤ n * n := by
    have hinj : Function.Injective (fun e : Fin m => (G.tail e, G.head e)) := fun e₁ e₂ h =>
      hbi.injective e₁ e₂ (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2
    have hcard := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_fin, Fintype.card_prod] using hcard
  have hn_pow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have harg_nat : 20000 * (m + 1) ≤ 2 ^ (16 + 2 * Nat.clog 2 n) := by
    have hm1 : m + 1 ≤ 2 * (n * n) := by nlinarith
    have hnn : n * n ≤ 2 ^ (2 * Nat.clog 2 n) := by
      rw [two_mul, pow_add]; exact Nat.mul_le_mul hn_pow hn_pow
    have h16 : 40000 ≤ 2 ^ 16 := by decide
    calc 20000 * (m + 1) ≤ 20000 * (2 * (n * n)) := Nat.mul_le_mul_left _ hm1
      _ = 40000 * (n * n) := by ring
      _ ≤ 2 ^ 16 * 2 ^ (2 * Nat.clog 2 n) := Nat.mul_le_mul h16 hnn
      _ = 2 ^ (16 + 2 * Nat.clog 2 n) := (pow_add 2 16 _).symm
  have harg_real : (20000 : ℝ) * ((m : ℝ) + 1) ≤ (2 : ℝ) ^ (16 + 2 * Nat.clog 2 n) := by
    exact_mod_cast harg_nat
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog_le : Real.log (20000 * ((m : ℝ) + 1)) ≤ (16 : ℝ) + 2 * (Nat.clog 2 n : ℝ) := by
    calc Real.log (20000 * ((m : ℝ) + 1))
        ≤ Real.log ((2 : ℝ) ^ (16 + 2 * Nat.clog 2 n)) := Real.log_le_log (by positivity) harg_real
      _ = ((16 + 2 * Nat.clog 2 n : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
      _ ≤ ((16 + 2 * Nat.clog 2 n : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg _)
      _ = 16 + 2 * (Nat.clog 2 n : ℝ) := by push_cast; ring
  have hcl_sq : (Nat.clog 2 n : ℝ) ≤ ((Nat.sqrt (Nat.clog 2 n) : ℝ) + 1) ^ 2 := by
    have hle : Nat.clog 2 n ≤ (Nat.sqrt (Nat.clog 2 n) + 1) ^ 2 := by
      rw [sq]; exact le_of_lt (Nat.lt_succ_sqrt (Nat.clog 2 n))
    exact_mod_cast hle
  have hsq1 : Real.sqrt (2 * Real.log (20000 * ((m : ℝ) + 1))) ≤
      8 + 2 * (Nat.sqrt (Nat.clog 2 n) : ℝ) := by
    have hs_nn : (0 : ℝ) ≤ (Nat.sqrt (Nat.clog 2 n) : ℝ) := Nat.cast_nonneg _
    have hle : 2 * Real.log (20000 * ((m : ℝ) + 1)) ≤
        (8 + 2 * (Nat.sqrt (Nat.clog 2 n) : ℝ)) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by linarith))
  have hsq2 : 2 * Real.sqrt (10240 / 9 : ℝ) ≤ 68 := by
    have h1 : Real.sqrt (10240 / 9 : ℝ) ≤ 34 :=
      (Real.sqrt_le_sqrt (by norm_num : (10240 / 9 : ℝ) ≤ 34 ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))
    linarith
  unfold dualSignEdgeFactor
  linarith

/-- Linearization helper with an additive `32 * n * δEff` term (giving `33 * n * δEff`). -/
private theorem fscOutBoundary_linearize_add32 {n m : ℕ} (G : DSDigraph n m) (S : Finset (Fin n))
    (hn1 : 1 ≤ n) {K γ γ_ub δEff : ℝ}
    (hK : 0 ≤ K) (hγ_ub : 1 ≤ γ_ub) (hγ_le : γ ≤ γ_ub) (hδ_nn : 0 ≤ δEff)
    (hbnd : ((G.outBoundary S).card : ℝ) ≤
      K * (Real.sqrt (6 * (γ + δEff)) * Real.sqrt ((m : ℝ) + (n : ℝ)) + δEff) +
        32 * (n : ℝ) * δEff) :
    ((G.outBoundary S).card : ℝ) ≤
      5 * K * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) + 33 * (n : ℝ) * δEff := by
  have hsq1 : (1 : ℝ) ≤ Real.sqrt γ_ub := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hγ_ub
  have hsq2 : (1 : ℝ) ≤ Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith)
  have hmain_nn : 0 ≤ 5 * K * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by positivity
  by_cases hδ1 : 1 ≤ δEff
  · have hcard : ((G.outBoundary S).card : ℝ) ≤ (n : ℝ) := by
      have hle : (G.outBoundary S).card ≤ n :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      exact_mod_cast hle
    have hmul : (n : ℝ) ≤ (n : ℝ) * δEff := le_mul_of_one_le_right (Nat.cast_nonneg n) hδ1
    linarith
  · push Not at hδ1
    have hsq_le : Real.sqrt (6 * (γ + δEff)) ≤ 4 * Real.sqrt γ_ub := by
      calc Real.sqrt (6 * (γ + δEff))
          ≤ Real.sqrt (16 * γ_ub) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt (4 ^ 2 * γ_ub) := by norm_num
        _ = 4 * Real.sqrt γ_ub := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hmn_le : Real.sqrt ((m : ℝ) + (n : ℝ)) ≤ Real.sqrt (2 * (m : ℝ) + (n : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hprod1 : Real.sqrt (6 * (γ + δEff)) * Real.sqrt ((m : ℝ) + (n : ℝ)) ≤
        4 * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by
      calc _ ≤ (4 * Real.sqrt γ_ub) * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) :=
            mul_le_mul hsq_le hmn_le (Real.sqrt_nonneg _) (by positivity)
        _ = 4 * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by ring
    have hprod2 : δEff ≤ Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by nlinarith
    have hall : K * (Real.sqrt (6 * (γ + δEff)) * Real.sqrt ((m : ℝ) + (n : ℝ)) + δEff) ≤
        5 * K * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by
      calc _ ≤ K * (4 * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) +
              Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) hK
        _ = 5 * K * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by ring
    have hnd_nn : 0 ≤ (n : ℝ) * δEff := mul_nonneg (Nat.cast_nonneg n) hδ_nn
    linarith

/-- **(UNRESTRICTED Almost-Linear `m^{1 + o(1)}` Corollary 1 — Arbitrary Induced-Minor-Free `H`):**
For **EVERY** finite simple graph `H : SimpleGraph (Fin h)` with `IsInducedMinorFree H Γ`
(**ZERO size cap on `H`, ZERO `Γ.Connected`, ZERO `4 ≤ u.n`, ZERO `√(log m)`!**),
`tSpectralFarSetsCutAlmostLinear` returns a `(9 / 671088640)`-balanced vertex separator of size
`O(√(h + |E(H)| + 1) · log²(4 · max(h, |E(H)|, 2)) · √(2m + n) + n · δEff)`. -/
theorem tSpectralFarSetsCutAlmostLinear_inducedMinorFree (a : ℕ) :
    SolvesAlmostLinearMC
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj],
            IsInducedMinorFree H Γ →
            let B := (6 : ℝ) * 10 ^ 14 *
                Real.sqrt ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) *
                (Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))) ^ 2 *
                Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              33 * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            9 * u.n ≤ 671088640 * min S.card Sᶜ.card ∧
            ((G.outBoundary S).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 9 / 671088640)) a := by
  refine (tSpectralFarSetsCutAlmostLinear a).mono fun x y hacc => ?_
  dsimp only
  intro Γ hbi h H _ hfree
  obtain ⟨hlen, hbal, hB_branch, hcl1, _⟩ := hacc Γ hbi
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  have hlog1 := fscLog4M_gt_one H
  set logM := Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
  set M_edge := (h : ℝ) + (H.edgeFinset.card : ℝ) + 1
  set L_ub := Real.sqrt (6 * (x.1.toInvDegCutData.targetGamma
      (UnifiedVertexCutData.toInvDegCutData_valid x.2) + x.1.δEff)) *
    Real.sqrt ((x.1.m : ℝ) + (x.1.n : ℝ)) + x.1.δEff
  have hL_ub_nn : 0 ≤ L_ub := by
    dsimp only [L_ub]; unfold UnifiedVertexCutData.δEff; positivity
  have hδ_nn : 0 ≤ x.1.δEff := by unfold UnifiedVertexCutData.δEff; positivity
  have hM1 : (1 : ℝ) ≤ M_edge := by
    dsimp only [M_edge]
    have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    have he0 : (0 : ℝ) ≤ (H.edgeFinset.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hcut_unr : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ) ≤
      180000000 * logM * L_ub + 32 * (x.1.n : ℝ) * x.1.δEff := by
    by_cases hcap : h ≤ 2 ^ Nat.sqrt (Nat.clog 2 x.1.n) ∧
        H.edgeFinset.card ≤ 2 ^ Nat.sqrt (Nat.clog 2 x.1.n)
    · have h1 := hcl1 H hfree hcap.1 hcap.2
      have hnd : 0 ≤ 32 * (x.1.n : ℝ) * x.1.δEff := by positivity
      linarith
    · have hgt : 2 ^ Nat.sqrt (Nat.clog 2 x.1.n) < max h H.edgeFinset.card := by
        by_contra hle; apply hcap
        exact ⟨le_trans (le_max_left _ _) (not_lt.mp hle),
          le_trans (le_max_right _ _) (not_lt.mp hle)⟩
      have hgt_r : ((2 : ℝ) ^ Nat.sqrt (Nat.clog 2 x.1.n)) ≤
          4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) := by
        have h1 : (2 ^ Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) ≤ (max h H.edgeFinset.card : ℝ) := by
          exact_mod_cast le_of_lt hgt
        have h2 : max (h : ℝ) (H.edgeFinset.card : ℝ) ≤
            max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) :=
          max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
        have h3 : (0 : ℝ) ≤ max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) := by
          exact le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
        have hcast : ((2 ^ Nat.sqrt (Nat.clog 2 x.1.n) : ℕ) : ℝ) =
            (2 : ℝ) ^ Nat.sqrt (Nat.clog 2 x.1.n) := by push_cast; rfl
        linarith
      have hlog_pow_le : (Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) * Real.log 2 ≤ logM := by
        have h1 := Real.log_le_log (by positivity) hgt_r
        rwa [Real.log_pow] at h1
      have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hsq_le : (Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) ≤ 2 * logM := by
        have hsnn : (0 : ℝ) ≤ (Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hfac := (fscDualSignFactor_le_sqrt_clog hn2 hbi).trans (by linarith :
        76 + 2 * (Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) ≤ 80 * logM)
      have h64 : 64 * dualSignEdgeFactor x.1.m (10240 / 9) ≤ 180000000 * logM := by linarith
      linarith [mul_le_mul_of_nonneg_right h64 hL_ub_nn]
  have hB : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ) ≤
      (6 : ℝ) * 10 ^ 14 * Real.sqrt M_edge * logM ^ 2 *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) + 33 * (x.1.n : ℝ) * x.1.δEff := by
    by_cases hn4 : 4 ≤ x.1.n
    · have hgam : x.1.toInvDegCutData.targetGamma
          (UnifiedVertexCutData.toInvDegCutData_valid x.2) ≤
          (620000 * logM * Real.sqrt M_edge) ^ 2 := by
        rw [stInvDeg_targetGamma_eq_vertexCost x.1 x.2]
        have h1 := inducedMinorFree_gamma_balanced_le hbi hfree
          (unifProbMeasure x.1.n (by omega)) (stUnif_le_quarter hn4)
          (stInvDeg_cV_pos x.1 x.2) (by norm_num : (0 : ℝ) < 2)
          (stInvDeg_cV_bounds x.1 x.2 hbi).2.2
        have h2 : 80000 * (1536 * logM) ^ 2 * M_edge * 2 ≤
            (620000 * logM * Real.sqrt M_edge) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
          have : 0 ≤ logM ^ 2 * M_edge := by positivity
          nlinarith
        exact h1.trans h2
      have hγ_ub_ge1 : (1 : ℝ) ≤ (620000 * logM * Real.sqrt M_edge) ^ 2 := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt M_edge := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
        have : (1 : ℝ) ≤ 620000 * logM * Real.sqrt M_edge := by nlinarith
        nlinarith
      have hlin := fscOutBoundary_linearize_add32 x.1.toDigraph (Output.cutSet (n := x.1.n) y)
        (by omega) (by positivity) hγ_ub_ge1 hgam hδ_nn hcut_unr
      rw [Real.sqrt_sq (by positivity)] at hlin
      have hcoef : 5 * (180000000 * logM) * (620000 * logM * Real.sqrt M_edge) ≤
          (6 : ℝ) * 10 ^ 14 * Real.sqrt M_edge * logM ^ 2 := by
        have hnum : (5 : ℝ) * 180000000 * 620000 ≤ (6 : ℝ) * 10 ^ 14 := by norm_num
        have hnn : 0 ≤ Real.sqrt M_edge * logM ^ 2 := by positivity
        calc 5 * (180000000 * logM) * (620000 * logM * Real.sqrt M_edge)
            = ((5 : ℝ) * 180000000 * 620000) * (Real.sqrt M_edge * logM ^ 2) := by ring
          _ ≤ ((6 : ℝ) * 10 ^ 14) * (Real.sqrt M_edge * logM ^ 2) :=
              mul_le_mul_of_nonneg_right hnum hnn
          _ = (6 : ℝ) * 10 ^ 14 * Real.sqrt M_edge * logM ^ 2 := by ring
      have hmul := mul_le_mul_of_nonneg_right hcoef
        (Real.sqrt_nonneg (2 * (x.1.m : ℝ) + (x.1.n : ℝ)))
      linarith
    · have hcard : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ) ≤ 3 := by
        have : (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card ≤ x.1.n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin x.1.n)
        exact_mod_cast (by omega : (x.1.toDigraph.outBoundary _).card ≤ 3)
      have hsqM : (1 : ℝ) ≤ Real.sqrt M_edge := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
      have hsqN : (1 : ℝ) ≤ Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by
          have h2 : (2 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast hn2
          have hm0 : (0 : ℝ) ≤ (x.1.m : ℝ) := Nat.cast_nonneg _
          linarith)
      have hlog_sq : (1 : ℝ) ≤ logM ^ 2 := by nlinarith
      have hprod : (1 : ℝ) ≤
          Real.sqrt M_edge * logM ^ 2 * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt M_edge * logM ^ 2 := by nlinarith
        nlinarith
      have hnd : 0 ≤ 33 * (x.1.n : ℝ) * x.1.δEff := by positivity
      have h3 : (3 : ℝ) ≤ (6 : ℝ) * 10 ^ 14 * (Real.sqrt M_edge * logM ^ 2 *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ))) := by
        have hnum : (3 : ℝ) ≤ (6 : ℝ) * 10 ^ 14 := by norm_num
        exact hnum.trans (le_mul_of_one_le_right (by positivity) hprod)
      linarith
  exact ⟨hlen, hbal, hB, outBoundary_to_componentSep_671088640 hn2 hbi _ hbal hB⟩

/-- **(UNRESTRICTED Almost-Linear `m^{1 + o(1)}` Corollary 2 — Generic Hereditary `L₁` Average
Distortion):** For **EVERY** `D ≥ 1` with `HasHereditaryL1AvgDistortion Γ D` (**ZERO cap on `D`,
ZERO `Γ.Connected`, ZERO `4 ≤ u.n`, ZERO `√(log m)`!**), `tSpectralFarSetsCutAlmostLinear` returns a
`(9 / 671088640)`-balanced vertex separator of size
`O(D · √(max γ_{5/3}(G, π, (deg+1)⁻¹) 1 · (2m + n)) + n · δEff)`. -/
theorem tSpectralFarSetsCutAlmostLinear_L1AvgDistortion (a : ℕ) :
    SolvesAlmostLinearMC
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {D : ℝ}, 1 ≤ D → HasHereditaryL1AvgDistortion Γ D →
            let γ := gammaKappa G π
              (vertexCostCapacities G (fun v => ((deg Γ v : ℝ) + 1)⁻¹) (fun _ => by positivity))
              (5 / 3)
            let B := (3 : ℝ) * 10 ^ 12 * D * Real.sqrt (max γ 1) *
                Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              33 * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            9 * u.n ≤ 671088640 * min S.card Sᶜ.card ∧
            ((G.outBoundary S).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 9 / 671088640)) a := by
  refine (tSpectralFarSetsCutAlmostLinear a).mono fun x y hacc => ?_
  dsimp only
  intro Γ hbi D hD hL1
  obtain ⟨hlen, hbal, hB_branch, _, hcl2⟩ := hacc Γ hbi
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  set π := unifProbMeasure x.1.n (by omega)
  set γ := gammaKappa x.1.toDigraph π
    (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
      (fun _ => by positivity)) (5 / 3)
  set L_ub := Real.sqrt (6 * (x.1.toInvDegCutData.targetGamma
      (UnifiedVertexCutData.toInvDegCutData_valid x.2) + x.1.δEff)) *
    Real.sqrt ((x.1.m : ℝ) + (x.1.n : ℝ)) + x.1.δEff
  have hL_ub_nn : 0 ≤ L_ub := by
    dsimp only [L_ub]; unfold UnifiedVertexCutData.δEff; positivity
  have hδ_nn : 0 ≤ x.1.δEff := by unfold UnifiedVertexCutData.δEff; positivity
  have hcut_unr : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ) ≤
      400000000000 * D * L_ub + 32 * (x.1.n : ℝ) * x.1.δEff := by
    by_cases hD_cap : 2 * Real.exp (2065 * D) < (2 ^ Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) / 32
    · have h1 := hcl2 hD hL1 hD_cap
      have hnd : 0 ≤ 32 * (x.1.n : ℝ) * x.1.δEff := by positivity
      linarith
    · push Not at hD_cap
      have hpow_le : (2 : ℝ) ^ Nat.sqrt (Nat.clog 2 x.1.n) ≤ 64 * Real.exp (2065 * D) := by
        have hcast : ((2 ^ Nat.sqrt (Nat.clog 2 x.1.n) : ℕ) : ℝ) =
            (2 : ℝ) ^ Nat.sqrt (Nat.clog 2 x.1.n) := by push_cast; rfl
        linarith
      have hlog_le : (Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) * Real.log 2 ≤
          6 * Real.log 2 + 2065 * D := by
        have h1 := Real.log_le_log (by positivity) hpow_le
        rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)),
          Real.log_exp] at h1
        have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
          rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith
      have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2_lt : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hsq_le : (Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) ≤ 4142 * D := by
        have hsnn : (0 : ℝ) ≤ (Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hfac := (fscDualSignFactor_le_sqrt_clog hn2 hbi).trans (by linarith :
        76 + 2 * (Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) ≤ 8360 * D)
      have h64 : 64 * dualSignEdgeFactor x.1.m (10240 / 9) ≤ 400000000000 * D := by linarith
      linarith [mul_le_mul_of_nonneg_right h64 hL_ub_nn]
  have hB : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ) ≤
      (3 : ℝ) * 10 ^ 12 * D * Real.sqrt (max γ 1) *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) + 33 * (x.1.n : ℝ) * x.1.δEff := by
    by_cases hn4 : 4 ≤ x.1.n
    · have hgam : x.1.toInvDegCutData.targetGamma
          (UnifiedVertexCutData.toInvDegCutData_valid x.2) ≤ 2 * max γ 1 :=
        (fscTargetGamma_le_two_invDeg x.1 x.2 hn4 hbi).trans
          (mul_le_mul_of_nonneg_left (le_max_left γ 1) (by norm_num))
      have hγ_ub_ge1 : (1 : ℝ) ≤ 2 * max γ 1 := by linarith [le_max_right γ 1]
      have hlin := fscOutBoundary_linearize_add32 x.1.toDigraph (Output.cutSet (n := x.1.n) y)
        (by omega) (by positivity) hγ_ub_ge1 hgam hδ_nn hcut_unr
      have hsq2 : Real.sqrt (2 * max γ 1) ≤ (3 / 2 : ℝ) * Real.sqrt (max γ 1) := by
        rw [Real.sqrt_mul (by norm_num)]
        have h2 : Real.sqrt 2 ≤ 3 / 2 := by
          calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 3 / 2 := Real.sqrt_sq (by norm_num)
        exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      have hcoef : 5 * (400000000000 * D) * Real.sqrt (2 * max γ 1) ≤
          (3 : ℝ) * 10 ^ 12 * D * Real.sqrt (max γ 1) := by
        have h1 := mul_le_mul_of_nonneg_left hsq2 (by positivity : (0 : ℝ) ≤ 5 * (400000000000 * D))
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef
        (Real.sqrt_nonneg (2 * (x.1.m : ℝ) + (x.1.n : ℝ)))
      linarith
    · have hcard : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ) ≤ 3 := by
        have : (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card ≤ x.1.n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin x.1.n)
        exact_mod_cast (by omega : (x.1.toDigraph.outBoundary _).card ≤ 3)
      have hsqG : (1 : ℝ) ≤ Real.sqrt (max γ 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (max γ 1) := Real.sqrt_le_sqrt (le_max_right γ 1)
      have hsqN : (1 : ℝ) ≤ Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by
          have h2 : (2 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast hn2
          have hm0 : (0 : ℝ) ≤ (x.1.m : ℝ) := Nat.cast_nonneg _
          linarith)
      have hprod : (1 : ℝ) ≤
          D * Real.sqrt (max γ 1) * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
        have h1 : (1 : ℝ) ≤ D * Real.sqrt (max γ 1) := by nlinarith
        nlinarith
      have hnd : 0 ≤ 33 * (x.1.n : ℝ) * x.1.δEff := by positivity
      have h3 : (3 : ℝ) ≤ (3 : ℝ) * 10 ^ 12 * (D * Real.sqrt (max γ 1) *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ))) := by
        have hnum : (3 : ℝ) ≤ (3 : ℝ) * 10 ^ 12 := by norm_num
        exact hnum.trans (le_mul_of_one_le_right (by positivity) hprod)
      linarith
  exact ⟨hlen, hbal, hB, outBoundary_to_componentSep_671088640 hn2 hbi _ hbal hB⟩

/-- **(UNRESTRICTED Almost-Linear `m^{1 + o(1)}` Corollary 3 — Generic Hereditary Line (`ℝ`)
Average Distortion):** Direct specialization of `tSpectralFarSetsCutAlmostLinear_L1AvgDistortion`
via `HasHereditaryLineAvgDistortion.toL1` (**ZERO cap on `D`, ZERO `Γ.Connected`,
ZERO `√(log m)`!**). -/
theorem tSpectralFarSetsCutAlmostLinear_lineAvgDistortion (a : ℕ) :
    SolvesAlmostLinearMC
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {D : ℝ}, 1 ≤ D → HasHereditaryLineAvgDistortion Γ D →
            let γ := gammaKappa G π
              (vertexCostCapacities G (fun v => ((deg Γ v : ℝ) + 1)⁻¹) (fun _ => by positivity))
              (5 / 3)
            let B := (3 : ℝ) * 10 ^ 12 * D * Real.sqrt (max γ 1) *
                Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              33 * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            9 * u.n ≤ 671088640 * min S.card Sᶜ.card ∧
            ((G.outBoundary S).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 9 / 671088640)) a :=
  (tSpectralFarSetsCutAlmostLinear_L1AvgDistortion a).mono fun _ _ hacc Γ hbi _ hD hline =>
    hacc Γ hbi hD hline.toL1

/-- **(UNRESTRICTED Almost-Linear `m^{1 + o(1)}` Corollary 4 — Hereditary Line Average Distortion +
Spread `Δ₀`):** For **EVERY** `D ≥ 1` and `Δ₀ > 0` (**ZERO cap on `D`, ZERO `Γ.Connected`,
ZERO `√(log m)`!**), `tSpectralFarSetsCutAlmostLinear` returns a `(9 / 671088640)`-balanced
separator of size `O(D · max (D / Δ₀) 1 · √(2m + n) + n · δEff)`
(i.e. `O(D² · √(2m + n) + n · δEff)` for `Δ₀ = Ω(1)`). -/
theorem tSpectralFarSetsCutAlmostLinear_lineAvgDistortion_spread (a : ℕ) :
    SolvesAlmostLinearMC
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {D Δ₀ : ℝ}, 1 ≤ D → 0 < Δ₀ → HasHereditaryLineAvgDistortion Γ D →
            (∀ (k : ℕ) (ι : Fin k ↪ Fin u.n) (μ : ProbMeasure k),
              (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
              (Γ.comap ι).Connected →
              let c' : Fin k → ℝ := fun i => ((deg Γ (ι i) : ℝ) + 1)⁻¹ * μ i / π (ι i)
              ∃ ℓ : Fin k → ℝ, (∀ i, 0 ≤ ℓ i) ∧
                (∑ i : Fin k, c' i * (ℓ i) ^ 2 ≤ 1) ∧
                Δ₀ ≤ avgVertexDist (Γ.comap ι) μ ℓ) →
            let B := (6 : ℝ) * 10 ^ 12 * D * max (D / Δ₀) 1 *
                Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              33 * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            9 * u.n ≤ 671088640 * min S.card Sᶜ.card ∧
            ((G.outBoundary S).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 9 / 671088640)) a := by
  refine (tSpectralFarSetsCutAlmostLinear_lineAvgDistortion a).mono fun x y hacc => ?_
  dsimp only
  intro Γ hbi D Δ₀ hD hΔ₀ hline hspread
  obtain ⟨hlen, hbal, hcut, _⟩ := hacc Γ hbi hD hline
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  set π := unifProbMeasure x.1.n (by omega)
  have hpi2 : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := fun v => by
    unfold π unifProbMeasure; dsimp only
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
  have hγ_le : gammaKappa x.1.toDigraph π
      (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
        (fun _ => by positivity)) (5 / 3) ≤ 4 * D ^ 2 / Δ₀ ^ 2 := by
    refine gamma_balanced_le_of_lineAvgDistortion hbi π hpi2 (fun _ => by positivity)
      hΔ₀ (by linarith) fun k ι μ hμ hconn => ?_
    obtain ⟨ℓ, hℓ, hbud, havg⟩ := hspread k ι μ hμ hconn
    obtain ⟨g, hLip, hspr⟩ := hline k ι μ ℓ hconn hℓ
    exact ⟨ℓ, g, hℓ, hbud, havg, hLip, hspr⟩
  have hmax_le : max (gammaKappa x.1.toDigraph π
      (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
        (fun _ => by positivity)) (5 / 3)) 1 ≤ (2 * max (D / Δ₀) 1) ^ 2 := by
    refine max_le (hγ_le.trans ?_) ?_
    · have h1 : 4 * D ^ 2 / Δ₀ ^ 2 = (2 * (D / Δ₀)) ^ 2 := by ring
      rw [h1]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) 2
    · have : (1 : ℝ) ≤ 2 * max (D / Δ₀) 1 := by linarith [le_max_right (D / Δ₀) 1]
      nlinarith
  have hsq_le : Real.sqrt (max (gammaKappa x.1.toDigraph π
      (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
        (fun _ => by positivity)) (5 / 3)) 1) ≤ 2 * max (D / Δ₀) 1 :=
    (Real.sqrt_le_sqrt hmax_le).trans_eq (Real.sqrt_sq (by linarith [le_max_right (D / Δ₀) 1]))
  have hB : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ) ≤
      (6 : ℝ) * 10 ^ 12 * D * max (D / Δ₀) 1 *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) + 33 * (x.1.n : ℝ) * x.1.δEff := by
    have hmul : (3 : ℝ) * 10 ^ 12 * D *
        Real.sqrt (max (gammaKappa x.1.toDigraph π
          (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
            (fun _ => by positivity)) (5 / 3)) 1) *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) ≤
        (6 : ℝ) * 10 ^ 12 * D * max (D / Δ₀) 1 *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ (3 : ℝ) * 10 ^ 12 * D))
        (Real.sqrt_nonneg (2 * (x.1.m : ℝ) + (x.1.n : ℝ)))
      exact h1.trans_eq (by ring)
    linarith
  exact ⟨hlen, hbal, hB, outBoundary_to_componentSep_671088640 hn2 hbi _ hbal hB⟩

end BlockFlow.Word.DirectedSpectral
