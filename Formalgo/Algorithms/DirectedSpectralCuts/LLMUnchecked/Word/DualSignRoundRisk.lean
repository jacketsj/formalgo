import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.DualSignRounding
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.RoundRegion

set_option linter.all false

/-!
# Oblivious Dual-Length Risk Analysis for the Compiled Rounding Core (`DualSignRoundRisk.lean`)

Connects `DualSignRounding.lean` (simultaneous Rademacher edge-Lipschitz concentration and
dual-certificate cost bounds at uniform vertex capacities `vertexCapacities G π`) to a
self-contained compiled word-RAM rounding core built from the public regions of
`RoundRegion.lean`, `DualCertRegion.lean`, and `SweepRegion.lean`:

1. **`RoundCoreData.AcceptsDualLenCut`**: acceptance predicate for a balanced directed vertex
   cut bounded in terms of the total dual vertex length `L` and `dualSignEdgeFactor`.
2. **`round_single_trial_dualLen_fail_le`**: sharp single-trial Fubini failure bound
   `≤ 8191 / 8192` using the `1 / 8 < F - Q / (64 κ)` moment event (probability `≥ 9 / 16384`)
   combined with `rademacher_all_edges_lip_prob` (failure `≤ 1 / 10000`) and
   `dualCertSolverRegion 2` (failure `≤ 1 / 16384`, approximation `2 * circCost + δ`), yielding
   the exact `64 * (dualSignEdgeFactor m κ * L / n) + 64 * δ` expansion guarantee.
3. **`roundCoreRegion_combined` and `roundCoreRegion_dualLen`**: one compiled oblivious
   `VerifiedRegion` simultaneously achieving the general ball-entropy guarantee
   (`I.AcceptsCut hI`) and the dual-length guarantee (`I.AcceptsDualLenCut hI (∑ v, ℓ v)`) in
   `O((n + m + 1)(k + 1) · (log I.R)^d)` word-RAM steps with Monte Carlo failure probability
   `≤ 1 / I.R ^ a`.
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

/-! ## Section 1: Dual-Length Acceptance Predicate and Single-Trial Fubini Bound -/

/-- Dual-length acceptance predicate on a vertex cut indicator `cutList : List (ℕ × ℕ)`
under uniform vertex capacities: length `n`, balance `≥ 1 / (65536 κ)`, and
`directedVertexExpansion G π S ≤ 64 * (dualSignEdgeFactor m κ * L / n) + 64 * δ`. -/
def RoundCoreData.AcceptsDualLenCut (I : RoundCoreData) (hI : I.Valid)
    (L : ℝ) (cutList : List (ℕ × ℕ)) : Prop :=
  let G := I.d.toDigraph
  let π := I.d.toMeasure hI.d_valid
  let S : Finset (Fin I.d.n) := Finset.univ.filter fun v => cutList.getD v.val (0, 0) = (1, 0)
  cutList.length = I.d.n ∧
    1 / (65536 * I.kappaReal) ≤ min (π.measure S) (π.measure Sᶜ) ∧
    directedVertexExpansion G π S ≤
      64 * (dualSignEdgeFactor I.d.m I.kappaReal * L / (I.d.n : ℝ)) + 64 * I.deltaReal

/-- Scaling `I.toEmbedding` by `qNum / qDen` (`normSq ≤ 1`) does not increase pairwise
squared distances relative to `normalizeEmbed π I.toEmbedding`. -/
theorem roundScaledEmbed_sqDist_le (I : RoundCoreData) (hI : I.Valid) (u v : Fin I.d.n) :
    sqDist (roundScaledEmbed I) u v ≤
      sqDist (normalizeEmbed (I.d.toMeasure hI.d_valid) I.toEmbedding) u v := by
  set π := I.d.toMeasure hI.d_valid
  set norm := roundComputeNorm I.toFlat
  set q : ℝ := (norm.1.2.2.2.1 : ℝ) / (norm.1.2.2.2.2.1 : ℝ)
  have hnorm_sp := roundComputeNorm_spec I hI
  have hnorm_le1 : normSq π (roundScaledEmbed I) ≤ 1 := hnorm_sp.2.2.2.2.2.2.2.2.2.2.1
  have hnorm_eq : normSq π (roundScaledEmbed I) = q ^ 2 * normSq π I.toEmbedding := by
    unfold normSq vecNormSq roundScaledEmbed
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [q, norm]
    ring
  have hq_sq : q ^ 2 ≤ 1 / normSq π I.toEmbedding := by
    rw [le_div_iff₀ hI.nonzero]
    linarith [hnorm_le1, hnorm_eq]
  have hsd_eq : sqDist (roundScaledEmbed I) u v = q ^ 2 * sqDist I.toEmbedding u v := by
    unfold sqDist roundScaledEmbed
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [q, norm]
    ring
  rw [hsd_eq, sqDist_normalizeEmbed π hI.nonzero u v]
  have hmul := mul_le_mul_of_nonneg_right hq_sq (sqDist_nonneg I.toEmbedding u v)
  simpa [one_div, div_eq_mul_inv, mul_comm] using hmul

private theorem paley_zygmund_eighth {k : ℕ} (F Z : (Fin k → Bool) → ℝ)
    (hZ_le_F : ∀ ξ, Z ξ ≤ F ξ)
    (hEZ : (7 / 32 : ℝ) ≤ roundRadExpect k Z)
    (hEF2 : roundRadExpect k (fun ξ => (F ξ) ^ 2) ≤ 16) :
    let E_ev := Finset.univ.filter (fun ξ : Fin k → Bool => (1 / 8 : ℝ) < Z ξ)
    (9 / 16384 : ℝ) ≤ (E_ev.card : ℝ) / (2 : ℝ) ^ k := by
  classical
  intro E_ev
  have hZ_le_ind : ∀ ξ : Fin k → Bool, Z ξ ≤ (1 / 8 : ℝ) + if ξ ∈ E_ev then F ξ else 0 := by
    intro ξ
    by_cases hmem : ξ ∈ E_ev
    · rw [if_pos hmem]
      linarith [hZ_le_F ξ]
    · rw [if_neg hmem, add_zero]
      have hnot : ¬ ((1 / 8 : ℝ) < Z ξ) := fun hgt =>
        hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hgt⟩)
      linarith
  have h332 : (3 / 32 : ℝ) ≤ roundRadExpect k (fun ξ => if ξ ∈ E_ev then F ξ else 0) := by
    have h1 := hEZ.trans (radExpect_mono hZ_le_ind)
    rw [roundRadExpect_add, roundRadExpect_const] at h1
    linarith
  have hcs_ev : (roundRadExpect k (fun ξ => if ξ ∈ E_ev then F ξ else 0)) ^ 2 ≤
      roundRadExpect k (fun ξ => (F ξ) ^ 2) * ((E_ev.card : ℝ) / (2 : ℝ) ^ k) := by
    unfold roundRadExpect
    rw [div_pow, div_mul_div_comm, ← pow_two]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : ∑ ξ : Fin k → Bool, (if ξ ∈ E_ev then F ξ else 0) =
        ∑ ξ : Fin k → Bool, F ξ * (if ξ ∈ E_ev then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl (fun ξ _ => by split_ifs <;> ring)
    rw [h1]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F
      (fun ξ : Fin k → Bool => if ξ ∈ E_ev then (1 : ℝ) else 0)
    have hcard : ∑ ξ : Fin k → Bool, (if ξ ∈ E_ev then (1 : ℝ) else 0) ^ 2 = (E_ev.card : ℝ) := by
      have hsq : ∀ ξ : Fin k → Bool, (if ξ ∈ E_ev then (1 : ℝ) else 0) ^ 2 =
          if ξ ∈ E_ev then 1 else 0 := fun ξ => by split_ifs <;> ring
      simp_rw [hsq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rwa [hcard] at h2
  have hsq : (3 / 32 : ℝ) ^ 2 ≤ (roundRadExpect k (fun ξ => if ξ ∈ E_ev then F ξ else 0)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h332 2
  have hnn : 0 ≤ (E_ev.card : ℝ) / (2 : ℝ) ^ k :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hm := mul_le_mul_of_nonneg_right hEF2 hnn
  linarith

private theorem dsTapeFraction_eq_bool_card (M : ℕ) (P : List Bool → Prop)
    [DecidablePred fun f : Fin M → Bool => P (List.ofFn f)] :
    (tapeFraction M P : ℝ) =
      ((Finset.univ.filter fun f : Fin M → Bool => P (List.ofFn f)).card : ℝ) / (2 : ℝ) ^ M := by
  classical
  unfold tapeFraction
  push_cast
  congr 1
  have hcard :
      (Finset.univ.filter fun f : Fin M → Fin 2 => P ((List.ofFn f).map finTwoEquiv)).card =
      (Finset.univ.filter fun f : Fin M → Bool => P (List.ofFn f)).card := by
    refine Finset.card_bij (fun f _ => fun i => finTwoEquiv (f i)) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have heq : List.ofFn (fun i => finTwoEquiv (f i)) = (List.ofFn f).map finTwoEquiv := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2; simp
      rwa [heq]
    · intro f1 _ f2 _ h
      funext i
      exact finTwoEquiv.injective (congrFun h i)
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨fun i => finTwoEquiv.symm (g i), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (List.ofFn (fun i => finTwoEquiv.symm (g i))).map finTwoEquiv =
            List.ofFn g := by
          apply List.ext_getElem (by simp)
          intro i hi1 hi2; simp
        rwa [heq]
      · funext i; simp
  exact_mod_cast hcard

private theorem dsDualLen_goodXi_prob (I : RoundCoreData) (hI : I.Valid)
    {Γ : SimpleGraph (Fin I.d.n)} (hbi : IsBidirectedOf I.d.toDigraph Γ)
    {ℓ : Fin I.d.n → ℝ} (hℓ_nn : ∀ v : Fin I.d.n, 0 ≤ ℓ v)
    (hℓ_lip : ∀ u v : Fin I.d.n, Γ.Adj u v →
      Real.sqrt (sqDist (normalizeEmbed (I.d.toMeasure hI.d_valid) I.toEmbedding) u v) ≤
        (ℓ u + ℓ v) / 2) :
    let G := I.d.toDigraph
    let π := I.d.toMeasure hI.d_valid
    let fT := roundScaledEmbed I
    let E1 := Finset.univ.filter (fun ξ : Fin I.k → Bool =>
      (1 / 8 : ℝ) <
        (∑ v : Fin I.d.n, π v * |gRad π fT ξ v|) -
          (∑ v : Fin I.d.n, π v * (gRad π fT ξ v) ^ 2) / (64 * I.kappaReal))
    let E2 := Finset.univ.filter (fun ξ : Fin I.k → Bool =>
      ∀ e : Fin I.d.m,
        |gRad π fT ξ (G.tail e) - gRad π fT ξ (G.head e)| ≤
          dualSignEdgeFactor I.d.m I.kappaReal * (ℓ (G.tail e) + ℓ (G.head e)) / 2)
    (9 / 16384 - 1 / 10000 : ℝ) ≤ ((E1 ∩ E2).card : ℝ) / (2 : ℝ) ^ I.k := by
  classical
  intro G π fT E1 E2
  have hnorm := roundComputeNorm_spec I hI
  have hnorm_lo : (3 / 4 : ℝ) ≤ normSq π fT := hnorm.2.2.2.2.2.2.2.2.2.1
  have hnorm_hi : normSq π fT ≤ 5 / 4 :=
    hnorm.2.2.2.2.2.2.2.2.2.2.1.trans (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have hlen_fT : ∀ v : Fin I.d.n, vecNormSq (fT v) ≤ I.kappaReal :=
    hnorm.2.2.2.2.2.2.2.2.2.2.2.1
  have hℓ_lip_fT : ∀ u v : Fin I.d.n, Γ.Adj u v → Real.sqrt (sqDist fT u v) ≤ (ℓ u + ℓ v) / 2 :=
    fun u v huv => (Real.sqrt_le_sqrt (roundScaledEmbed_sqDist_le I hI u v)).trans (hℓ_lip u v huv)
  let F : (Fin I.k → Bool) → ℝ := fun ξ => ∑ v : Fin I.d.n, π v * |gRad π fT ξ v|
  let Q : (Fin I.k → Bool) → ℝ := fun ξ => ∑ v : Fin I.d.n, π v * (gRad π fT ξ v) ^ 2
  let Z : (Fin I.k → Bool) → ℝ := fun ξ => F ξ - Q ξ / (64 * I.kappaReal)
  obtain ⟨hEF, hEF2, hEQ⟩ := projected_moments π hI.kappaReal_ge_one hnorm_lo hnorm_hi hlen_fT
  have hκ_pos : 0 < I.kappaReal := lt_of_lt_of_le zero_lt_one hI.kappaReal_ge_one
  have hEZ : (7 / 32 : ℝ) ≤ roundRadExpect I.k Z := by
    dsimp only [Z]
    rw [radExpect_sub]
    have hQ_term : roundRadExpect I.k (fun ξ => Q ξ / (64 * I.kappaReal)) ≤ 1 / 32 := by
      rw [show (fun ξ => Q ξ / (64 * I.kappaReal)) = (fun ξ => (1 / (64 * I.kappaReal)) * Q ξ)
          by funext ξ; ring, roundRadExpect_mul_const]
      have h1 : (1 / (64 * I.kappaReal)) * roundRadExpect I.k Q ≤
          (1 / (64 * I.kappaReal)) * (2 * I.kappaReal) :=
        mul_le_mul_of_nonneg_left hEQ (by positivity)
      have h2 : (1 / (64 * I.kappaReal)) * (2 * I.kappaReal) = 1 / 32 := by
        field_simp [ne_of_gt hκ_pos]
        ring
      linarith
    linarith
  have hZ_le_F : ∀ ξ : Fin I.k → Bool, Z ξ ≤ F ξ := fun ξ => by
    dsimp only [Z]
    have h1 : 0 ≤ Q ξ / (64 * I.kappaReal) :=
      div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _))
        (by positivity)
    linarith
  have hE1 : (9 / 16384 : ℝ) ≤ (E1.card : ℝ) / (2 : ℝ) ^ I.k :=
    paley_zygmund_eighth F Z hZ_le_F hEZ hEF2
  have hE2 : (1 - 1 / 10000 : ℝ) ≤ (E2.card : ℝ) / (2 : ℝ) ^ I.k :=
    rademacher_all_edges_lip_prob hbi π hI.kappaReal_ge_one hlen_fT hℓ_nn hℓ_lip_fT
  have hunion_le : (E1 ∪ E2).card ≤ 2 ^ I.k := by
    have h1 : (E1 ∪ E2).card ≤ (Finset.univ : Finset (Fin I.k → Bool)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simpa [Fintype.card_pi, Fintype.card_bool] using h1
  have hinc : (E1 ∩ E2).card + (E1 ∪ E2).card = E1.card + E2.card := by
    rw [add_comm]
    exact Finset.card_union_add_card_inter E1 E2
  have hunion_r : ((E1 ∪ E2).card : ℝ) ≤ (2 : ℝ) ^ I.k := by exact_mod_cast hunion_le
  have hinc_r : ((E1 ∩ E2).card : ℝ) + ((E1 ∪ E2).card : ℝ) = (E1.card : ℝ) + (E2.card : ℝ) := by
    exact_mod_cast hinc
  have hdiv : ((E1.card : ℝ) + (E2.card : ℝ) - (2 : ℝ) ^ I.k) / (2 : ℝ) ^ I.k ≤
      ((E1 ∩ E2).card : ℝ) / (2 : ℝ) ^ I.k :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hsplit : ((E1.card : ℝ) + (E2.card : ℝ) - (2 : ℝ) ^ I.k) / (2 : ℝ) ^ I.k =
      (E1.card : ℝ) / (2 : ℝ) ^ I.k + (E2.card : ℝ) / (2 : ℝ) ^ I.k - 1 := by
    have hpow : (2 : ℝ) ^ I.k ≠ 0 := by positivity
    field_simp [hpow]
  linarith

private theorem dsDualLen_sweep_of_goodXi (I : RoundCoreData) (hI : I.Valid)
    (hπ_unif : ∀ v : Fin I.d.n, (I.d.toMeasure hI.d_valid) v = 1 / (I.d.n : ℝ))
    (hc_vert : I.d.toCapacities hI.d_valid =
      vertexCapacities I.d.toDigraph (I.d.toMeasure hI.d_valid))
    {ℓ : Fin I.d.n → ℝ} (hℓ_nn : ∀ v : Fin I.d.n, 0 ≤ ℓ v)
    {ξ : Fin I.k → Bool}
    (h1 : (1 / 8 : ℝ) <
      (∑ v : Fin I.d.n, (I.d.toMeasure hI.d_valid) v *
        |gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ v|) -
      (∑ v : Fin I.d.n, (I.d.toMeasure hI.d_valid) v *
        (gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ v) ^ 2) / (64 * I.kappaReal))
    (h2 : ∀ e : Fin I.d.m,
      |gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.toDigraph.tail e) -
        gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.toDigraph.head e)| ≤
        dualSignEdgeFactor I.d.m I.kappaReal *
          (ℓ (I.d.toDigraph.tail e) + ℓ (I.d.toDigraph.head e)) / 2)
    {yV : Fin I.d.n → ℝ} {yE : Fin I.d.m → ℝ} {φ : Fin I.d.n → ℝ}
    (hcert : IsDualCert I.d.toDigraph (I.d.toCapacities hI.d_valid)
      (fun e => |gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.toDigraph.tail e) -
        gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.toDigraph.head e)|) yV yE φ)
    (hobj : dualObj I.d.toDigraph (I.d.toCapacities hI.d_valid) yV yE ≤
      2 * circCost I.d.toDigraph (I.d.toCapacities hI.d_valid)
        (fun e => |gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.toDigraph.tail e) -
          gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.toDigraph.head e)|) +
        I.deltaReal) :
    ∃ (sgn : Bool) (t : ℝ),
      let π := I.d.toMeasure hI.d_valid
      let S := Finset.univ.filter fun v : Fin I.d.n =>
        (if sgn then φ v + gRad π (roundScaledEmbed I) ξ v
         else φ v - gRad π (roundScaledEmbed I) ξ v) ≤ t
      1 / (65536 * I.kappaReal) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion I.d.toDigraph π S ≤
        64 * (dualSignEdgeFactor I.d.m I.kappaReal * (∑ v : Fin I.d.n, ℓ v) / (I.d.n : ℝ)) +
          64 * I.deltaReal := by
  set G := I.d.toDigraph
  set π := I.d.toMeasure hI.d_valid
  set c := I.d.toCapacities hI.d_valid
  set fT := roundScaledEmbed I
  set L : ℝ := ∑ v : Fin I.d.n, ℓ v
  set F : ℝ := ∑ v : Fin I.d.n, π v * |gRad π fT ξ v|
  set Q : ℝ := ∑ v : Fin I.d.n, π v * (gRad π fT ξ v) ^ 2
  have hnorm := roundComputeNorm_spec I hI
  have hcent_fT : IsCentred π fT := hnorm.2.2.2.2.2.2.2.2.1
  have hκ_pos : 0 < I.kappaReal := lt_of_lt_of_le zero_lt_one hI.kappaReal_ge_one
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun v _ =>
    mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _)
  have hF_gt : (1 / 8 : ℝ) < F := by
    have hq : 0 ≤ Q / (64 * I.kappaReal) := div_nonneg hQ_nn (by positivity)
    linarith
  have hF_pos : 0 < F := by linarith
  have hQ_lt : Q < 64 * I.kappaReal * F := by
    have hq : Q / (64 * I.kappaReal) < F := by linarith
    have hmul := (div_lt_iff₀ (by positivity : 0 < 64 * I.kappaReal)).mp hq
    linarith
  have hQ_pos : 0 < Q := by
    have hcs : F ^ 2 ≤ Q := by
      have hrew : F = ∑ v : Fin I.d.n, Real.sqrt (π v) * (Real.sqrt (π v) * |gRad π fT ξ v|) :=
        Finset.sum_congr rfl fun v _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (π.pos v))]
      rw [hrew]
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun v : Fin I.d.n => Real.sqrt (π v))
        (fun v : Fin I.d.n => Real.sqrt (π v) * |gRad π fT ξ v|)
      have hL : ∑ v : Fin I.d.n, Real.sqrt (π v) ^ 2 = 1 := by
        rw [Finset.sum_congr rfl fun v _ => Real.sq_sqrt (le_of_lt (π.pos v))]
        exact π.sum_eq_one
      have hR : ∑ v : Fin I.d.n, (Real.sqrt (π v) * |gRad π fT ξ v|) ^ 2 = Q :=
        Finset.sum_congr rfl fun v _ => by
          rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos v)), sq_abs]
      rw [hL, one_mul, hR] at hsq
      exact hsq
    nlinarith
  have hdual_le : dualCost G (vertexCapacities G π)
      (fun e => |gRad π fT ξ (G.tail e) - gRad π fT ξ (G.head e)|) ≤
      dualSignEdgeFactor I.d.m I.kappaReal * L / (I.d.n : ℝ) :=
    dualCost_uniform_le_of_edge_lip G hπ_unif (gRad π fT ξ) ℓ
      (dualSignEdgeFactor_nonneg I.d.m I.kappaReal) hℓ_nn h2
  have hcirc_le : circCost G c
      (fun e => |gRad π fT ξ (G.tail e) - gRad π fT ξ (G.head e)|) ≤
      dualSignEdgeFactor I.d.m I.kappaReal * L / (I.d.n : ℝ) := by
    rw [show c = vertexCapacities G π from hc_vert]
    exact (circCost_le_dualCost G (vertexCapacities G π) _).trans hdual_le
  obtain ⟨sgn, t, hbal, _, hexp⟩ :=
    threshold_cut_exists G π c (gRad_centred π hcent_fT ξ) hF_pos hcert
  refine ⟨sgn, t, ?_, ?_⟩
  · have h1b : 1 / (65536 * I.kappaReal) ≤ F ^ 2 / (64 * Q) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hstep1 : 64 * Q < 64 * (64 * I.kappaReal * F) := by linarith
      have hstep2 : 64 * (64 * I.kappaReal * F) ≤ F ^ 2 * (65536 * I.kappaReal) := by nlinarith
      linarith
    exact h1b.trans hbal
  · have hobj_nn : 0 ≤ dualObj G c yV yE := dualObj_nonneg G c hcert
    have hdiv_le : 4 * dualObj G c yV yE / F ≤ 32 * dualObj G c yV yE := by
      rw [div_le_iff₀ hF_pos]
      nlinarith
    have hdir : directedVertexExpansion G π
        (Finset.univ.filter fun v : Fin I.d.n =>
          (if sgn then φ v + gRad π fT ξ v else φ v - gRad π fT ξ v) ≤ t) =
        expansion G π c
          (Finset.univ.filter fun v : Fin I.d.n =>
            (if sgn then φ v + gRad π fT ξ v else φ v - gRad π fT ξ v) ≤ t) := by
      rw [show c = vertexCapacities G π from hc_vert, expansion_vertexCapacities]
    have hdel_pos : 0 < I.deltaReal := hI.deltaReal_pos
    rw [hdir]
    linarith

/-- **Single-trial Fubini failure bound for oblivious dual-length rounding**:
on a bidirected simple graph `(G, Γ)` with uniform `π` and `vertexCapacities G π`, given
nonnegative vertex lengths `ℓ` covering `normalizeEmbed π I.toEmbedding` on edges of `Γ`,
if the dual-certificate oracle fails with probability `≤ 1 / 16384` per `ξ` and otherwise
returns a valid `(2 * circCost + δ)` certificate whose threshold sweep implies `goodTrial`,
then the single-trial failure fraction is at most `8191 / 8192`. -/
theorem round_single_trial_dualLen_fail_le (I : RoundCoreData) (hI : I.Valid) (L_dc : ℕ)
    {Γ : SimpleGraph (Fin I.d.n)} (hbi : IsBidirectedOf I.d.toDigraph Γ)
    (hπ_unif : ∀ v : Fin I.d.n, (I.d.toMeasure hI.d_valid) v = 1 / (I.d.n : ℝ))
    (hc_vert : I.d.toCapacities hI.d_valid =
      vertexCapacities I.d.toDigraph (I.d.toMeasure hI.d_valid))
    {ℓ : Fin I.d.n → ℝ} (hℓ_nn : ∀ v : Fin I.d.n, 0 ≤ ℓ v)
    (hℓ_lip : ∀ u v : Fin I.d.n, Γ.Adj u v →
      Real.sqrt (sqDist (normalizeEmbed (I.d.toMeasure hI.d_valid) I.toEmbedding) u v) ≤
        (ℓ u + ℓ v) / 2)
    (goodDC : (Fin I.k → Bool) → List Bool → Prop)
    (yV : (Fin I.k → Bool) → List Bool → Fin I.d.n → ℝ)
    (yE : (Fin I.k → Bool) → List Bool → Fin I.d.m → ℝ)
    (φ : (Fin I.k → Bool) → List Bool → Fin I.d.n → ℝ)
    (hDC_risk : ∀ ξ : Fin I.k → Bool,
      (tapeFraction L_dc (fun w => ¬ goodDC ξ w) : ℝ) ≤ 1 / 16384)
    (hDC_cert : ∀ (ξ : Fin I.k → Bool) (w : List Bool), w.length = L_dc → goodDC ξ w →
      IsDualCert I.d.toDigraph (I.d.toCapacities hI.d_valid)
        (fun e => |gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.toDigraph.tail e) -
          gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.toDigraph.head e)|)
        (yV ξ w) (yE ξ w) (φ ξ w) ∧
      dualObj I.d.toDigraph (I.d.toCapacities hI.d_valid) (yV ξ w) (yE ξ w) ≤
        2 * circCost I.d.toDigraph (I.d.toCapacities hI.d_valid)
          (fun e => |gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.toDigraph.tail e) -
            gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ (I.d.toDigraph.head e)|) +
          I.deltaReal)
    (goodTrial : List Bool → Prop)
    (hGood_imp : ∀ (ξ : Fin I.k → Bool) (w : List Bool), w.length = L_dc → goodDC ξ w →
      (∃ (sgn : Bool) (t : ℝ),
        let S := Finset.univ.filter fun v : Fin I.d.n =>
          (if sgn then φ ξ w v + gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ v
           else φ ξ w v - gRad (I.d.toMeasure hI.d_valid) (roundScaledEmbed I) ξ v) ≤ t
        1 / (65536 * I.kappaReal) ≤ min ((I.d.toMeasure hI.d_valid).measure S)
          ((I.d.toMeasure hI.d_valid).measure Sᶜ) ∧
        directedVertexExpansion I.d.toDigraph (I.d.toMeasure hI.d_valid) S ≤
          64 * (dualSignEdgeFactor I.d.m I.kappaReal * (∑ v : Fin I.d.n, ℓ v) / (I.d.n : ℝ)) +
            64 * I.deltaReal) →
      goodTrial (List.ofFn ξ ++ w)) :
    (tapeFraction (I.k + L_dc) (fun bs => ¬ goodTrial bs) : ℝ) ≤ 8191 / 8192 := by
  classical
  set G := I.d.toDigraph
  set π := I.d.toMeasure hI.d_valid
  set fT := roundScaledEmbed I
  let E1 := Finset.univ.filter (fun ξ : Fin I.k → Bool =>
    (1 / 8 : ℝ) <
      (∑ v : Fin I.d.n, π v * |gRad π fT ξ v|) -
        (∑ v : Fin I.d.n, π v * (gRad π fT ξ v) ^ 2) / (64 * I.kappaReal))
  let E2 := Finset.univ.filter (fun ξ : Fin I.k → Bool =>
    ∀ e : Fin I.d.m,
      |gRad π fT ξ (G.tail e) - gRad π fT ξ (G.head e)| ≤
        dualSignEdgeFactor I.d.m I.kappaReal * (ℓ (G.tail e) + ℓ (G.head e)) / 2)
  let Egood := E1 ∩ E2
  have hEgood : (9 / 16384 - 1 / 10000 : ℝ) ≤ (Egood.card : ℝ) / (2 : ℝ) ^ I.k :=
    dsDualLen_goodXi_prob I hI hbi hℓ_nn hℓ_lip
  have hpair_good : ∀ (ξ : Fin I.k → Bool) (w : Fin L_dc → Bool),
      ξ ∈ Egood → goodDC ξ (List.ofFn w) → goodTrial (List.ofFn ξ ++ List.ofFn w) := by
    intro ξ w hξ hgd
    rcases Finset.mem_inter.mp hξ with ⟨h1, h2⟩
    obtain ⟨hcert, hobj⟩ := hDC_cert ξ (List.ofFn w) (by simp) hgd
    exact hGood_imp ξ (List.ofFn w) (by simp) hgd
      (dsDualLen_sweep_of_goodXi I hI hπ_unif hc_vert hℓ_nn
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 hcert hobj)
  let split : (Fin (I.k + L_dc) → Bool) ≃ (Fin I.k → Bool) × (Fin L_dc → Bool) :=
    { toFun := fun f => (fun j => f ⟨j.val, by omega⟩, fun i => f ⟨I.k + i.val, by omega⟩)
      invFun := fun p idx =>
        if h : idx.val < I.k then p.1 ⟨idx.val, h⟩ else p.2 ⟨idx.val - I.k, by omega⟩
      left_inv := fun f => by
        funext idx; dsimp only; split_ifs with h
        · rfl
        · congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun p => by
        ext i
        · dsimp only; rw [dif_pos i.isLt]
        · dsimp only; rw [dif_neg (by omega)]
          exact congrArg p.2 (Fin.ext (by dsimp only; omega)) }
  have hofFn_app : ∀ f : Fin (I.k + L_dc) → Bool,
      List.ofFn f = List.ofFn (split f).1 ++ List.ofFn (split f).2 := by
    intro f
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_ofFn]
    by_cases hk : i < I.k
    · rw [List.getElem_append_left (by simp [hk]), List.getElem_ofFn]; rfl
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      congr 1; apply Fin.ext; simp; omega
  have hgood_card_ge :
      ∑ ξ ∈ Egood,
        ((Finset.univ.filter fun w : Fin L_dc → Bool => goodDC ξ (List.ofFn w)).card : ℝ) ≤
      ((Finset.univ.filter fun bs : Fin (I.k + L_dc) → Bool =>
          goodTrial (List.ofFn bs)).card : ℝ) := by
    have hnat :
        (Egood.sigma fun ξ =>
          Finset.univ.filter fun w : Fin L_dc → Bool => goodDC ξ (List.ofFn w)).card ≤
        (Finset.univ.filter fun bs : Fin (I.k + L_dc) → Bool => goodTrial (List.ofFn bs)).card := by
      refine Finset.card_le_card_of_injOn (fun p => split.symm (p.1, p.2)) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hofFn_app, split.apply_symm_apply]
        exact hpair_good p.1 p.2 hp.1 hp.2
      · intro p1 _ p2 _ h
        have hp := split.symm.injective h
        cases p1; cases p2
        simp only [Prod.mk.injEq] at hp
        exact Sigma.ext hp.1 (heq_of_eq hp.2)
    rw [Finset.card_sigma] at hnat
    exact_mod_cast hnat
  have hper_ξ : ∀ ξ : Fin I.k → Bool,
      (16383 / 16384 : ℝ) * (2 : ℝ) ^ L_dc ≤
        ((Finset.univ.filter fun w : Fin L_dc → Bool => goodDC ξ (List.ofFn w)).card : ℝ) := by
    intro ξ
    have h := hDC_risk ξ
    rw [dsTapeFraction_eq_bool_card L_dc (fun w => ¬ goodDC ξ w)] at h
    have h2L : (0 : ℝ) < (2 : ℝ) ^ L_dc := by positivity
    have hfail := (div_le_iff₀ h2L).mp h
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin L_dc → Bool)))
      (p := fun w => goodDC ξ (List.ofFn w))
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcomp
    have hcomp_r :
        ((Finset.univ.filter fun w : Fin L_dc → Bool => goodDC ξ (List.ofFn w)).card : ℝ) +
        ((Finset.univ.filter fun w : Fin L_dc → Bool => ¬ goodDC ξ (List.ofFn w)).card : ℝ) =
        (2 : ℝ) ^ L_dc := by exact_mod_cast hcomp
    linarith
  have hsum_lb :
      (Egood.card : ℝ) * ((16383 / 16384 : ℝ) * (2 : ℝ) ^ L_dc) ≤
      ((Finset.univ.filter fun bs : Fin (I.k + L_dc) → Bool =>
          goodTrial (List.ofFn bs)).card : ℝ) := by
    have h1 : ∑ _ξ ∈ Egood, ((16383 / 16384 : ℝ) * (2 : ℝ) ^ L_dc) ≤
        ∑ ξ ∈ Egood,
          ((Finset.univ.filter fun w : Fin L_dc → Bool => goodDC ξ (List.ofFn w)).card : ℝ) :=
      Finset.sum_le_sum fun ξ _ => hper_ξ ξ
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1.trans hgood_card_ge
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ I.k := by positivity
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L_dc := by positivity
  have h2tot : (2 : ℝ) ^ (I.k + L_dc) = (2 : ℝ) ^ I.k * (2 : ℝ) ^ L_dc := by rw [pow_add]
  have hgood_frac :
      (1 / 8192 : ℝ) * (2 : ℝ) ^ (I.k + L_dc) ≤
      ((Finset.univ.filter fun bs : Fin (I.k + L_dc) → Bool =>
          goodTrial (List.ofFn bs)).card : ℝ) := by
    have hE_mul : (9 / 16384 - 1 / 10000 : ℝ) * (2 : ℝ) ^ I.k ≤ (Egood.card : ℝ) :=
      (le_div_iff₀ h2k_pos).mp hEgood
    have hcoef : (1 / 8192 : ℝ) ≤ (9 / 16384 - 1 / 10000 : ℝ) * (16383 / 16384 : ℝ) := by norm_num
    have hstep1 : (1 / 8192 : ℝ) * ((2 : ℝ) ^ I.k * (2 : ℝ) ^ L_dc) ≤
        ((9 / 16384 - 1 / 10000 : ℝ) * (2 : ℝ) ^ I.k) * ((16383 / 16384 : ℝ) * (2 : ℝ) ^ L_dc) := by
      have hprod :=
        mul_le_mul_of_nonneg_right hcoef (mul_nonneg (le_of_lt h2k_pos) (le_of_lt h2L_pos))
      linarith
    have hstep2 : ((9 / 16384 - 1 / 10000 : ℝ) * (2 : ℝ) ^ I.k) *
        ((16383 / 16384 : ℝ) * (2 : ℝ) ^ L_dc) ≤
        (Egood.card : ℝ) * ((16383 / 16384 : ℝ) * (2 : ℝ) ^ L_dc) :=
      mul_le_mul_of_nonneg_right hE_mul (by positivity)
    rw [h2tot]
    exact (hstep1.trans hstep2).trans hsum_lb
  have hcompl :
      ((Finset.univ.filter fun bs : Fin (I.k + L_dc) → Bool =>
          ¬ goodTrial (List.ofFn bs)).card : ℝ) +
      ((Finset.univ.filter fun bs : Fin (I.k + L_dc) → Bool =>
          goodTrial (List.ofFn bs)).card : ℝ) =
      (2 : ℝ) ^ (I.k + L_dc) := by
    have hnat := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (I.k + L_dc) → Bool)))
      (p := fun bs => goodTrial (List.ofFn bs))
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hnat
    have hcast :
        ((Finset.univ.filter fun bs : Fin (I.k + L_dc) → Bool =>
            goodTrial (List.ofFn bs)).card : ℝ) +
        ((Finset.univ.filter fun bs : Fin (I.k + L_dc) → Bool =>
            ¬ goodTrial (List.ofFn bs)).card : ℝ) =
        (2 : ℝ) ^ (I.k + L_dc) := by exact_mod_cast hnat
    linarith
  rw [dsTapeFraction_eq_bool_card (I.k + L_dc) (fun bs => ¬ goodTrial bs)]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (I.k + L_dc) := by positivity
  rw [div_le_iff₀ h2pos]
  linarith

/-! ## Section 2: Self-Contained Compiled Rounding Core and Cost Bound -/

private def dsMin (a b : ℕ) : ℕ := if a ≤ b then a else b
private theorem dsMin_eq (a b : ℕ) : dsMin a b = min a b := by unfold dsMin; split_ifs <;> omega

private theorem dsLog2_le_poly {C d R : ℕ} (x : ℕ) (hx : x ≤ C * R ^ d) :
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

private abbrev DsLinState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)
private def dsLinRem (s : DsLinState) : ℕ := s.1.1
private def dsLinFlag (_s : DsLinState) : ℕ := 0

private def dsLinStep (s : DsLinState) : DsLinState :=
  let rem := s.1.1; let v := s.1.2.1; let j := s.1.2.2.1
  let accP := s.1.2.2.2.1; let accN := s.1.2.2.2.2.1
  let k := s.1.2.2.2.2.2.1; let cap := s.1.2.2.2.2.2.2
  let ePos := s.2.1; let eNeg := s.2.2.1; let xi := s.2.2.2.1
  let outP := s.2.2.2.2.1; let outN := s.2.2.2.2.2
  let idx := v * k + j
  let ep := ePos.getD idx 0; let en := eNeg.getD idx 0
  let addP := if xi.getD j 0 = 0 then en else ep
  let addN := if xi.getD j 0 = 0 then ep else en
  let accP' := dsMin (accP + addP) cap
  let accN' := dsMin (accN + addN) cap
  if j + 1 < k then
    ((rem - 1, v, j + 1, accP', accN', k, cap), (ePos, eNeg, xi, outP, outN))
  else
    ((rem - 1, v + 1, 0, 0, 0, k, cap), (ePos, eNeg, xi, outP.set v accP', outN.set v accN'))

private noncomputable def dsLinStepReg : VerifiedRegion dsLinStep := verified_action(dsLinStep)
private noncomputable def dsLinProbe : CheckedProbe (Countdown.more dsLinRem dsLinFlag) :=
  compile_checked_probe(Countdown.more dsLinRem dsLinFlag)

private def dsLinBound : IterationBound (Kernel.call dsLinStep dsLinStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧ SizeOK (m + t) s.1.2.2.1 ∧
      SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2.1 ∧
      SizeOK m s.1.2.2.2.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧
      SizeOK m s.2.2.2.2.1 ∧ SizeOK m s.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h122221, h122222⟩ := SizeOK.pair_iff.mp h12222
    obtain ⟨h1222221, h1222222⟩ := SizeOK.pair_iff.mp h122222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h1221.widen (by omega),
      h12221, h122221, h1222221, h1222222, h21, h221, h2221, h22221, h22222⟩
  step := by
    intro m t s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, hv, hj, hap, han, hk, hcap, hep, hen, hxi, hop, hon⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hvv := SizeOK.nat_iff.mp hv
    have hjv := SizeOK.nat_iff.mp hj
    have hcapv := SizeOK.nat_iff.mp hcap
    have hmin_lt : ∀ u, dsMin u s.1.2.2.2.2.2.2 < m := fun u => by
      rw [dsMin_eq]; exact lt_of_le_of_lt (min_le_right _ _) hcapv
    unfold dsLinStep; dsimp only
    split_ifs <;> dsimp only <;>
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by first | exact hmin_lt _ | omega),
        SizeOK.nat_iff.mpr (by first | exact hmin_lt _ | omega),
        hk, hcap, hep, hen, hxi,
        by first | exact hop | exact SizeOK.rowSet hop (SizeOK.nat_iff.mpr (hmin_lt _)),
        by first | exact hon | exact SizeOK.rowSet hon (SizeOK.nat_iff.mpr (hmin_lt _))⟩
  fits := by
    intro m t s _ hst
    obtain ⟨_, hr, hv, hj, hap, han, hk, hcap, hep, hen, hxi, hop, hon⟩ := hst
    change SizeOK (m + 2 * t) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hj.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hap.widen (by omega),
           SizeOK.pair_iff.mpr ⟨han.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hk.widen (by omega), hcap.widen (by omega)⟩⟩⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hep.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hen.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hxi.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hop.widen (by omega), hon.widen (by omega)⟩⟩⟩⟩⟩

private instance : Growth dsLinRem := by unfold dsLinRem; infer_instance

private noncomputable def dsLinLoopReg :
    VerifiedRegion (Countdown.output dsLinRem dsLinFlag dsLinStep) :=
  VerifiedRegion.countdown dsLinRem dsLinFlag dsLinStep dsLinStepReg dsLinProbe
    (fun s _ => by unfold dsLinRem dsLinStep; dsimp only; split_ifs <;> rfl) dsLinBound

private theorem dsLinLoop_eq (n k eMax : ℕ) (ePos eNeg xi : List ℕ)
    (heMax : ∀ idx < n * k, ePos.getD idx 0 ≤ eMax ∧ eNeg.getD idx 0 ≤ eMax) :
    let cap := k * eMax + 2
    let fin := Countdown.output dsLinRem dsLinFlag dsLinStep
      ((n * k, 0, 0, 0, 0, k, cap), (ePos, eNeg, xi, List.replicate n 0, List.replicate n 0))
    fin.2.1 = ePos ∧ fin.2.2.1 = eNeg ∧ fin.2.2.2.1 = xi ∧
    fin.2.2.2.2.1 = (List.range n).map (fun v =>
      (List.range k).foldl (fun acc j =>
        acc + if xi.getD j 0 = 0 then eNeg.getD (v * k + j) 0 else ePos.getD (v * k + j) 0) 0) ∧
    fin.2.2.2.2.2 = (List.range n).map (fun v =>
      (List.range k).foldl (fun acc j =>
        acc + if xi.getD j 0 = 0 then ePos.getD (v * k + j) 0 else eNeg.getD (v * k + j) 0) 0) := by
  intro cap fin
  by_cases hk0 : k = 0
  · subst hk0
    simp only [fin, Countdown.output, dsLinRem, Nat.mul_zero, Countdown.run, List.range_zero,
      List.foldl_nil, List.map_const', List.length_range, true_and]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    let rowP : ℕ → ℕ → ℕ := fun v j =>
      (List.range j).foldl (fun acc i =>
        acc + if xi.getD i 0 = 0 then eNeg.getD (v * k + i) 0 else ePos.getD (v * k + i) 0) 0
    let rowN : ℕ → ℕ → ℕ := fun v j =>
      (List.range j).foldl (fun acc i =>
        acc + if xi.getD i 0 = 0 then ePos.getD (v * k + i) 0 else eNeg.getD (v * k + i) 0) 0
    have hrow_le : ∀ v < n, ∀ j ≤ k, rowP v j ≤ j * eMax ∧ rowN v j ≤ j * eMax := by
      intro v hv j hj
      induction j with
      | zero => simp [rowP, rowN]
      | succ j ih =>
        have hlt : v * k + j < n * k := by
          calc v * k + j < v * k + k := by omega
            _ = (v + 1) * k := by ring
            _ ≤ n * k := Nat.mul_le_mul_right k hv
        have hb := heMax (v * k + j) hlt
        have hih := ih (by omega)
        have hsucc : (j + 1) * eMax = j * eMax + eMax := by ring
        simp only [rowP, rowN] at hih
        simp only [rowP, rowN, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        constructor <;> (split_ifs <;> omega)
    have hinv : ∀ (rem v j : ℕ) (outP outN : List ℕ),
        v * k + j + rem = n * k → j < k → outP.length = n → outN.length = n →
        (∀ u < v, outP.getD u 0 = rowP u k ∧ outN.getD u 0 = rowN u k) →
        let res := Countdown.run dsLinFlag dsLinStep rem
          ((rem, v, j, rowP v j, rowN v j, k, cap), (ePos, eNeg, xi, outP, outN))
        res.2.1 = ePos ∧ res.2.2.1 = eNeg ∧ res.2.2.2.1 = xi ∧
        res.2.2.2.2.1 = (List.range n).map (fun u => rowP u k) ∧
        res.2.2.2.2.2 = (List.range n).map (fun u => rowN u k) := by
      intro rem
      induction rem with
      | zero =>
        intro v j outP outN hsum hj hlp hln hout
        have hv_eq : v = n := by
          have : v ≤ n := Nat.le_of_mul_le_mul_right (by omega : v * k ≤ n * k) hk_pos
          by_contra hne
          have : (v + 1) * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
          nlinarith
        simp only [Countdown.run]
        refine ⟨trivial, trivial, trivial, ?_, ?_⟩
        · apply List.ext_getElem (by simp [hlp])
          intro u hu1 hu2
          rw [List.getElem_map, List.getElem_range]
          have hgd := (hout u (by omega)).1
          rwa [List.getD_eq_getElem _ _ (by omega)] at hgd
        · apply List.ext_getElem (by simp [hln])
          intro u hu1 hu2
          rw [List.getElem_map, List.getElem_range]
          have hgd := (hout u (by omega)).2
          rwa [List.getD_eq_getElem _ _ (by omega)] at hgd
      | succ rem ih =>
        intro v j outP outN hsum hj hlp hln hout
        have hvlt : v < n := Nat.lt_of_mul_lt_mul_right (by omega : v * k < n * k)
        simp only [Countdown.run, dsLinFlag, ↓reduceIte, dsLinStep]
        have hsp : rowP v j +
            (if xi.getD j 0 = 0 then eNeg.getD (v * k + j) 0 else ePos.getD (v * k + j) 0) =
            rowP v (j + 1) := by
          simp only [rowP, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hsn : rowN v j +
            (if xi.getD j 0 = 0 then ePos.getD (v * k + j) 0 else eNeg.getD (v * k + j) 0) =
            rowN v (j + 1) := by
          simp only [rowN, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hsp, hsn]
        have hleP : rowP v (j + 1) ≤ cap :=
          (hrow_le v hvlt (j + 1) (by omega)).1.trans
            ((Nat.mul_le_mul_right eMax (by omega : j + 1 ≤ k)).trans (by dsimp only [cap]; omega))
        have hleN : rowN v (j + 1) ≤ cap :=
          (hrow_le v hvlt (j + 1) (by omega)).2.trans
            ((Nat.mul_le_mul_right eMax (by omega : j + 1 ≤ k)).trans (by dsimp only [cap]; omega))
        rw [dsMin_eq, Nat.min_eq_left hleP, dsMin_eq, Nat.min_eq_left hleN]
        by_cases hj1 : j + 1 < k
        · rw [if_pos hj1]; exact ih v (j + 1) outP outN (by omega) hj1 hlp hln hout
        · rw [if_neg hj1]
          have hj_eq : j + 1 = k := by omega
          rw [hj_eq]
          have hsum' : (v + 1) * k + 0 + rem = n * k := by
            have : (v + 1) * k = v * k + k := by ring
            omega
          have hres := ih (v + 1) 0 (outP.set v (rowP v k)) (outN.set v (rowN v k))
            hsum' hk_pos (by simp [hlp]) (by simp [hln])
            (fun u hu => by
              rw [List.getD_eq_getElem _ _ (by simp [hlp]; omega),
                  List.getD_eq_getElem _ _ (by simp [hln]; omega)]
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hult | rfl
              · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
                have hgd := hout u hult
                rw [List.getD_eq_getElem _ _ (by omega),
                    List.getD_eq_getElem _ _ (by omega)] at hgd
                exact hgd
              · rw [List.getElem_set_self, List.getElem_set_self]; exact ⟨rfl, rfl⟩)
          simpa [rowP, rowN] using hres
    exact hinv (n * k) 0 0 (List.replicate n 0) (List.replicate n 0)
      (by omega) hk_pos (by simp) (by simp) (fun u hu => by omega)

private abbrev DsGScaleCtx := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
private def dsGPosWord (c : DsGScaleCtx) (v : ℕ) : ℕ :=
  c.1.2.1 * c.2.1.getD v 0 + c.1.2.2.1 * c.2.2.2.getD v 0
private def dsGNegWord (c : DsGScaleCtx) (v : ℕ) : ℕ :=
  c.1.2.1 * c.2.2.1.getD v 0 + c.1.2.2.2
private def dsGScaleWork (c : DsGScaleCtx) : ℕ := 3 * c.1.1 + 4
private instance : Growth dsGScaleWork := by unfold dsGScaleWork; infer_instance

private noncomputable def dsGPosFillReg :
    VerifiedRegion (fun c : DsGScaleCtx => (c, (List.range c.1.1).map (dsGPosWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : DsGScaleCtx => c.1.1) dsGPosWord,
    dsGScaleWork, fill_cost (fun c : DsGScaleCtx => c.1.1) dsGPosWord)

private noncomputable def dsGNegFillReg :
    VerifiedRegion (fun c : DsGScaleCtx => (c, (List.range c.1.1).map (dsGNegWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : DsGScaleCtx => c.1.1) dsGNegWord,
    dsGScaleWork, fill_cost (fun c : DsGScaleCtx => c.1.1) dsGNegWord)

private abbrev DsEllCtx := ℕ × (List ℕ × List ℕ × List ℕ × List ℕ)
private def dsEllWord (c : DsEllCtx) (e : ℕ) : ℕ :=
  let u := c.2.1.getD e 0; let v := c.2.2.1.getD e 0
  let a := c.2.2.2.1.getD u 0 + c.2.2.2.2.getD v 0
  let b := c.2.2.2.2.getD u 0 + c.2.2.2.1.getD v 0
  if a ≤ b then b - a else a - b
private def dsEllWork (c : DsEllCtx) : ℕ := 3 * c.1 + 4
private instance : Growth dsEllWork := by unfold dsEllWork; infer_instance

private noncomputable def dsEllFillReg :
    VerifiedRegion (fun c : DsEllCtx => (c, (List.range c.1).map (dsEllWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : DsEllCtx => c.1) dsEllWord,
    dsEllWork, fill_cost (fun c : DsEllCtx => c.1) dsEllWord)

private abbrev DsBuildGEIn := (RoundCoreFlat × RoundNormData) × List ℕ

private def dsBuildGEFn (u : DsBuildGEIn) : DsBuildGEIn × (List ℕ × List ℕ × List ℕ) :=
  let x := u.1.1; let norm := u.1.2; let xi := u.2
  let n := x.1.1.1; let k := x.1.1.2.2.2.1; let den := x.1.1.2.2.2.2
  let eMax := norm.1.2.2.2.2.2.2.2
  let cap := k * eMax + 2
  let fin := Countdown.output dsLinRem dsLinFlag dsLinStep
    ((n * k, 0, 0, 0, 0, k, cap),
     (x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, xi, List.replicate n 0, List.replicate n 0))
  let lPos := fin.2.2.2.2.1; let lNeg := fin.2.2.2.2.2
  let piTot := norm.1.1; let normNum := norm.1.2.1
  let qNum := norm.1.2.2.2.1; let qDen := norm.1.2.2.2.2.1
  let linScale := piTot * qNum * qDen * den
  let quadScale := piTot * (qNum * qNum)
  let constNeg := (qNum * qNum) * normNum
  let gPos := (List.range n).map fun v => linScale * lPos.getD v 0 + quadScale * norm.2.getD v 0
  let gNeg := (List.range n).map fun v => linScale * lNeg.getD v 0 + constNeg
  let ell := roundBuildEll x gPos gNeg
  (u, (gPos, gNeg, ell))

private theorem dsBuildGEFn_eq (x : RoundCoreFlat) (xi : List ℕ) :
    let norm := roundComputeNorm x
    let g := roundBuildG x norm xi
    dsBuildGEFn ((x, norm), xi) = (((x, norm), xi), (g.1, g.2, roundBuildEll x g.1 g.2)) := by
  intro norm g
  have heMax_ge : ∀ idx < x.1.1.1 * x.1.1.2.2.2.1,
      x.2.2.2.2.2.2.1.getD idx 0 ≤ norm.1.2.2.2.2.2.2.2 ∧
      x.2.2.2.2.2.2.2.getD idx 0 ≤ norm.1.2.2.2.2.2.2.2 := by
    have hfold : ∀ m0 : ℕ, m0 ≤ x.1.1.1 * x.1.1.2.2.2.1 → ∀ idx < m0,
        max (x.2.2.2.2.2.2.1.getD idx 0) (x.2.2.2.2.2.2.2.getD idx 0) ≤
          (List.range m0).foldl (fun acc i =>
            max acc (max (x.2.2.2.2.2.2.1.getD i 0) (x.2.2.2.2.2.2.2.getD i 0))) 0 := by
      intro m0 hm0
      induction m0 with
      | zero => intro idx h; omega
      | succ m0 ih =>
        intro idx hidx
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
        · exact (ih (by omega) idx hlt).trans (le_max_left _ _)
        · exact le_max_right _ _
    intro idx hidx
    have h := hfold (x.1.1.1 * x.1.1.2.2.2.1) le_rfl idx hidx
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  have hl := dsLinLoop_eq x.1.1.1 x.1.1.2.2.2.1 norm.1.2.2.2.2.2.2.2
    x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 xi heMax_ge
  unfold dsBuildGEFn; dsimp only
  rw [hl.2.2.2.1, hl.2.2.2.2]
  have hg1 : ((List.range x.1.1.1).map fun v =>
      norm.1.1 * norm.1.2.2.2.1 * norm.1.2.2.2.2.1 * x.1.1.2.2.2.2 *
        ((List.range x.1.1.1).map fun v' => (List.range x.1.1.2.2.2.1).foldl (fun acc j =>
          acc + if xi.getD j 0 = 0 then x.2.2.2.2.2.2.2.getD (v' * x.1.1.2.2.2.1 + j) 0
                else x.2.2.2.2.2.2.1.getD (v' * x.1.1.2.2.2.1 + j) 0) 0).getD v 0 +
      norm.1.1 * (norm.1.2.2.2.1 * norm.1.2.2.2.1) * norm.2.getD v 0) = g.1 := by
    apply List.ext_getElem (by simp [g, roundBuildG])
    intro v hv _
    have hvlt : v < x.1.1.1 := by simpa using hv
    simp only [g, roundBuildG, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simp [hvlt]), List.getElem_map, List.getElem_range]
  have hg2 : ((List.range x.1.1.1).map fun v =>
      norm.1.1 * norm.1.2.2.2.1 * norm.1.2.2.2.2.1 * x.1.1.2.2.2.2 *
        ((List.range x.1.1.1).map fun v' => (List.range x.1.1.2.2.2.1).foldl (fun acc j =>
          acc + if xi.getD j 0 = 0 then x.2.2.2.2.2.2.1.getD (v' * x.1.1.2.2.2.1 + j) 0
                else x.2.2.2.2.2.2.2.getD (v' * x.1.1.2.2.2.1 + j) 0) 0).getD v 0 +
      norm.1.2.2.2.1 * norm.1.2.2.2.1 * norm.1.2.1) = g.2 := by
    apply List.ext_getElem (by simp [g, roundBuildG])
    intro v hv _
    have hvlt : v < x.1.1.1 := by simpa using hv
    simp only [g, roundBuildG, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simp [hvlt]), List.getElem_map, List.getElem_range]
  rw [hg1, hg2]

private noncomputable def dsBuildGERegion : VerifiedRegion dsBuildGEFn :=
  let s1 := verified_action(fun u : DsBuildGEIn => (u.1.1.1.1.1, u))
  let s2 := s1.thenDo (zerosRegion.first DsBuildGEIn)
  let s3 := s2.thenDo (verified_action(fun z : List ℕ × DsBuildGEIn => (z.2.1.1.1.1.1, z)))
  let s4 := s3.thenDo (zerosRegion.first (List ℕ × DsBuildGEIn))
  let s5 := s4.thenDo (verified_moving_action
    (fun z : List ℕ × (List ℕ × DsBuildGEIn) =>
      let outN := z.1; let outP := z.2.1; let u := z.2.2
      let x := u.1.1; let norm := u.1.2; let xi := u.2
      let n := x.1.1.1; let k := x.1.1.2.2.2.1; let eMax := norm.1.2.2.2.2.2.2.2
      let cap := k * eMax + 2
      ((((n * k, 0, 0, 0, 0, k, cap),
         (x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, xi, outP, outN)) : DsLinState),
       (x.1, (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1), norm))))
  let s6 := s5.thenDo (dsLinLoopReg.first
    (RoundCoreMeta × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × RoundNormData))
  let s7 := s6.thenDo (verified_moving_action
    (fun z : DsLinState ×
        (RoundCoreMeta × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × RoundNormData) =>
      let ePos := z.1.2.1; let eNeg := z.1.2.2.1; let xi := z.1.2.2.2.1
      let lPos := z.1.2.2.2.2.1; let lNeg := z.1.2.2.2.2.2
      let md := z.2.1; let a5 := z.2.2.1; let norm := z.2.2.2
      let n := md.1.1; let den := md.1.2.2.2.2
      let piTot := norm.1.1; let normNum := norm.1.2.1
      let qNum := norm.1.2.2.2.1; let qDen := norm.1.2.2.2.2.1
      let linScale := piTot * qNum * qDen * den
      let quadScale := piTot * (qNum * qNum)
      let constNeg := (qNum * qNum) * normNum
      ((((n, linScale, quadScale, constNeg), (lPos, lNeg, norm.2)) : DsGScaleCtx),
       (md, a5, ePos, eNeg, norm.1, xi))))
  let s8 := s7.thenDo (dsGPosFillReg.first
    (RoundCoreMeta × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ × List ℕ ×
      RoundNormMeta × List ℕ))
  let s9 := s8.thenDo (verified_moving_action
    (fun z : (DsGScaleCtx × List ℕ) ×
        (RoundCoreMeta × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ × List ℕ ×
          RoundNormMeta × List ℕ) => (z.1.1, (z.1.2, z.2))))
  let s10 := s9.thenDo (dsGNegFillReg.first
    (List ℕ × (RoundCoreMeta × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ × List ℕ ×
      RoundNormMeta × List ℕ)))
  let s11 := s10.thenDo (verified_moving_action
    (fun z : (DsGScaleCtx × List ℕ) ×
        (List ℕ × (RoundCoreMeta × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ × List ℕ ×
          RoundNormMeta × List ℕ)) =>
      let vSq := z.1.1.2.2.2; let gNeg := z.1.2; let gPos := z.2.1
      let md := z.2.2.1; let a5 := z.2.2.2.1; let ePos := z.2.2.2.2.1
      let eNeg := z.2.2.2.2.2.1; let nm := z.2.2.2.2.2.2.1; let xi := z.2.2.2.2.2.2.2
      ((((md.1.2.1, (a5.1, a5.2.1, gPos, gNeg)) : DsEllCtx),
        (md, a5.2.2.1, a5.2.2.2.1, a5.2.2.2.2, ePos, eNeg, nm, vSq, xi)))))
  let s12 := s11.thenDo (dsEllFillReg.first
    (RoundCoreMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × RoundNormMeta × List ℕ × List ℕ))
  let s13 := s12.thenDo (verified_moving_action
    (fun z : (DsEllCtx × List ℕ) ×
        (RoundCoreMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × RoundNormMeta ×
          List ℕ × List ℕ) =>
      let tail := z.1.1.2.1; let head := z.1.1.2.2.1
      let gPos := z.1.1.2.2.2.1; let gNeg := z.1.1.2.2.2.2; let ell := z.1.2
      let md := z.2.1; let piN := z.2.2.1; let cVN := z.2.2.2.1; let cEN := z.2.2.2.2.1
      let ePos := z.2.2.2.2.2.1; let eNeg := z.2.2.2.2.2.2.1
      let nm := z.2.2.2.2.2.2.2.1; let vSq := z.2.2.2.2.2.2.2.2.1
      let xi := z.2.2.2.2.2.2.2.2.2
      let x : RoundCoreFlat := (md, (tail, head, piN, cVN, cEN, ePos, eNeg))
      ((((x, (nm, vSq)), xi) : DsBuildGEIn), (gPos, gNeg, ell))))
  s13.congr (fun u => by
    dsimp only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, dsBuildGEFn]
    have hpres : ∀ (rem : ℕ) (s : DsLinState),
        (Countdown.run dsLinFlag dsLinStep rem s).2.1 = s.2.1 ∧
        (Countdown.run dsLinFlag dsLinStep rem s).2.2.1 = s.2.2.1 ∧
        (Countdown.run dsLinFlag dsLinStep rem s).2.2.2.1 = s.2.2.2.1 := by
      intro rem
      induction rem with
      | zero => intro s; exact ⟨rfl, rfl, rfl⟩
      | succ rem ih =>
        intro s; simp only [Countdown.run, dsLinFlag, ↓reduceIte]
        have h := ih (dsLinStep s)
        have hs : (dsLinStep s).2.1 = s.2.1 ∧ (dsLinStep s).2.2.1 = s.2.2.1 ∧
            (dsLinStep s).2.2.2.1 = s.2.2.2.1 := by
          unfold dsLinStep; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
        exact ⟨h.1.trans hs.1, h.2.1.trans hs.2.1, h.2.2.trans hs.2.2⟩
    have hp := hpres (u.1.1.1.1.1 * u.1.1.1.1.2.2.2.1)
      ((u.1.1.1.1.1 * u.1.1.1.1.2.2.2.1, 0, 0, 0, 0, u.1.1.1.1.2.2.2.1,
        u.1.1.1.1.2.2.2.1 * u.1.2.1.2.2.2.2.2.2.2 + 2),
       (u.1.1.2.2.2.2.2.2.1, u.1.1.2.2.2.2.2.2.2, u.2,
        List.replicate u.1.1.1.1.1 0, List.replicate u.1.1.1.1.1 0))
    dsimp only [Countdown.output, dsLinRem] at hp ⊢
    rw [hp.1, hp.2.1, hp.2.2]
    rfl)

private theorem dsBuildGERegion_cost (u : DsBuildGEIn) :
    dsBuildGERegion.plan.cost u ≤
      20 * u.1.1.1.1.1 + 4 * u.1.1.1.1.2.1 + 4 * (u.1.1.1.1.1 * u.1.1.1.1.2.2.2.1) + 45 := by
  have hlp : dsLinLoopReg.plan.cost
      ((u.1.1.1.1.1 * u.1.1.1.1.2.2.2.1, 0, 0, 0, 0, u.1.1.1.1.2.2.2.1,
        u.1.1.1.1.2.2.2.1 * u.1.2.1.2.2.2.2.2.2.2 + 2),
       (u.1.1.2.2.2.2.2.2.1, u.1.1.2.2.2.2.2.2.2, u.2,
        List.replicate u.1.1.1.1.1 0, List.replicate u.1.1.1.1.1 0)) ≤
      3 * (u.1.1.1.1.1 * u.1.1.1.1.2.2.2.1) + 1 :=
    countdown_charge_le_const_one dsLinFlag dsLinStep (u.1.1.1.1.1 * u.1.1.1.1.2.2.2.1)
      ((u.1.1.1.1.1 * u.1.1.1.1.2.2.2.1, 0, 0, 0, 0, u.1.1.1.1.2.2.2.1,
        u.1.1.1.1.2.2.2.1 * u.1.2.1.2.2.2.2.2.2.2 + 2),
       (u.1.1.2.2.2.2.2.2.1, u.1.1.2.2.2.2.2.2.2, u.2,
        List.replicate u.1.1.1.1.1 0, List.replicate u.1.1.1.1.1 0))
  dsimp only [dsBuildGERegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  change (((((((((((1 + (6 * u.1.1.1.1.1 + 5)) + 1) + (6 * u.1.1.1.1.1 + 5)) + 1) +
    dsLinLoopReg.plan.cost _) + 1) + (3 * u.1.1.1.1.1 + 4)) + 1) +
    (3 * u.1.1.1.1.1 + 4)) + 1) + (3 * u.1.1.1.1.2.1 + 4)) + 1 ≤ _
  omega

private def dsLoopRem (s : RoundLoopState) : ℕ := s.1.1
private def dsLoopFlag (_s : RoundLoopState) : ℕ := 0

private def dsSliceWinWord (z : (ℕ × ℕ) × List ℕ) (i : ℕ) : ℕ :=
  if z.2.getD (z.1.1 + i) 0 = 0 then 0 else 1
private def dsSliceWinWork (z : (ℕ × ℕ) × List ℕ) : ℕ := 3 * z.1.2 + 4
private instance : Growth dsSliceWinWork := by unfold dsSliceWinWork; infer_instance

private noncomputable def dsSliceWinReg :
    VerifiedRegion (fun z : (ℕ × ℕ) × List ℕ =>
      (z, (List.range z.1.2).map (dsSliceWinWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : (ℕ × ℕ) × List ℕ => z.1.2) dsSliceWinWord,
    dsSliceWinWork, fill_cost (fun z : (ℕ × ℕ) × List ℕ => z.1.2) dsSliceWinWord)

private theorem dsFoldl_range_nat_sum_eq (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Fin.sum_univ_castSucc]
    rfl

private def dsTrialStep (dcRun : DualCertFlat × List ℕ → DualCertOut)
    (s : RoundLoopState) : RoundLoopState :=
  let rem := s.1.1; let r := s.1.2; let cur := s.2.1; let env := s.2.2
  let pad := env.1.1; let cutCap := env.1.2.1; let balCap := env.1.2.2.1
  let dcLen := env.1.2.2.2.1; let slLen := env.1.2.2.2.2.1
  let x := env.2.1; let norm := env.2.2.1; let xs := env.2.2.2
  let n := x.1.1.1; let m := x.1.1.2.1; let k := x.1.1.2.2.2.1
  let kapNum := x.1.2.1; let kapDen := x.1.2.2.1
  let xiBits := roundSliceBits (r * slLen) k xs
  let dcBits := roundSliceBits (r * slLen + k) dcLen xs
  let ge := (dsBuildGEFn ((x, norm), xiBits)).2
  let dcIn := roundMakeDualCertFlat x norm ge.2.2 pad
  let dcOut := dcRun (dcIn, dcBits)
  let nextBest :=
    if dcOut.1.1 = 1 ∧ 1 ≤ dcOut.1.2 then
      let sc := roundBuildScores n norm.1.2.2.2.2.2.1 ge.1 ge.2.1 dcOut
      let swP := thresholdSweep
        ((n, m, sc.1.1, kapDen, 65536 * kapNum),
         (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, sc.1.2))
      let swM := thresholdSweep
        ((n, m, sc.2.1, kapDen, 65536 * kapNum),
         (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, sc.2.2))
      let b1 := bestCutUpdate cur (sweepToBestClamped cutCap balCap swP)
      bestCutUpdate b1 (sweepToBestClamped cutCap balCap swM)
    else cur
  ((rem - 1, r + 1), nextBest, env)

private abbrev DsDcOkIn := DualCertOut × (List ℕ × List ℕ) × RoundLoopState
private def dsDcOkTest (z : DsDcOkIn) : Prop := z.1.1.1 = 1 ∧ 1 ≤ z.1.1.2
private instance : DecidablePred dsDcOkTest :=
  fun z => inferInstanceAs (Decidable (z.1.1.1 = 1 ∧ 1 ≤ z.1.1.2))
private noncomputable def dsDcOkProbe : CheckedProbe dsDcOkTest :=
  compile_checked_probe(dsDcOkTest)

private noncomputable def dsCopy5NatListRegion :
    VerifiedRegion (fun a : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ => (a, a)) :=
  ((copyNatListRegion.first (List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ) =>
        (z.2.1, (z.1.1, z.1.2, z.2.2))))
    |>.thenDo (copyNatListRegion.first (List ℕ × List ℕ × (List ℕ × List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × (List ℕ × List ℕ × (List ℕ × List ℕ × List ℕ)) =>
        (z.2.2.2.1, (z.2.1, z.2.2.1, z.1.1, z.1.2, z.2.2.2.2))))
    |>.thenDo (copyNatListRegion.first (List ℕ × List ℕ × List ℕ × List ℕ × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × (List ℕ × List ℕ)) =>
        (z.2.2.2.2.2.1, (z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.1.1, z.1.2, z.2.2.2.2.2.2))))
    |>.thenDo (copyNatListRegion.first
      (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) ×
          (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
        (z.2.2.2.2.2.2.2, (z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1,
          z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.1.1, z.1.2))))
    |>.thenDo (copyNatListRegion.first
      (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) ×
          (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
        ((z.2.1, z.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.2.1, z.1.1),
         (z.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2, z.1.2)))))
    |>.congr (fun _ => rfl)

private theorem dsCopy5NatListRegion_cost (a : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) :
    dsCopy5NatListRegion.plan.cost a ≤
      7 * (a.1.length + a.2.1.length + a.2.2.1.length + a.2.2.2.1.length +
        a.2.2.2.2.length) + 30 := by
  dsimp only [dsCopy5NatListRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, copyNatListRegion_cost]
  omega

private noncomputable def dsCopy4NatListRegion :
    VerifiedRegion (fun a : List ℕ × List ℕ × List ℕ × List ℕ => (a, a)) :=
  ((copyNatListRegion.first (List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ) => (z.2.1, (z.1.1, z.1.2, z.2.2))))
    |>.thenDo (copyNatListRegion.first (List ℕ × List ℕ × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × (List ℕ × List ℕ × (List ℕ × List ℕ)) =>
        (z.2.2.2.1, (z.2.1, z.2.2.1, z.1.1, z.1.2, z.2.2.2.2))))
    |>.thenDo (copyNatListRegion.first (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
        (z.2.2.2.2.2, (z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.1.1, z.1.2))))
    |>.thenDo (copyNatListRegion.first (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
        ((z.2.1, z.2.2.2.1, z.2.2.2.2.2.1, z.1.1),
         (z.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.2, z.1.2)))))
    |>.congr (fun _ => rfl)

private theorem dsCopy4NatListRegion_cost (a : List ℕ × List ℕ × List ℕ × List ℕ) :
    dsCopy4NatListRegion.plan.cost a ≤
      7 * (a.1.length + a.2.1.length + a.2.2.1.length + a.2.2.2.length) + 25 := by
  dsimp only [dsCopy4NatListRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, copyNatListRegion_cost]
  omega

private def dsTakeCandPred (z : BestCutState × BestCutState) : Prop :=
  z.2.1.1 = 1 ∧ (z.1.1.1 = 0 ∨ z.2.1.2.1 * z.1.1.2.2 < z.1.1.2.1 * z.2.1.2.2)

private instance : DecidablePred dsTakeCandPred := fun z =>
  inferInstanceAs
    (Decidable (z.2.1.1 = 1 ∧ (z.1.1.1 = 0 ∨ z.2.1.2.1 * z.1.1.2.2 < z.1.1.2.1 * z.2.1.2.2)))

private noncomputable def dsTakeCandProbe : CheckedProbe dsTakeCandPred :=
  compile_checked_probe(dsTakeCandPred)

private noncomputable def dsBestCutUpdateRegion :
    VerifiedRegion (fun z : BestCutState × BestCutState => bestCutUpdate z.1 z.2) :=
  (VerifiedRegion.branch dsTakeCandPred dsTakeCandProbe
    (verified_moving_action(fun z : BestCutState × BestCutState => z.2))
    (verified_moving_action(fun z : BestCutState × BestCutState => z.1)))
    |>.congr (fun z => by
      unfold bestCutUpdate dsTakeCandPred
      by_cases h1 : z.2.1.1 = 1
      · by_cases h2 : z.1.1.1 = 0
        · simp [h1, h2]
        · by_cases h3 : z.2.1.2.1 * z.1.1.2.2 < z.1.1.2.1 * z.2.1.2.2 <;> simp [h1, h2, h3]
      · simp [h1])

private theorem dsBestCutUpdateRegion_cost (z : BestCutState × BestCutState) :
    dsBestCutUpdateRegion.plan.cost z = 2 := by
  dsimp only [dsBestCutUpdateRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost, VerifiedRegion.action_cost]
  split_ifs <;> rfl

private abbrev DsSweepMidRest :=
  (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × (ℕ × List ℕ) × (ℕ × ℕ) ×
    (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreMeta × List ℕ × List ℕ × RoundNormData × List ℕ

private abbrev DsSweepMidState := BestCutState × DsSweepMidRest

private def dsTrialSweep1Fn (z : DsDcOkIn) : DsSweepMidState :=
  let dcOut := z.1; let gs := z.2.1; let s := z.2.2
  let cur := s.2.1; let env := s.2.2
  let cutCap := env.1.2.1; let balCap := env.1.2.2.1
  let x := env.2.1; let norm := env.2.2.1
  let n := x.1.1.1; let m := x.1.1.2.1
  let kapNum := x.1.2.1; let kapDen := x.1.2.2.1
  let sc := roundBuildScores n norm.1.2.2.2.2.2.1 gs.1 gs.2 dcOut
  let a5 := (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1)
  let swP := thresholdSweep
    ((n, m, sc.1.1, kapDen, 65536 * kapNum),
     (a5.1, a5.2.1, a5.2.2.1, a5.2.2.2.1, a5.2.2.2.2, sc.1.2))
  let b1 := bestCutUpdate cur (sweepToBestClamped cutCap balCap swP)
  (b1, (a5, sc.2, s.1, env.1, x.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, norm, env.2.2.2))

private noncomputable def dsTrialSweep1Reg : VerifiedRegion dsTrialSweep1Fn :=
  ((verified_moving_action(fun z : DsDcOkIn =>
      (((z.2.2.2.2.2.1.1.1.1, z.2.2.2.2.2.2.1.1.2.2.2.2.2.1), z.2.1, z.1), z.2.2)))
    |>.thenDo (roundBuildScoresRegion.first RoundLoopState)
    |>.thenDo (verified_moving_action(fun z : ((ℕ × List ℕ) × (ℕ × List ℕ)) × RoundLoopState =>
      let x := z.2.2.2.2.1
      ((x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1),
       (z.1, z.2.1, z.2.2.1, z.2.2.2.1, x.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2,
        z.2.2.2.2.2.1, z.2.2.2.2.2.2))))
    |>.thenDo (dsCopy5NatListRegion.first
      (((ℕ × List ℕ) × (ℕ × List ℕ)) × (ℕ × ℕ) × BestCutState ×
        (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreMeta × List ℕ × List ℕ × RoundNormData × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) ×
          (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
          (((ℕ × List ℕ) × (ℕ × List ℕ)) × (ℕ × ℕ) × BestCutState ×
            (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreMeta × List ℕ × List ℕ ×
            RoundNormData × List ℕ) =>
        let a1 := z.1.1; let a2 := z.1.2
        let sc := z.2.1; let md := z.2.2.2.2.2.1
        ((((md.1.1, md.1.2.1, sc.1.1, md.2.2.1, 65536 * md.2.1),
           (a1.1, a1.2.1, a1.2.2.1, a1.2.2.2.1, a1.2.2.2.2, sc.1.2)) : ThresholdSweepInput),
         (a2, sc.2, z.2.2))))
    |>.thenDo (thresholdSweepRegion.first
      ((List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × (ℕ × List ℕ) ×
        ((ℕ × ℕ) × BestCutState × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreMeta ×
          List ℕ × List ℕ × RoundNormData × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : ThresholdSweepOut ×
          ((List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × (ℕ × List ℕ) ×
            ((ℕ × ℕ) × BestCutState × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreMeta ×
              List ℕ × List ℕ × RoundNormData × List ℕ)) =>
        let swP := z.1; let a2 := z.2.1; let scM := z.2.2.1; let rest := z.2.2.2
        let cur := rest.2.1; let caps := rest.2.2.1
        let candP := sweepToBestClamped caps.2.1 caps.2.2.1 swP
        ((cur, candP), ((a2, scM, rest.1, caps, rest.2.2.2) : DsSweepMidRest))))
    |>.thenDo (dsBestCutUpdateRegion.first DsSweepMidRest))
    |>.congr (fun _ => rfl)

private theorem dsTrialSweep1Reg_cost (z : DsDcOkIn) :
    let dcOut := z.1; let gs := z.2.1; let s := z.2.2
    let x := s.2.2.2.1; let norm := s.2.2.2.2.1
    let n := x.1.1.1; let m := x.1.1.2.1
    let kapNum := x.1.2.1; let kapDen := x.1.2.2.1
    let sc := roundBuildScores n norm.1.2.2.2.2.2.1 gs.1 gs.2 dcOut
    dsTrialSweep1Reg.plan.cost z ≤
      roundBuildScoresRegion.plan.cost ((n, norm.1.2.2.2.2.2.1), gs, dcOut) +
      dsCopy5NatListRegion.plan.cost
        (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1) +
      thresholdSweepRegion.plan.cost
        ((n, m, sc.1.1, kapDen, 65536 * kapNum),
         (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, sc.1.2)) + 8 := by
  dsimp only [dsTrialSweep1Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, dsBestCutUpdateRegion_cost]
  omega

private abbrev DsSweepEndRest :=
  (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × (ℕ × ℕ) ×
    (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreMeta × List ℕ × List ℕ × RoundNormData × List ℕ

private def dsTrialSweep2Fn (u : DsSweepMidState) : RoundLoopState :=
  let b1 := u.1; let a5 := u.2.1; let scM := u.2.2.1; let hdr := u.2.2.2.1
  let caps := u.2.2.2.2.1; let md := u.2.2.2.2.2.1
  let ePos := u.2.2.2.2.2.2.1; let eNeg := u.2.2.2.2.2.2.2.1
  let norm := u.2.2.2.2.2.2.2.2.1; let xs := u.2.2.2.2.2.2.2.2.2
  let swM := thresholdSweep
    ((md.1.1, md.1.2.1, scM.1, md.2.2.1, 65536 * md.2.1),
     (a5.1, a5.2.1, a5.2.2.1, a5.2.2.2.1, a5.2.2.2.2, scM.2))
  let b2 := bestCutUpdate b1 (sweepToBestClamped caps.2.1 caps.2.2.1 swM)
  let x : RoundCoreFlat := (md, (a5.1, a5.2.1, a5.2.2.1, a5.2.2.2.1, a5.2.2.2.2, ePos, eNeg))
  ((hdr.1 - 1, hdr.2 + 1), b2, (caps, (x, norm, xs)))

private noncomputable def dsTrialSweep2Reg : VerifiedRegion dsTrialSweep2Fn :=
  ((verified_moving_action(fun u : DsSweepMidState => (u.2.1, (u.1, u.2.2))))
    |>.thenDo (dsCopy5NatListRegion.first
      (BestCutState × (ℕ × List ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
        RoundCoreMeta × List ℕ × List ℕ × RoundNormData × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) ×
          (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
          (BestCutState × (ℕ × List ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
            RoundCoreMeta × List ℕ × List ℕ × RoundNormData × List ℕ) =>
        let a1 := z.1.1; let a2 := z.1.2
        let b1 := z.2.1; let scM := z.2.2.1; let hdr := z.2.2.2.1
        let caps := z.2.2.2.2.1; let md := z.2.2.2.2.2.1
        ((((md.1.1, md.1.2.1, scM.1, md.2.2.1, 65536 * md.2.1),
           (a1.1, a1.2.1, a1.2.2.1, a1.2.2.2.1, a1.2.2.2.2, scM.2)) : ThresholdSweepInput),
         (a2, b1, hdr, caps, md, z.2.2.2.2.2.2))))
    |>.thenDo (thresholdSweepRegion.first
      ((List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × BestCutState × (ℕ × ℕ) ×
        (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreMeta × List ℕ × List ℕ × RoundNormData × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ThresholdSweepOut ×
          ((List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × BestCutState × (ℕ × ℕ) ×
            (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreMeta × List ℕ × List ℕ ×
            RoundNormData × List ℕ) =>
        let swM := z.1; let a2 := z.2.1; let b1 := z.2.2.1; let rest := z.2.2.2
        let caps := rest.2.1
        let candM := sweepToBestClamped caps.2.1 caps.2.2.1 swM
        ((b1, candM), ((a2, rest) : DsSweepEndRest))))
    |>.thenDo (dsBestCutUpdateRegion.first DsSweepEndRest)
    |>.thenDo (verified_moving_action(fun z : BestCutState × DsSweepEndRest =>
      let b2 := z.1; let a2 := z.2.1; let hdr := z.2.2.1
      let caps := z.2.2.2.1; let md := z.2.2.2.2.1
      let ePos := z.2.2.2.2.2.1; let eNeg := z.2.2.2.2.2.2.1
      let norm := z.2.2.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2.2.2
      let x : RoundCoreFlat := (md, (a2.1, a2.2.1, a2.2.2.1, a2.2.2.2.1, a2.2.2.2.2, ePos, eNeg))
      (((hdr.1 - 1, hdr.2 + 1), b2, (caps, (x, norm, xs))) : RoundLoopState))))
    |>.congr (fun _ => rfl)

private theorem dsTrialSweep2Reg_cost (u : DsSweepMidState) :
    let a5 := u.2.1; let scM := u.2.2.1; let md := u.2.2.2.2.2.1
    dsTrialSweep2Reg.plan.cost u ≤
      dsCopy5NatListRegion.plan.cost a5 +
      thresholdSweepRegion.plan.cost
        ((md.1.1, md.1.2.1, scM.1, md.2.2.1, 65536 * md.2.1),
         (a5.1, a5.2.1, a5.2.2.1, a5.2.2.2.1, a5.2.2.2.2, scM.2)) + 7 := by
  dsimp only [dsTrialSweep2Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, dsBestCutUpdateRegion_cost]
  omega

private def dsTrialSweepFn (z : DsDcOkIn) : RoundLoopState :=
  dsTrialSweep2Fn (dsTrialSweep1Fn z)

private noncomputable def dsTrialSweepReg : VerifiedRegion dsTrialSweepFn :=
  (dsTrialSweep1Reg.thenDo dsTrialSweep2Reg).congr (fun _ => rfl)

private theorem dsTrialSweepReg_cost (z : DsDcOkIn) :
    let dcOut := z.1; let gs := z.2.1; let s := z.2.2
    let x := s.2.2.2.1; let norm := s.2.2.2.2.1
    let n := x.1.1.1; let m := x.1.1.2.1
    let kapNum := x.1.2.1; let kapDen := x.1.2.2.1
    let sc := roundBuildScores n norm.1.2.2.2.2.2.1 gs.1 gs.2 dcOut
    dsTrialSweepReg.plan.cost z ≤
      roundBuildScoresRegion.plan.cost ((n, norm.1.2.2.2.2.2.1), gs, dcOut) +
      2 * dsCopy5NatListRegion.plan.cost
        (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1) +
      thresholdSweepRegion.plan.cost
        ((n, m, sc.1.1, kapDen, 65536 * kapNum),
         (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, sc.1.2)) +
      thresholdSweepRegion.plan.cost
        ((n, m, sc.2.1, kapDen, 65536 * kapNum),
         (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, sc.2.2)) + 15 := by
  have h1 := dsTrialSweep1Reg_cost z
  have h2 := dsTrialSweep2Reg_cost (dsTrialSweep1Fn z)
  dsimp only [dsTrialSweepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
  dsimp only [dsTrialSweep1Fn] at h2 ⊢
  omega

private def dsTrialFailFn (z : DsDcOkIn) : RoundLoopState :=
  let s := z.2.2; (((s.1.1 - 1, s.1.2 + 1), s.2.1, s.2.2) : RoundLoopState)

private noncomputable def dsTrialFailReg : VerifiedRegion dsTrialFailFn :=
  verified_moving_action(dsTrialFailFn)

private theorem dsTrialFailReg_cost (z : DsDcOkIn) :
    dsTrialFailReg.plan.cost z = 1 := rfl

private def dsTrialPrepFn (s : RoundLoopState) :
    (DualCertFlat × List ℕ) × (List ℕ × List ℕ) × RoundLoopState :=
  let r := s.1.2; let env := s.2.2
  let pad := env.1.1; let dcLen := env.1.2.2.2.1; let slLen := env.1.2.2.2.2.1
  let x := env.2.1; let norm := env.2.2.1; let xs := env.2.2.2
  let k := x.1.1.2.2.2.1
  let xiBits := roundSliceBits (r * slLen) k xs
  let dcBits := roundSliceBits (r * slLen + k) dcLen xs
  let ge := (dsBuildGEFn ((x, norm), xiBits)).2
  let dcIn := roundMakeDualCertFlat x norm ge.2.2 pad
  ((dcIn, dcBits), ((ge.1, ge.2.1), s))

private noncomputable def dsTrialPrepReg : VerifiedRegion dsTrialPrepFn :=
  ((verified_moving_action (fun s : RoundLoopState =>
      let r := s.1.2; let slLen := s.2.2.1.2.2.2.2.1; let k := s.2.2.2.1.1.1.2.2.2.1
      (((r * slLen, k), s.2.2.2.2.2), (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1))))
    |>.thenDo (dsSliceWinReg.first
      ((ℕ × ℕ) × BestCutState × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreFlat × RoundNormData))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          ((ℕ × ℕ) × BestCutState × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreFlat × RoundNormData) =>
        let xs := z.1.1.2; let xi := z.1.2
        let hdr := z.2.1; let cur := z.2.2.1; let caps := z.2.2.2.1
        let x := z.2.2.2.2.1; let norm := z.2.2.2.2.2
        let r := hdr.2; let dcLen := caps.2.2.2.1; let slLen := caps.2.2.2.2.1
        let k := x.1.1.2.2.2.1
        (((r * slLen + k, dcLen), xs), (xi, hdr, cur, caps, x, norm))))
    |>.thenDo (dsSliceWinReg.first
      (List ℕ × (ℕ × ℕ) × BestCutState × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreFlat × RoundNormData))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          (List ℕ × (ℕ × ℕ) × BestCutState × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
            RoundCoreFlat × RoundNormData) =>
        let xs := z.1.1.2; let dcBits := z.1.2; let xi := z.2.1
        let hdr := z.2.2.1; let cur := z.2.2.2.1; let caps := z.2.2.2.2.1
        let x := z.2.2.2.2.2.1; let norm := z.2.2.2.2.2.2
        ((((x, norm), xi) : DsBuildGEIn), (dcBits, hdr, cur, caps, xs))))
    |>.thenDo (dsBuildGERegion.first
      (List ℕ × (ℕ × ℕ) × BestCutState × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DsBuildGEIn × (List ℕ × List ℕ × List ℕ)) ×
          (List ℕ × (ℕ × ℕ) × BestCutState × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ) =>
        let x := z.1.1.1.1; let norm := z.1.1.1.2
        let gPos := z.1.2.1; let gNeg := z.1.2.2.1; let ell := z.1.2.2.2
        let dcBits := z.2.1; let hdr := z.2.2.1; let cur := z.2.2.2.1
        let caps := z.2.2.2.2.1; let xs := z.2.2.2.2.2
        ((x.2.1, x.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1),
         (x.1, x.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, norm, gPos, gNeg, ell, dcBits,
          hdr, cur, caps, xs))))
    |>.thenDo (dsCopy4NatListRegion.first
      (RoundCoreMeta × List ℕ × List ℕ × List ℕ × RoundNormData × List ℕ × List ℕ × List ℕ ×
        List ℕ × (ℕ × ℕ) × BestCutState × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((List ℕ × List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)) ×
          (RoundCoreMeta × List ℕ × List ℕ × List ℕ × RoundNormData × List ℕ × List ℕ × List ℕ ×
            List ℕ × (ℕ × ℕ) × BestCutState × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ) =>
        let c1 := z.1.1; let c2 := z.1.2
        let md := z.2.1; let piN := z.2.2.1; let ePos := z.2.2.2.1; let eNeg := z.2.2.2.2.1
        let norm := z.2.2.2.2.2.1; let gPos := z.2.2.2.2.2.2.1; let gNeg := z.2.2.2.2.2.2.2.1
        let ell := z.2.2.2.2.2.2.2.2.1; let dcBits := z.2.2.2.2.2.2.2.2.2.1
        let hdr := z.2.2.2.2.2.2.2.2.2.2.1; let cur := z.2.2.2.2.2.2.2.2.2.2.2.1
        let caps := z.2.2.2.2.2.2.2.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2.2.2.2.2.2.2.2
        let x : RoundCoreFlat := (md, (c2.1, c2.2.1, piN, c2.2.2.1, c2.2.2.2, ePos, eNeg))
        let dcIn : DualCertFlat :=
          ((md.1.1, md.1.2.1, md.1.2.2.1, norm.1.2.2.2.2.2.1,
            md.2.2.2.1 * caps.1, md.2.2.2.2 * caps.1),
           (c1.1, c1.2.1, c1.2.2.1, c1.2.2.2, ell))
        ((dcIn, dcBits), ((gPos, gNeg), ((hdr, cur, (caps, (x, norm, xs))) : RoundLoopState))))))
    |>.congr (fun _ => rfl)

private theorem dsTrialPrepReg_cost (s : RoundLoopState) :
    let r := s.1.2; let env := s.2.2
    let dcLen := env.1.2.2.2.1; let slLen := env.1.2.2.2.2.1
    let x := env.2.1; let norm := env.2.2.1; let xs := env.2.2.2
    let k := x.1.1.2.2.2.1
    let xiBits := roundSliceBits (r * slLen) k xs
    dsTrialPrepReg.plan.cost s ≤
      (3 * k + 4) + (3 * dcLen + 4) +
      dsBuildGERegion.plan.cost ((x, norm), xiBits) +
      dsCopy4NatListRegion.plan.cost (x.2.1, x.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1) + 15 := by
  dsimp only [dsTrialPrepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((((((1 + (3 * s.2.2.2.1.1.1.2.2.2.1 + 4)) + 1) +
    (3 * s.2.2.1.2.2.2.1 + 4)) + 1) +
    dsBuildGERegion.plan.cost ((s.2.2.2.1, s.2.2.2.2.1),
      roundSliceBits (s.1.2 * s.2.2.1.2.2.2.2.1) s.2.2.2.1.1.1.2.2.2.1 s.2.2.2.2.2)) + 1) +
    dsCopy4NatListRegion.plan.cost (s.2.2.2.1.2.1, s.2.2.2.1.2.2.1,
      s.2.2.2.1.2.2.2.2.1, s.2.2.2.1.2.2.2.2.2.1)) + 1) ≤ _
  omega

private noncomputable def dsTrialStepRegion {dcRun : DualCertFlat × List ℕ → DualCertOut}
    (dcReg : VerifiedRegion dcRun) : VerifiedRegion (dsTrialStep dcRun) :=
  (dsTrialPrepReg
    |>.thenDo (dcReg.first ((List ℕ × List ℕ) × RoundLoopState))
    |>.thenDo (VerifiedRegion.branch dsDcOkTest dsDcOkProbe dsTrialSweepReg dsTrialFailReg))
    |>.congr (fun s => by
      unfold dsTrialStep dsTrialPrepFn dsTrialSweepFn dsTrialSweep1Fn
        dsTrialSweep2Fn dsTrialFailFn dsDcOkTest
      dsimp only
      split_ifs <;> rfl)

private theorem dsTrialStepRegion_cost_eq {dcRun : DualCertFlat × List ℕ → DualCertOut}
    (dcReg : VerifiedRegion dcRun) (s : RoundLoopState) :
    (dsTrialStepRegion dcReg).plan.cost s =
      let p := dsTrialPrepFn s
      let dcOut := dcRun p.1
      dsTrialPrepReg.plan.cost s + dcReg.plan.cost p.1 + 1 +
        (if dsDcOkTest (dcOut, p.2) then dsTrialSweepReg.plan.cost (dcOut, p.2)
         else dsTrialFailReg.plan.cost (dcOut, p.2)) := by
  dsimp only [dsTrialStepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.branch_cost]
  omega

private theorem dsSizeOK_pairList {M : ℕ} {xs : List (ℕ × ℕ)}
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

private theorem dsSweepToBestClamped_sizeOK {m : ℕ} (hm : 0 < m) (cutCap balCap : ℕ)
    (hcut : cutCap < m) (hbal : balCap < m) (out : ThresholdSweepOut)
    (hlen : out.2.length < m)
    (h01 : ∀ p ∈ out.2, p = (0, 0) ∨ p = (1, 0)) :
    SizeOK (4 * m) (sweepToBestClamped cutCap balCap out) := by
  have hlist : SizeOK (4 * m) out.2 :=
    dsSizeOK_pairList (by omega) (by omega) fun p hp => by
      rcases h01 p hp with rfl | rfl <;> exact ⟨by omega, by omega⟩
  unfold sweepToBestClamped
  refine SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ?_,
    SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ?_, SizeOK.nat_iff.mpr ?_⟩⟩, hlist⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

private theorem dsThresholdSweep_out_01 (x : ThresholdSweepInput) :
    (thresholdSweep x).2.length = x.1.1 ∧
    ∀ p ∈ (thresholdSweep x).2, p = (0, 0) ∨ p = (1, 0) := by
  unfold thresholdSweep
  dsimp only
  refine ⟨by simp, fun p hp => ?_⟩
  simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨v, _, rfl⟩ := hp
  split_ifs <;> simp

private def dsLoopBound {dcRun : DualCertFlat × List ℕ → DualCertOut}
    (dcReg : VerifiedRegion dcRun) :
    IterationBound (Kernel.call (dsTrialStep dcRun) (dsTrialStepRegion dcReg).plan.cost) where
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
    obtain ⟨hm, hrem, hr, hcur, henv⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hrv := SizeOK.nat_iff.mp hr
    have hcaps := (SizeOK.pair_iff.mp henv).1
    have hcut_lt : s.2.2.1.2.1 < m :=
      SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hcaps).2).1
    have hbal_lt : s.2.2.1.2.2.1 < m :=
      SizeOK.nat_iff.mp
        (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hcaps).2).2).1
    have hn_lt : s.2.2.2.1.1.1.1 < m := by
      have h1 := (SizeOK.pair_iff.mp henv).2
      have h2 := (SizeOK.pair_iff.mp h1).1
      have h3 := (SizeOK.pair_iff.mp h2).1
      have h4 := (SizeOK.pair_iff.mp h3).1
      exact SizeOK.nat_iff.mp (SizeOK.pair_iff.mp h4).1
    have hupd : ∀ a b : BestCutState, SizeOK (4 * m) a → SizeOK (4 * m) b →
        SizeOK (4 * m) (bestCutUpdate a b) := by
      intro a b ha hb; unfold bestCutUpdate; split_ifs <;> assumption
    unfold dsTrialStep; dsimp only
    refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), ?_, henv⟩
    split_ifs
    · set x := s.2.2.2.1
      set norm := s.2.2.2.2.1
      set xs := s.2.2.2.2.2
      set xiBits := roundSliceBits (s.1.2 * s.2.2.1.2.2.2.2.1) x.1.1.2.2.2.1 xs
      set dcBits := roundSliceBits (s.1.2 * s.2.2.1.2.2.2.2.1 + x.1.1.2.2.2.1) s.2.2.1.2.2.2.1 xs
      set ge := (dsBuildGEFn ((x, norm), xiBits)).2
      set dcOut := dcRun (roundMakeDualCertFlat x norm ge.2.2 s.2.2.1.1, dcBits)
      set sc := roundBuildScores x.1.1.1 norm.1.2.2.2.2.2.1 ge.1 ge.2.1 dcOut
      have hp := dsThresholdSweep_out_01
        ((x.1.1.1, x.1.1.2.1, sc.1.1, x.1.2.2.1, 65536 * x.1.2.1),
         (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, sc.1.2))
      have hP := dsSweepToBestClamped_sizeOK hm s.2.2.1.2.1 s.2.2.1.2.2.1 hcut_lt hbal_lt _
        (by rw [hp.1]; exact hn_lt) hp.2
      have hm' := dsThresholdSweep_out_01
        ((x.1.1.1, x.1.1.2.1, sc.2.1, x.1.2.2.1, 65536 * x.1.2.1),
         (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, sc.2.2))
      have hM := dsSweepToBestClamped_sizeOK hm s.2.2.1.2.1 s.2.2.1.2.2.1 hcut_lt hbal_lt _
        (by rw [hm'.1]; exact hn_lt) hm'.2
      exact hupd _ _ (hupd _ _ hcur hP) hM
    · exact hcur
  fits := by
    intro m t s _ hst
    obtain ⟨_, hrem, hr, hcur, henv⟩ := hst
    change SizeOK (((m + m) + (m + m)) + 2 * t) s
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), hr.widen (by omega)⟩,
      SizeOK.pair_iff.mpr ⟨hcur.widen (by omega), henv.widen (by omega)⟩⟩

private instance : Growth dsLoopRem := by unfold dsLoopRem; infer_instance

private noncomputable def dsLoopRegion {dcRun : DualCertFlat × List ℕ → DualCertOut}
    (dcReg : VerifiedRegion dcRun) :
    VerifiedRegion (Countdown.output dsLoopRem dsLoopFlag (dsTrialStep dcRun)) :=
  VerifiedRegion.countdown dsLoopRem dsLoopFlag (dsTrialStep dcRun)
    (dsTrialStepRegion dcReg)
    (compile_checked_probe(Countdown.more dsLoopRem dsLoopFlag))
    (fun s _ => by unfold dsLoopRem dsTrialStep; rfl)
    (dsLoopBound dcReg)

private def dsSumCVCapStep (x : RoundCoreFlat) (acc v : ℕ) : ℕ := acc + x.2.2.2.2.1.getD v 0
private def dsSumCECapStep (x : RoundCoreFlat) (acc e : ℕ) : ℕ := acc + x.2.2.2.2.2.1.getD e 0
private def dsSumCVWork (z : RoundCoreFlat × ℕ) : ℕ := 4 * z.1.1.1.1 + 3
private def dsSumCEWork (z : RoundCoreFlat × ℕ) : ℕ := 4 * z.1.1.1.2.1 + 3
private instance : Growth dsSumCVWork := by unfold dsSumCVWork; infer_instance
private instance : Growth dsSumCEWork := by unfold dsSumCEWork; infer_instance

private noncomputable def dsSumCVFoldReg :
    VerifiedRegion (fun z : RoundCoreFlat × ℕ =>
      (z.1, (List.range z.1.1.1.1).foldl (dsSumCVCapStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun x : RoundCoreFlat => x.1.1.1) dsSumCVCapStep,
    dsSumCVWork, foldPlan_cost (fun x : RoundCoreFlat => x.1.1.1) dsSumCVCapStep)

private noncomputable def dsSumCEFoldReg :
    VerifiedRegion (fun z : RoundCoreFlat × ℕ =>
      (z.1, (List.range z.1.1.1.2.1).foldl (dsSumCECapStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun x : RoundCoreFlat => x.1.1.2.1) dsSumCECapStep,
    dsSumCEWork, foldPlan_cost (fun x : RoundCoreFlat => x.1.1.2.1) dsSumCECapStep)

private def dsZeroPairWord (_n _i : ℕ) : ℕ × ℕ := (0, 0)
private def dsZeroPairWork (n : ℕ) : ℕ := 3 * n + 4
private instance : Growth dsZeroPairWork := by unfold dsZeroPairWork; infer_instance

private noncomputable def dsZeroPairFillReg :
    VerifiedRegion (fun n : ℕ => (n, (List.range n).map (dsZeroPairWord n))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) dsZeroPairWord,
    dsZeroPairWork, fill_cost (fun n : ℕ => n) dsZeroPairWord)

private def dsCorePrep1Fn (p : RoundCoreFlat × List ℕ) :
    ℕ × (ℕ × ℕ × ℕ × RoundCoreFlat × RoundNormData × List ℕ) :=
  let x := p.1; let xs := p.2
  let norm := roundComputeNorm x
  let n := x.1.1.1; let m := x.1.1.2.1; let U := x.1.1.2.2.1; let k := x.1.1.2.2.2.1
  let den := x.1.1.2.2.2.2; let kapNum := x.1.2.1; let kapDen := x.1.2.2.1
  let delNum := x.1.2.2.2.1; let delDen := x.1.2.2.2.2
  let cVSum := (List.range n).foldl (dsSumCVCapStep x) 0
  let cESum := (List.range m).foldl (dsSumCECapStep x) 0
  let dR := 2 * (2 + n + m + U)
  let pad := 128 + dR + 2 * k + den + kapNum + kapDen + delNum + delDen + norm.1.2.2.2.2.2.2.2
  let rDcCap := roundDcRCap x norm pad
  (rDcCap, (pad, cVSum + cESum + 2, norm.1.1 + 2, x, norm, xs))

private noncomputable def dsCorePrep1Region : VerifiedRegion dsCorePrep1Fn :=
  ((roundComputeNormKeepRegion.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (RoundCoreFlat × RoundNormData) × List ℕ => ((z.1.1, (0 : ℕ)), (z.1.2, z.2))))
    |>.thenDo (dsSumCVFoldReg.first (RoundNormData × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (RoundCoreFlat × ℕ) × (RoundNormData × List ℕ) =>
        ((z.1.1, (0 : ℕ)), (z.1.2, z.2.1, z.2.2))))
    |>.thenDo (dsSumCEFoldReg.first (ℕ × RoundNormData × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (RoundCoreFlat × ℕ) × (ℕ × RoundNormData × List ℕ) =>
        let x := z.1.1; let cESum := z.1.2; let cVSum := z.2.1
        let norm := z.2.2.1; let xs := z.2.2.2
        let n := x.1.1.1; let m := x.1.1.2.1; let U := x.1.1.2.2.1; let k := x.1.1.2.2.2.1
        let den := x.1.1.2.2.2.2; let kapNum := x.1.2.1; let kapDen := x.1.2.2.1
        let delNum := x.1.2.2.2.1; let delDen := x.1.2.2.2.2
        let dR := 2 * (2 + n + m + U)
        let pad := 128 + dR + 2 * k + den + kapNum + kapDen + delNum + delDen +
          norm.1.2.2.2.2.2.2.2
        let rDcCap := roundDcRCap x norm pad
        (rDcCap, (pad, cVSum + cESum + 2, norm.1.1 + 2, x, norm, xs)))))
    |>.congr (fun _ => rfl)

private theorem dsCorePrep1Region_cost (p : RoundCoreFlat × List ℕ) :
    dsCorePrep1Region.plan.cost p ≤
      roundComputeNormKeepRegion.plan.cost p.1 +
        (4 * p.1.1.1.1 + 3) + (4 * p.1.1.1.2.1 + 3) + 5 := by
  dsimp only [dsCorePrep1Region]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((roundComputeNormKeepRegion.plan.cost p.1 + 1) + (4 * p.1.1.1.1 + 3)) + 1) +
    (4 * p.1.1.1.2.1 + 3)) + 1 ≤ _
  omega

private def dsCorePrep2Fn (a C_dc d_dc : ℕ)
    (u : ℕ × (ℕ × ℕ × ℕ × RoundCoreFlat × RoundNormData × List ℕ)) : RoundLoopState :=
  let rDcCap := u.1; let pad := u.2.1; let cutCap := u.2.2.1; let balCap := u.2.2.2.1
  let x := u.2.2.2.2.1; let norm := u.2.2.2.2.2.1; let xs := u.2.2.2.2.2.2
  let n := x.1.1.1; let m := x.1.1.2.1; let k := x.1.1.2.2.2.1
  let dcLen := C_dc * (n + m + 1) * (Nat.clog 2 rDcCap + 1) ^ d_dc
  let slLen := k + dcLen
  let numTrials := 8192 * (a + 1) * (Nat.clog 2 pad + 1)
  let initInd : List (ℕ × ℕ) := (List.range n).map (fun _ => (0, 0))
  ((numTrials, 0), ((0, 0, 0), initInd),
   ((pad, cutCap, balCap, dcLen, slLen, numTrials), (x, norm, xs)))

private noncomputable def dsCorePrep2Region (a C_dc d_dc : ℕ) :
    VerifiedRegion (dsCorePrep2Fn a C_dc d_dc) :=
  ((ceilLogRegion.first (ℕ × ℕ × ℕ × RoundCoreFlat × RoundNormData × List ℕ))
    |>.thenDo (verified_action
      (fun z : ℕ × (ℕ × ℕ × ℕ × RoundCoreFlat × RoundNormData × List ℕ) => (z.1 + 1, z.2)))
    |>.thenDo ((powNatRegion d_dc).first (ℕ × ℕ × ℕ × RoundCoreFlat × RoundNormData × List ℕ))
    |>.thenDo (verified_action
      (fun z : ℕ × (ℕ × ℕ × ℕ × RoundCoreFlat × RoundNormData × List ℕ) =>
        (z.2.1, (z.1, z.2))))
    |>.thenDo (ceilLogRegion.first (ℕ × (ℕ × ℕ × ℕ × RoundCoreFlat × RoundNormData × List ℕ)))
    |>.thenDo (verified_action
      (fun z : ℕ × (ℕ × (ℕ × ℕ × ℕ × RoundCoreFlat × RoundNormData × List ℕ)) => ((0 : ℕ), z)))
    |>.thenDo ((BlockFlow.MaxFlow.Public.Write.scalarRegion C_dc).first
      (ℕ × (ℕ × (ℕ × ℕ × ℕ × RoundCoreFlat × RoundNormData × List ℕ))))
    |>.thenDo (verified_action
      (fun z : ℕ × (ℕ × (ℕ × (ℕ × ℕ × ℕ × RoundCoreFlat × RoundNormData × List ℕ))) =>
        ((0 : ℕ), z)))
    |>.thenDo ((BlockFlow.MaxFlow.Public.Write.scalarRegion (8192 * (a + 1))).first
      (ℕ × (ℕ × (ℕ × (ℕ × ℕ × ℕ × RoundCoreFlat × RoundNormData × List ℕ)))))
    |>.thenDo (verified_moving_action
      (fun z : ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ × ℕ × RoundCoreFlat × RoundNormData × List ℕ)))) =>
        let trialCoef := z.1; let cDcVal := z.2.1
        let logPad := z.2.2.1; let logPow := z.2.2.2.1
        let pad := z.2.2.2.2.1; let cutCap := z.2.2.2.2.2.1; let balCap := z.2.2.2.2.2.2.1
        let x := z.2.2.2.2.2.2.2.1; let norm := z.2.2.2.2.2.2.2.2.1
        let xs := z.2.2.2.2.2.2.2.2.2
        let n := x.1.1.1; let m := x.1.1.2.1; let k := x.1.1.2.2.2.1
        let dcLen := cDcVal * (n + m + 1) * logPow
        let slLen := k + dcLen
        let numTrials := trialCoef * (logPad + 1)
        (n, (((pad, cutCap, balCap, dcLen, slLen, numTrials), (x, norm, xs)) : RoundEnv))))
    |>.thenDo (dsZeroPairFillReg.first RoundEnv)
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List (ℕ × ℕ)) × RoundEnv =>
        (((z.2.1.2.2.2.2.2, 0), ((0, 0, 0), z.1.2), z.2) : RoundLoopState))))
    |>.congr (fun _ => rfl)

private theorem dsCorePrep2Region_cost (a C_dc d_dc : ℕ)
    (u : ℕ × (ℕ × ℕ × ℕ × RoundCoreFlat × RoundNormData × List ℕ)) :
    (dsCorePrep2Region a C_dc d_dc).plan.cost u ≤
      ceilLogRegion.plan.cost u.1 + (powNatRegion d_dc).plan.cost (Nat.clog 2 u.1 + 1) +
      ceilLogRegion.plan.cost u.2.1 + (3 * u.2.2.2.2.1.1.1.1 + 4) + 12 := by
  dsimp only [dsCorePrep2Region]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, BlockFlow.MaxFlow.Public.Write.scalar_cost]
  change ((((((((((ceilLogRegion.plan.cost u.1 + 1) +
    (powNatRegion d_dc).plan.cost (Nat.clog 2 u.1 + 1)) + 1) +
    ceilLogRegion.plan.cost u.2.1) + 1) + 1) + 1) + 1) + 1) +
    (3 * u.2.2.2.2.1.1.1.1 + 4)) + 1 ≤ _
  omega

private def dsCorePostFn (s : RoundLoopState) : Output :=
  (s.2.1.1.1, 1, s.2.1.2, [])

private noncomputable def dsCorePostRegion : VerifiedRegion dsCorePostFn :=
  ((verified_moving_action(fun s : RoundLoopState => ((0 : ℕ), (s.2.1.1.1, s.2.1.2))))
    |>.thenDo (dsZeroPairFillReg.first (ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ)) =>
        (((z.2.1, 1, z.2.2, z.1.2)) : Output))))
    |>.congr (fun _ => rfl)

private theorem dsCorePostRegion_cost (s : RoundLoopState) :
    dsCorePostRegion.plan.cost s = 6 := by
  dsimp only [dsCorePostRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((1 + (3 * 0 + 4)) + 1) = 6
  rfl

/-- Pure functional oblivious rounding core for dual-length and ball-entropy guarantees. -/
def dsRoundCoreFn (a C_dc d_dc : ℕ) (dcRun : DualCertFlat × List ℕ → DualCertOut)
    (p : RoundCoreFlat × List ℕ) : Output :=
  let s0 := dsCorePrep2Fn a C_dc d_dc (dsCorePrep1Fn p)
  dsCorePostFn (Countdown.output dsLoopRem dsLoopFlag (dsTrialStep dcRun) s0)

/-- Compiled `VerifiedRegion` implementing `dsRoundCoreFn`. -/
noncomputable def dsRoundCoreRegionImpl (a C_dc d_dc : ℕ)
    {dcRun : DualCertFlat × List ℕ → DualCertOut} (dcReg : VerifiedRegion dcRun) :
    VerifiedRegion (dsRoundCoreFn a C_dc d_dc dcRun) :=
  ((dsCorePrep1Region.thenDo (dsCorePrep2Region a C_dc d_dc))
    |>.thenDo (dsLoopRegion dcReg)
    |>.thenDo dsCorePostRegion)
    |>.congr (fun _ => rfl)

private theorem dsRoundCoreRegionImpl_cost_eq (a C_dc d_dc : ℕ)
    {dcRun : DualCertFlat × List ℕ → DualCertOut} (dcReg : VerifiedRegion dcRun)
    (p : RoundCoreFlat × List ℕ) :
    (dsRoundCoreRegionImpl a C_dc d_dc dcReg).plan.cost p =
      dsCorePrep1Region.plan.cost p +
      (dsCorePrep2Region a C_dc d_dc).plan.cost (dsCorePrep1Fn p) +
      (dsLoopRegion dcReg).plan.cost (dsCorePrep2Fn a C_dc d_dc (dsCorePrep1Fn p)) + 6 := by
  dsimp only [dsRoundCoreRegionImpl]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, dsCorePostRegion_cost]

private theorem dsCore_pad_and_cap (I : RoundCoreData) (hI : I.Valid) :
    let norm := roundComputeNorm I.toFlat
    let pad := 128 + 2 * (2 + I.d.n + I.d.m + I.d.U) + 2 * I.k + I.embedDen +
      I.kapNum + I.kapDen + I.deltaNum + I.deltaDen + norm.1.2.2.2.2.2.2.2
    let rDcCap := roundDcRCap I.toFlat norm pad
    pad = I.R ∧ rDcCap ≤ I.R ^ 16 ∧ Nat.clog 2 rDcCap + 1 ≤ 17 * (Nat.clog 2 I.R + 1) := by
  intro norm pad rDcCap
  have hR128 : 128 ≤ I.R := hI.R_ge_128
  have hnorm_poly := roundComputeNorm_poly I hI
  have heMax_eq : norm.1.2.2.2.2.2.2.2 = I.embedMax := roundComputeNorm_eMax_eq I hI
  have hpad_eq : pad = I.R := by
    dsimp only [pad]; rw [heMax_eq]; unfold RoundCoreData.R DirectedCutData.R; rfl
  have hrDcCap_le : rDcCap ≤ I.R ^ 16 := by
    unfold rDcCap roundDcRCap RoundCoreData.toFlat
    dsimp only
    rw [hpad_eq]
    have h1 : 2 * (I.d.n + I.d.m + 2) + 4 * I.d.U ≤ 2 * I.R := by
      unfold RoundCoreData.R DirectedCutData.R; omega
    have hdelN : I.deltaNum ≤ I.R := by unfold RoundCoreData.R; omega
    have hdelD : I.deltaDen ≤ I.R := by unfold RoundCoreData.R; omega
    have hDg : norm.1.2.2.2.2.2.1 ≤ 1100 * I.R ^ 11 := hnorm_poly.2.2.2.2.2.1
    have hgM : norm.1.2.2.2.2.2.2.1 ≤ 200000 * I.R ^ 13 := hnorm_poly.2.2.2.2.2.2.2
    have hR1_13 : I.R ≤ I.R ^ 13 := by
      calc I.R = I.R ^ 1 := (pow_one _).symm
        _ ≤ I.R ^ 13 := Nat.pow_le_pow_right (by omega) (by omega)
    have hR2_13 : I.R ^ 2 ≤ I.R ^ 13 := Nat.pow_le_pow_right (by omega) (by omega)
    have hR11_13 : I.R ^ 11 ≤ I.R ^ 13 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1_13 : 1 ≤ I.R ^ 13 := Nat.one_le_pow 13 I.R (by omega)
    have hmul1 : I.deltaNum * I.R ≤ I.R ^ 2 := by
      calc I.deltaNum * I.R ≤ I.R * I.R := Nat.mul_le_mul_right _ hdelN
        _ = I.R ^ 2 := by ring
    have hmul2 : I.deltaDen * I.R ≤ I.R ^ 2 := by
      calc I.deltaDen * I.R ≤ I.R * I.R := Nat.mul_le_mul_right _ hdelD
        _ = I.R ^ 2 := by ring
    have htot : 4 + (2 * (I.d.n + I.d.m + 2) + 4 * I.d.U) + norm.1.2.2.2.2.2.1 +
        2 * norm.1.2.2.2.2.2.2.1 + I.deltaNum * I.R + I.deltaDen * I.R ≤ 500000 * I.R ^ 13 := by
      omega
    have h500k : 500000 ≤ I.R ^ 3 := by
      have : (128 : ℕ) ^ 3 ≤ I.R ^ 3 := Nat.pow_le_pow_left hR128 3; omega
    calc _ ≤ 500000 * I.R ^ 13 := htot
      _ ≤ I.R ^ 3 * I.R ^ 13 := Nat.mul_le_mul_right _ h500k
      _ = I.R ^ 16 := by ring
  have hlogDcCap : Nat.clog 2 rDcCap + 1 ≤ 17 * (Nat.clog 2 I.R + 1) := by
    have h1 : I.R ≤ 2 ^ Nat.clog 2 I.R := Nat.le_pow_clog (by decide) I.R
    have h2 : rDcCap ≤ 2 ^ (16 * Nat.clog 2 I.R) := by
      calc rDcCap ≤ I.R ^ 16 := hrDcCap_le
        _ ≤ (2 ^ Nat.clog 2 I.R) ^ 16 := Nat.pow_le_pow_left h1 16
        _ = 2 ^ (16 * Nat.clog 2 I.R) := by rw [← pow_mul, Nat.mul_comm]
    have := Nat.clog_le_of_le_pow h2
    omega
  exact ⟨hpad_eq, hrDcCap_le, hlogDcCap⟩

private theorem dsCore_bits_to_xi (k : ℕ) (xs : List ℕ) (off : ℕ) :
    roundSliceBits off k xs =
      (List.ofFn fun j : Fin k => decide (xs.getD (off + j.val) 0 ≠ 0)).map
        (fun b => if b then 1 else 0) := by
  apply List.ext_getElem (by simp [roundSliceBits])
  intro j hj _
  have hlt : j < k := by simpa [roundSliceBits] using hj
  simp only [roundSliceBits, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  by_cases h0 : xs.getD (off + j) 0 = 0
  · simp only [h0, ↓reduceIte, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true]
  · simp only [h0, ↓reduceIte, ne_eq, not_false_eq_true, decide_true]

private theorem dsCore_binary_flag (a C_dc d_dc : ℕ)
    (dcRun : DualCertFlat × List ℕ → DualCertOut) (p : RoundCoreFlat × List ℕ) :
    (dsRoundCoreFn a C_dc d_dc dcRun p).1 = 0 ∨ (dsRoundCoreFn a C_dc d_dc dcRun p).1 = 1 := by
  have hinv : ∀ (t : ℕ) (s : RoundLoopState),
      (s.2.1.1.1 = 0 ∨ s.2.1.1.1 = 1) →
      (Countdown.run dsLoopFlag (dsTrialStep dcRun) t s).2.1.1.1 = 0 ∨
      (Countdown.run dsLoopFlag (dsTrialStep dcRun) t s).2.1.1.1 = 1 := by
    intro t
    induction t with
    | zero => intro s hs; exact hs
    | succ t ih =>
      intro s hs
      simp only [Countdown.run, dsLoopFlag, ↓reduceIte]
      apply ih
      have hcl : ∀ c b o, (sweepToBestClamped c b o).1.1 = 0 ∨
          (sweepToBestClamped c b o).1.1 = 1 := by
        intro c b o; unfold sweepToBestClamped; dsimp only; split_ifs <;> simp
      have hupd : ∀ u v : BestCutState, (u.1.1 = 0 ∨ u.1.1 = 1) → (v.1.1 = 0 ∨ v.1.1 = 1) →
          (bestCutUpdate u v).1.1 = 0 ∨ (bestCutUpdate u v).1.1 = 1 := by
        intro u v hu hv; unfold bestCutUpdate; split_ifs <;> assumption
      unfold dsTrialStep; dsimp only
      split_ifs
      · exact hupd _ _ (hupd _ _ hs (hcl _ _ _)) (hcl _ _ _)
      · exact hs
  unfold dsRoundCoreFn
  dsimp only [dsCorePostFn, Countdown.output, dsLoopRem]
  exact hinv _ _ (Or.inl rfl)

private theorem dsDualCertOut_le_inputMetric (o : DualCertOut) :
    o.1.2 ≤ inputMetric o ∧
    (∀ v : ℕ, o.2.1.getD v 0 ≤ inputMetric o) ∧
    (∀ v : ℕ, o.2.2.getD v 0 ≤ inputMetric o) := by
  rcases o with ⟨⟨flag, Dphi⟩, ⟨phiP, phiN⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · have h1 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_fst_le
      (flag, Dphi) (phiP, phiN)
    have h2 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le flag Dphi
    rw [BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_nat] at h2
    exact (le_max_right 1 Dphi).trans (h2.trans h1)
  · intro v
    dsimp only
    by_cases hv : v < phiP.length
    · rw [List.getD_eq_getElem _ _ hv]
      have h1 := BlockFlow.Word.Program.RefineRegion.ReplayHelpers.list_mem_le_inputMetric_nat
        (List.getElem_mem hv)
      have h2 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_fst_le phiP phiN
      have h3 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le
        (flag, Dphi) (phiP, phiN)
      exact (h1.trans h2).trans h3
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  · intro v
    dsimp only
    by_cases hv : v < phiN.length
    · rw [List.getD_eq_getElem _ _ hv]
      have h1 := BlockFlow.Word.Program.RefineRegion.ReplayHelpers.list_mem_le_inputMetric_nat
        (List.getElem_mem hv)
      have h2 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le phiP phiN
      have h3 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le
        (flag, Dphi) (phiP, phiN)
      exact (h1.trans h2).trans h3
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

private theorem dsCore_sweep_step_cost (C_dcm d_dcm d_dcc d_dc : ℕ)
    (I : RoundCoreData) (hI : I.Valid)
    (hdr : ℕ × ℕ) (cur : BestCutState) (caps : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (xs : List ℕ)
    (xiBits : List ℕ) (ξ : Fin I.k → Bool)
    (hxi_eq : xiBits = (List.ofFn ξ).map (fun b => if b then 1 else 0))
    (dcOut : DualCertOut)
    (hdcOut_met : inputMetric dcOut ≤ C_dcm * 3 ^ d_dcm * I.R ^ (16 * d_dcm)) :
    let norm := roundComputeNorm I.toFlat
    let env : RoundEnv := (caps, (I.toFlat, norm, xs))
    let d_sc := 16 * d_dcm + 15
    let C_sc := 1000000 * C_dcm * 3 ^ d_dcm + 100
    dsTrialSweepReg.plan.cost
      (dcOut, (((dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1,
        (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1), (hdr, cur, env))) ≤
      (1500 + 100 * (C_sc.log2 + d_sc + 5)) * (I.d.n + I.d.m + 1) * (I.k + 1) *
        (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := by
  intro norm env d_sc C_sc
  have hR128 : 128 ≤ I.R := hI.R_ge_128
  have hlog1 : 1 ≤ Nat.clog 2 I.R + 1 := by omega
  have hlog1_zero : (1 : ℕ).log2 = 0 := rfl
  have hnorm_poly := roundComputeNorm_poly I hI
  have hge_eq := dsBuildGEFn_eq I.toFlat xiBits
  have hpow_1 : Nat.clog 2 I.R + 1 ≤ (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := by
    calc Nat.clog 2 I.R + 1 = (Nat.clog 2 I.R + 1) ^ 1 := (pow_one _).symm
      _ ≤ (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := Nat.pow_le_pow_right hlog1 (by omega)
  have hmet := dsDualCertOut_le_inputMetric dcOut
  have hDphi_le : dcOut.1.2 ≤ inputMetric dcOut := hmet.1
  have hphiP_le : ∀ v : ℕ, dcOut.2.1.getD v 0 ≤ inputMetric dcOut := hmet.2.1
  have hphiN_le : ∀ v : ℕ, dcOut.2.2.getD v 0 ≤ inputMetric dcOut := hmet.2.2
  have hg_ub := (roundBuildG_eq I hI ξ).2
  have hsc_le :
      let sc := roundBuildScores I.d.n norm.1.2.2.2.2.2.1
        (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1
        (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1 dcOut
      sc.1.1 ≤ C_sc * I.R ^ d_sc ∧ sc.2.1 ≤ C_sc * I.R ^ d_sc := by
    intro sc
    have hDg_le : norm.1.2.2.2.2.2.1 ≤ 1100 * I.R ^ 11 := hnorm_poly.2.2.2.2.2.1
    have hgM_le : norm.1.2.2.2.2.2.2.1 ≤ 200000 * I.R ^ 13 := hnorm_poly.2.2.2.2.2.2.2
    have hterm_le : ∀ v < I.d.n,
        (dcOut.2.1.getD v 0 + dcOut.2.2.getD v 0) * norm.1.2.2.2.2.2.1 +
        ((dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 +
         (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0) * dcOut.1.2 ≤
        450000 * C_dcm * 3 ^ d_dcm * I.R ^ d_sc := by
      intro v hv
      have hp1 := (hphiP_le v).trans hdcOut_met
      have hp2 := (hphiN_le v).trans hdcOut_met
      have hd1 := hDphi_le.trans hdcOut_met
      have hg12 : (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 ≤ norm.1.2.2.2.2.2.2.1 ∧
          (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0 ≤ norm.1.2.2.2.2.2.2.1 := by
        rw [hge_eq]; simpa [hxi_eq] using hg_ub ⟨v, hv⟩
      have ha : (dcOut.2.1.getD v 0 + dcOut.2.2.getD v 0) * norm.1.2.2.2.2.2.1 ≤
          2200 * C_dcm * 3 ^ d_dcm * I.R ^ (16 * d_dcm + 11) := by
        calc _ ≤ (2 * (C_dcm * 3 ^ d_dcm * I.R ^ (16 * d_dcm))) * (1100 * I.R ^ 11) :=
              Nat.mul_le_mul (by omega) hDg_le
          _ = 2200 * C_dcm * 3 ^ d_dcm * I.R ^ (16 * d_dcm + 11) := by rw [pow_add]; ring
      have hb : ((dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 +
          (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0) * dcOut.1.2 ≤
          400000 * C_dcm * 3 ^ d_dcm * I.R ^ (16 * d_dcm + 13) := by
        calc _ ≤ (2 * (200000 * I.R ^ 13)) * (C_dcm * 3 ^ d_dcm * I.R ^ (16 * d_dcm)) :=
              Nat.mul_le_mul (by omega) hd1
          _ = 400000 * C_dcm * 3 ^ d_dcm * I.R ^ (16 * d_dcm + 13) := by rw [pow_add]; ring
      have h11 : I.R ^ (16 * d_dcm + 11) ≤ I.R ^ d_sc :=
        Nat.pow_le_pow_right (by omega) (by dsimp only [d_sc]; omega)
      have h13 : I.R ^ (16 * d_dcm + 13) ≤ I.R ^ d_sc :=
        Nat.pow_le_pow_right (by omega) (by dsimp only [d_sc]; omega)
      have h1 := Nat.mul_le_mul_left (2200 * C_dcm * 3 ^ d_dcm) h11
      have h2 := Nat.mul_le_mul_left (400000 * C_dcm * 3 ^ d_dcm) h13
      have hsum : 2200 * C_dcm * 3 ^ d_dcm * I.R ^ d_sc +
          400000 * C_dcm * 3 ^ d_dcm * I.R ^ d_sc ≤
          450000 * C_dcm * 3 ^ d_dcm * I.R ^ d_sc := by
        calc _ = (2200 + 400000) * (C_dcm * 3 ^ d_dcm * I.R ^ d_sc) := by ring
          _ ≤ 450000 * (C_dcm * 3 ^ d_dcm * I.R ^ d_sc) := Nat.mul_le_mul_right _ (by decide)
          _ = _ := by ring
      omega
    have hfold_ub : ∀ (f : ℕ → ℕ) (B : ℕ), (∀ v < I.d.n, f v ≤ B) →
        (List.range I.d.n).foldl (fun acc v => max acc (f v)) 0 ≤ B := by
      intro f B hf
      have aux : ∀ m0, m0 ≤ I.d.n →
          (List.range m0).foldl (fun acc v => max acc (f v)) 0 ≤ B := by
        intro m0 hm0; induction m0 with
        | zero => simp
        | succ m0 ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact max_le (ih (by omega)) (hf m0 (by omega))
      exact aux I.d.n le_rfl
    have hnmP : (List.range I.d.n).foldl (fun acc v =>
        max acc (dcOut.2.2.getD v 0 * norm.1.2.2.2.2.2.1 +
          (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0 * dcOut.1.2)) 0 ≤
        450000 * C_dcm * 3 ^ d_dcm * I.R ^ d_sc :=
      hfold_ub _ _ fun v hv => by
        have ht := hterm_le v hv
        have h1 : dcOut.2.2.getD v 0 * norm.1.2.2.2.2.2.1 ≤
            (dcOut.2.1.getD v 0 + dcOut.2.2.getD v 0) * norm.1.2.2.2.2.2.1 :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0 * dcOut.1.2 ≤
            ((dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 +
             (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0) * dcOut.1.2 :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    have hnmM : (List.range I.d.n).foldl (fun acc v =>
        max acc (dcOut.2.2.getD v 0 * norm.1.2.2.2.2.2.1 +
          (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 * dcOut.1.2)) 0 ≤
        450000 * C_dcm * 3 ^ d_dcm * I.R ^ d_sc :=
      hfold_ub _ _ fun v hv => by
        have ht := hterm_le v hv
        have h1 : dcOut.2.2.getD v 0 * norm.1.2.2.2.2.2.1 ≤
            (dcOut.2.1.getD v 0 + dcOut.2.2.getD v 0) * norm.1.2.2.2.2.2.1 :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 * dcOut.1.2 ≤
            ((dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 +
             (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0) * dcOut.1.2 :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    have hC_ge : 900000 * C_dcm * 3 ^ d_dcm * I.R ^ d_sc ≤ C_sc * I.R ^ d_sc := by
      refine Nat.mul_le_mul_right _ ?_
      dsimp only [C_sc]
      calc 900000 * C_dcm * 3 ^ d_dcm = 900000 * (C_dcm * 3 ^ d_dcm) := by ring
        _ ≤ 1000000 * (C_dcm * 3 ^ d_dcm) := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 1000000 * C_dcm * 3 ^ d_dcm + 100 := by rw [← Nat.mul_assoc]; omega
    have h2x : 450000 * C_dcm * 3 ^ d_dcm * I.R ^ d_sc +
        450000 * C_dcm * 3 ^ d_dcm * I.R ^ d_sc =
        900000 * C_dcm * 3 ^ d_dcm * I.R ^ d_sc := by ring
    constructor
    · refine (hfold_ub _ _ fun v hv => ?_).trans hC_ge
      rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
      have ht := hterm_le v hv
      have h1 : dcOut.2.1.getD v 0 * norm.1.2.2.2.2.2.1 ≤
          (dcOut.2.1.getD v 0 + dcOut.2.2.getD v 0) * norm.1.2.2.2.2.2.1 :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 * dcOut.1.2 ≤
          ((dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 +
           (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0) * dcOut.1.2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · refine (hfold_ub _ _ fun v hv => ?_).trans hC_ge
      rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
      have ht := hterm_le v hv
      have h1 : dcOut.2.1.getD v 0 * norm.1.2.2.2.2.2.1 ≤
          (dcOut.2.1.getD v 0 + dcOut.2.2.getD v 0) * norm.1.2.2.2.2.2.1 :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0 * dcOut.1.2 ≤
          ((dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 +
           (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0) * dcOut.1.2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  have hsc_c := roundBuildScoresRegion_cost
    ((I.d.n, norm.1.2.2.2.2.2.1),
     ((dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1,
      (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1), dcOut)
  have hcp5 := dsCopy5NatListRegion_cost
    (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1, I.toFlat.2.2.2.2.2.1)
  set sc := roundBuildScores I.d.n norm.1.2.2.2.2.2.1
    (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1
    (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1 dcOut
  have hsw_reg : dsTrialSweepReg.plan.cost
      (dcOut, (((dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1,
        (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1), (hdr, cur, env))) ≤
      roundBuildScoresRegion.plan.cost
        ((I.d.n, norm.1.2.2.2.2.2.1),
         ((dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1,
          (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1), dcOut) +
      2 * dsCopy5NatListRegion.plan.cost
        (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1,
         I.toFlat.2.2.2.2.1, I.toFlat.2.2.2.2.2.1) +
      thresholdSweepRegion.plan.cost
        ((I.d.n, I.d.m, sc.1.1, I.kapDen, 65536 * I.kapNum),
         (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
          I.toFlat.2.2.2.2.2.1, sc.1.2)) +
      thresholdSweepRegion.plan.cost
        ((I.d.n, I.d.m, sc.2.1, I.kapDen, 65536 * I.kapNum),
         (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
          I.toFlat.2.2.2.2.2.1, sc.2.2)) + 15 :=
    dsTrialSweepReg_cost
      (dcOut, (((dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1,
        (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1), (hdr, cur, env)))
  have hswP := thresholdSweepRegion_cost
    ((I.d.n, I.d.m, sc.1.1, I.kapDen, 65536 * I.kapNum),
     (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
      I.toFlat.2.2.2.2.2.1, sc.1.2))
  have hswM := thresholdSweepRegion_cost
    ((I.d.n, I.d.m, sc.2.1, I.kapDen, 65536 * I.kapNum),
     (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
      I.toFlat.2.2.2.2.2.1, sc.2.2))
  have hlogP : sc.1.1.log2 + 1 ≤ (C_sc.log2 + d_sc + 2) * (Nat.clog 2 I.R + 1) := by
    have h := dsLog2_le_poly _ hsc_le.1
    have h1 : C_sc.log2 + 2 ≤ (C_sc.log2 + 2) * (Nat.clog 2 I.R + 1) :=
      Nat.le_mul_of_pos_right _ hlog1
    have h2 : d_sc * Nat.clog 2 I.R ≤ d_sc * (Nat.clog 2 I.R + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hd : (C_sc.log2 + d_sc + 2) * (Nat.clog 2 I.R + 1) =
        (C_sc.log2 + 2) * (Nat.clog 2 I.R + 1) + d_sc * (Nat.clog 2 I.R + 1) := by ring
    omega
  have hlogM : sc.2.1.log2 + 1 ≤ (C_sc.log2 + d_sc + 2) * (Nat.clog 2 I.R + 1) := by
    have h := dsLog2_le_poly _ hsc_le.2
    have h1 : C_sc.log2 + 2 ≤ (C_sc.log2 + 2) * (Nat.clog 2 I.R + 1) :=
      Nat.le_mul_of_pos_right _ hlog1
    have h2 : d_sc * Nat.clog 2 I.R ≤ d_sc * (Nat.clog 2 I.R + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hd : (C_sc.log2 + d_sc + 2) * (Nat.clog 2 I.R + 1) =
        (C_sc.log2 + 2) * (Nat.clog 2 I.R + 1) + d_sc * (Nat.clog 2 I.R + 1) := by ring
    omega
  have hlog2n : (2 * I.d.n).log2 + 1 ≤ 2 * (Nat.clog 2 I.R + 1) := by
    have hnR : 2 * I.d.n ≤ 1 * I.R ^ 1 := by
      unfold RoundCoreData.R DirectedCutData.R; simp only [one_mul, pow_one]; omega
    have h := dsLog2_le_poly _ hnR
    rw [hlog1_zero] at h; omega
  have hlen5 : I.toFlat.2.1.length = I.d.m ∧ I.toFlat.2.2.1.length = I.d.m ∧
      I.toFlat.2.2.2.1.length = I.d.n ∧ I.toFlat.2.2.2.2.1.length = I.d.n ∧
      I.toFlat.2.2.2.2.2.1.length = I.d.m := by simp [RoundCoreData.toFlat]
  have hnm_log : I.d.n + I.d.m + 1 ≤ (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) :=
    Nat.le_mul_of_pos_right _ hlog1
  have h1 : thresholdSweepRegion.plan.cost
      ((I.d.n, I.d.m, sc.1.1, I.kapDen, 65536 * I.kapNum),
       (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
        I.toFlat.2.2.2.2.2.1, sc.1.2)) ≤
      (300 + 40 * (C_sc.log2 + d_sc + 2)) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) := by
    have hm1 : (sc.1.1.log2 + 1) * (11 * I.d.n + 20) ≤
        40 * (C_sc.log2 + d_sc + 2) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) := by
      calc (sc.1.1.log2 + 1) * (11 * I.d.n + 20)
          ≤ ((C_sc.log2 + d_sc + 2) * (Nat.clog 2 I.R + 1)) * (20 * (I.d.n + I.d.m + 1)) :=
            Nat.mul_le_mul hlogP (by omega)
        _ ≤ ((C_sc.log2 + d_sc + 2) * (Nat.clog 2 I.R + 1)) * (40 * (I.d.n + I.d.m + 1)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have hm2 : 2 * ((2 * I.d.n).log2 + 1) * (11 * (I.d.n + I.d.m) + 20) ≤
        80 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) := by
      calc 2 * ((2 * I.d.n).log2 + 1) * (11 * (I.d.n + I.d.m) + 20)
          ≤ (2 * (2 * (Nat.clog 2 I.R + 1))) * (20 * (I.d.n + I.d.m + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hlog2n) (by omega)
        _ = _ := by ring
    have hlin : 60 * I.d.n + 21 * I.d.m + 137 ≤
        180 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) := by
      have := Nat.mul_le_mul_left 180 hnm_log; rw [← Nat.mul_assoc] at this; omega
    have h300 : 80 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) +
        180 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ≤
        300 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) := by
      calc _ = 260 * ((I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1)) := by ring
        _ ≤ 300 * ((I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1)) :=
            Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
    have hd : (300 + 40 * (C_sc.log2 + d_sc + 2)) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) =
        300 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) +
        40 * (C_sc.log2 + d_sc + 2) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) := by ring
    dsimp only at hswP; omega
  have h2 : thresholdSweepRegion.plan.cost
      ((I.d.n, I.d.m, sc.2.1, I.kapDen, 65536 * I.kapNum),
       (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
        I.toFlat.2.2.2.2.2.1, sc.2.2)) ≤
      (300 + 40 * (C_sc.log2 + d_sc + 2)) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) := by
    have hm1 : (sc.2.1.log2 + 1) * (11 * I.d.n + 20) ≤
        40 * (C_sc.log2 + d_sc + 2) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) := by
      calc (sc.2.1.log2 + 1) * (11 * I.d.n + 20)
          ≤ ((C_sc.log2 + d_sc + 2) * (Nat.clog 2 I.R + 1)) * (20 * (I.d.n + I.d.m + 1)) :=
            Nat.mul_le_mul hlogM (by omega)
        _ ≤ ((C_sc.log2 + d_sc + 2) * (Nat.clog 2 I.R + 1)) * (40 * (I.d.n + I.d.m + 1)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have hm2 : 2 * ((2 * I.d.n).log2 + 1) * (11 * (I.d.n + I.d.m) + 20) ≤
        80 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) := by
      calc 2 * ((2 * I.d.n).log2 + 1) * (11 * (I.d.n + I.d.m) + 20)
          ≤ (2 * (2 * (Nat.clog 2 I.R + 1))) * (20 * (I.d.n + I.d.m + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hlog2n) (by omega)
        _ = _ := by ring
    have hlin : 60 * I.d.n + 21 * I.d.m + 137 ≤
        180 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) := by
      have := Nat.mul_le_mul_left 180 hnm_log; rw [← Nat.mul_assoc] at this; omega
    have h300 : 80 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) +
        180 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ≤
        300 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) := by
      calc _ = 260 * ((I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1)) := by ring
        _ ≤ 300 * ((I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1)) :=
            Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
    have hd : (300 + 40 * (C_sc.log2 + d_sc + 2)) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) =
        300 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) +
        40 * (C_sc.log2 + d_sc + 2) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) := by ring
    dsimp only at hswM; omega
  have h3 : roundBuildScoresRegion.plan.cost
      ((I.d.n, norm.1.2.2.2.2.2.1),
       ((dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1,
        (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1), dcOut) +
      2 * dsCopy5NatListRegion.plan.cost
        (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
          I.toFlat.2.2.2.2.2.1) + 15 ≤
      500 * ((I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1)) := by
    dsimp only at hsc_c hcp5
    rw [hlen5.1, hlen5.2.1, hlen5.2.2.1, hlen5.2.2.2.1, hlen5.2.2.2.2] at hcp5
    have := Nat.mul_le_mul_left 500 hnm_log; omega
  have htot1 : dsTrialSweepReg.plan.cost
      (dcOut, (((dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1,
        (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1), (hdr, cur, env))) ≤
      (1500 + 100 * (C_sc.log2 + d_sc + 5)) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) := by
    have hd1 : (300 + 40 * (C_sc.log2 + d_sc + 2)) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) =
        300 * ((I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1)) +
        40 * ((C_sc.log2 + d_sc + 2) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1)) := by ring
    have hd2 : (1500 + 100 * (C_sc.log2 + d_sc + 5)) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) =
        1800 * ((I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1)) +
        100 * ((C_sc.log2 + d_sc + 2) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1)) := by ring
    omega
  have hmul_k : I.d.n + I.d.m + 1 ≤ (I.d.n + I.d.m + 1) * (I.k + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  calc _ ≤ (1500 + 100 * (C_sc.log2 + d_sc + 5)) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) :=
        htot1
    _ ≤ (1500 + 100 * (C_sc.log2 + d_sc + 5)) * ((I.d.n + I.d.m + 1) * (I.k + 1)) *
          (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hmul_k) hpow_1
    _ = _ := by ring

private theorem dsCore_trialStep_cost (a C_dc0 d_dc0 C_dcc0 d_dcc0 C_dcm0 d_dcm0 : ℕ)
    {dcRun : DualCertFlat × List ℕ → DualCertOut} (dcReg : VerifiedRegion dcRun)
    (hDC_cost : ∀ (J : DualCertData) (_ : J.Valid) (w : List ℕ),
      dcReg.plan.cost (J.toFlat, w) ≤
        C_dcc0 * (J.d.n + J.d.m + w.length + 1) * (Nat.clog 2 J.R + 1) ^ d_dcc0)
    (hDC_met : ∀ (J : DualCertData) (_ : J.Valid) (w : List ℕ),
      inputMetric (dcRun (J.toFlat, w)) ≤ C_dcm0 * (J.R + 2) ^ d_dcm0)
    (I : RoundCoreData) (hI : I.Valid) (xs : List ℕ) (s : RoundLoopState) :
    let C_dc := C_dc0 + 1
    let d_dc := d_dc0
    let C_dcc := C_dcc0 + 1
    let d_dcc := d_dcc0
    let C_dcm := C_dcm0 + 1
    let d_dcm := d_dcm0 + 1
    let d_sc := 16 * d_dcm + 15
    let C_sc := 1000000 * C_dcm * 3 ^ d_dcm + 100
    let C_step := 2000 + 100 * (C_sc.log2 + d_sc + 5) +
      100 * C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc) + 10 * C_dc * 17 ^ d_dc
    let norm := roundComputeNorm I.toFlat
    let pad := 128 + 2 * (2 + I.d.n + I.d.m + I.d.U) + 2 * I.k + I.embedDen +
      I.kapNum + I.kapDen + I.deltaNum + I.deltaDen + norm.1.2.2.2.2.2.2.2
    let rDcCap := roundDcRCap I.toFlat norm pad
    let dcLen := C_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 rDcCap + 1) ^ d_dc
    let slLen := I.k + dcLen
    let numTrials := 8192 * (a + 1) * (Nat.clog 2 pad + 1)
    let cVSum := (List.range I.d.n).foldl (dsSumCVCapStep I.toFlat) 0
    let cESum := (List.range I.d.m).foldl (dsSumCECapStep I.toFlat) 0
    let env : RoundEnv :=
      ((pad, cVSum + cESum + 2, norm.1.1 + 2, dcLen, slLen, numTrials), (I.toFlat, norm, xs))
    s.2.2 = env →
    (dsTrialStepRegion dcReg).plan.cost s ≤
      C_step * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := by
  intro C_dc d_dc C_dcc d_dcc C_dcm d_dcm d_sc C_sc C_step norm pad rDcCap dcLen slLen
    numTrials cVSum cESum env hs_env
  have hR128 : 128 ≤ I.R := hI.R_ge_128
  have hlog1 : 1 ≤ Nat.clog 2 I.R + 1 := by omega
  have hpc := dsCore_pad_and_cap I hI
  have hpad_eq : pad = I.R := hpc.1
  have hrDcCap_le : rDcCap ≤ I.R ^ 16 := hpc.2.1
  have hlogDcCap : Nat.clog 2 rDcCap + 1 ≤ 17 * (Nat.clog 2 I.R + 1) := hpc.2.2
  have hdcLen_le :
      dcLen ≤ C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by
    dsimp only [dcLen]
    calc C_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 rDcCap + 1) ^ d_dc
        ≤ C_dc * (I.d.n + I.d.m + 1) * (17 * (Nat.clog 2 I.R + 1)) ^ d_dc :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlogDcCap d_dc)
      _ = C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by
          rw [Nat.mul_pow]; ring
  rcases s with ⟨hdr, cur, env'⟩
  dsimp only at hs_env
  subst hs_env
  rw [dsTrialStepRegion_cost_eq dcReg (hdr, cur, env)]
  set r := hdr.2
  set xiBits := roundSliceBits (r * slLen) I.k xs
  set dcBits := roundSliceBits (r * slLen + I.k) dcLen xs
  have hxi_eq : xiBits =
      (List.ofFn fun j : Fin I.k => decide (xs.getD (r * slLen + j.val) 0 ≠ 0)).map
        (fun b => if b then 1 else 0) := dsCore_bits_to_xi I.k xs (r * slLen)
  set ξ : Fin I.k → Bool := fun j => decide (xs.getD (r * slLen + j.val) 0 ≠ 0)
  set I_dc := roundMakeDualCertData I norm xiBits pad
  have hIdc_v : I_dc.Valid := roundMakeDualCertData_valid I hI xiBits (pad := pad) (by omega)
  have hge_eq := dsBuildGEFn_eq I.toFlat xiBits
  have hdcFlat_eq : roundMakeDualCertFlat I.toFlat norm
      (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.2 pad = I_dc.toFlat := by
    rw [hge_eq]; exact roundMakeDualCertFlat_eq I norm xiBits pad
  have hIdc_R : I_dc.R ≤ rDcCap := by
    have := (roundMakeDualCertData_R_bounds I hI ξ (pad := pad) (by omega)).2
    simpa [I_dc, hxi_eq] using this
  have hlogIdc : Nat.clog 2 I_dc.R + 1 ≤ 17 * (Nat.clog 2 I.R + 1) :=
    (Nat.add_le_add_right (Nat.clog_mono_right 2 hIdc_R) 1).trans hlogDcCap
  have hdc_cost := hDC_cost I_dc hIdc_v dcBits
  have hdc_met := hDC_met I_dc hIdc_v dcBits
  have hprep_c := dsTrialPrepReg_cost (hdr, cur, env)
  have hge_c := dsBuildGERegion_cost ((I.toFlat, norm), xiBits)
  have hcp4 := dsCopy4NatListRegion_cost
    (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.2.1, I.toFlat.2.2.2.2.2.1)
  have hdcBits_len : dcBits.length = dcLen := by simp [dcBits, roundSliceBits]
  have hpow_ge1 : 1 ≤ (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := Nat.one_le_pow _ _ hlog1
  have hpow_dc : (Nat.clog 2 I.R + 1) ^ d_dc ≤ (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) :=
    Nat.pow_le_pow_right hlog1 (by omega)
  have hdc_bound : dcReg.plan.cost (I_dc.toFlat, dcBits) ≤
      C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc) * (I.d.n + I.d.m + 1) *
        (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc) := by
    have h17_le : C_dc * 17 ^ d_dc + 1 ≤ (C_dc + 2) * 17 ^ d_dc := by
      have h1 : 1 ≤ 17 ^ d_dc := Nat.one_le_pow _ _ (by decide)
      have hd : (C_dc + 2) * 17 ^ d_dc = C_dc * 17 ^ d_dc + 2 * 17 ^ d_dc := by ring
      omega
    have hsum : I.d.n + I.d.m + dcBits.length + 1 ≤
        (C_dc + 2) * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by
      rw [hdcBits_len]
      have h1 : 1 ≤ (Nat.clog 2 I.R + 1) ^ d_dc := Nat.one_le_pow _ _ hlog1
      have hnm : I.d.n + I.d.m + 1 ≤ (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc :=
        Nat.le_mul_of_pos_right _ h1
      have hsum1 : I.d.n + I.d.m + dcLen + 1 ≤
          (C_dc * 17 ^ d_dc + 1) * ((I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc) := by
        have hd : (C_dc * 17 ^ d_dc + 1) * ((I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc) =
            C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc +
            (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by ring
        omega
      calc I.d.n + I.d.m + dcLen + 1
          ≤ (C_dc * 17 ^ d_dc + 1) * ((I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc) := hsum1
        _ ≤ ((C_dc + 2) * 17 ^ d_dc) * ((I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc) :=
            Nat.mul_le_mul_right _ h17_le
        _ = _ := by ring
    have hpow_c : (Nat.clog 2 I_dc.R + 1) ^ d_dcc0 ≤ 17 ^ d_dcc * (Nat.clog 2 I.R + 1) ^ d_dcc := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlogIdc d_dcc
    calc dcReg.plan.cost (I_dc.toFlat, dcBits)
        ≤ C_dcc0 * (I.d.n + I.d.m + dcBits.length + 1) * (Nat.clog 2 I_dc.R + 1) ^ d_dcc0 :=
          hdc_cost
      _ ≤ C_dcc * ((C_dc + 2) * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc) *
            (17 ^ d_dcc * (Nat.clog 2 I.R + 1) ^ d_dcc) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) hsum) hpow_c
      _ = C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc) * (I.d.n + I.d.m + 1) *
            (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc) := by rw [pow_add, pow_add]; ring
  have hpre_bound :
      dsTrialPrepReg.plan.cost (hdr, cur, env) + dcReg.plan.cost (I_dc.toFlat, dcBits) + 2 ≤
      (500 + 10 * C_dc * 17 ^ d_dc + 100 * C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc)) *
        (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := by
    have hlen4 : I.toFlat.2.1.length = I.d.m ∧ I.toFlat.2.2.1.length = I.d.m ∧
        I.toFlat.2.2.2.2.1.length = I.d.n ∧ I.toFlat.2.2.2.2.2.1.length = I.d.m := by
      simp [RoundCoreData.toFlat]
    have hdc_fin : dcReg.plan.cost (I_dc.toFlat, dcBits) ≤
        C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc) * (I.d.n + I.d.m + 1) * (I.k + 1) *
          (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := by
      have h1 : (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc) ≤
          (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) :=
        Nat.pow_le_pow_right hlog1 (by omega)
      have h2 : I.d.n + I.d.m + 1 ≤ (I.d.n + I.d.m + 1) * (I.k + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      calc dcReg.plan.cost (I_dc.toFlat, dcBits)
          ≤ (C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc)) * (I.d.n + I.d.m + 1) *
              (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc) := by simpa [Nat.mul_assoc] using hdc_bound
        _ ≤ (C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc)) * ((I.d.n + I.d.m + 1) * (I.k + 1)) *
              (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h1
        _ = _ := by ring
    have hdcLen_fin : 3 * dcLen ≤
        3 * C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (I.k + 1) *
          (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := by
      have h2 : I.d.n + I.d.m + 1 ≤ (I.d.n + I.d.m + 1) * (I.k + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      calc 3 * dcLen
          ≤ 3 * (C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc) :=
            Nat.mul_le_mul_left 3 hdcLen_le
        _ = (3 * C_dc * 17 ^ d_dc) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by ring
        _ ≤ (3 * C_dc * 17 ^ d_dc) * ((I.d.n + I.d.m + 1) * (I.k + 1)) *
              (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) hpow_dc
        _ = _ := by ring
    have hlin_fin : (3 * I.k + 4) + 4 + dsBuildGERegion.plan.cost ((I.toFlat, norm), xiBits) +
        dsCopy4NatListRegion.plan.cost (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.2.1,
          I.toFlat.2.2.2.2.2.1) + 17 ≤
        500 * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := by
      have h0 : (3 * I.k + 4) + 4 + dsBuildGERegion.plan.cost ((I.toFlat, norm), xiBits) +
          dsCopy4NatListRegion.plan.cost (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.2.1,
            I.toFlat.2.2.2.2.2.1) + 17 ≤ 500 * (I.d.n + I.d.m + 1) * (I.k + 1) := by
        have hnk : I.d.n * I.k ≤ (I.d.n + I.d.m + 1) * (I.k + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hn : I.d.n ≤ (I.d.n + I.d.m + 1) * (I.k + 1) :=
          le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega : 0 < I.k + 1))
        have hm : I.d.m ≤ (I.d.n + I.d.m + 1) * (I.k + 1) :=
          le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega : 0 < I.k + 1))
        have hk : I.k ≤ (I.d.n + I.d.m + 1) * (I.k + 1) :=
          le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega : 0 < I.d.n + I.d.m + 1))
        have h1 : 1 ≤ (I.d.n + I.d.m + 1) * (I.k + 1) := Nat.mul_pos (by omega) (by omega)
        have hcp4' : dsCopy4NatListRegion.plan.cost (I.toFlat.2.1, I.toFlat.2.2.1,
            I.toFlat.2.2.2.2.1, I.toFlat.2.2.2.2.2.1) ≤
            7 * (I.d.m + I.d.m + I.d.n + I.d.m) + 25 := by
          rw [hlen4.1, hlen4.2.1, hlen4.2.2.1, hlen4.2.2.2] at hcp4; exact hcp4
        have hge' : dsBuildGERegion.plan.cost ((I.toFlat, norm), xiBits) ≤
            20 * I.d.n + 4 * I.d.m + 4 * (I.d.n * I.k) + 45 := hge_c
        have h500 : 500 * (I.d.n + I.d.m + 1) * (I.k + 1) =
            500 * ((I.d.n + I.d.m + 1) * (I.k + 1)) := by ring
        omega
      exact h0.trans (Nat.le_mul_of_pos_right _ hpow_ge1)
    have hdist : (500 + 10 * C_dc * 17 ^ d_dc + 100 * C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc)) *
        (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) =
        500 * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) +
        10 * (C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (I.k + 1) *
          (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1)) +
        100 * (C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc) * (I.d.n + I.d.m + 1) * (I.k + 1) *
          (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1)) := by ring
    have hf2 : 3 * C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (I.k + 1) *
        (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) =
        3 * (C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (I.k + 1) *
          (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1)) := by ring
    have hprep' : dsTrialPrepReg.plan.cost (hdr, cur, env) ≤
        (3 * I.k + 4) + (3 * dcLen + 4) +
        dsBuildGERegion.plan.cost ((I.toFlat, norm), xiBits) +
        dsCopy4NatListRegion.plan.cost (I.toFlat.2.1, I.toFlat.2.2.1,
          I.toFlat.2.2.2.2.1, I.toFlat.2.2.2.2.2.1) + 15 := hprep_c
    omega
  dsimp only [dsTrialPrepFn, env]
  change dsTrialPrepReg.plan.cost (hdr, cur, env) +
    dcReg.plan.cost (roundMakeDualCertFlat I.toFlat norm
      (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.2 pad, dcBits) + 1 +
    (if dsDcOkTest (dcRun (roundMakeDualCertFlat I.toFlat norm
        (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.2 pad, dcBits),
        (((dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1,
          (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1), (hdr, cur, env)))
      then dsTrialSweepReg.plan.cost (dcRun (roundMakeDualCertFlat I.toFlat norm
        (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.2 pad, dcBits),
        (((dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1,
          (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1), (hdr, cur, env)))
      else dsTrialFailReg.plan.cost (dcRun (roundMakeDualCertFlat I.toFlat norm
        (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.2 pad, dcBits),
        (((dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1,
          (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1), (hdr, cur, env)))) ≤ _
  rw [hdcFlat_eq]
  split_ifs with hok
  · set dcOut := dcRun (I_dc.toFlat, dcBits)
    have hdcOut_met : inputMetric dcOut ≤ C_dcm * 3 ^ d_dcm * I.R ^ (16 * d_dcm) := by
      have h1 : I_dc.R + 2 ≤ 3 * I.R ^ 16 := by
        have := Nat.one_le_pow 16 I.R (by omega); omega
      have h2 : (I_dc.R + 2) ^ d_dcm0 ≤ (3 * I.R ^ 16) ^ d_dcm :=
        (Nat.pow_le_pow_right (by omega) (by dsimp only [d_dcm]; omega)).trans
          (Nat.pow_le_pow_left h1 d_dcm)
      calc inputMetric dcOut ≤ C_dcm0 * (I_dc.R + 2) ^ d_dcm0 := hdc_met
        _ ≤ C_dcm * (3 * I.R ^ 16) ^ d_dcm := Nat.mul_le_mul (by omega) h2
        _ = C_dcm * 3 ^ d_dcm * I.R ^ (16 * d_dcm) := by rw [Nat.mul_pow, ← pow_mul]; ring
    have hsw_tot :
        dsTrialSweepReg.plan.cost
          (dcOut, (((dsBuildGEFn ((I.toFlat, norm), xiBits)).2.1,
            (dsBuildGEFn ((I.toFlat, norm), xiBits)).2.2.1), (hdr, cur, env))) ≤
        (1500 + 100 * (C_sc.log2 + d_sc + 5)) * (I.d.n + I.d.m + 1) * (I.k + 1) *
          (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) :=
      dsCore_sweep_step_cost C_dcm d_dcm d_dcc d_dc I hI hdr cur
        (pad, cVSum + cESum + 2, norm.1.1 + 2, dcLen, slLen, numTrials) xs xiBits ξ hxi_eq
        dcOut hdcOut_met
    have hC_s : (500 + 10 * C_dc * 17 ^ d_dc + 100 * C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc)) +
        (1500 + 100 * (C_sc.log2 + d_sc + 5)) = C_step := by dsimp only [C_step]; ring
    have hrew : (500 + 10 * C_dc * 17 ^ d_dc + 100 * C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc)) *
        (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) +
        (1500 + 100 * (C_sc.log2 + d_sc + 5)) * (I.d.n + I.d.m + 1) * (I.k + 1) *
        (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) =
        C_step * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := by
      rw [← hC_s]; ring
    omega
  · rw [dsTrialFailReg_cost]
    have hle : 500 + 10 * C_dc * 17 ^ d_dc + 100 * C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc) ≤
        C_step := by dsimp only [C_step]; omega
    have hmul := Nat.mul_le_mul_right ((Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1))
      (Nat.mul_le_mul_right (I.k + 1) (Nat.mul_le_mul_right (I.d.n + I.d.m + 1) hle))
    omega

private theorem dsRoundCore_cost_bound (a C_dc0 d_dc0 C_dcc0 d_dcc0 C_dcm0 d_dcm0 : ℕ)
    {dcRun : DualCertFlat × List ℕ → DualCertOut} (dcReg : VerifiedRegion dcRun)
    (hDC_cost : ∀ (J : DualCertData) (_ : J.Valid) (w : List ℕ),
      dcReg.plan.cost (J.toFlat, w) ≤
        C_dcc0 * (J.d.n + J.d.m + w.length + 1) * (Nat.clog 2 J.R + 1) ^ d_dcc0)
    (hDC_met : ∀ (J : DualCertData) (_ : J.Valid) (w : List ℕ),
      inputMetric (dcRun (J.toFlat, w)) ≤ C_dcm0 * (J.R + 2) ^ d_dcm0)
    (I : RoundCoreData) (hI : I.Valid) (xs : List ℕ) :
    let C_dc := C_dc0 + 1
    let d_dc := d_dc0
    let C_dcc := C_dcc0 + 1
    let d_dcc := d_dcc0
    let C_dcm := C_dcm0 + 1
    let d_dcm := d_dcm0 + 1
    let d_sc := 16 * d_dcm + 15
    let C_sc := 1000000 * C_dcm * 3 ^ d_dcm + 100
    let d_cost := max (d_dcc + d_dc + 2) 3
    let C_step := 2000 + 100 * (C_sc.log2 + d_sc + 5) +
      100 * C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc) + 10 * C_dc * 17 ^ d_dc
    let C_cost := 5000 + 20 * d_dc + 8192 * (a + 1) * (C_step + 10)
    (dsRoundCoreRegionImpl a C_dc d_dc dcReg).plan.cost (I.toFlat, xs) ≤
      C_cost * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cost := by
  intro C_dc d_dc C_dcc d_dcc C_dcm d_dcm d_sc C_sc d_cost C_step C_cost
  have hR128 : 128 ≤ I.R := hI.R_ge_128
  have hlog1 : 1 ≤ Nat.clog 2 I.R + 1 := by omega
  have hlog1_zero : (1 : ℕ).log2 = 0 := rfl
  have hnorm_poly := roundComputeNorm_poly I hI
  set norm := roundComputeNorm I.toFlat
  set pad := 128 + 2 * (2 + I.d.n + I.d.m + I.d.U) + 2 * I.k + I.embedDen +
    I.kapNum + I.kapDen + I.deltaNum + I.deltaDen + norm.1.2.2.2.2.2.2.2
  set rDcCap := roundDcRCap I.toFlat norm pad
  have hpc := dsCore_pad_and_cap I hI
  have hpad_eq : pad = I.R := hpc.1
  have hrDcCap_le : rDcCap ≤ I.R ^ 16 := hpc.2.1
  have hlogDcCap : Nat.clog 2 rDcCap + 1 ≤ 17 * (Nat.clog 2 I.R + 1) := hpc.2.2
  set dcLen := C_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 rDcCap + 1) ^ d_dc
  set slLen := I.k + dcLen
  set numTrials := 8192 * (a + 1) * (Nat.clog 2 pad + 1)
  set cVSum := (List.range I.d.n).foldl (dsSumCVCapStep I.toFlat) 0
  set cESum := (List.range I.d.m).foldl (dsSumCECapStep I.toFlat) 0
  set cutCap := cVSum + cESum + 2
  set balCap := norm.1.1 + 2
  set env : RoundEnv := ((pad, cutCap, balCap, dcLen, slLen, numTrials), (I.toFlat, norm, xs))
  have hstep_cost : ∀ s : RoundLoopState, s.2.2 = env →
      (dsTrialStepRegion dcReg).plan.cost s ≤
        C_step * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) :=
    fun s hse => dsCore_trialStep_cost a C_dc0 d_dc0 C_dcc0 d_dcc0 C_dcm0 d_dcm0 dcReg
      hDC_cost hDC_met I hI xs s hse
  set s0 : RoundLoopState :=
    ((numTrials, 0), ((0, 0, 0), (List.range I.d.n).map (fun _ => (0, 0))), env)
  have hloop_cost : (dsLoopRegion dcReg).plan.cost s0 ≤
      numTrials * (C_step * (I.d.n + I.d.m + 1) * (I.k + 1) *
        (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) + 3) + 1 := by
    have hcharge : ∀ (t : ℕ) (s : RoundLoopState), s.2.2 = env →
        Countdown.charge dsLoopFlag (dsTrialStep dcRun)
          (dsTrialStepRegion dcReg).plan.cost t s ≤
          t * (C_step * (I.d.n + I.d.m + 1) * (I.k + 1) *
            (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) + 3) + 1 := by
      intro t
      induction t with
      | zero => intro s _; simp [Countdown.charge]
      | succ t ih =>
        intro s hse
        simp only [Countdown.charge, dsLoopFlag, ↓reduceIte]
        have h1 := hstep_cost s hse
        have h2 := ih (dsTrialStep dcRun s) hse
        have hdist : (t + 1) * (C_step * (I.d.n + I.d.m + 1) * (I.k + 1) *
            (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) + 3) + 1 =
            (C_step * (I.d.n + I.d.m + 1) * (I.k + 1) *
              (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) + 3) +
            (t * (C_step * (I.d.n + I.d.m + 1) * (I.k + 1) *
              (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) + 3) + 1) := by ring
        omega
    exact hcharge numTrials s0 rfl
  have hnorm_c := roundComputeNormKeepRegion_cost I.toFlat
  have hlogD : (1024 * norm.1.2.2.1 + 1).log2 ≤ 12 * (Nat.clog 2 I.R + 1) := by
    have h1 : 1024 * norm.1.2.2.1 + 1 ≤ 2048 * I.R ^ 5 := by
      have := hnorm_poly.2.1; have := Nat.one_le_pow 5 I.R (by omega); omega
    have h2 := dsLog2_le_poly _ h1
    have : (2048 : ℕ).log2 = 11 := by decide
    rw [this] at h2; omega
  have hlogN : (1024 * norm.1.2.1 + 1).log2 ≤ 12 * (Nat.clog 2 I.R + 1) := by
    have h1 : 1024 * norm.1.2.1 + 1 ≤ 2048 * I.R ^ 6 := by
      have := hnorm_poly.2.2.1; have := Nat.one_le_pow 6 I.R (by omega); omega
    have h2 := dsLog2_le_poly _ h1
    have : (2048 : ℕ).log2 = 11 := by decide
    rw [this] at h2; omega
  have hcl1 : ceilLogRegion.plan.cost rDcCap = 2 * rDcCap.log2 + 6 := rfl
  have hcl2 : ceilLogRegion.plan.cost pad = 2 * pad.log2 + 6 := rfl
  have hlog_rDc : rDcCap.log2 ≤ 17 * (Nat.clog 2 I.R + 1) := by
    have h1 : rDcCap ≤ 1 * I.R ^ 16 := by simpa using hrDcCap_le
    have h := dsLog2_le_poly _ h1; rw [hlog1_zero] at h; omega
  have hlog_pad : pad.log2 ≤ 2 * (Nat.clog 2 I.R + 1) := by
    rw [hpad_eq]
    have h1 : I.R ≤ 1 * I.R ^ 1 := by simp
    have h := dsLog2_le_poly _ h1; rw [hlog1_zero] at h; omega
  have hp_dc := powNatRegion_cost_le d_dc (Nat.clog 2 rDcCap + 1)
  have hpow_d : (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 2) ≤ (Nat.clog 2 I.R + 1) ^ d_cost :=
    Nat.pow_le_pow_right hlog1 (le_max_left _ _)
  have hpow_1d : Nat.clog 2 I.R + 1 ≤ (Nat.clog 2 I.R + 1) ^ d_cost := by
    calc Nat.clog 2 I.R + 1 = (Nat.clog 2 I.R + 1) ^ 1 := (pow_one _).symm
      _ ≤ (Nat.clog 2 I.R + 1) ^ d_cost :=
        Nat.pow_le_pow_right hlog1 (by dsimp only [d_cost]; omega)
  have hloop_fin : (dsLoopRegion dcReg).plan.cost s0 ≤
      8192 * (a + 1) * (C_step + 10) * (I.d.n + I.d.m + 1) * (I.k + 1) *
        (Nat.clog 2 I.R + 1) ^ d_cost := by
    have hge_sub :
        1 ≤ (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.one_le_pow _ _ hlog1)
    have h1 : C_step * (I.d.n + I.d.m + 1) * (I.k + 1) *
          (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) + 3 ≤
        (C_step + 3) * (I.d.n + I.d.m + 1) * (I.k + 1) *
          (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := by
      have hd : (C_step + 3) * (I.d.n + I.d.m + 1) * (I.k + 1) *
            (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) =
          C_step * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) +
          3 * ((I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1)) := by
        ring
      omega
    have hge1 : 1 ≤ (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cost :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.one_le_pow _ _ hlog1)
    calc (dsLoopRegion dcReg).plan.cost s0
        ≤ numTrials * ((C_step + 3) * (I.d.n + I.d.m + 1) * (I.k + 1) *
            (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1)) + 1 := by
          have := Nat.mul_le_mul_left numTrials h1; omega
      _ = 8192 * (a + 1) * (C_step + 3) * (I.d.n + I.d.m + 1) * (I.k + 1) *
            (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 2) + 1 := by
          dsimp only [numTrials]; rw [hpad_eq, pow_succ]; ring
      _ ≤ 8192 * (a + 1) * (C_step + 10) * (I.d.n + I.d.m + 1) * (I.k + 1) *
            (Nat.clog 2 I.R + 1) ^ d_cost := by
          have hstep1 := Nat.mul_le_mul_left
            (8192 * (a + 1) * (C_step + 3) * (I.d.n + I.d.m + 1) * (I.k + 1)) hpow_d
          have hd : 8192 * (a + 1) * (C_step + 10) * (I.d.n + I.d.m + 1) * (I.k + 1) *
              (Nat.clog 2 I.R + 1) ^ d_cost =
              8192 * (a + 1) * (C_step + 3) * (I.d.n + I.d.m + 1) * (I.k + 1) *
                (Nat.clog 2 I.R + 1) ^ d_cost +
              7 * 8192 * (a + 1) * ((I.d.n + I.d.m + 1) * (I.k + 1) *
                (Nat.clog 2 I.R + 1) ^ d_cost) := by ring
          have hge7 : 1 ≤ 7 * 8192 * (a + 1) * ((I.d.n + I.d.m + 1) * (I.k + 1) *
              (Nat.clog 2 I.R + 1) ^ d_cost) := Nat.mul_pos (by omega) hge1
          omega
  have hp1 : dsCorePrep1Region.plan.cost (I.toFlat, xs) ≤
      roundComputeNormKeepRegion.plan.cost I.toFlat + (4 * I.d.n + 3) + (4 * I.d.m + 3) + 5 :=
    dsCorePrep1Region_cost (I.toFlat, xs)
  have hp2 : (dsCorePrep2Region a C_dc d_dc).plan.cost (dsCorePrep1Fn (I.toFlat, xs)) ≤
      ceilLogRegion.plan.cost rDcCap + (powNatRegion d_dc).plan.cost (Nat.clog 2 rDcCap + 1) +
      ceilLogRegion.plan.cost pad + (3 * I.d.n + 4) + 12 :=
    dsCorePrep2Region_cost a C_dc d_dc (dsCorePrep1Fn (I.toFlat, xs))
  have hnorm_c' : roundComputeNormKeepRegion.plan.cost I.toFlat ≤
      20 * I.d.n + 10 * (I.d.n * I.k) + 5 * (1024 * norm.1.2.2.1 + 1).log2 +
      5 * (1024 * norm.1.2.1 + 1).log2 + 90 := hnorm_c
  have hpre_fin : dsCorePrep1Region.plan.cost (I.toFlat, xs) +
      (dsCorePrep2Region a C_dc d_dc).plan.cost (dsCorePrep1Fn (I.toFlat, xs)) + 6 ≤
      (5000 + 20 * d_dc) * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cost := by
    have h0 : dsCorePrep1Region.plan.cost (I.toFlat, xs) +
        (dsCorePrep2Region a C_dc d_dc).plan.cost (dsCorePrep1Fn (I.toFlat, xs)) + 6 ≤
        (5000 + 20 * d_dc) * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) := by
      rw [hcl1, hcl2] at hp2
      have hnk : I.d.n * I.k ≤ (I.d.n + I.d.m + 1) * (I.k + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hn : I.d.n ≤ (I.d.n + I.d.m + 1) * (I.k + 1) :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega : 0 < I.k + 1))
      have hm : I.d.m ≤ (I.d.n + I.d.m + 1) * (I.k + 1) :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega : 0 < I.k + 1))
      have h1 : 1 ≤ (I.d.n + I.d.m + 1) * (I.k + 1) := Nat.mul_pos (by omega) (by omega)
      have hml : (I.d.n + I.d.m + 1) * (I.k + 1) ≤
          (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) :=
        Nat.le_mul_of_pos_right _ hlog1
      have hl : Nat.clog 2 I.R + 1 ≤ (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) :=
        Nat.le_mul_of_pos_left _ h1
      have hddc : 4 * d_dc ≤
          20 * d_dc * ((I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1)) := by
        have := Nat.le_mul_of_pos_right (20 * d_dc) (Nat.mul_pos h1 hlog1); omega
      have hd : (5000 + 20 * d_dc) * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) =
          5000 * ((I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1)) +
          20 * d_dc * ((I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1)) := by ring
      omega
    exact h0.trans (Nat.mul_le_mul_left _ hpow_1d)
  have hdist :
      (5000 + 20 * d_dc) * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cost +
      8192 * (a + 1) * (C_step + 10) * (I.d.n + I.d.m + 1) * (I.k + 1) *
        (Nat.clog 2 I.R + 1) ^ d_cost =
      C_cost * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cost := by
    dsimp only [C_cost]; ring
  rw [dsRoundCoreRegionImpl_cost_eq]
  have hs0_eq : dsCorePrep2Fn a C_dc d_dc (dsCorePrep1Fn (I.toFlat, xs)) = s0 := rfl
  rw [hs0_eq]
  omega

/-! ## Section 3: Shared Loop Invariant and Dual-Length / Ball-Entropy Risk Bounds -/

private theorem dsBestCutUpdate_of_two (I : RoundCoreData) (hI : I.Valid)
    (cur p m : BestCutState)
    (hcur : BestCutInv I hI cur) (hp : BestCutInv I hI p) (hm : BestCutInv I hI m)
    (h1 : (bestCutUpdate p m).1.1 = 1) :
    let G := I.d.toDigraph; let π := I.d.toMeasure hI.d_valid; let c := I.d.toCapacities hI.d_valid
    (bestCutUpdate (bestCutUpdate cur p) m).1.1 = 1 ∧
      expansion G π c (Finset.univ.filter fun v =>
        (bestCutUpdate (bestCutUpdate cur p) m).2.getD v.val (0, 0) = (1, 0)) ≤
      expansion G π c (Finset.univ.filter fun v =>
        (bestCutUpdate p m).2.getD v.val (0, 0) = (1, 0)) := by
  have hu1 := bestCutUpdate_spec I hI hcur hp
  have hu2 := bestCutUpdate_spec I hI hu1.1 hm
  have hpm : bestCutUpdate p m = p ∨ bestCutUpdate p m = m := by
    unfold bestCutUpdate; split_ifs <;> simp
  dsimp only
  rcases hpm with h_eq | h_eq
  · have hp1 : p.1.1 = 1 := by rwa [h_eq] at h1
    obtain ⟨h1a, he1⟩ := hu1.2.2 hp1
    obtain ⟨h2a, he2⟩ := hu2.2.1 h1a
    exact ⟨h2a, Eq.subst (motive := fun b : BestCutState =>
      expansion I.d.toDigraph (I.d.toMeasure hI.d_valid) (I.d.toCapacities hI.d_valid)
        (Finset.univ.filter fun v =>
          (bestCutUpdate (bestCutUpdate cur p) m).2.getD v.val (0, 0) = (1, 0)) ≤
      expansion I.d.toDigraph (I.d.toMeasure hI.d_valid) (I.d.toCapacities hI.d_valid)
        (Finset.univ.filter fun v => b.2.getD v.val (0, 0) = (1, 0)))
      h_eq.symm (he2.trans he1)⟩
  · have hm1 : m.1.1 = 1 := by rwa [h_eq] at h1
    obtain ⟨h2a, he2⟩ := hu2.2.2 hm1
    exact ⟨h2a, Eq.subst (motive := fun b : BestCutState =>
      expansion I.d.toDigraph (I.d.toMeasure hI.d_valid) (I.d.toCapacities hI.d_valid)
        (Finset.univ.filter fun v =>
          (bestCutUpdate (bestCutUpdate cur p) m).2.getD v.val (0, 0) = (1, 0)) ≤
      expansion I.d.toDigraph (I.d.toMeasure hI.d_valid) (I.d.toCapacities hI.d_valid)
        (Finset.univ.filter fun v => b.2.getD v.val (0, 0) = (1, 0)))
      h_eq.symm he2⟩

/-- Generic amplification lemma for `dsRoundCoreFn`: for any expansion threshold `B`, if the
single-slice success event (finding a valid cut of expansion `≤ B`) has failure fraction
`≤ 8191 / 8192`, then across `numTrials = 8192 * (a + 1) * (clog 2 I.R + 1)` slices
`dsRoundCoreFn` returns a balanced cut of expansion `≤ B` outside an exceptional set of
fraction `≤ 1 / I.R ^ a`. -/
private theorem dsRoundCore_amplify_of_single (a C_dc0 d_dc0 : ℕ)
    (dcRun : DualCertFlat × List ℕ → DualCertOut)
    (I : RoundCoreData) (hI : I.Valid) (N : ℕ)
    (hN : 8192 * (a + 1) * (1 + (C_dc0 + 1) * 17 ^ d_dc0) *
      (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dc0 + 1) ≤ N)
    (B : ℝ)
    (hSingle :
      let norm := roundComputeNorm I.toFlat
      let pad := 128 + 2 * (2 + I.d.n + I.d.m + I.d.U) + 2 * I.k + I.embedDen +
        I.kapNum + I.kapDen + I.deltaNum + I.deltaDen + norm.1.2.2.2.2.2.2.2
      let rDcCap := roundDcRCap I.toFlat norm pad
      let dcLen := (C_dc0 + 1) * (I.d.n + I.d.m + 1) * (Nat.clog 2 rDcCap + 1) ^ d_dc0
      let cutCap := (List.range I.d.n).foldl (dsSumCVCapStep I.toFlat) 0 +
        (List.range I.d.m).foldl (dsSumCECapStep I.toFlat) 0 + 2
      let balCap := norm.1.1 + 2
      let singleCut (sl : List Bool) : BestCutState :=
        let xiN := (sl.take I.k).map fun b => if b then 1 else 0
        let dcN := (sl.drop I.k).map fun b => if b then 1 else 0
        let g := roundBuildG I.toFlat norm xiN
        let ell := roundBuildEll I.toFlat g.1 g.2
        let dcOut := dcRun (roundMakeDualCertFlat I.toFlat norm ell pad, dcN)
        if dcOut.1.1 = 1 ∧ 1 ≤ dcOut.1.2 then
          let sc := roundBuildScores I.d.n norm.1.2.2.2.2.2.1 g.1 g.2 dcOut
          let swP := thresholdSweep
            ((I.d.n, I.d.m, sc.1.1, I.kapDen, 65536 * I.kapNum),
             (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
              I.toFlat.2.2.2.2.2.1, sc.1.2))
          let swM := thresholdSweep
            ((I.d.n, I.d.m, sc.2.1, I.kapDen, 65536 * I.kapNum),
             (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
              I.toFlat.2.2.2.2.2.1, sc.2.2))
          bestCutUpdate (sweepToBestClamped cutCap balCap swP)
            (sweepToBestClamped cutCap balCap swM)
        else ((0, 0, 0), (List.range I.d.n).map (fun _ => (0, 0)))
      let goodTrial (sl : List Bool) : Prop :=
        let G := I.d.toDigraph; let π := I.d.toMeasure hI.d_valid
        let c := I.d.toCapacities hI.d_valid
        let S := Finset.univ.filter fun v : Fin I.d.n => (singleCut sl).2.getD v.val (0, 0) = (1, 0)
        (singleCut sl).1.1 = 1 ∧ (singleCut sl).2.length = I.d.n ∧
          1 / (65536 * I.kappaReal) ≤ min (π.measure S) (π.measure Sᶜ) ∧
          expansion G π c S ≤ B
      (tapeFraction (I.k + dcLen) (fun sl => ¬ goodTrial sl) : ℝ) ≤ 8191 / 8192) :
    ∃ bad : List Bool → Prop,
      (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ a ∧
      ∀ bs : List Bool, bs.length = N → ¬ bad bs →
        let y := dsRoundCoreFn a (C_dc0 + 1) d_dc0 dcRun
          (I.toFlat, bs.map fun b => if b then 1 else 0)
        let G := I.d.toDigraph; let π := I.d.toMeasure hI.d_valid
        let c := I.d.toCapacities hI.d_valid
        let S := Finset.univ.filter fun v : Fin I.d.n => y.2.2.1.getD v.val (0, 0) = (1, 0)
        y.1 = 1 ∧ y.2.2.1.length = I.d.n ∧
          1 / (65536 * I.kappaReal) ≤ min (π.measure S) (π.measure Sᶜ) ∧
          expansion G π c S ≤ B := by
  let C_dc := C_dc0 + 1
  let d_dc := d_dc0
  have hR128 : 128 ≤ I.R := hI.R_ge_128
  have hlog1 : 1 ≤ Nat.clog 2 I.R + 1 := by omega
  have hnorm_sp := roundComputeNorm_spec I hI
  set norm := roundComputeNorm I.toFlat
  set pad := 128 + 2 * (2 + I.d.n + I.d.m + I.d.U) + 2 * I.k + I.embedDen +
    I.kapNum + I.kapDen + I.deltaNum + I.deltaDen + norm.1.2.2.2.2.2.2.2
  set rDcCap := roundDcRCap I.toFlat norm pad
  have hpc := dsCore_pad_and_cap I hI
  have hpad_eq : pad = I.R := hpc.1
  have hlogDcCap : Nat.clog 2 rDcCap + 1 ≤ 17 * (Nat.clog 2 I.R + 1) := hpc.2.2
  set dcLen := C_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 rDcCap + 1) ^ d_dc
  set slLen := I.k + dcLen
  set numTrials := 8192 * (a + 1) * (Nat.clog 2 pad + 1)
  have hdcLen_le :
      dcLen ≤ C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by
    dsimp only [dcLen]
    calc C_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 rDcCap + 1) ^ d_dc
        ≤ C_dc * (I.d.n + I.d.m + 1) * (17 * (Nat.clog 2 I.R + 1)) ^ d_dc :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlogDcCap d_dc)
      _ = C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by
          rw [Nat.mul_pow]; ring
  have htotTape_le : numTrials * slLen ≤ N := by
    have h1 : 1 ≤ (Nat.clog 2 I.R + 1) ^ d_dc := Nat.one_le_pow _ _ hlog1
    have h2 : I.k ≤ (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by
      calc I.k ≤ 1 * (I.k + 1) * 1 := by omega
        _ ≤ (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_dc :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) h1
    have h3 : dcLen ≤
        C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by
      calc dcLen ≤ C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := hdcLen_le
        _ ≤ C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by
            have := Nat.le_mul_of_pos_right (C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1))
              (by omega : 0 < I.k + 1)
            exact Nat.mul_le_mul_right _ this
    have hsl : slLen ≤
        (1 + C_dc * 17 ^ d_dc) * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by
      have hd : (1 + C_dc * 17 ^ d_dc) * (I.d.n + I.d.m + 1) * (I.k + 1) *
            (Nat.clog 2 I.R + 1) ^ d_dc =
          (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_dc +
          C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by
        ring
      dsimp only [slLen]; omega
    calc numTrials * slLen
        = 8192 * (a + 1) * (Nat.clog 2 I.R + 1) * slLen := by dsimp only [numTrials]; rw [hpad_eq]
      _ ≤ 8192 * (a + 1) * (Nat.clog 2 I.R + 1) *
            ((1 + C_dc * 17 ^ d_dc) * (I.d.n + I.d.m + 1) * (I.k + 1) *
              (Nat.clog 2 I.R + 1) ^ d_dc) :=
          Nat.mul_le_mul_left _ hsl
      _ = 8192 * (a + 1) * (1 + (C_dc0 + 1) * 17 ^ d_dc0) *
            (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dc0 + 1) := by
          dsimp only [C_dc, d_dc]; rw [pow_succ]; ring
      _ ≤ N := hN
  set cVSum := (List.range I.d.n).foldl (dsSumCVCapStep I.toFlat) 0
  set cESum := (List.range I.d.m).foldl (dsSumCECapStep I.toFlat) 0
  set cutCap := cVSum + cESum + 2
  set balCap := norm.1.1 + 2
  set G := I.d.toDigraph
  set π := I.d.toMeasure hI.d_valid
  set c := I.d.toCapacities hI.d_valid
  let singleCut (sl : List Bool) : BestCutState :=
    let xiN := (sl.take I.k).map fun b => if b then 1 else 0
    let dcN := (sl.drop I.k).map fun b => if b then 1 else 0
    let g := roundBuildG I.toFlat norm xiN
    let ell := roundBuildEll I.toFlat g.1 g.2
    let dcOut := dcRun (roundMakeDualCertFlat I.toFlat norm ell pad, dcN)
    if dcOut.1.1 = 1 ∧ 1 ≤ dcOut.1.2 then
      let sc := roundBuildScores I.d.n norm.1.2.2.2.2.2.1 g.1 g.2 dcOut
      let swP := thresholdSweep
        ((I.d.n, I.d.m, sc.1.1, I.kapDen, 65536 * I.kapNum),
         (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
          I.toFlat.2.2.2.2.2.1, sc.1.2))
      let swM := thresholdSweep
        ((I.d.n, I.d.m, sc.2.1, I.kapDen, 65536 * I.kapNum),
         (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
          I.toFlat.2.2.2.2.2.1, sc.2.2))
      bestCutUpdate (sweepToBestClamped cutCap balCap swP) (sweepToBestClamped cutCap balCap swM)
    else ((0, 0, 0), (List.range I.d.n).map (fun _ => (0, 0)))
  let goodTrial (sl : List Bool) : Prop :=
    let S := Finset.univ.filter fun v : Fin I.d.n => (singleCut sl).2.getD v.val (0, 0) = (1, 0)
    (singleCut sl).1.1 = 1 ∧ (singleCut sl).2.length = I.d.n ∧
      1 / (65536 * I.kappaReal) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      expansion G π c S ≤ B
  have hsingle_fail : (tapeFraction slLen (fun sl => ¬ goodTrial sl) : ℝ) ≤ 8191 / 8192 :=
    hSingle
  let badAll (bs : List Bool) : Prop :=
    ∀ r < numTrials, ¬ goodTrial ((bs.drop (r * slLen)).take slLen)
  refine ⟨badAll, ?_, ?_⟩
  · have hindep := tapeFraction_indep_all_fail numTrials slLen N htotTape_le
      (fun sl => ¬ goodTrial sl)
    rw [hindep]
    have hpow1 : (tapeFraction slLen (fun sl => ¬ goodTrial sl) : ℝ) ^ numTrials ≤
        ((8191 : ℝ) / 8192) ^ numTrials :=
      pow_le_pow_left₀ (by unfold tapeFraction; positivity) hsingle_fail numTrials
    have hpow2 : ((8191 : ℝ) / 8192) ^ numTrials ≤ 1 / (I.R : ℝ) ^ a := by
      dsimp only [numTrials]; rw [hpad_eq]
      exact pow_8191_div_8192_le a I.R hR128
    exact hpow1.trans hpow2
  · intro bs hbs hnb
    have hex_r : ∃ r0 < numTrials, goodTrial ((bs.drop (r0 * slLen)).take slLen) := by
      by_contra hnone
      push Not at hnone
      exact hnb hnone
    obtain ⟨r0, hr0, hgood_r0⟩ := hex_r
    set xs := bs.map fun b => if b then 1 else 0
    set env : RoundEnv := ((pad, cutCap, balCap, dcLen, slLen, numTrials), (I.toFlat, norm, xs))
    set s0 : RoundLoopState :=
      ((numTrials, 0), ((0, 0, 0), (List.range I.d.n).map (fun _ => (0, 0))), env)
    have hloop_inv : ∀ (t : ℕ) (s : RoundLoopState),
        s.2.2 = env → s.1.2 + t = numTrials → BestCutInv I hI s.2.1 →
        let fin := Countdown.run dsLoopFlag (dsTrialStep dcRun) t s
        BestCutInv I hI fin.2.1 ∧
        (s.2.1.1.1 = 1 → fin.2.1.1.1 = 1 ∧
          expansion G π c (Finset.univ.filter fun v => fin.2.1.2.getD v.val (0, 0) = (1, 0)) ≤
          expansion G π c (Finset.univ.filter fun v => s.2.1.2.getD v.val (0, 0) = (1, 0))) ∧
        (∀ r, s.1.2 ≤ r → r < numTrials → goodTrial ((bs.drop (r * slLen)).take slLen) →
          fin.2.1.1.1 = 1 ∧
          expansion G π c (Finset.univ.filter fun v => fin.2.1.2.getD v.val (0, 0) = (1, 0)) ≤
          expansion G π c (Finset.univ.filter fun v =>
            (singleCut ((bs.drop (r * slLen)).take slLen)).2.getD v.val (0, 0) = (1, 0))) := by
      intro t
      induction t with
      | zero =>
        intro s _ hsum hinv
        exact ⟨hinv, fun h1 => ⟨h1, le_rfl⟩, fun r hr1 hr2 _ => by omega⟩
      | succ t ih =>
        intro s hse hsum hinv
        rcases s with ⟨hdr, cur, env'⟩
        dsimp only at hse hsum hinv ⊢
        subst hse
        simp only [Countdown.run, dsLoopFlag, ↓reduceIte]
        set s' := dsTrialStep dcRun (hdr, cur, env)
        have hse' : s'.2.2 = env := rfl
        have hstep_ok : BestCutInv I hI s'.2.1 ∧
            (cur.1.1 = 1 → s'.2.1.1.1 = 1 ∧
              expansion G π c
                (Finset.univ.filter fun v => s'.2.1.2.getD v.val (0, 0) = (1, 0)) ≤
              expansion G π c
                (Finset.univ.filter fun v => cur.2.getD v.val (0, 0) = (1, 0))) ∧
            (goodTrial ((bs.drop (hdr.2 * slLen)).take slLen) →
              s'.2.1.1.1 = 1 ∧
              expansion G π c
                (Finset.univ.filter fun v => s'.2.1.2.getD v.val (0, 0) = (1, 0)) ≤
              expansion G π c (Finset.univ.filter fun v =>
                (singleCut ((bs.drop (hdr.2 * slLen)).take slLen)).2.getD v.val (0, 0) =
                  (1, 0))) := by
          have hoff_le : (hdr.2 + 1) * slLen ≤ bs.length := by
            have h1 : hdr.2 + 1 ≤ numTrials := by omega
            have h2 : (hdr.2 + 1) * slLen ≤ numTrials * slLen := Nat.mul_le_mul_right _ h1
            omega
          have hmul_sl : (hdr.2 + 1) * slLen = hdr.2 * slLen + slLen := by ring
          have hsl_eq : ∀ off len, off + len ≤ bs.length →
              roundSliceBits off len xs =
                ((bs.drop off).take len).map fun b => if b then 1 else 0 := by
            intro off len hoff
            apply List.ext_getElem (by simp [roundSliceBits]; omega)
            intro i hi1 hi2
            have hilt : i < len := by simpa [roundSliceBits] using hi1
            simp only [roundSliceBits, List.getElem_map, List.getElem_range, List.getElem_take,
              List.getElem_drop]
            rw [List.getD_eq_getElem _ _ (by simp [xs]; omega), List.getElem_map]
            cases bs[off + i] <;> simp
          set xiN := (((bs.drop (hdr.2 * slLen)).take slLen).take I.k).map fun b =>
            if b then 1 else 0
          set dcN := (((bs.drop (hdr.2 * slLen)).take slLen).drop I.k).map fun b =>
            if b then 1 else 0
          set g := roundBuildG I.toFlat norm xiN
          set ell := roundBuildEll I.toFlat g.1 g.2
          set dcOut := dcRun (roundMakeDualCertFlat I.toFlat norm ell pad, dcN)
          have hxi_sl : roundSliceBits (hdr.2 * slLen) I.k xs = xiN := by
            rw [hsl_eq (hdr.2 * slLen) I.k (by dsimp only [slLen] at hmul_sl hoff_le ⊢; omega)]
            dsimp only [xiN]
            rw [List.take_take, Nat.min_eq_left (by dsimp only [slLen]; omega)]
          have hdc_sl : roundSliceBits (hdr.2 * slLen + I.k) dcLen xs = dcN := by
            rw [hsl_eq (hdr.2 * slLen + I.k) dcLen
              (by dsimp only [slLen] at hmul_sl hoff_le ⊢; omega)]
            dsimp only [dcN]
            rw [List.drop_take, List.drop_drop,
              show slLen - I.k = dcLen by dsimp only [slLen]; omega]
          let targetCut : BestCutState :=
            if dcOut.1.1 = 1 ∧ 1 ≤ dcOut.1.2 then
              let sc := roundBuildScores I.d.n norm.1.2.2.2.2.2.1 g.1 g.2 dcOut
              let swP := thresholdSweep
                ((I.d.n, I.d.m, sc.1.1, I.kapDen, 65536 * I.kapNum),
                 (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
                  I.toFlat.2.2.2.2.2.1, sc.1.2))
              let swM := thresholdSweep
                ((I.d.n, I.d.m, sc.2.1, I.kapDen, 65536 * I.kapNum),
                 (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
                  I.toFlat.2.2.2.2.2.1, sc.2.2))
              bestCutUpdate (bestCutUpdate cur (sweepToBestClamped cutCap balCap swP))
                (sweepToBestClamped cutCap balCap swM)
            else cur
          have hs'_eq : s'.2.1 = targetCut := by
            have h1 : roundSliceBits (hdr.2 * slLen) I.toFlat.1.1.2.2.2.1 xs = xiN := hxi_sl
            have h2 : roundSliceBits (hdr.2 * slLen + I.toFlat.1.1.2.2.2.1) dcLen xs = dcN := hdc_sl
            have h3 : (dsBuildGEFn ((I.toFlat, norm), xiN)).2 = (g.1, g.2, ell) := by
              rw [dsBuildGEFn_eq]
            dsimp only [s', dsTrialStep, env, targetCut]
            simp only [h1, h2, h3]
            rfl
          suffices htarget : BestCutInv I hI targetCut ∧
              (cur.1.1 = 1 → targetCut.1.1 = 1 ∧
                expansion G π c
                  (Finset.univ.filter fun v => targetCut.2.getD v.val (0, 0) = (1, 0)) ≤
                expansion G π c
                  (Finset.univ.filter fun v => cur.2.getD v.val (0, 0) = (1, 0))) ∧
              (goodTrial ((bs.drop (hdr.2 * slLen)).take slLen) →
                targetCut.1.1 = 1 ∧
                expansion G π c
                  (Finset.univ.filter fun v => targetCut.2.getD v.val (0, 0) = (1, 0)) ≤
                expansion G π c (Finset.univ.filter fun v =>
                  (singleCut ((bs.drop (hdr.2 * slLen)).take slLen)).2.getD v.val (0, 0) =
                    (1, 0))) by
            exact Eq.subst (motive := fun b : BestCutState =>
              BestCutInv I hI b ∧
              (cur.1.1 = 1 → b.1.1 = 1 ∧
                expansion G π c (Finset.univ.filter fun v => b.2.getD v.val (0, 0) = (1, 0)) ≤
                expansion G π c (Finset.univ.filter fun v => cur.2.getD v.val (0, 0) = (1, 0))) ∧
              (goodTrial ((bs.drop (hdr.2 * slLen)).take slLen) →
                b.1.1 = 1 ∧
                expansion G π c (Finset.univ.filter fun v => b.2.getD v.val (0, 0) = (1, 0)) ≤
                expansion G π c (Finset.univ.filter fun v =>
                  (singleCut ((bs.drop (hdr.2 * slLen)).take slLen)).2.getD v.val (0, 0) =
                    (1, 0))))
              hs'_eq.symm htarget
          have hbalDen_pos : 1 ≤ 65536 * I.kapNum := by
            have := le_trans hI.kapDen_pos hI.kapDen_le_kapNum; omega
          have hbal_ratio :
              (I.kapDen : ℝ) / ((65536 * I.kapNum : ℕ) : ℝ) = 1 / (65536 * I.kappaReal) := by
            unfold RoundCoreData.kappaReal
            have h1 : (I.kapDen : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hI.kapDen_pos
            have h2 : (I.kapNum : ℝ) ≠ 0 := by
              have := le_trans hI.kapDen_pos hI.kapDen_le_kapNum; exact_mod_cast Nat.ne_of_gt this
            push_cast; field_simp [h1, h2]
          dsimp only [targetCut]
          split_ifs with hok
          · have hsc := roundBuildScores_spec (n := I.d.n) norm.1.2.2.2.2.2.1
              hnorm_sp.2.2.2.2.2.1 g.1 g.2 dcOut hok.2
            set sc := roundBuildScores I.d.n norm.1.2.2.2.2.2.1 g.1 g.2 dcOut
            have hswP_sp := thresholdSweep_spec I.d hI.d_valid (balNum := I.kapDen)
              hbalDen_pos sc.1.2 hsc.1
            have hswM_sp := thresholdSweep_spec I.d hI.d_valid (balNum := I.kapDen)
              hbalDen_pos sc.2.2 hsc.2.1
            have hinv_cl : ∀ sw, (sw.2.length = I.d.n) →
                (sw.1.1 = 1 → (I.kapDen : ℝ) / ((65536 * I.kapNum : ℕ) : ℝ) ≤
                  min (π.measure (Finset.univ.filter fun v => sw.2.getD v.val (0, 0) = (1, 0)))
                      (π.measure (Finset.univ.filter fun v => sw.2.getD v.val (0, 0) = (1, 0))ᶜ) ∧
                  (sw.1.2.2.1 : ℝ) = (I.d.U : ℝ) *
                    min (cutCost G c (Finset.univ.filter fun v => sw.2.getD v.val (0, 0) = (1, 0)))
                        (cutCost G c
                          (Finset.univ.filter fun v => sw.2.getD v.val (0, 0) = (1, 0))ᶜ) ∧
                  (sw.1.2.2.2 : ℝ) = (I.d.piTotal : ℝ) *
                    min (π.measure (Finset.univ.filter fun v => sw.2.getD v.val (0, 0) = (1, 0)))
                        (π.measure
                          (Finset.univ.filter fun v => sw.2.getD v.val (0, 0) = (1, 0))ᶜ)) →
                BestCutInv I hI (sweepToBestClamped cutCap balCap sw) := by
              intro sw hlen hok'
              unfold sweepToBestClamped
              by_cases hok1 : sw.1.1 = 1 ∧ sw.1.2.2.1 < cutCap ∧ sw.1.2.2.2 < balCap
              · simp only [hok1, and_self, ↓reduceIte]
                refine ⟨Or.inr rfl, hlen, fun _ => ?_⟩
                have := hok' hok1.1; rwa [hbal_ratio] at this
              · simp only [hok1, ↓reduceIte]
                exact ⟨Or.inl rfl, hlen, fun h => by dsimp only at h; omega⟩
            have hinvP : BestCutInv I hI (sweepToBestClamped cutCap balCap
                (thresholdSweep
                  ((I.d.n, I.d.m, sc.1.1, I.kapDen, 65536 * I.kapNum),
                   (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
                    I.toFlat.2.2.2.2.2.1, sc.1.2)))) :=
              hinv_cl _ hswP_sp.1 hswP_sp.2.1
            have hinvM : BestCutInv I hI (sweepToBestClamped cutCap balCap
                (thresholdSweep
                  ((I.d.n, I.d.m, sc.2.1, I.kapDen, 65536 * I.kapNum),
                   (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
                    I.toFlat.2.2.2.2.2.1, sc.2.2)))) :=
              hinv_cl _ hswM_sp.1 hswM_sp.2.1
            have hu1 := bestCutUpdate_spec I hI hinv hinvP
            have hu2 := bestCutUpdate_spec I hI hu1.1 hinvM
            refine ⟨hu2.1, fun h1 => ?_, fun hgd => ?_⟩
            · obtain ⟨h1a, he1⟩ := hu1.2.1 h1
              obtain ⟨h2a, he2⟩ := hu2.2.1 h1a
              exact ⟨h2a, he2.trans he1⟩
            · set swP := thresholdSweep
                ((I.d.n, I.d.m, sc.1.1, I.kapDen, 65536 * I.kapNum),
                 (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
                  I.toFlat.2.2.2.2.2.1, sc.1.2))
              set swM := thresholdSweep
                ((I.d.n, I.d.m, sc.2.1, I.kapDen, 65536 * I.kapNum),
                 (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
                  I.toFlat.2.2.2.2.2.1, sc.2.2))
              have hsc_eq : singleCut ((bs.drop (hdr.2 * slLen)).take slLen) =
                  bestCutUpdate (sweepToBestClamped cutCap balCap swP)
                    (sweepToBestClamped cutCap balCap swM) := by
                dsimp only [singleCut]; rw [if_pos hok]
              have hpm1 : (bestCutUpdate (sweepToBestClamped cutCap balCap swP)
                  (sweepToBestClamped cutCap balCap swM)).1.1 = 1 := by
                dsimp only [goodTrial] at hgd; rw [hsc_eq] at hgd; exact hgd.1
              have htwo := dsBestCutUpdate_of_two I hI cur
                (sweepToBestClamped cutCap balCap swP)
                (sweepToBestClamped cutCap balCap swM) hinv hinvP hinvM hpm1
              exact ⟨htwo.1, Eq.subst (motive := fun b : BestCutState =>
                expansion G π c (Finset.univ.filter fun v =>
                  (bestCutUpdate (bestCutUpdate cur (sweepToBestClamped cutCap balCap swP))
                    (sweepToBestClamped cutCap balCap swM)).2.getD v.val (0, 0) = (1, 0)) ≤
                expansion G π c (Finset.univ.filter fun v => b.2.getD v.val (0, 0) = (1, 0)))
                hsc_eq.symm htwo.2⟩
          · refine ⟨hinv, fun h1 => ⟨h1, le_rfl⟩, fun hgd => ?_⟩
            dsimp only [goodTrial] at hgd
            have h1 := hgd.1
            dsimp only [singleCut] at h1
            rw [if_neg hok] at h1; simp at h1
        have hih := ih s' hse' (by dsimp only [s', dsTrialStep]; omega) hstep_ok.1
        refine ⟨hih.1, fun h1 => ?_, fun r hr1 hr2 hgr => ?_⟩
        · obtain ⟨ha, hea⟩ := hstep_ok.2.1 h1
          obtain ⟨hb, heb⟩ := hih.2.1 ha
          exact ⟨hb, heb.trans hea⟩
        · rcases eq_or_lt_of_le hr1 with rfl | hlt
          · obtain ⟨ha, hea⟩ := hstep_ok.2.2 hgr
            obtain ⟨hb, heb⟩ := hih.2.1 ha
            exact ⟨hb, heb.trans hea⟩
          · exact hih.2.2 r (by dsimp only [s', dsTrialStep]; omega) hr2 hgr
    have hinit_inv : BestCutInv I hI ((0, 0, 0), (List.range I.d.n).map (fun _ => (0, 0))) :=
      ⟨Or.inl rfl, by simp, fun h => by dsimp only at h; omega⟩
    obtain ⟨fin, hfin_eq⟩ : ∃ fin : RoundLoopState,
        Countdown.run dsLoopFlag (dsTrialStep dcRun) numTrials s0 = fin := ⟨_, rfl⟩
    have hfin := hloop_inv numTrials s0 rfl (by dsimp only [s0]; omega) hinit_inv
    dsimp only at hfin
    rw [hfin_eq] at hfin
    obtain ⟨hflag1, hexp_le⟩ :=
      hfin.2.2 r0 (by dsimp only [s0]; exact Nat.zero_le _) hr0 hgood_r0
    have hfin_len : fin.2.1.2.length = I.d.n := hfin.1.2.1
    have hfin_bal :
        1 / (65536 * I.kappaReal) ≤
          min (π.measure (Finset.univ.filter fun v => fin.2.1.2.getD v.val (0, 0) = (1, 0)))
              (π.measure (Finset.univ.filter fun v => fin.2.1.2.getD v.val (0, 0) = (1, 0))ᶜ) :=
      (hfin.1.2.2 hflag1).1
    have hout_eq :
        dsRoundCoreFn a (C_dc0 + 1) d_dc0 dcRun (I.toFlat, bs.map fun b => if b then 1 else 0) =
        dsCorePostFn fin := by
      unfold dsRoundCoreFn
      have hs0_eq :
          dsCorePrep2Fn a (C_dc0 + 1) d_dc0
            (dsCorePrep1Fn (I.toFlat, bs.map fun b => if b then 1 else 0)) = s0 := rfl
      rw [hs0_eq]
      dsimp only [Countdown.output, dsLoopRem]
      exact congrArg dsCorePostFn hfin_eq
    dsimp only
    rw [hout_eq]
    dsimp only [dsCorePostFn]
    exact ⟨hflag1, hfin_len, hfin_bal, hexp_le.trans hgood_r0.2.2.2⟩

/-- Helper extracting a single-slice cut of expansion `≤ B` from `thresholdSweep` whenever
`goodDC ξ w` holds and a balanced threshold cut of `φ ± gRad` of expansion `≤ B` exists. -/
private theorem dsSingleCut_of_threshold (C_dc0 d_dc0 : ℕ)
    (dcRun : DualCertFlat × List ℕ → DualCertOut)
    (I : RoundCoreData) (hI : I.Valid) (B : ℝ)
    (ξ : Fin I.k → Bool) (w : List Bool)
    (hDC_ok :
      let norm := roundComputeNorm I.toFlat
      let pad := 128 + 2 * (2 + I.d.n + I.d.m + I.d.U) + 2 * I.k + I.embedDen +
        I.kapNum + I.kapDen + I.deltaNum + I.deltaDen + norm.1.2.2.2.2.2.2.2
      let xiN := (List.ofFn ξ).map fun b => if b then 1 else 0
      let I_dc := roundMakeDualCertData I norm xiN pad
      let dcOut := dcRun (I_dc.toFlat, w.map fun b => if b then 1 else 0)
      dcOut.1.1 = 1 ∧ 1 ≤ dcOut.1.2)
    (hCut :
      let norm := roundComputeNorm I.toFlat
      let pad := 128 + 2 * (2 + I.d.n + I.d.m + I.d.U) + 2 * I.k + I.embedDen +
        I.kapNum + I.kapDen + I.deltaNum + I.deltaDen + norm.1.2.2.2.2.2.2.2
      let xiN := (List.ofFn ξ).map fun b => if b then 1 else 0
      let I_dc := roundMakeDualCertData I norm xiN pad
      let dcOut := dcRun (I_dc.toFlat, w.map fun b => if b then 1 else 0)
      let G := I.d.toDigraph; let π := I.d.toMeasure hI.d_valid
      let c := I.d.toCapacities hI.d_valid
      ∃ (sgn : Bool) (t : ℝ),
        let S := Finset.univ.filter fun v : Fin I.d.n =>
          (if sgn then dcOut.phi v + gRad π (roundScaledEmbed I) ξ v
           else dcOut.phi v - gRad π (roundScaledEmbed I) ξ v) ≤ t
        1 / (65536 * I.kappaReal) ≤ min (π.measure S) (π.measure Sᶜ) ∧
        expansion G π c S ≤ B) :
    let norm := roundComputeNorm I.toFlat
    let pad := 128 + 2 * (2 + I.d.n + I.d.m + I.d.U) + 2 * I.k + I.embedDen +
      I.kapNum + I.kapDen + I.deltaNum + I.deltaDen + norm.1.2.2.2.2.2.2.2
    let cutCap := (List.range I.d.n).foldl (dsSumCVCapStep I.toFlat) 0 +
      (List.range I.d.m).foldl (dsSumCECapStep I.toFlat) 0 + 2
    let balCap := norm.1.1 + 2
    let sl := List.ofFn ξ ++ w
    let xiN := (sl.take I.k).map fun b => if b then 1 else 0
    let dcN := (sl.drop I.k).map fun b => if b then 1 else 0
    let g := roundBuildG I.toFlat norm xiN
    let ell := roundBuildEll I.toFlat g.1 g.2
    let dcOut := dcRun (roundMakeDualCertFlat I.toFlat norm ell pad, dcN)
    let res :=
      if dcOut.1.1 = 1 ∧ 1 ≤ dcOut.1.2 then
        let sc := roundBuildScores I.d.n norm.1.2.2.2.2.2.1 g.1 g.2 dcOut
        let swP := thresholdSweep
          ((I.d.n, I.d.m, sc.1.1, I.kapDen, 65536 * I.kapNum),
           (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
            I.toFlat.2.2.2.2.2.1, sc.1.2))
        let swM := thresholdSweep
          ((I.d.n, I.d.m, sc.2.1, I.kapDen, 65536 * I.kapNum),
           (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
            I.toFlat.2.2.2.2.2.1, sc.2.2))
        bestCutUpdate (sweepToBestClamped cutCap balCap swP) (sweepToBestClamped cutCap balCap swM)
      else ((0, 0, 0), (List.range I.d.n).map (fun _ => (0, 0)))
    let G := I.d.toDigraph; let π := I.d.toMeasure hI.d_valid
    let c := I.d.toCapacities hI.d_valid
    let S := Finset.univ.filter fun v : Fin I.d.n => res.2.getD v.val (0, 0) = (1, 0)
    res.1.1 = 1 ∧ res.2.length = I.d.n ∧
      1 / (65536 * I.kappaReal) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      expansion G π c S ≤ B := by
  let _ := (C_dc0, d_dc0)
  intro norm pad cutCap balCap sl xiN dcN g ell dcOut res G π c S
  have hnorm_sp := roundComputeNorm_spec I hI
  set cVSum := (List.range I.d.n).foldl (dsSumCVCapStep I.toFlat) 0
  set cESum := (List.range I.d.m).foldl (dsSumCECapStep I.toFlat) 0
  have hcVSum_eq : cVSum = ∑ v : Fin I.d.n, I.d.cVNum v := by
    change (List.range I.d.n).foldl (fun acc v => acc + I.toFlat.2.2.2.2.1.getD v 0) 0 = _
    rw [dsFoldl_range_nat_sum_eq]
    refine Finset.sum_congr rfl fun v _ => by
      dsimp only [RoundCoreData.toFlat]
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]
  have hcESum_eq : cESum = ∑ e : Fin I.d.m, I.d.cENum e := by
    change (List.range I.d.m).foldl (fun acc e => acc + I.toFlat.2.2.2.2.2.1.getD e 0) 0 = _
    rw [dsFoldl_range_nat_sum_eq]
    refine Finset.sum_congr rfl fun e _ => by
      dsimp only [RoundCoreData.toFlat]
      rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn]
  have htk : sl.take I.k = List.ofFn ξ := by
    dsimp only [sl]
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hdr : sl.drop I.k = w := by
    dsimp only [sl]
    rw [List.drop_append_of_le_length (by simp)]; simp
  have hxiN_eq : xiN = (List.ofFn ξ).map fun b => if b then 1 else 0 := by
    dsimp only [xiN]; rw [htk]
  have hdcN_eq : dcN = w.map fun b => if b then 1 else 0 := by
    dsimp only [dcN]; rw [hdr]
  have hdcOut_eq : dcOut =
      dcRun ((roundMakeDualCertData I norm
        ((List.ofFn ξ).map fun b => if b then 1 else 0) pad).toFlat,
        w.map fun b => if b then 1 else 0) := by
    dsimp only [dcOut, ell, g]
    rw [hxiN_eq, hdcN_eq, roundMakeDualCertFlat_eq]
  have hok : dcOut.1.1 = 1 ∧ 1 ≤ dcOut.1.2 := by rw [hdcOut_eq]; exact hDC_ok
  obtain ⟨sgn, t, hbal_t, hexp_t⟩ := hCut
  rw [← hdcOut_eq] at hbal_t hexp_t
  have hsc := roundBuildScores_spec (n := I.d.n) norm.1.2.2.2.2.2.1 hnorm_sp.2.2.2.2.2.1
    g.1 g.2 dcOut hok.2
  set sc := roundBuildScores I.d.n norm.1.2.2.2.2.2.1 g.1 g.2 dcOut
  have hbalDen_pos : 1 ≤ 65536 * I.kapNum := by
    have := le_trans hI.kapDen_pos hI.kapDen_le_kapNum; omega
  have hbal_ratio :
      (I.kapDen : ℝ) / ((65536 * I.kapNum : ℕ) : ℝ) = 1 / (65536 * I.kappaReal) := by
    unfold RoundCoreData.kappaReal
    have h1 : (I.kapDen : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hI.kapDen_pos
    have h2 : (I.kapNum : ℝ) ≠ 0 := by
      have := le_trans hI.kapDen_pos hI.kapDen_le_kapNum; exact_mod_cast Nat.ne_of_gt this
    push_cast; field_simp [h1, h2]
  have hswP_sp := thresholdSweep_spec I.d hI.d_valid (balNum := I.kapDen) hbalDen_pos sc.1.2 hsc.1
  have hswM_sp := thresholdSweep_spec I.d hI.d_valid (balNum := I.kapDen) hbalDen_pos sc.2.2 hsc.2.1
  have hswP_lt := thresholdSweep_cut_bal_lt I.d hI.d_valid (balNum := I.kapDen)
    hbalDen_pos sc.1.2 hsc.1
  have hswM_lt := thresholdSweep_cut_bal_lt I.d hI.d_valid (balNum := I.kapDen)
    hbalDen_pos sc.2.2 hsc.2.1
  set swP := thresholdSweep (mkThresholdSweepInput I.d sc.1.1 I.kapDen (65536 * I.kapNum) sc.1.2)
  set swM := thresholdSweep (mkThresholdSweepInput I.d sc.2.1 I.kapDen (65536 * I.kapNum) sc.2.2)
  have hinv_cl : ∀ sw, (sw.2.length = I.d.n) →
      (sw.1.1 = 1 → (I.kapDen : ℝ) / ((65536 * I.kapNum : ℕ) : ℝ) ≤
        min (π.measure (Finset.univ.filter fun v => sw.2.getD v.val (0, 0) = (1, 0)))
            (π.measure (Finset.univ.filter fun v => sw.2.getD v.val (0, 0) = (1, 0))ᶜ) ∧
        (sw.1.2.2.1 : ℝ) = (I.d.U : ℝ) *
          min (cutCost G c (Finset.univ.filter fun v => sw.2.getD v.val (0, 0) = (1, 0)))
              (cutCost G c (Finset.univ.filter fun v => sw.2.getD v.val (0, 0) = (1, 0))ᶜ) ∧
        (sw.1.2.2.2 : ℝ) = (I.d.piTotal : ℝ) *
          min (π.measure (Finset.univ.filter fun v => sw.2.getD v.val (0, 0) = (1, 0)))
              (π.measure (Finset.univ.filter fun v => sw.2.getD v.val (0, 0) = (1, 0))ᶜ)) →
      BestCutInv I hI (sweepToBestClamped cutCap balCap sw) := by
    intro sw hlen hok'
    unfold sweepToBestClamped
    by_cases hok1 : sw.1.1 = 1 ∧ sw.1.2.2.1 < cutCap ∧ sw.1.2.2.2 < balCap
    · simp only [hok1, and_self, ↓reduceIte]
      refine ⟨Or.inr rfl, hlen, fun _ => ?_⟩
      have := hok' hok1.1; rwa [hbal_ratio] at this
    · simp only [hok1, ↓reduceIte]
      exact ⟨Or.inl rfl, hlen, fun h => by dsimp only at h; omega⟩
  have hinvP : BestCutInv I hI (sweepToBestClamped cutCap balCap swP) :=
    hinv_cl swP hswP_sp.1 hswP_sp.2.1
  have hinvM : BestCutInv I hI (sweepToBestClamped cutCap balCap swM) :=
    hinv_cl swM hswM_sp.1 hswM_sp.2.1
  have hupd := bestCutUpdate_spec I hI hinvP hinvM
  have hres_eq : res =
      bestCutUpdate (sweepToBestClamped cutCap balCap swP)
        (sweepToBestClamped cutCap balCap swM) := by
    dsimp only [res]; rw [if_pos hok]; rfl
  have hκ_pos : 0 < I.kappaReal := lt_of_lt_of_le zero_lt_one hI.kappaReal_ge_one
  have hpos_t : 0 < min (π.measure (Finset.univ.filter fun v : Fin I.d.n =>
      (if sgn then dcOut.phi v + gRad π (roundScaledEmbed I) ξ v
       else dcOut.phi v - gRad π (roundScaledEmbed I) ξ v) ≤ t))
      (π.measure (Finset.univ.filter fun v : Fin I.d.n =>
      (if sgn then dcOut.phi v + gRad π (roundScaledEmbed I) ξ v
       else dcOut.phi v - gRad π (roundScaledEmbed I) ξ v) ≤ t)ᶜ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (65536 * I.kappaReal)) hbal_t
  have hg_eq : (fun v : Fin I.d.n => ((g.1.getD v.val 0 : ℝ) - (g.2.getD v.val 0 : ℝ)) /
      (norm.1.2.2.2.2.2.1 : ℝ)) = gRad π (roundScaledEmbed I) ξ := by
    dsimp only [g]; rw [hxiN_eq]; exact funext (roundBuildG_eq I hI ξ).1
  dsimp only [S]
  rw [hres_eq]
  cases sgn
  · obtain ⟨t', ht'⟩ := hsc.2.2.2 t
    rw [hg_eq] at ht'
    simp only [Bool.false_eq_true, ↓reduceIte] at hbal_t hexp_t hpos_t
    rw [ht'] at hbal_t hexp_t hpos_t
    obtain ⟨hM1, hMexp⟩ := hswM_sp.2.2 t' hpos_t (by rwa [hbal_ratio])
    have hclM : (sweepToBestClamped cutCap balCap swM).1.1 = 1 ∧
        (sweepToBestClamped cutCap balCap swM).2 = swM.2 := by
      have hlt := hswM_lt hM1
      have hc : swM.1.2.2.1 < cutCap := by
        change swM.1.2.2.1 < cVSum + cESum + 2; rw [hcVSum_eq, hcESum_eq]; exact hlt.1
      have hb : swM.1.2.2.2 < balCap := by
        dsimp only [balCap]; rw [hnorm_sp.1]; exact hlt.2
      have hM1' : swM.1.1 = 1 := hM1
      unfold sweepToBestClamped
      exact ⟨by rw [if_pos ⟨hM1', hc, hb⟩], rfl⟩
    obtain ⟨hres1, hresexp⟩ := hupd.2.2 hclM.1
    rw [hclM.2] at hresexp
    exact ⟨hres1, hupd.1.2.1, (hupd.1.2.2 hres1).1, hresexp.trans (hMexp.trans hexp_t)⟩
  · obtain ⟨t', ht'⟩ := hsc.2.2.1 t
    rw [hg_eq] at ht'
    simp only [↓reduceIte] at hbal_t hexp_t hpos_t
    rw [ht'] at hbal_t hexp_t hpos_t
    obtain ⟨hP1, hPexp⟩ := hswP_sp.2.2 t' hpos_t (by rwa [hbal_ratio])
    have hclP : (sweepToBestClamped cutCap balCap swP).1.1 = 1 ∧
        (sweepToBestClamped cutCap balCap swP).2 = swP.2 := by
      have hlt := hswP_lt hP1
      have hc : swP.1.2.2.1 < cutCap := by
        change swP.1.2.2.1 < cVSum + cESum + 2; rw [hcVSum_eq, hcESum_eq]; exact hlt.1
      have hb : swP.1.2.2.2 < balCap := by
        dsimp only [balCap]; rw [hnorm_sp.1]; exact hlt.2
      have hP1' : swP.1.1 = 1 := hP1
      unfold sweepToBestClamped
      exact ⟨by rw [if_pos ⟨hP1', hc, hb⟩], rfl⟩
    obtain ⟨hres1, hresexp⟩ := hupd.2.1 hclP.1
    rw [hclP.2] at hresexp
    exact ⟨hres1, hupd.1.2.1, (hupd.1.2.2 hres1).1, hresexp.trans (hPexp.trans hexp_t)⟩

private theorem dsRoundCore_risk_bound_std (a C_dc0 d_dc0 : ℕ)
    (dcRun : DualCertFlat × List ℕ → DualCertOut)
    (hDC_sound : ∀ (J : DualCertData) (hJ : J.Valid) (w : List ℕ),
      (dcRun (J.toFlat, w)).1.1 = 1 → J.Accepts hJ (dcRun (J.toFlat, w)))
    (hDC_risk : ∀ (J : DualCertData) (_ : J.Valid) (N : ℕ),
      C_dc0 * (J.d.n + J.d.m + 1) * (Nat.clog 2 J.R + 1) ^ d_dc0 ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (J.R : ℝ) ^ 2 ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            (dcRun (J.toFlat, bs.map fun b => if b then 1 else 0)).1.1 = 1)
    (I : RoundCoreData) (hI : I.Valid) (N : ℕ)
    (hN : 8192 * (a + 1) * (1 + (C_dc0 + 1) * 17 ^ d_dc0) *
      (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dc0 + 1) ≤ N) :
    ∃ bad : List Bool → Prop,
      (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ a ∧
      ∀ bs : List Bool, bs.length = N → ¬ bad bs →
        let y := dsRoundCoreFn a (C_dc0 + 1) d_dc0 dcRun
          (I.toFlat, bs.map fun b => if b then 1 else 0)
        y.1 = 1 ∧ I.AcceptsCut hI y.2.2.1 := by
  set G := I.d.toDigraph
  set π := I.d.toMeasure hI.d_valid
  set c := I.d.toCapacities hI.d_valid
  set f := normalizeEmbed π I.toEmbedding
  set B_std := 896 * Real.sqrt (embedCost G c f * capRatioMax G π c *
    ballEntropyProfile π (shadowGraph G c)) + 64 * I.deltaReal
  have hnorm_sp := roundComputeNorm_spec I hI
  have hpc := dsCore_pad_and_cap I hI
  set norm := roundComputeNorm I.toFlat
  set pad := 128 + 2 * (2 + I.d.n + I.d.m + I.d.U) + 2 * I.k + I.embedDen +
    I.kapNum + I.kapDen + I.deltaNum + I.deltaDen + norm.1.2.2.2.2.2.2.2
  set rDcCap := roundDcRCap I.toFlat norm pad
  set dcLen := (C_dc0 + 1) * (I.d.n + I.d.m + 1) * (Nat.clog 2 rDcCap + 1) ^ d_dc0
  have hpad_eq : pad = I.R := hpc.1
  have hpad_ge : 128 ≤ pad := by rw [hpad_eq]; exact hI.R_ge_128
  let goodDC (ξ : Fin I.k → Bool) (w : List Bool) : Prop :=
    let xiN := (List.ofFn ξ).map fun b => if b then 1 else 0
    let I_dc := roundMakeDualCertData I norm xiN pad
    (dcRun (I_dc.toFlat, w.map fun b => if b then 1 else 0)).1.1 = 1
  have hDC_cert_ex : ∀ (ξ : Fin I.k → Bool) (w : List Bool), goodDC ξ w →
      let xiN := (List.ofFn ξ).map fun b => if b then 1 else 0
      let I_dc := roundMakeDualCertData I norm xiN pad
      let dcOut := dcRun (I_dc.toFlat, w.map fun b => if b then 1 else 0)
      1 ≤ dcOut.1.2 ∧
      ∃ yV yE,
        IsDualCert G c
          (fun e => |gRad π (roundScaledEmbed I) ξ (G.tail e) -
            gRad π (roundScaledEmbed I) ξ (G.head e)|) yV yE dcOut.phi ∧
        dualObj G c yV yE ≤
          2 * circCost G c
            (fun e => |gRad π (roundScaledEmbed I) ξ (G.tail e) -
              gRad π (roundScaledEmbed I) ξ (G.head e)|) + I.deltaReal := by
    intro ξ w hgd xiN I_dc dcOut
    have hIv := roundMakeDualCertData_valid I hI xiN (pad := pad) (by omega)
    have hacc := hDC_sound I_dc hIv (w.map fun b => if b then 1 else 0) hgd
    have hell := (roundBuildEll_eq I hI ξ pad).1
    have hdel := roundMakeDualCertData_deltaReal I norm xiN (by omega : 1 ≤ pad)
    have hell_fun : I_dc.ellReal =
        fun e => |gRad π (roundScaledEmbed I) ξ (G.tail e) -
          gRad π (roundScaledEmbed I) ξ (G.head e)| := funext hell
    obtain ⟨hDphi, _, _, yV, yE, hcert, hobj⟩ := hacc
    change IsDualCert G c I_dc.ellReal yV yE dcOut.phi at hcert
    change dualObj G c yV yE ≤ 2 * circCost G c I_dc.ellReal + I_dc.deltaReal at hobj
    rw [hell_fun] at hcert hobj
    rw [hdel] at hobj
    exact ⟨hDphi, yV, yE, hcert, hobj⟩
  let yV_fn (ξ : Fin I.k → Bool) (w : List Bool) : Fin I.d.n → ℝ :=
    if h : goodDC ξ w then Classical.choose (hDC_cert_ex ξ w h).2 else fun _ => 0
  let yE_fn (ξ : Fin I.k → Bool) (w : List Bool) : Fin I.d.m → ℝ :=
    if h : goodDC ξ w then Classical.choose (Classical.choose_spec (hDC_cert_ex ξ w h).2)
    else fun _ => 0
  let φ_fn (ξ : Fin I.k → Bool) (w : List Bool) : Fin I.d.n → ℝ :=
    let xiN := (List.ofFn ξ).map fun b => if b then 1 else 0
    (dcRun ((roundMakeDualCertData I norm xiN pad).toFlat, w.map fun b => if b then 1 else 0)).phi
  have hcost_mono :
      896 * Real.sqrt (embedCost G c (roundScaledEmbed I) * capRatioMax G π c *
        ballEntropyProfile π (shadowGraph G c)) + 64 * I.deltaReal ≤ B_std := by
    have hM_nn := capRatioMax_nonneg G π c
    have hXi_nn : 0 ≤ ballEntropyProfile π (shadowGraph G c) :=
      le_of_lt (lt_trans zero_lt_one (one_lt_ballEntropyProfile π (shadowGraph G c)))
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hnorm_sp.2.2.2.2.2.2.2.2.2.2.2.2 hM_nn) hXi_nn
    have h2 := Real.sqrt_le_sqrt h1
    dsimp only [B_std]; linarith
  have hamp := dsRoundCore_amplify_of_single a C_dc0 d_dc0 dcRun I hI N hN B_std (by
    refine round_single_trial_fail_le I hI dcLen goodDC yV_fn yE_fn φ_fn ?_ ?_ _ ?_
    · intro ξ
      set xiN := (List.ofFn ξ).map fun b => if b then 1 else 0
      set I_dc := roundMakeDualCertData I norm xiN pad
      have hIv := roundMakeDualCertData_valid I hI xiN (pad := pad) (by omega)
      have hR_b := roundMakeDualCertData_R_bounds I hI ξ (pad := pad) (by omega)
      have hneed : C_dc0 * (I_dc.d.n + I_dc.d.m + 1) * (Nat.clog 2 I_dc.R + 1) ^ d_dc0 ≤ dcLen := by
        have h1 : Nat.clog 2 I_dc.R + 1 ≤ Nat.clog 2 rDcCap + 1 :=
          Nat.add_le_add_right (Nat.clog_mono_right 2 hR_b.2) 1
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_left h1 d_dc0)
      obtain ⟨badW, hfracW, hokW⟩ := hDC_risk I_dc hIv dcLen hneed
      have hsub :
          (tapeFraction dcLen (fun w => ¬ goodDC ξ w) : ℝ) ≤ (tapeFraction dcLen badW : ℝ) := by
        unfold tapeFraction
        push_cast
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_le_card fun f hf => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          by_contra hnb
          exact hf (hokW ((List.ofFn f).map finTwoEquiv) (by simp) hnb)
      have h16384 : 1 / (I_dc.R : ℝ) ^ 2 ≤ 1 / 16384 := by
        have hpad_le : pad ≤ I_dc.R := hR_b.1
        have h128 : (128 : ℝ) ≤ (I_dc.R : ℝ) := by exact_mod_cast (by omega : 128 ≤ I_dc.R)
        have hsq : (16384 : ℝ) ≤ (I_dc.R : ℝ) ^ 2 := by nlinarith only [h128]
        exact one_div_le_one_div_of_le (by norm_num) hsq
      exact hsub.trans (hfracW.trans h16384)
    · intro ξ w _ hgd
      dsimp only [yV_fn, yE_fn, φ_fn]
      rw [dif_pos hgd, dif_pos hgd]
      exact Classical.choose_spec (Classical.choose_spec (hDC_cert_ex ξ w hgd).2)
    · intro ξ w _ hgd ⟨sgn, t, hbal_t, hexp_t⟩
      exact dsSingleCut_of_threshold C_dc0 d_dc0 dcRun I hI B_std ξ w
        ⟨hgd, (hDC_cert_ex ξ w hgd).1⟩ ⟨sgn, t, hbal_t, hexp_t.trans hcost_mono⟩)
  obtain ⟨bad, hfrac, hok⟩ := hamp
  refine ⟨bad, hfrac, fun bs hbs hnb => ?_⟩
  obtain ⟨h1, hlen, hbal, hexp⟩ := hok bs hbs hnb
  exact ⟨h1, hlen, hbal, hexp⟩

private theorem dsRoundCore_risk_bound_dualLen (a C_dc0 d_dc0 : ℕ)
    (dcRun : DualCertFlat × List ℕ → DualCertOut)
    (hDC_sound : ∀ (J : DualCertData) (hJ : J.Valid) (w : List ℕ),
      (dcRun (J.toFlat, w)).1.1 = 1 → J.Accepts hJ (dcRun (J.toFlat, w)))
    (hDC_risk : ∀ (J : DualCertData) (_ : J.Valid) (N : ℕ),
      C_dc0 * (J.d.n + J.d.m + 1) * (Nat.clog 2 J.R + 1) ^ d_dc0 ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (J.R : ℝ) ^ 2 ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            (dcRun (J.toFlat, bs.map fun b => if b then 1 else 0)).1.1 = 1)
    (I : RoundCoreData) (hI : I.Valid)
    {Γ : SimpleGraph (Fin I.d.n)} (hbi : IsBidirectedOf I.d.toDigraph Γ)
    (hπ_unif : ∀ v : Fin I.d.n, (I.d.toMeasure hI.d_valid) v = 1 / (I.d.n : ℝ))
    (hc_vert : I.d.toCapacities hI.d_valid =
      vertexCapacities I.d.toDigraph (I.d.toMeasure hI.d_valid))
    {ℓ : Fin I.d.n → ℝ} (hℓ_nn : ∀ v : Fin I.d.n, 0 ≤ ℓ v)
    (hℓ_lip : ∀ u v : Fin I.d.n, Γ.Adj u v →
      Real.sqrt (sqDist (normalizeEmbed (I.d.toMeasure hI.d_valid) I.toEmbedding) u v) ≤
        (ℓ u + ℓ v) / 2)
    (N : ℕ)
    (hN : 8192 * (a + 1) * (1 + (C_dc0 + 1) * 17 ^ d_dc0) *
      (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dc0 + 1) ≤ N) :
    ∃ bad : List Bool → Prop,
      (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ a ∧
      ∀ bs : List Bool, bs.length = N → ¬ bad bs →
        let y := dsRoundCoreFn a (C_dc0 + 1) d_dc0 dcRun
          (I.toFlat, bs.map fun b => if b then 1 else 0)
        y.1 = 1 ∧ I.AcceptsDualLenCut hI (∑ v : Fin I.d.n, ℓ v) y.2.2.1 := by
  set G := I.d.toDigraph
  set π := I.d.toMeasure hI.d_valid
  set c := I.d.toCapacities hI.d_valid
  set L : ℝ := ∑ v : Fin I.d.n, ℓ v
  set B_dl : ℝ := 64 * (dualSignEdgeFactor I.d.m I.kappaReal * L / (I.d.n : ℝ)) + 64 * I.deltaReal
  have hpc := dsCore_pad_and_cap I hI
  set norm := roundComputeNorm I.toFlat
  set pad := 128 + 2 * (2 + I.d.n + I.d.m + I.d.U) + 2 * I.k + I.embedDen +
    I.kapNum + I.kapDen + I.deltaNum + I.deltaDen + norm.1.2.2.2.2.2.2.2
  set rDcCap := roundDcRCap I.toFlat norm pad
  set dcLen := (C_dc0 + 1) * (I.d.n + I.d.m + 1) * (Nat.clog 2 rDcCap + 1) ^ d_dc0
  have hpad_eq : pad = I.R := hpc.1
  have hpad_ge : 128 ≤ pad := by rw [hpad_eq]; exact hI.R_ge_128
  let goodDC (ξ : Fin I.k → Bool) (w : List Bool) : Prop :=
    let xiN := (List.ofFn ξ).map fun b => if b then 1 else 0
    let I_dc := roundMakeDualCertData I norm xiN pad
    (dcRun (I_dc.toFlat, w.map fun b => if b then 1 else 0)).1.1 = 1
  have hDC_cert_ex : ∀ (ξ : Fin I.k → Bool) (w : List Bool), goodDC ξ w →
      let xiN := (List.ofFn ξ).map fun b => if b then 1 else 0
      let I_dc := roundMakeDualCertData I norm xiN pad
      let dcOut := dcRun (I_dc.toFlat, w.map fun b => if b then 1 else 0)
      1 ≤ dcOut.1.2 ∧
      ∃ yV yE,
        IsDualCert G c
          (fun e => |gRad π (roundScaledEmbed I) ξ (G.tail e) -
            gRad π (roundScaledEmbed I) ξ (G.head e)|) yV yE dcOut.phi ∧
        dualObj G c yV yE ≤
          2 * circCost G c
            (fun e => |gRad π (roundScaledEmbed I) ξ (G.tail e) -
              gRad π (roundScaledEmbed I) ξ (G.head e)|) + I.deltaReal := by
    intro ξ w hgd xiN I_dc dcOut
    have hIv := roundMakeDualCertData_valid I hI xiN (pad := pad) (by omega)
    have hacc := hDC_sound I_dc hIv (w.map fun b => if b then 1 else 0) hgd
    have hell := (roundBuildEll_eq I hI ξ pad).1
    have hdel := roundMakeDualCertData_deltaReal I norm xiN (by omega : 1 ≤ pad)
    have hell_fun : I_dc.ellReal =
        fun e => |gRad π (roundScaledEmbed I) ξ (G.tail e) -
          gRad π (roundScaledEmbed I) ξ (G.head e)| := funext hell
    obtain ⟨hDphi, _, _, yV, yE, hcert, hobj⟩ := hacc
    change IsDualCert G c I_dc.ellReal yV yE dcOut.phi at hcert
    change dualObj G c yV yE ≤ 2 * circCost G c I_dc.ellReal + I_dc.deltaReal at hobj
    rw [hell_fun] at hcert hobj
    rw [hdel] at hobj
    exact ⟨hDphi, yV, yE, hcert, hobj⟩
  let yV_fn (ξ : Fin I.k → Bool) (w : List Bool) : Fin I.d.n → ℝ :=
    if h : goodDC ξ w then Classical.choose (hDC_cert_ex ξ w h).2 else fun _ => 0
  let yE_fn (ξ : Fin I.k → Bool) (w : List Bool) : Fin I.d.m → ℝ :=
    if h : goodDC ξ w then Classical.choose (Classical.choose_spec (hDC_cert_ex ξ w h).2)
    else fun _ => 0
  let φ_fn (ξ : Fin I.k → Bool) (w : List Bool) : Fin I.d.n → ℝ :=
    let xiN := (List.ofFn ξ).map fun b => if b then 1 else 0
    (dcRun ((roundMakeDualCertData I norm xiN pad).toFlat, w.map fun b => if b then 1 else 0)).phi
  have hamp := dsRoundCore_amplify_of_single a C_dc0 d_dc0 dcRun I hI N hN B_dl (by
    refine round_single_trial_dualLen_fail_le I hI dcLen hbi hπ_unif hc_vert hℓ_nn hℓ_lip
      goodDC yV_fn yE_fn φ_fn ?_ ?_ _ ?_
    · intro ξ
      set xiN := (List.ofFn ξ).map fun b => if b then 1 else 0
      set I_dc := roundMakeDualCertData I norm xiN pad
      have hIv := roundMakeDualCertData_valid I hI xiN (pad := pad) (by omega)
      have hR_b := roundMakeDualCertData_R_bounds I hI ξ (pad := pad) (by omega)
      have hneed : C_dc0 * (I_dc.d.n + I_dc.d.m + 1) * (Nat.clog 2 I_dc.R + 1) ^ d_dc0 ≤ dcLen := by
        have h1 : Nat.clog 2 I_dc.R + 1 ≤ Nat.clog 2 rDcCap + 1 :=
          Nat.add_le_add_right (Nat.clog_mono_right 2 hR_b.2) 1
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_left h1 d_dc0)
      obtain ⟨badW, hfracW, hokW⟩ := hDC_risk I_dc hIv dcLen hneed
      have hsub :
          (tapeFraction dcLen (fun w => ¬ goodDC ξ w) : ℝ) ≤ (tapeFraction dcLen badW : ℝ) := by
        unfold tapeFraction
        push_cast
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_le_card fun f hf => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          by_contra hnb
          exact hf (hokW ((List.ofFn f).map finTwoEquiv) (by simp) hnb)
      have h16384 : 1 / (I_dc.R : ℝ) ^ 2 ≤ 1 / 16384 := by
        have hpad_le : pad ≤ I_dc.R := hR_b.1
        have h128 : (128 : ℝ) ≤ (I_dc.R : ℝ) := by exact_mod_cast (by omega : 128 ≤ I_dc.R)
        have hsq : (16384 : ℝ) ≤ (I_dc.R : ℝ) ^ 2 := by nlinarith only [h128]
        exact one_div_le_one_div_of_le (by norm_num) hsq
      exact hsub.trans (hfracW.trans h16384)
    · intro ξ w _ hgd
      dsimp only [yV_fn, yE_fn, φ_fn]
      rw [dif_pos hgd, dif_pos hgd]
      exact Classical.choose_spec (Classical.choose_spec (hDC_cert_ex ξ w hgd).2)
    · intro ξ w _ hgd ⟨sgn, t, hbal_t, hexp_t⟩
      refine dsSingleCut_of_threshold C_dc0 d_dc0 dcRun I hI B_dl ξ w
        ⟨hgd, (hDC_cert_ex ξ w hgd).1⟩ ⟨sgn, t, hbal_t, ?_⟩
      change expansion G π c _ ≤ _
      rw [hc_vert, expansion_vertexCapacities]
      exact hexp_t)
  obtain ⟨bad, hfrac, hok⟩ := hamp
  refine ⟨bad, hfrac, fun bs hbs hnb => ?_⟩
  obtain ⟨h1, hlen, hbal, hexp⟩ := hok bs hbs hnb
  refine ⟨h1, hlen, hbal, ?_⟩
  change expansion G π c _ ≤ _ at hexp
  rw [hc_vert, expansion_vertexCapacities] at hexp
  exact hexp

/-! ## Section 4: Public Exported Combined and Dual-Length Rounding Core Theorems -/

/-- **Combined oblivious compiled rounding core**: a single compiled `VerifiedRegion` that
runs in `O((n + m + 1)(k + 1) · (log I.R)^d)` word-RAM steps and simultaneously achieves
BOTH the general ball-entropy directed Cheeger guarantee (`I.AcceptsCut hI`) AND the
dual-length vertex-expansion guarantee (`I.AcceptsDualLenCut hI (∑ v, ℓ v)`) with Monte
Carlo failure probability at most `1 / I.R ^ a`. -/
theorem roundCoreRegion_combined (a : ℕ) :
    ∃ (run : RoundCoreFlat × List ℕ → Output)
      (R_reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost : ℕ),
      ∀ (I : RoundCoreData) (hI : I.Valid),
        let tapeNeed := C_tape * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tape
        (∀ xs : List ℕ, (run (I.toFlat, xs)).1 = 0 ∨ (run (I.toFlat, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          R_reg.plan.cost (I.toFlat, xs) ≤
            C_cost * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cost) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              let y := run (I.toFlat, bs.map fun b => if b then 1 else 0)
              y.1 = 1 ∧ I.AcceptsCut hI y.2.2.1) ∧
        (∀ {Γ : SimpleGraph (Fin I.d.n)},
          IsBidirectedOf I.d.toDigraph Γ →
          (∀ v : Fin I.d.n, (I.d.toMeasure hI.d_valid) v = 1 / (I.d.n : ℝ)) →
          I.d.toCapacities hI.d_valid =
            vertexCapacities I.d.toDigraph (I.d.toMeasure hI.d_valid) →
          ∀ {ℓ : Fin I.d.n → ℝ},
            (∀ v, 0 ≤ ℓ v) →
            (∀ u v, Γ.Adj u v →
              Real.sqrt (sqDist (normalizeEmbed (I.d.toMeasure hI.d_valid) I.toEmbedding) u v) ≤
                (ℓ u + ℓ v) / 2) →
            ∀ N : ℕ, tapeNeed ≤ N →
              ∃ bad : List Bool → Prop,
                (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ a ∧
                ∀ bs : List Bool, bs.length = N → ¬ bad bs →
                  let y := run (I.toFlat, bs.map fun b => if b then 1 else 0)
                  y.1 = 1 ∧ I.AcceptsDualLenCut hI (∑ v, ℓ v) y.2.2.1) := by
  obtain ⟨dcRun, dcReg, C_dc0, d_dc0, C_dcc0, d_dcc0, C_dcm0, d_dcm0, hDC⟩ :=
    dualCertSolverRegion 2
  let C_dc := C_dc0 + 1
  let d_dc := d_dc0
  let C_dcc := C_dcc0 + 1
  let d_dcc := d_dcc0
  let C_dcm := C_dcm0 + 1
  let d_dcm := d_dcm0 + 1
  let d_tape := d_dc + 1
  let C_tape := 8192 * (a + 1) * (1 + C_dc * 17 ^ d_dc)
  let d_sc := 16 * d_dcm + 15
  let C_sc := 1000000 * C_dcm * 3 ^ d_dcm + 100
  let d_cost := max (d_dcc + d_dc + 2) 3
  let C_step := 2000 + 100 * (C_sc.log2 + d_sc + 5) +
    100 * C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc) + 10 * C_dc * 17 ^ d_dc
  let C_cost := 5000 + 20 * d_dc + 8192 * (a + 1) * (C_step + 10)
  refine ⟨dsRoundCoreFn a C_dc d_dc dcRun, dsRoundCoreRegionImpl a C_dc d_dc dcReg,
    C_tape, d_tape, C_cost, d_cost, fun I hI => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro xs
    exact dsCore_binary_flag a C_dc d_dc dcRun (I.toFlat, xs)
  · intro xs
    exact dsRoundCore_cost_bound a C_dc0 d_dc0 C_dcc0 d_dcc0 C_dcm0 d_dcm0 dcReg
      (fun J hJ w => (hDC J hJ).2.2.1 w) (fun J hJ w => (hDC J hJ).2.2.2.1 w) I hI xs
  · intro N hN
    dsimp only [C_dc, d_dc, C_tape, d_tape] at hN ⊢
    exact dsRoundCore_risk_bound_std a C_dc0 d_dc0 dcRun
      (fun J hJ w h1 => (hDC J hJ).1 w h1) (fun J hJ N' hN' => (hDC J hJ).2.2.2.2 N' hN')
      I hI N hN
  · intro Γ hbi hπ_unif hc_vert ℓ hℓ_nn hℓ_lip N hN
    dsimp only [C_dc, d_dc, C_tape, d_tape] at hN ⊢
    exact dsRoundCore_risk_bound_dualLen a C_dc0 d_dc0 dcRun
      (fun J hJ w h1 => (hDC J hJ).1 w h1) (fun J hJ N' hN' => (hDC J hJ).2.2.2.2 N' hN')
      I hI hbi hπ_unif hc_vert hℓ_nn hℓ_lip N hN

/-- **Oblivious dual-length rounding core**: compiled `VerifiedRegion` achieving the
`DualSignRounding` guarantee `I.AcceptsDualLenCut hI (∑ v, ℓ v)` on uniform vertex-capacitated
bidirected graphs in `O((n + m + 1)(k + 1) · (log I.R)^d)` word-RAM steps with failure
probability at most `1 / I.R ^ a`. -/
theorem roundCoreRegion_dualLen (a : ℕ) :
    ∃ (run : RoundCoreFlat × List ℕ → Output)
      (R_reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost : ℕ),
      ∀ (I : RoundCoreData) (hI : I.Valid),
        let tapeNeed := C_tape * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tape
        (∀ xs : List ℕ, (run (I.toFlat, xs)).1 = 0 ∨ (run (I.toFlat, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          R_reg.plan.cost (I.toFlat, xs) ≤
            C_cost * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cost) ∧
        (∀ {Γ : SimpleGraph (Fin I.d.n)},
          IsBidirectedOf I.d.toDigraph Γ →
          (∀ v : Fin I.d.n, (I.d.toMeasure hI.d_valid) v = 1 / (I.d.n : ℝ)) →
          I.d.toCapacities hI.d_valid =
            vertexCapacities I.d.toDigraph (I.d.toMeasure hI.d_valid) →
          ∀ {ℓ : Fin I.d.n → ℝ},
            (∀ v, 0 ≤ ℓ v) →
            (∀ u v, Γ.Adj u v →
              Real.sqrt (sqDist (normalizeEmbed (I.d.toMeasure hI.d_valid) I.toEmbedding) u v) ≤
                (ℓ u + ℓ v) / 2) →
            ∀ N : ℕ, tapeNeed ≤ N →
              ∃ bad : List Bool → Prop,
                (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ a ∧
                ∀ bs : List Bool, bs.length = N → ¬ bad bs →
                  let y := run (I.toFlat, bs.map fun b => if b then 1 else 0)
                  y.1 = 1 ∧ I.AcceptsDualLenCut hI (∑ v, ℓ v) y.2.2.1) := by
  obtain ⟨run, R_reg, C_tape, d_tape, C_cost, d_cost, h⟩ := roundCoreRegion_combined a
  exact ⟨run, R_reg, C_tape, d_tape, C_cost, d_cost, fun I hI =>
    ⟨(h I hI).1, (h I hI).2.1, (h I hI).2.2.2⟩⟩

end BlockFlow.Word.DirectedSpectral
