import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.QOLOracleMath

set_option linter.all false

/-!
# QOL Oracle Exact Rational Decoding & Two-Outcome Bridge (`DirectedSpectral/QOLOracleDecode.lean`)

Connects `SqOverLinInput.acceptsDual` on `Q.toSqOverLinInput h` directly to
`Formalgo.Algorithms.DirectedSpectralCuts.qol_two_outcome_decoding` via:
1. Path-segment constancy on subdivided resource arcs (`feasible_path_const`).
2. Exact integer-fraction primal decoding `(xNum, dNum) / D_xd` (`decodeXD_inDomainD`,
   `decodeXD_Q_g_upper`).
3. Primal weak duality via scalar Fenchel (`primal_weak_duality`).
4. Lifting any `(x', d') ∈ D` to `G_sub` and invoking `sqOverLinDual_qol_supply_form`
   (`liftToGSub`, `dual_qol_bound`).
5. Zero-LCM integer upper-rounding of `2 * energy` over `D_E = 128 * qolK * ε₀Den`
   (`energyUpperNum`, `energyUpper_bounds`).
6. Exact integer-fraction centred dual embedding `fTildeNum / (D_π * y.2.1)` and the master
   two-outcome theorem (`qol_two_outcome_from_acceptsDual`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Formalgo Formalgo.Algorithms.DirectedSpectralCuts
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word.Applications.Direct

namespace QOLOracleData

variable (Q : QOLOracleData)

/-! ## 1. Elementary Algebraic Helpers -/

private lemma mul_add_lt_mul {a b c d : ℕ} (ha : a < c) (hb : b < d) :
    a * d + b < c * d := by
  have h1 : (a + 1) * d ≤ c * d := Nat.mul_le_mul_right d ha
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

private lemma vH_lt_qolN (Q : QOLOracleData) (j : Fin Q.k) (v : Fin Q.n) :
    Q.vH j.val v.val < Q.qolN := by
  unfold vH qolN nVertsH
  have h1 := mul_add_lt_mul j.isLt (show v.val < Q.n + 1 by omega)
  omega

private lemma rH_lt_qolN (Q : QOLOracleData) (j : Fin Q.k) :
    Q.rH j.val < Q.qolN := by
  unfold rH qolN nVertsH
  have h1 := mul_add_lt_mul j.isLt (show Q.n < Q.n + 1 by omega)
  omega

private lemma Valid.lower_denArc {Q : QOLOracleData} (h : Q.Valid) (b : Fin Q.qolK) :
    (Q.toSqOverLinData h).lower (⟨Q.qolK + b.val, by unfold qolM; omega⟩ : Fin Q.qolM) =
      (Q.blockLoDℓ h b : ℤ) * (Q.scaleDℓ : ℤ) := by
  unfold toSqOverLinData qolBounds blockLoDℓ; dsimp only
  rw [dif_neg (by omega), dif_pos (by omega)]
  by_cases hb1 : b.val < Q.nPiArcs
  · rw [dif_pos (by omega), dif_pos hb1]
  · rw [dif_neg (by omega), dif_neg hb1]
    by_cases hb2 : b.val < Q.nPiArcs + Q.nEdgeArcs
    · rw [dif_pos (by omega), dif_pos hb2]
      dsimp only
      have heq : (Q.qolK + b.val - Q.qolK - Q.nPiArcs) / 2 % Q.mIn =
          (b.val - Q.nPiArcs) / 2 % Q.mIn := by
        rw [Nat.add_sub_cancel_left]
      congr 4; exact Fin.ext heq
    · rw [dif_neg (by omega), dif_neg hb2]

private theorem scalar_fenchel_half {w g f Δ : ℝ} (hw : 0 < w) (hg : 0 < g) (hf : 0 ≤ f) :
    Δ * f - (1 / 2 : ℝ) * (w * g) * (max 0 Δ) ^ 2 ≤ f ^ 2 / (2 * w * g) := by
  have hwg : 0 < w * g := mul_pos hw hg
  by_cases hΔ : 0 ≤ Δ
  · rw [max_eq_right hΔ]
    have h2 : 0 < 2 * w * g := by linarith
    have hsq : 0 ≤ (f - w * g * Δ) ^ 2 := sq_nonneg _
    rw [le_div_iff₀ h2]
    nlinarith
  · push Not at hΔ
    rw [max_eq_left hΔ.le, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
    have h1 : Δ * f ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hΔ.le hf
    have h2 : 0 ≤ f ^ 2 / (2 * w * g) := div_nonneg (sq_nonneg f) (by linarith)
    linarith

private theorem max_sq_add_max_neg_sq (t : ℝ) :
    (max 0 t) ^ 2 + (max 0 (-t)) ^ 2 = t ^ 2 := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_right ht, max_eq_left (by linarith)]; ring
  · push Not at ht; rw [max_eq_left ht.le, max_eq_right (by linarith)]; ring

private theorem readNumber_eq_nat_div_of_nonneg {S : ℕ} {p : ℕ × ℕ}
    (hS : 0 < S) (hnn : 0 ≤ readNumber S p) :
    p.2 ≤ p.1 ∧ readNumber S p = ((p.1 - p.2 : ℕ) : ℝ) / S := by
  unfold readNumber at hnn ⊢
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hsub : (0 : ℝ) ≤ (p.1 : ℝ) - p.2 := ((div_nonneg_iff.mp hnn).resolve_right
    (fun h => absurd h.2 (not_le.mpr hS'))).1
  have hle : p.2 ≤ p.1 := by exact_mod_cast (show (p.2 : ℝ) ≤ p.1 by linarith)
  refine ⟨hle, ?_⟩
  rw [Nat.cast_sub hle]

/-! ## 2. Path-Segment Constancy for Any Feasible Flow -/

/-- Any feasible flow on `Q.toSqOverLinData h` is constant along every subdivided path. -/
theorem Valid.feasible_path_const {Q : QOLOracleData} (h : Q.Valid)
    {g : Fin Q.qolM → ℝ} (hg : (Q.toSqOverLinData h).toNetData.Feasible g) :
    (∀ s : Fin Q.nPiArcs,
      g (Q.aFixSeg s) = g (Q.aFixSeg ⟨0, by have := h.nPiArcs_pos; omega⟩)) ∧
    (∀ (idx : Fin Q.mIn) (s : Fin (2 * Q.k)),
      g (Q.aEdgeSeg idx s) = g (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩)) ∧
    (∀ (v : Fin Q.n) (s : Fin (2 * Q.k)),
      g (Q.aDSeg v s) = g (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩)) := by
  have hdem0 : ∀ w : Fin Q.qolN, Q.nVertsH ≤ w.val →
      (Q.toSqOverLinData h).toNetData.graph.inflow g w = 0 := fun w hw => by
    rw [hg.2 w]
    change (Q.toSqOverLinData h).toNetData.val (Q.qolDemand h w) = 0
    rw [h.qolDemand_Gsub w hw]; simp [NetData.val]
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨s, hs⟩
    induction s with
    | zero => rfl
    | succ s ih =>
      have hs1 : s < Q.nPiArcs - 1 := by omega
      have hw : Q.vFixInt s < Q.qolN := by unfold vFixInt qolN; omega
      have hbal := hdem0 ⟨Q.vFixInt s, hw⟩ (by dsimp only; unfold vFixInt; omega)
      erw [h.inflow_vFixInt g s hs1 hw] at hbal
      have heq : g (Q.aFixSeg ⟨s + 1, hs⟩) = g (Q.aFixSeg ⟨s, by omega⟩) := by linarith
      exact heq.trans (ih (by omega))
  · intro idx ⟨s, hs⟩
    induction s with
    | zero => rfl
    | succ s ih =>
      have hs1 : s < 2 * Q.k - 1 := by omega
      have hw : Q.vEdgeInt idx.val s < Q.qolN := by
        unfold vEdgeInt qolN
        have := mul_add_lt_mul idx.isLt hs1; omega
      have hbal := hdem0 ⟨Q.vEdgeInt idx.val s, hw⟩ (by dsimp only; unfold vEdgeInt; omega)
      erw [h.inflow_vEdgeInt g idx s hs1 hw] at hbal
      have heq : g (Q.aEdgeSeg idx ⟨s + 1, hs⟩) = g (Q.aEdgeSeg idx ⟨s, by omega⟩) := by linarith
      exact heq.trans (ih (by omega))
  · intro v ⟨s, hs⟩
    induction s with
    | zero => rfl
    | succ s ih =>
      have hs1 : s < 2 * Q.k - 1 := by omega
      have hw : Q.vDInt v.val s < Q.qolN := by
        unfold vDInt qolN
        have := mul_add_lt_mul v.isLt hs1; omega
      have hbal := hdem0 ⟨Q.vDInt v.val s, hw⟩ (by dsimp only; unfold vDInt; omega)
      erw [h.inflow_vDInt g v s hs1 hw] at hbal
      have heq : g (Q.aDSeg v ⟨s + 1, hs⟩) = g (Q.aDSeg v ⟨s, by omega⟩) := by linarith
      exact heq.trans (ih (by omega))

/-! ## 3. Exact Rational Primal Decoding `(xNum, dNum) / D_xd` -/

/-- Exact integer denominator for the decoded sparse pair `(x, d)` from `y : Output`. -/
def decodeXDDen (y : Output) : ℕ :=
  y.2.1 * (8 * Q.ε₀Den + Q.ε₀Num)

/-- Exact integer numerator for decoded `d(v)` (`v : Fin Q.n`) over `decodeXDDen y`. -/
def decodeDNum (h : Q.Valid) (y : Output) (v : Fin Q.n) : ℕ :=
  let p := y.2.2.1.getD (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩).val (0, 0)
  8 * Q.ε₀Den * (p.1 - p.2)

/-- Exact integer numerator for `x(actEdge idx)` (`idx : Fin Q.mIn`) over `decodeXDDen y`. -/
def decodeActXNum (h : Q.Valid) (y : Output) (idx : Fin Q.mIn) : ℕ :=
  let p := y.2.2.1.getD (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩).val (0, 0)
  8 * Q.ε₀Den * (p.1 - p.2)

/-- Exact integer numerator for decoded `x(e)` (`e : Fin Q.m`) over `decodeXDDen y`
(`0` on inter-SCC arcs). -/
noncomputable def decodeXNum (h : Q.Valid) (y : Output) (e : Fin Q.m) : ℕ :=
  if h_in : Q.comp (Q.tail e) = Q.comp (Q.head e) then
    Q.decodeActXNum h y (Classical.choose (h.actEdge_surj e h_in))
  else 0

theorem Valid.decodeXNum_actEdge {Q : QOLOracleData} (h : Q.Valid) (y : Output) (idx : Fin Q.mIn) :
    Q.decodeXNum h y (Q.actEdge idx) = Q.decodeActXNum h y idx := by
  unfold decodeXNum
  rw [dif_pos (h.actEdge_intra idx)]
  congr 1
  exact h.actEdge_inj (Classical.choose_spec (h.actEdge_surj (Q.actEdge idx) (h.actEdge_intra idx)))

/-- Decoded real circulation `x(e) = decodeXNum / decodeXDDen`. -/
noncomputable def decodeX (h : Q.Valid) (y : Output) (e : Fin Q.m) : ℝ :=
  (Q.decodeXNum h y e : ℝ) / Q.decodeXDDen y

/-- Decoded real vertex distribution `d(v) = decodeDNum / decodeXDDen`. -/
noncomputable def decodeD (h : Q.Valid) (y : Output) (v : Fin Q.n) : ℝ :=
  (Q.decodeDNum h y v : ℝ) / Q.decodeXDDen y

/-- Effective resource quadratic form `Q_g(z')` determined by a feasible primal flow `g`. -/
noncomputable def resourceQuadForm (h : Q.Valid) (g : Fin Q.qolM → ℝ)
    (z' : Fin Q.n → Fin Q.k → ℝ) : ℝ :=
  g (Q.aFixSeg ⟨0, by have := h.nPiArcs_pos; omega⟩) * normSq (Q.probMeasure h) z' +
  (1 / Q.σReal) * (∑ idx : Fin Q.mIn,
    g (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩) *
      sqDist z' (Q.tail (Q.actEdge idx)) (Q.head (Q.actEdge idx))) +
  (Q.ε₀Real / Q.κReal) * (∑ v : Fin Q.n,
    g (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩) * vecNormSq (z' v))

/-- Helper: real value of `(hi * scaleDℓ : ℤ) / qolU` equals `hi / Dℓ`. -/
theorem Valid.val_scaledDℓ {Q : QOLOracleData} (h : Q.Valid) (x : ℕ) :
    (Q.toSqOverLinData h).toNetData.val ((x : ℤ) * (Q.scaleDℓ : ℤ)) = (x : ℝ) / Q.Dℓ := by
  have hDℓ : (Q.Dℓ : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.Dℓ_pos
  have hsc : (Q.scaleDℓ : ℝ) ≠ 0 := by
    unfold scaleDℓ; have := h.Dw_pos; have := h.D_f_pos; positivity
  unfold toSqOverLinData NetData.val; dsimp only
  rw [Q.qolU_eq_Dℓ]; push_cast; field_simp [hDℓ, hsc]

theorem Valid.decodeXD_spec {Q : QOLOracleData} (h : Q.Valid) {y : Output}
    (hy : (Q.toSqOverLinInput h).acceptsDual y) :
    let x := Q.decodeX h y
    let d := Q.decodeD h y
    IsInDomainD Q.digraph (Q.capacities h) x d ∧
    (∀ z' : Fin Q.n → Fin Q.k → ℝ,
      Q.resourceQuadForm h y.flow z' ≤
        (1 + Q.ε₀Real / 4) *
          embedQuadForm Q.digraph (Q.probMeasure h) Q.σReal Q.ε₀Real Q.κReal x d z') := by
  intro x d
  have hS_pos : 0 < y.2.1 := hy.1
  have hFeas : (Q.toSqOverLinData h).toNetData.Feasible y.flow := hy.2.2.2.1
  have hConst := h.feasible_path_const hFeas
  have hεD_pos : (0 : ℝ) < Q.ε₀Den := by exact_mod_cast h.ε₀Den_pos
  have hε_pos : 0 < Q.ε₀Real := h.ε₀_pos
  have h1θ_pos : (0 : ℝ) < 1 + Q.ε₀Real / 8 := by linarith
  have hDxd_eq : (Q.decodeXDDen y : ℝ) = (y.2.1 : ℝ) * (8 * Q.ε₀Den) * (1 + Q.ε₀Real / 8) := by
    unfold decodeXDDen ε₀Real; push_cast; field_simp [hεD_pos.ne']
  -- Nonnegativity of `y.flow` on `G_sub` arcs and exact equality with `decodeX` / `decodeD`
  have hgE_nn : ∀ idx : Fin Q.mIn, 0 ≤ y.flow (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩) := by
    intro idx
    have hb := (hFeas.1 (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩)).1
    have hlow : (Q.toSqOverLinData h).lower (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩) =
        (Q.edgeLoDℓ (Q.actEdge idx) : ℤ) * (Q.scaleDℓ : ℤ) := by
      unfold toSqOverLinData; dsimp only; rw [h.bounds_aEdgeSeg]
    rw [hlow, h.val_scaledDℓ] at hb
    exact le_trans (by positivity) hb
  have hgD_nn : ∀ v : Fin Q.n, 0 ≤ y.flow (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩) := by
    intro v
    have hb := (hFeas.1 (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩)).1
    have hlow : (Q.toSqOverLinData h).lower (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩) =
        (Q.dArcLoDℓ : ℤ) * (Q.scaleDℓ : ℤ) := by
      unfold toSqOverLinData; dsimp only; rw [h.bounds_aDSeg]
    rw [hlow, h.val_scaledDℓ] at hb
    exact le_trans (by positivity) hb
  have hx_act_eq : ∀ idx : Fin Q.mIn,
      x (Q.actEdge idx) =
        y.flow (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩) / (1 + Q.ε₀Real / 8) := fun idx => by
    have hr := readNumber_eq_nat_div_of_nonneg hS_pos (hgE_nn idx)
    dsimp only [x]; unfold decodeX
    rw [h.decodeXNum_actEdge y idx]; unfold decodeActXNum
    rw [hDxd_eq]; change _ = readNumber y.2.1 _ / _
    rw [hr.2]; push_cast
    have hS' : (y.2.1 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS_pos
    field_simp [hS', hεD_pos.ne', h1θ_pos.ne']
  have hx_inter_zero : ∀ e : Fin Q.m, Q.comp (Q.tail e) ≠ Q.comp (Q.head e) → x e = 0 := by
    intro e hne; dsimp only [x]; unfold decodeX decodeXNum; rw [dif_neg hne]; simp
  have hd_eq : ∀ v : Fin Q.n,
      d v = y.flow (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩) / (1 + Q.ε₀Real / 8) := fun v => by
    have hr := readNumber_eq_nat_div_of_nonneg hS_pos (hgD_nn v)
    dsimp only [d]; unfold decodeD decodeDNum
    rw [hDxd_eq]; change _ = readNumber y.2.1 _ / _
    rw [hr.2]; push_cast
    have hS' : (y.2.1 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS_pos
    field_simp [hS', hεD_pos.ne', h1θ_pos.ne']
  -- Helper: real upper bounds on `r_fix`, `e_gate`, `gate`, `r_slack`, `r_ret`
  have hDℓ_pos : (0 : ℝ) < Q.Dℓ := by exact_mod_cast h.Dℓ_pos
  have hUc_pos : (0 : ℝ) < Q.U_c := by exact_mod_cast h.U_c_pos
  have hn_pos : (0 : ℝ) < Q.n := by exact_mod_cast (show 0 < Q.n by have := h.n_ge2; omega)
  have hhc_pos : (0 : ℝ) < Q.hCircSum + 1 := by positivity
  have hEdgeHi_real : ∀ e : Fin Q.m,
      (Q.edgeHiDℓ e : ℝ) / Q.Dℓ = (1 + Q.ε₀Real / 8) * ((Q.cEFinNum e : ℝ) / Q.U_c) := fun e => by
    unfold edgeHiDℓ Dℓ ε₀Real; push_cast
    field_simp [hn_pos.ne', hεD_pos.ne', hUc_pos.ne', hhc_pos.ne']; ring
  have hGateHi_real : ∀ v : Fin Q.n,
      (Q.gateHiDℓ v : ℝ) / Q.Dℓ = (1 + Q.ε₀Real / 8) * ((Q.cVFinNum v : ℝ) / Q.U_c) := fun v => by
    unfold gateHiDℓ Dℓ ε₀Real; push_cast
    field_simp [hn_pos.ne', hεD_pos.ne', hUc_pos.ne', hhc_pos.ne']; ring
  have hFixHi_real : (Q.fixHiDℓ : ℝ) / Q.Dℓ = 1 + Q.ε₀Real / 4 := by
    unfold fixHiDℓ Dℓ ε₀Real; push_cast
    field_simp [hn_pos.ne', hεD_pos.ne', hUc_pos.ne', hhc_pos.ne']; ring
  have hSlackLo_real : (Q.slackLoDℓ : ℝ) / Q.Dℓ = Q.ε₀Real / 8 := by
    unfold slackLoDℓ Dℓ ε₀Real; push_cast
    field_simp [hn_pos.ne', hεD_pos.ne', hUc_pos.ne', hhc_pos.ne']; ring
  have hRetHi_real : (Q.retHiDℓ : ℝ) / Q.Dℓ = 1 + Q.ε₀Real / 4 := by
    unfold retHiDℓ Dℓ ε₀Real; push_cast
    field_simp [hn_pos.ne', hεD_pos.ne', hUc_pos.ne', hhc_pos.ne']; ring
  -- Helper: `inFlow x v` and `outFlow x v` expressed over `Fin Q.mIn`
  have hinFlow_eq : ∀ v : Fin Q.n,
      Q.digraph.inFlow x v =
        (∑ idx : Fin Q.mIn,
          if Q.head (Q.actEdge idx) = v then
            y.flow (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩)
          else 0) / (1 + Q.ε₀Real / 8) := fun v => by
    unfold Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.inFlow
      Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.inArcs digraph; dsimp only
    rw [Finset.sum_filter, Finset.sum_div]
    have himg := Finset.sum_image
      (f := fun e : Fin Q.m => if Q.head e = v then x e else 0)
      (g := Q.actEdge) (s := Finset.univ) (fun a _ b _ he => h.actEdge_inj he)
    have hsub : ∑ e : Fin Q.m, (if Q.head e = v then x e else 0) =
        ∑ e ∈ Finset.univ.image Q.actEdge, (if Q.head e = v then x e else 0) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ hnot
      by_cases hhe : Q.head e = v
      · rw [if_pos hhe]
        apply hx_inter_zero
        intro heq; obtain ⟨idx, hidx⟩ := h.actEdge_surj e heq
        exact hnot (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩)
      · exact if_neg hhe
    rw [hsub, himg]
    refine Finset.sum_congr rfl fun idx _ => ?_
    split_ifs <;> simp [hx_act_eq]
  have houtFlow_eq : ∀ v : Fin Q.n,
      Q.digraph.outFlow x v =
        (∑ idx : Fin Q.mIn,
          if Q.tail (Q.actEdge idx) = v then
            y.flow (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩)
          else 0) / (1 + Q.ε₀Real / 8) := fun v => by
    unfold Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outFlow
      Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outArcs digraph; dsimp only
    rw [Finset.sum_filter, Finset.sum_div]
    have himg := Finset.sum_image
      (f := fun e : Fin Q.m => if Q.tail e = v then x e else 0)
      (g := Q.actEdge) (s := Finset.univ) (fun a _ b _ he => h.actEdge_inj he)
    have hsub : ∑ e : Fin Q.m, (if Q.tail e = v then x e else 0) =
        ∑ e ∈ Finset.univ.image Q.actEdge, (if Q.tail e = v then x e else 0) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ hnot
      by_cases hte : Q.tail e = v
      · rw [if_pos hte]
        apply hx_inter_zero
        intro heq; obtain ⟨idx, hidx⟩ := h.actEdge_surj e heq
        exact hnot (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩)
      · exact if_neg hte
    rw [hsub, himg]
    refine Finset.sum_congr rfl fun idx _ => ?_
    split_ifs <;> simp [hx_act_eq]
  have hdem0 : ∀ w : Fin Q.qolN, Q.nVertsH ≤ w.val →
      (Q.toSqOverLinData h).toNetData.graph.inflow y.flow w = 0 := fun w hw => by
    rw [hFeas.2 w]
    change (Q.toSqOverLinData h).toNetData.val (Q.qolDemand h w) = 0
    rw [h.qolDemand_Gsub w hw]; simp [NetData.val]
  -- Part 1: `IsInDomainD Q.digraph (Q.capacities h) x d`
  have hDomain : IsInDomainD Q.digraph (Q.capacities h) x d := by
    refine ⟨{ nonneg := ?_, capE := ?_, balanced := ?_, capV := ?_ }, ?_, ?_⟩
    · -- `x e ≥ 0`
      intro e; dsimp only [x]; unfold decodeX; positivity
    · -- `capE`
      intro e; unfold capacities; dsimp only
      split_ifs with h0
      · trivial
      · change x e ≤ (Q.cENum e : ℝ) / Q.U_c
        by_cases hin : Q.comp (Q.tail e) = Q.comp (Q.head e)
        · obtain ⟨idx, rfl⟩ := h.actEdge_surj e hin
          rw [hx_act_eq idx, div_le_iff₀ h1θ_pos]
          have hhi := (hFeas.1 (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩)).2
          have hu_eq : (Q.toSqOverLinData h).upper (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩) =
              (Q.edgeHiDℓ (Q.actEdge idx) : ℤ) * (Q.scaleDℓ : ℤ) := by
            unfold toSqOverLinData; dsimp only; rw [h.bounds_aEdgeSeg]
          rw [hu_eq, h.val_scaledDℓ, hEdgeHi_real] at hhi
          have hfin : Q.cEFinNum (Q.actEdge idx) = Q.cENum (Q.actEdge idx) := by
            unfold cEFinNum; rw [if_neg h0]
          rw [hfin] at hhi; exact hhi.trans (le_of_eq (mul_comm _ _))
        · rw [hx_inter_zero e hin]; positivity
    · -- `inFlow x v = outFlow x v`
      intro v
      rw [hinFlow_eq v, houtFlow_eq v]
      by_cases hact : ∃ i : Fin Q.nAct, Q.actVert i = v
      · obtain ⟨i, rfl⟩ := hact
        have hwin : Q.vGateIn i.val < Q.qolN := by unfold vGateIn qolN nVertsResOrig; omega
        have hwout : Q.vGateOut i.val < Q.qolN := by unfold vGateOut qolN nVertsResOrig; omega
        have hbin := hdem0 ⟨Q.vGateIn i.val, hwin⟩ (by dsimp only; unfold vGateIn; omega)
        have hbout := hdem0 ⟨Q.vGateOut i.val, hwout⟩ (by dsimp only; unfold vGateOut; omega)
        erw [h.inflow_vGateIn] at hbin
        erw [h.inflow_vGateOut] at hbout
        have hsum_in : (∑ idx : Fin Q.mIn,
            if Q.head (Q.actEdge idx) = Q.actVert i then
              y.flow (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩)
            else 0) = y.flow (Q.aGate i) := by
          have hceq : ∀ idx : Fin Q.mIn,
              y.flow (Q.aEdgeSeg idx ⟨2 * Q.k - 1, by have := h.k_pos; omega⟩) =
                y.flow (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩) :=
            fun idx => hConst.2.1 idx _
          have hsum_eq : (∑ idx : Fin Q.mIn,
              if Q.head (Q.actEdge idx) = Q.actVert i then
                y.flow (Q.aEdgeSeg idx ⟨2 * Q.k - 1, by have := h.k_pos; omega⟩)
              else 0) =
              ∑ idx : Fin Q.mIn,
              if Q.head (Q.actEdge idx) = Q.actVert i then
                y.flow (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩)
              else 0 :=
            Finset.sum_congr rfl fun idx _ => by split_ifs <;> simp [hceq idx]
          change (∑ idx : Fin Q.mIn,
              if Q.head (Q.actEdge idx) = Q.actVert i then
                y.flow (Q.aEdgeSeg idx ⟨2 * Q.k - 1, by have := h.k_pos; omega⟩)
              else 0) - y.flow (Q.aGate i) = 0 at hbin
          rw [hsum_eq] at hbin; linarith
        have hsum_out : (∑ idx : Fin Q.mIn,
            if Q.tail (Q.actEdge idx) = Q.actVert i then
              y.flow (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩)
            else 0) = y.flow (Q.aGate i) := by
          change y.flow (Q.aGate i) - (∑ idx : Fin Q.mIn,
              if Q.tail (Q.actEdge idx) = Q.actVert i then
                y.flow (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩)
              else 0) = 0 at hbout
          linarith
        rw [hsum_in, hsum_out]
      · -- Inactive vertex: no intra-SCC edge is incident to `v`
        have h0in : ∀ idx : Fin Q.mIn, Q.head (Q.actEdge idx) ≠ v := fun idx he =>
          hact (by obtain ⟨i, hi⟩ := h.head_act_mem idx; exact ⟨i, hi.trans he⟩)
        have h0out : ∀ idx : Fin Q.mIn, Q.tail (Q.actEdge idx) ≠ v := fun idx he =>
          hact (by obtain ⟨i, hi⟩ := h.tail_act_mem idx; exact ⟨i, hi.trans he⟩)
        simp [h0in, h0out]
    · -- `capV`
      intro v; unfold capacities; dsimp only
      split_ifs with h0
      · trivial
      · change Q.digraph.inFlow x v ≤ (Q.cVNum v : ℝ) / Q.U_c
        rw [hinFlow_eq v]
        by_cases hact : ∃ i : Fin Q.nAct, Q.actVert i = v
        · obtain ⟨i, rfl⟩ := hact
          have hwin : Q.vGateIn i.val < Q.qolN := by unfold vGateIn qolN nVertsResOrig; omega
          have hbin := hdem0 ⟨Q.vGateIn i.val, hwin⟩ (by dsimp only; unfold vGateIn; omega)
          erw [h.inflow_vGateIn] at hbin
          have hceq : ∀ idx : Fin Q.mIn,
              y.flow (Q.aEdgeSeg idx ⟨2 * Q.k - 1, by have := h.k_pos; omega⟩) =
                y.flow (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩) :=
            fun idx => hConst.2.1 idx _
          have hsum_eq : (∑ idx : Fin Q.mIn,
              if Q.head (Q.actEdge idx) = Q.actVert i then
                y.flow (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩)
              else 0) = y.flow (Q.aGate i) := by
            have hcongr : (∑ idx : Fin Q.mIn,
                if Q.head (Q.actEdge idx) = Q.actVert i then
                  y.flow (Q.aEdgeSeg idx ⟨2 * Q.k - 1, by have := h.k_pos; omega⟩)
                else 0) =
                ∑ idx : Fin Q.mIn,
                if Q.head (Q.actEdge idx) = Q.actVert i then
                  y.flow (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩)
                else 0 :=
              Finset.sum_congr rfl fun idx _ => by split_ifs <;> simp [hceq idx]
            change (∑ idx : Fin Q.mIn,
                if Q.head (Q.actEdge idx) = Q.actVert i then
                  y.flow (Q.aEdgeSeg idx ⟨2 * Q.k - 1, by have := h.k_pos; omega⟩)
                else 0) - y.flow (Q.aGate i) = 0 at hbin
            rw [hcongr] at hbin; linarith
          rw [hsum_eq, div_le_iff₀ h1θ_pos]
          have hhi := (hFeas.1 (Q.aGate i)).2
          have hu_eq : (Q.toSqOverLinData h).upper (Q.aGate i) =
              (Q.gateHiDℓ (Q.actVert i) : ℤ) * (Q.scaleDℓ : ℤ) := by
            unfold toSqOverLinData; dsimp only; rw [h.bounds_aGate]
          rw [hu_eq, h.val_scaledDℓ, hGateHi_real] at hhi
          have hfin : Q.cVFinNum (Q.actVert i) = Q.cVNum (Q.actVert i) := by
            unfold cVFinNum; rw [if_neg h0]
          rw [hfin] at hhi; rw [mul_comm]; exact hhi
        · have h0in : ∀ idx : Fin Q.mIn, Q.head (Q.actEdge idx) ≠ v := fun idx he =>
            hact (by obtain ⟨i, hi⟩ := h.head_act_mem idx; exact ⟨i, hi.trans he⟩)
          simp only [h0in, ite_false, Finset.sum_const_zero, zero_div]
          positivity
    · -- `d v ≥ 0`
      intro v; dsimp only [d]; unfold decodeD; positivity
    · -- `∑ v, d v ≤ 1`
      have hwSd : Q.vSd < Q.qolN := by unfold vSd qolN nVertsResOrig; omega
      have hbal := hdem0 ⟨Q.vSd, hwSd⟩ (by dsimp only; unfold vSd; omega)
      erw [h.inflow_vSd] at hbal
      change y.flow Q.aRet - y.flow Q.aSlack -
        ∑ v : Fin Q.n, y.flow (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩) = 0 at hbal
      have hSl_lo := (hFeas.1 Q.aSlack).1
      have hSl_eq : (Q.toSqOverLinData h).lower Q.aSlack = (Q.slackLoDℓ : ℤ) * (Q.scaleDℓ : ℤ) := by
        unfold toSqOverLinData; dsimp only; rw [h.bounds_aSlack]
      rw [hSl_eq, h.val_scaledDℓ, hSlackLo_real] at hSl_lo
      change Q.ε₀Real / 8 ≤ y.flow Q.aSlack at hSl_lo
      have hRt_hi := (hFeas.1 Q.aRet).2
      have hRt_eq : (Q.toSqOverLinData h).upper Q.aRet = (Q.retHiDℓ : ℤ) * (Q.scaleDℓ : ℤ) := by
        unfold toSqOverLinData; dsimp only; rw [h.bounds_aRet]
      rw [hRt_eq, h.val_scaledDℓ, hRetHi_real] at hRt_hi
      change y.flow Q.aRet ≤ 1 + Q.ε₀Real / 4 at hRt_hi
      have hsum_le : ∑ v : Fin Q.n, y.flow (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩) ≤
          1 + Q.ε₀Real / 8 := by linarith
      simp_rw [hd_eq, ← Finset.sum_div]
      exact (div_le_one h1θ_pos).mpr hsum_le
  -- Part 2: `Q_g z' ≤ (1 + ε₀ / 4) * embedQuadForm ... x d z'`
  refine ⟨hDomain, fun z' => ?_⟩
  have hFix_hi : y.flow (Q.aFixSeg ⟨0, by have := h.nPiArcs_pos; omega⟩) ≤ 1 + Q.ε₀Real / 4 := by
    have hhi := (hFeas.1 (Q.aFixSeg ⟨0, by have := h.nPiArcs_pos; omega⟩)).2
    have hu_eq : (Q.toSqOverLinData h).upper (Q.aFixSeg ⟨0, by have := h.nPiArcs_pos; omega⟩) =
        (Q.fixHiDℓ : ℤ) * (Q.scaleDℓ : ℤ) := by
      unfold toSqOverLinData; dsimp only; rw [h.bounds_aFixSeg]
    rw [hu_eq, h.val_scaledDℓ, hFixHi_real] at hhi; exact hhi
  have hnorm_nn : 0 ≤ normSq (Q.probMeasure h) z' :=
    Finset.sum_nonneg fun v _ => mul_nonneg (le_of_lt ((Q.probMeasure h).pos v)) (vecNormSq_nonneg _)
  have h1 : y.flow (Q.aFixSeg ⟨0, by have := h.nPiArcs_pos; omega⟩) * normSq (Q.probMeasure h) z' ≤
      (1 + Q.ε₀Real / 4) * normSq (Q.probMeasure h) z' :=
    mul_le_mul_of_nonneg_right hFix_hi hnorm_nn
  have h2 : ∑ idx : Fin Q.mIn,
      y.flow (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩) *
        sqDist z' (Q.tail (Q.actEdge idx)) (Q.head (Q.actEdge idx)) ≤
      (1 + Q.ε₀Real / 4) * ∑ e : Fin Q.m, x e * sqDist z' (Q.digraph.tail e) (Q.digraph.head e) := by
    have himg := Finset.sum_image
      (f := fun e : Fin Q.m => x e * sqDist z' (Q.tail e) (Q.head e))
      (g := Q.actEdge) (s := Finset.univ) (fun a _ b _ he => h.actEdge_inj he)
    have hsub : ∑ e : Fin Q.m, x e * sqDist z' (Q.digraph.tail e) (Q.digraph.head e) =
        ∑ idx : Fin Q.mIn, x (Q.actEdge idx) * sqDist z' (Q.tail (Q.actEdge idx)) (Q.head (Q.actEdge idx)) := by
      rw [← himg]; symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ hnot
      have hne : Q.comp (Q.tail e) ≠ Q.comp (Q.head e) := by
        intro heq; obtain ⟨idx, hidx⟩ := h.actEdge_surj e heq
        exact hnot (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩)
      rw [hx_inter_zero e hne, zero_mul]
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_le_sum fun idx _ => ?_
    have hge_eq : y.flow (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩) =
        (1 + Q.ε₀Real / 8) * x (Q.actEdge idx) := by
      rw [hx_act_eq idx, mul_div_cancel₀ _ h1θ_pos.ne']
    rw [hge_eq, ← mul_assoc]
    have hxnn : 0 ≤ x (Q.actEdge idx) := hDomain.circ.nonneg _
    have hsqnn : 0 ≤ sqDist z' (Q.tail (Q.actEdge idx)) (Q.head (Q.actEdge idx)) := sqDist_nonneg _ _ _
    have hle1 : (1 + Q.ε₀Real / 8) * x (Q.actEdge idx) ≤ (1 + Q.ε₀Real / 4) * x (Q.actEdge idx) :=
      mul_le_mul_of_nonneg_right (by linarith) hxnn
    exact mul_le_mul_of_nonneg_right hle1 hsqnn
  have h3 : ∑ v : Fin Q.n, y.flow (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩) * vecNormSq (z' v) ≤
      (1 + Q.ε₀Real / 4) * ∑ v : Fin Q.n, d v * vecNormSq (z' v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hgd_eq : y.flow (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩) = (1 + Q.ε₀Real / 8) * d v := by
      rw [hd_eq v, mul_div_cancel₀ _ h1θ_pos.ne']
    rw [hgd_eq, ← mul_assoc]
    have hdnn : 0 ≤ d v := hDomain.d_nonneg v
    have hvn : 0 ≤ vecNormSq (z' v) := vecNormSq_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hdnn) hvn
  have hσ_pos : 0 < Q.σReal := h.σ_pos
  have hκ_pos : 0 < Q.κReal := h.κ_pos
  have h2' := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / Q.σReal by positivity)
  have h3' := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ Q.ε₀Real / Q.κReal by positivity)
  unfold resourceQuadForm embedQuadForm
  linarith

/-! ## 4. Primal Weak Duality (`hprimal_weak`) -/

/-- Exact value of `blockWeight h` on the three block families. -/
theorem Valid.blockWeight_bPi {Q : QOLOracleData} (h : Q.Valid)
    (j : Fin Q.k) (v : Fin Q.n) (dir : Fin 2) :
    Q.blockWeight h (Q.bPi h j v dir) = Q.probMeasure h v := by
  have hn0 : 0 < Q.n := by have := h.n_ge2; omega
  have h1 : (Q.bPi h j v dir).val < Q.nPiArcs := by
    have := mul_add_lt_mul j.isLt v.isLt; have := Q.nPiArcs_eq; unfold bPi; dsimp only; omega
  have hq : (Q.bPi h j v dir).val / 2 = j.val * Q.n + v.val := by unfold bPi; dsimp only; omega
  have hv : (j.val * Q.n + v.val) % Q.n = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  have hv_eq : (⟨(Q.bPi h j v dir).val / 2 % Q.n, Nat.mod_lt _ hn0⟩ : Fin Q.n) = v :=
    Fin.ext (by dsimp only; rw [hq, hv])
  unfold blockWeight; rw [if_pos h1]; dsimp only; rw [hv_eq]

theorem Valid.blockWeight_bEdge {Q : QOLOracleData} (h : Q.Valid)
    (j : Fin Q.k) (idx : Fin Q.mIn) (dir : Fin 2) :
    Q.blockWeight h (Q.bEdge h j idx dir) = 1 / Q.σReal := by
  have h1 : ¬ (Q.bEdge h j idx dir).val < Q.nPiArcs := by unfold bEdge; dsimp only; omega
  have h2 : (Q.bEdge h j idx dir).val < Q.nPiArcs + Q.nEdgeArcs := by
    have := mul_add_lt_mul j.isLt idx.isLt; have := Q.nEdgeArcs_eq; unfold bEdge; dsimp only; omega
  unfold blockWeight; rw [if_neg h1, if_pos h2]

theorem Valid.blockWeight_bD {Q : QOLOracleData} (h : Q.Valid)
    (j : Fin Q.k) (v : Fin Q.n) (dir : Fin 2) :
    Q.blockWeight h (Q.bD h j v dir) = Q.ε₀Real / Q.κReal := by
  have h1 : ¬ (Q.bD h j v dir).val < Q.nPiArcs := by unfold bD; dsimp only; omega
  have h2 : ¬ (Q.bD h j v dir).val < Q.nPiArcs + Q.nEdgeArcs := by unfold bD; dsimp only; omega
  unfold blockWeight; rw [if_neg h1, if_neg h2]

theorem Valid.blockWeight_pos {Q : QOLOracleData} (h : Q.Valid) (b : Fin Q.qolK) :
    0 < Q.blockWeight h b := by
  unfold blockWeight; split_ifs
  · exact (Q.probMeasure h).pos _
  · exact div_pos one_pos h.σ_pos
  · exact div_pos h.ε₀_pos h.κ_pos

/-- Mapping of `⟨qolK + b.val, _⟩` on each of the three block families. -/
theorem Valid.denArc_bPi {Q : QOLOracleData} (h : Q.Valid)
    (j : Fin Q.k) (v : Fin Q.n) (dir : Fin 2) :
    (⟨Q.qolK + (Q.bPi h j v dir).val, by unfold qolM; omega⟩ : Fin Q.qolM) =
      Q.aFixSeg ⟨(Q.bPi h j v dir).val, by
        have := mul_add_lt_mul j.isLt v.isLt; have := Q.nPiArcs_eq; unfold bPi; dsimp only; omega⟩ := rfl

theorem Valid.denArc_bEdge {Q : QOLOracleData} (h : Q.Valid)
    (j : Fin Q.k) (idx : Fin Q.mIn) (dir : Fin 2) :
    (⟨Q.qolK + (Q.bEdge h j idx dir).val, by unfold qolM; omega⟩ : Fin Q.qolM) =
      Q.aEdgeSeg idx ⟨2 * j.val + dir.val, by omega⟩ := by
  apply Fin.ext; unfold bEdge aEdgeSeg; dsimp only
  have hdiv : (2 * j.val + dir.val) / 2 = j.val := by omega
  have hmod : (2 * j.val + dir.val) % 2 = dir.val := by omega
  rw [hdiv, hmod]; omega

theorem Valid.denArc_bD {Q : QOLOracleData} (h : Q.Valid)
    (j : Fin Q.k) (v : Fin Q.n) (dir : Fin 2) :
    (⟨Q.qolK + (Q.bD h j v dir).val, by unfold qolM; omega⟩ : Fin Q.qolM) =
      Q.aDSeg v ⟨2 * j.val + dir.val, by omega⟩ := by
  apply Fin.ext; unfold bD aDSeg; dsimp only
  have hdiv : (2 * j.val + dir.val) / 2 = j.val := by omega
  have hmod : (2 * j.val + dir.val) % 2 = dir.val := by omega
  rw [hdiv, hmod]; omega

/-- Quadratic form identity: summing `(1/2) * w_b * g(K+b) * max 0 (φ(tail b) - φ(head b))^2`
over all `b : Fin qolK` equals `(1/2) * resourceQuadForm h g z'` when `g` is path-constant
and `φ(vH j v) = z' v j`, `φ(rH j) = 0`. -/
theorem Valid.dual_quad_sum_eq {Q : QOLOracleData} (h : Q.Valid)
    (g : Fin Q.qolM → ℝ)
    (hFixC : ∀ s : Fin Q.nPiArcs,
      g (Q.aFixSeg s) = g (Q.aFixSeg ⟨0, by have := h.nPiArcs_pos; omega⟩))
    (hEdgeC : ∀ (idx : Fin Q.mIn) (s : Fin (2 * Q.k)),
      g (Q.aEdgeSeg idx s) = g (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩))
    (hDC : ∀ (v : Fin Q.n) (s : Fin (2 * Q.k)),
      g (Q.aDSeg v s) = g (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩))
    (q : Fin Q.qolN → ℝ) (z : Fin Q.n → Fin Q.k → ℝ)
    (hz : ∀ (j : Fin Q.k) (v : Fin Q.n) (hv : Q.vH j.val v.val < Q.qolN) (hr : Q.rH j.val < Q.qolN),
      q ⟨Q.vH j.val v.val, hv⟩ - q ⟨Q.rH j.val, hr⟩ = z v j) :
    ∑ b : Fin Q.qolK,
      (1 / 2 : ℝ) * (Q.blockWeight h b * g ⟨Q.qolK + b.val, by unfold qolM; omega⟩) *
        (max 0 (q ((Q.toSqOverLinData h).tail (Q.aNum b)) -
          q ((Q.toSqOverLinData h).head (Q.aNum b)))) ^ 2 =
      (1 / 2 : ℝ) * Q.resourceQuadForm h g z := by
  have hvH_lt : ∀ (j : Fin Q.k) (v : Fin Q.n), Q.vH j.val v.val < Q.qolN := Q.vH_lt_qolN
  have hrH_lt : ∀ (j : Fin Q.k), Q.rH j.val < Q.qolN := Q.rH_lt_qolN
  rw [h.sum_qolK]
  have h1 : ∑ j : Fin Q.k, ∑ v : Fin Q.n,
      ((1 / 2 : ℝ) * (Q.blockWeight h (Q.bPi h j v 0) *
          g ⟨Q.qolK + (Q.bPi h j v 0).val, by unfold qolM; omega⟩) *
        (max 0 (q ((Q.toSqOverLinData h).tail (Q.aNum (Q.bPi h j v 0))) -
          q ((Q.toSqOverLinData h).head (Q.aNum (Q.bPi h j v 0))))) ^ 2 +
       (1 / 2 : ℝ) * (Q.blockWeight h (Q.bPi h j v 1) *
          g ⟨Q.qolK + (Q.bPi h j v 1).val, by unfold qolM; omega⟩) *
        (max 0 (q ((Q.toSqOverLinData h).tail (Q.aNum (Q.bPi h j v 1))) -
          q ((Q.toSqOverLinData h).head (Q.aNum (Q.bPi h j v 1))))) ^ 2) =
      (1 / 2 : ℝ) * (g (Q.aFixSeg ⟨0, by have := h.nPiArcs_pos; omega⟩) *
        normSq (Q.probMeasure h) z) := by
    have hinner : ∀ (j : Fin Q.k) (v : Fin Q.n),
        (1 / 2 : ℝ) * (Q.blockWeight h (Q.bPi h j v 0) *
            g ⟨Q.qolK + (Q.bPi h j v 0).val, by unfold qolM; omega⟩) *
          (max 0 (q ((Q.toSqOverLinData h).tail (Q.aNum (Q.bPi h j v 0))) -
            q ((Q.toSqOverLinData h).head (Q.aNum (Q.bPi h j v 0))))) ^ 2 +
        (1 / 2 : ℝ) * (Q.blockWeight h (Q.bPi h j v 1) *
            g ⟨Q.qolK + (Q.bPi h j v 1).val, by unfold qolM; omega⟩) *
          (max 0 (q ((Q.toSqOverLinData h).tail (Q.aNum (Q.bPi h j v 1))) -
            q ((Q.toSqOverLinData h).head (Q.aNum (Q.bPi h j v 1))))) ^ 2 =
        (1 / 2 : ℝ) * g (Q.aFixSeg ⟨0, by have := h.nPiArcs_pos; omega⟩) *
          (Q.probMeasure h v * (z v j) ^ 2) := fun j v => by
      rw [h.blockWeight_bPi, h.blockWeight_bPi, h.denArc_bPi, h.denArc_bPi]
      rw [hFixC ⟨(Q.bPi h j v 0).val, _⟩, hFixC ⟨(Q.bPi h j v 1).val, _⟩]
      have he0 := h.endpoints_aPi j v 0; have he1 := h.endpoints_aPi j v 1
      have ht0 : (Q.toSqOverLinData h).tail (Q.aNum (Q.bPi h j v 0)) = ⟨Q.vH j.val v.val, hvH_lt j v⟩ :=
        Fin.ext (by change (Q.qolArcEndpoints h _).1.val = _; rw [he0.1]; rfl)
      have hh0 : (Q.toSqOverLinData h).head (Q.aNum (Q.bPi h j v 0)) = ⟨Q.rH j.val, hrH_lt j⟩ :=
        Fin.ext (by change (Q.qolArcEndpoints h _).2.val = _; rw [he0.2]; rfl)
      have ht1 : (Q.toSqOverLinData h).tail (Q.aNum (Q.bPi h j v 1)) = ⟨Q.rH j.val, hrH_lt j⟩ :=
        Fin.ext (by change (Q.qolArcEndpoints h _).1.val = _; rw [he1.1]; rfl)
      have hh1 : (Q.toSqOverLinData h).head (Q.aNum (Q.bPi h j v 1)) = ⟨Q.vH j.val v.val, hvH_lt j v⟩ :=
        Fin.ext (by change (Q.qolArcEndpoints h _).2.val = _; rw [he1.2]; rfl)
      rw [ht0, hh0, ht1, hh1]
      have hd0 : q ⟨Q.vH j.val v.val, hvH_lt j v⟩ - q ⟨Q.rH j.val, hrH_lt j⟩ = z v j :=
        hz j v (hvH_lt j v) (hrH_lt j)
      have hd1 : q ⟨Q.rH j.val, hrH_lt j⟩ - q ⟨Q.vH j.val v.val, hvH_lt j v⟩ = -(z v j) := by
        linarith
      erw [hd0, hd1]
      have hsq := max_sq_add_max_neg_sq (z v j)
      linear_combination (1 / 2 : ℝ) * (Q.probMeasure h v * g (Q.aFixSeg ⟨0, by have := h.nPiArcs_pos; omega⟩)) * hsq
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hnorm : ∑ v : Fin Q.n, ∑ j : Fin Q.k, Q.probMeasure h v * (z v j) ^ 2 =
        normSq (Q.probMeasure h) z := by
      unfold normSq vecNormSq
      refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    rw [hnorm]; ring
  have h2 : ∑ j : Fin Q.k, ∑ idx : Fin Q.mIn,
      ((1 / 2 : ℝ) * (Q.blockWeight h (Q.bEdge h j idx 0) *
          g ⟨Q.qolK + (Q.bEdge h j idx 0).val, by unfold qolM; omega⟩) *
        (max 0 (q ((Q.toSqOverLinData h).tail (Q.aNum (Q.bEdge h j idx 0))) -
          q ((Q.toSqOverLinData h).head (Q.aNum (Q.bEdge h j idx 0))))) ^ 2 +
       (1 / 2 : ℝ) * (Q.blockWeight h (Q.bEdge h j idx 1) *
          g ⟨Q.qolK + (Q.bEdge h j idx 1).val, by unfold qolM; omega⟩) *
        (max 0 (q ((Q.toSqOverLinData h).tail (Q.aNum (Q.bEdge h j idx 1))) -
          q ((Q.toSqOverLinData h).head (Q.aNum (Q.bEdge h j idx 1))))) ^ 2) =
      (1 / 2 : ℝ) * ((1 / Q.σReal) * ∑ idx : Fin Q.mIn,
        g (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩) *
          sqDist z (Q.tail (Q.actEdge idx)) (Q.head (Q.actEdge idx))) := by
    have hinner : ∀ (j : Fin Q.k) (idx : Fin Q.mIn),
        (1 / 2 : ℝ) * (Q.blockWeight h (Q.bEdge h j idx 0) *
            g ⟨Q.qolK + (Q.bEdge h j idx 0).val, by unfold qolM; omega⟩) *
          (max 0 (q ((Q.toSqOverLinData h).tail (Q.aNum (Q.bEdge h j idx 0))) -
            q ((Q.toSqOverLinData h).head (Q.aNum (Q.bEdge h j idx 0))))) ^ 2 +
        (1 / 2 : ℝ) * (Q.blockWeight h (Q.bEdge h j idx 1) *
            g ⟨Q.qolK + (Q.bEdge h j idx 1).val, by unfold qolM; omega⟩) *
          (max 0 (q ((Q.toSqOverLinData h).tail (Q.aNum (Q.bEdge h j idx 1))) -
            q ((Q.toSqOverLinData h).head (Q.aNum (Q.bEdge h j idx 1))))) ^ 2 =
        (1 / 2 : ℝ) * (1 / Q.σReal) * (g (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩) *
          (z (Q.tail (Q.actEdge idx)) j - z (Q.head (Q.actEdge idx)) j) ^ 2) := fun j idx => by
      rw [h.blockWeight_bEdge, h.blockWeight_bEdge, h.denArc_bEdge, h.denArc_bEdge]
      rw [hEdgeC idx ⟨2 * j.val + (0 : Fin 2).val, _⟩, hEdgeC idx ⟨2 * j.val + (1 : Fin 2).val, _⟩]
      let u := Q.tail (Q.actEdge idx); let v := Q.head (Q.actEdge idx)
      have he0 := h.endpoints_aEdge j idx 0; have he1 := h.endpoints_aEdge j idx 1
      have ht0 : (Q.toSqOverLinData h).tail (Q.aNum (Q.bEdge h j idx 0)) = ⟨Q.vH j.val u.val, hvH_lt j u⟩ :=
        Fin.ext (by change (Q.qolArcEndpoints h _).1.val = _; rw [he0.1]; rfl)
      have hh0 : (Q.toSqOverLinData h).head (Q.aNum (Q.bEdge h j idx 0)) = ⟨Q.vH j.val v.val, hvH_lt j v⟩ :=
        Fin.ext (by change (Q.qolArcEndpoints h _).2.val = _; rw [he0.2]; rfl)
      have ht1 : (Q.toSqOverLinData h).tail (Q.aNum (Q.bEdge h j idx 1)) = ⟨Q.vH j.val v.val, hvH_lt j v⟩ :=
        Fin.ext (by change (Q.qolArcEndpoints h _).1.val = _; rw [he1.1]; rfl)
      have hh1 : (Q.toSqOverLinData h).head (Q.aNum (Q.bEdge h j idx 1)) = ⟨Q.vH j.val u.val, hvH_lt j u⟩ :=
        Fin.ext (by change (Q.qolArcEndpoints h _).2.val = _; rw [he1.2]; rfl)
      rw [ht0, hh0, ht1, hh1]
      have hzu := hz j u (hvH_lt j u) (hrH_lt j)
      have hzv := hz j v (hvH_lt j v) (hrH_lt j)
      have hd0 : q ⟨Q.vH j.val u.val, hvH_lt j u⟩ - q ⟨Q.vH j.val v.val, hvH_lt j v⟩ =
          z u j - z v j := by linarith
      have hd1 : q ⟨Q.vH j.val v.val, hvH_lt j v⟩ - q ⟨Q.vH j.val u.val, hvH_lt j u⟩ =
          -(z u j - z v j) := by linarith
      erw [hd0, hd1]
      have hsq := max_sq_add_max_neg_sq (z u j - z v j)
      linear_combination (1 / 2 : ℝ) * ((1 / Q.σReal) * g (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩)) * hsq
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsq : ∑ idx : Fin Q.mIn, ∑ j : Fin Q.k,
        g (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩) *
          (z (Q.tail (Q.actEdge idx)) j - z (Q.head (Q.actEdge idx)) j) ^ 2 =
        ∑ idx : Fin Q.mIn, g (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩) *
          sqDist z (Q.tail (Q.actEdge idx)) (Q.head (Q.actEdge idx)) := by
      unfold sqDist
      refine Finset.sum_congr rfl fun idx _ => (Finset.mul_sum _ _ _).symm
    rw [hsq]; ring
  have h3 : ∑ j : Fin Q.k, ∑ v : Fin Q.n,
      ((1 / 2 : ℝ) * (Q.blockWeight h (Q.bD h j v 0) *
          g ⟨Q.qolK + (Q.bD h j v 0).val, by unfold qolM; omega⟩) *
        (max 0 (q ((Q.toSqOverLinData h).tail (Q.aNum (Q.bD h j v 0))) -
          q ((Q.toSqOverLinData h).head (Q.aNum (Q.bD h j v 0))))) ^ 2 +
       (1 / 2 : ℝ) * (Q.blockWeight h (Q.bD h j v 1) *
          g ⟨Q.qolK + (Q.bD h j v 1).val, by unfold qolM; omega⟩) *
        (max 0 (q ((Q.toSqOverLinData h).tail (Q.aNum (Q.bD h j v 1))) -
          q ((Q.toSqOverLinData h).head (Q.aNum (Q.bD h j v 1))))) ^ 2) =
      (1 / 2 : ℝ) * ((Q.ε₀Real / Q.κReal) * ∑ v : Fin Q.n,
        g (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩) * vecNormSq (z v)) := by
    have hinner : ∀ (j : Fin Q.k) (v : Fin Q.n),
        (1 / 2 : ℝ) * (Q.blockWeight h (Q.bD h j v 0) *
            g ⟨Q.qolK + (Q.bD h j v 0).val, by unfold qolM; omega⟩) *
          (max 0 (q ((Q.toSqOverLinData h).tail (Q.aNum (Q.bD h j v 0))) -
            q ((Q.toSqOverLinData h).head (Q.aNum (Q.bD h j v 0))))) ^ 2 +
        (1 / 2 : ℝ) * (Q.blockWeight h (Q.bD h j v 1) *
            g ⟨Q.qolK + (Q.bD h j v 1).val, by unfold qolM; omega⟩) *
          (max 0 (q ((Q.toSqOverLinData h).tail (Q.aNum (Q.bD h j v 1))) -
            q ((Q.toSqOverLinData h).head (Q.aNum (Q.bD h j v 1))))) ^ 2 =
        (1 / 2 : ℝ) * (Q.ε₀Real / Q.κReal) * (g (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩) *
          (z v j) ^ 2) := fun j v => by
      rw [h.blockWeight_bD, h.blockWeight_bD, h.denArc_bD, h.denArc_bD]
      rw [hDC v ⟨2 * j.val + (0 : Fin 2).val, _⟩, hDC v ⟨2 * j.val + (1 : Fin 2).val, _⟩]
      have he0 := h.endpoints_aD j v 0; have he1 := h.endpoints_aD j v 1
      have ht0 : (Q.toSqOverLinData h).tail (Q.aNum (Q.bD h j v 0)) = ⟨Q.vH j.val v.val, hvH_lt j v⟩ :=
        Fin.ext (by change (Q.qolArcEndpoints h _).1.val = _; rw [he0.1]; rfl)
      have hh0 : (Q.toSqOverLinData h).head (Q.aNum (Q.bD h j v 0)) = ⟨Q.rH j.val, hrH_lt j⟩ :=
        Fin.ext (by change (Q.qolArcEndpoints h _).2.val = _; rw [he0.2]; rfl)
      have ht1 : (Q.toSqOverLinData h).tail (Q.aNum (Q.bD h j v 1)) = ⟨Q.rH j.val, hrH_lt j⟩ :=
        Fin.ext (by change (Q.qolArcEndpoints h _).1.val = _; rw [he1.1]; rfl)
      have hh1 : (Q.toSqOverLinData h).head (Q.aNum (Q.bD h j v 1)) = ⟨Q.vH j.val v.val, hvH_lt j v⟩ :=
        Fin.ext (by change (Q.qolArcEndpoints h _).2.val = _; rw [he1.2]; rfl)
      rw [ht0, hh0, ht1, hh1]
      have hd0 : q ⟨Q.vH j.val v.val, hvH_lt j v⟩ - q ⟨Q.rH j.val, hrH_lt j⟩ = z v j :=
        hz j v (hvH_lt j v) (hrH_lt j)
      have hd1 : q ⟨Q.rH j.val, hrH_lt j⟩ - q ⟨Q.vH j.val v.val, hvH_lt j v⟩ = -(z v j) := by
        linarith
      erw [hd0, hd1]
      have hsq := max_sq_add_max_neg_sq (z v j)
      linear_combination (1 / 2 : ℝ) * ((Q.ε₀Real / Q.κReal) * g (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩)) * hsq
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hvn : ∑ v : Fin Q.n, ∑ j : Fin Q.k,
        g (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩) * (z v j) ^ 2 =
        ∑ v : Fin Q.n, g (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩) * vecNormSq (z v) := by
      unfold vecNormSq
      refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    rw [hvn]; ring
  rw [h1, h2, h3]; unfold resourceQuadForm; ring

/-- Linear supply pairing identity: for any potential `q : Fin Q.qolN → ℝ` with
`z v j := q (vH j v) - q (rH j)`,
`∑ w, q w * (-val (demand w)) = ∑ v, π v * ∑ j, fHat v j * z v j`. -/
theorem Valid.supply_pairing_eq {Q : QOLOracleData} (h : Q.Valid)
    (q : Fin Q.qolN → ℝ) (z : Fin Q.n → Fin Q.k → ℝ)
    (hz : ∀ (j : Fin Q.k) (v : Fin Q.n) (hv : Q.vH j.val v.val < Q.qolN) (hr : Q.rH j.val < Q.qolN),
      q ⟨Q.vH j.val v.val, hv⟩ - q ⟨Q.rH j.val, hr⟩ = z v j) :
    ∑ w : Fin Q.qolN, q w * (-(Q.toSqOverLinData h).toNetData.val ((Q.toSqOverLinData h).demand w)) =
      ∑ v : Fin Q.n, Q.probMeasure h v * ∑ j : Fin Q.k, Q.fHat v j * z v j := by
  have hvH_lt : ∀ (j : Fin Q.k) (v : Fin Q.n), Q.vH j.val v.val < Q.qolN := Q.vH_lt_qolN
  have hrH_lt : ∀ (j : Fin Q.k), Q.rH j.val < Q.qolN := Q.rH_lt_qolN
  have hDπ_ne : (Q.D_π : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.D_π_pos
  have hDf_ne : (Q.D_f : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.D_f_pos
  have hsc_ne : (Q.scaleDem : ℝ) ≠ 0 := by
    unfold scaleDem; have := h.σNum_pos; have := h.ε₀Den_pos; have := h.κNum_pos; have := h.Dℓ_pos
    positivity
  have hdem_vH : ∀ (j : Fin Q.k) (v : Fin Q.n),
      -(Q.toSqOverLinData h).toNetData.val ((Q.toSqOverLinData h).demand ⟨Q.vH j.val v.val, hvH_lt j v⟩) =
        Q.probMeasure h v * Q.fHat v j := fun j v => by
    change -(Q.toSqOverLinData h).toNetData.val (Q.qolDemand h _) = _
    erw [h.qolDemand_vH]
    unfold toSqOverLinData NetData.val probMeasure fHat; dsimp only
    rw [Q.qolU_eq_dem]; push_cast; field_simp [hDπ_ne, hDf_ne, hsc_ne]
  let idxH : Fin Q.k × Fin Q.n → Fin Q.qolN := fun p => ⟨Q.vH p.1.val p.2.val, hvH_lt p.1 p.2⟩
  have hidxH_inj : Function.Injective idxH := fun p1 p2 he => by
    have hv := congrArg Fin.val he; dsimp only [idxH, vH] at hv
    have hdiv := congrArg (· / (Q.n + 1)) hv
    have hmod := congrArg (· % (Q.n + 1)) hv
    rw [Nat.mul_comm p1.1.val, Nat.mul_add_div (Nat.succ_pos Q.n),
      Nat.div_eq_of_lt (Nat.lt_succ_of_lt p1.2.isLt), Nat.add_zero,
      Nat.mul_comm p2.1.val, Nat.mul_add_div (Nat.succ_pos Q.n),
      Nat.div_eq_of_lt (Nat.lt_succ_of_lt p2.2.isLt), Nat.add_zero] at hdiv
    rw [Nat.mul_comm p1.1.val, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt p1.2.isLt),
      Nat.mul_comm p2.1.val, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt p2.2.isLt)] at hmod
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
  have hsub : ∑ w : Fin Q.qolN,
        q w * (-(Q.toSqOverLinData h).toNetData.val ((Q.toSqOverLinData h).demand w)) =
      ∑ w ∈ Finset.univ.image idxH,
        q w * (-(Q.toSqOverLinData h).toNetData.val ((Q.toSqOverLinData h).demand w)) := by
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hnot
    change q w * (-(Q.toSqOverLinData h).toNetData.val (Q.qolDemand h w)) = 0
    have hdem0 : Q.qolDemand h w = 0 := by
      unfold qolDemand
      by_cases hw : w.val < Q.nVertsH
      · rw [dif_pos hw]; dsimp only
        by_cases hv : w.val % (Q.n + 1) < Q.n
        · exfalso; apply hnot
          have hj : w.val / (Q.n + 1) < Q.k := by
            unfold nVertsH at hw; exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos Q.n)).mpr hw
          refine Finset.mem_image.mpr ⟨(⟨w.val / (Q.n + 1), hj⟩, ⟨w.val % (Q.n + 1), hv⟩),
            Finset.mem_univ _, Fin.ext ?_⟩
          dsimp only [idxH, vH]
          have := Nat.div_add_mod w.val (Q.n + 1); rw [Nat.mul_comm] at this; exact this
        · rw [dif_neg hv]
      · rw [dif_neg hw]
    rw [hdem0]; simp [NetData.val]
  rw [hsub, Finset.sum_image (fun a _ b _ he => hidxH_inj he), Fintype.sum_prod_type]
  have hshift : ∀ j : Fin Q.k,
      ∑ v : Fin Q.n, q (idxH (j, v)) * (Q.probMeasure h v * Q.fHat v j) =
      ∑ v : Fin Q.n, z v j * (Q.probMeasure h v * Q.fHat v j) := fun j => by
    have hzero : ∑ v : Fin Q.n, q ⟨Q.rH j.val, hrH_lt j⟩ * (Q.probMeasure h v * Q.fHat v j) = 0 := by
      rw [← Finset.mul_sum, h.fHat_isCentred j, mul_zero]
    have hsub2 : ∑ v : Fin Q.n, (q (idxH (j, v)) - q ⟨Q.rH j.val, hrH_lt j⟩) *
        (Q.probMeasure h v * Q.fHat v j) =
        ∑ v : Fin Q.n, q (idxH (j, v)) * (Q.probMeasure h v * Q.fHat v j) -
        ∑ v : Fin Q.n, q ⟨Q.rH j.val, hrH_lt j⟩ * (Q.probMeasure h v * Q.fHat v j) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    have heq : ∑ v : Fin Q.n, (q (idxH (j, v)) - q ⟨Q.rH j.val, hrH_lt j⟩) *
        (Q.probMeasure h v * Q.fHat v j) =
        ∑ v : Fin Q.n, z v j * (Q.probMeasure h v * Q.fHat v j) :=
      Finset.sum_congr rfl fun v _ => by dsimp only [idxH]; rw [hz j v (hvH_lt j v) (hrH_lt j)]
    linarith
  have h1 : ∑ j : Fin Q.k, ∑ v : Fin Q.n,
        q (idxH (j, v)) * (-(Q.toSqOverLinData h).toNetData.val
          ((Q.toSqOverLinData h).demand (idxH (j, v)))) =
      ∑ j : Fin Q.k, ∑ v : Fin Q.n, z v j * (Q.probMeasure h v * Q.fHat v j) :=
    Finset.sum_congr rfl fun j _ => by
      have : ∀ v : Fin Q.n,
          q (idxH (j, v)) * (-(Q.toSqOverLinData h).toNetData.val
            ((Q.toSqOverLinData h).demand (idxH (j, v)))) =
          q (idxH (j, v)) * (Q.probMeasure h v * Q.fHat v j) := fun v => by
        dsimp only [idxH]; erw [hdem_vH j v]
      simp_rw [this]; exact hshift j
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

/-- Primal weak duality (`hprimal_weak` of `qol_two_outcome_decoding` with `E = 2 * energy g`). -/
theorem Valid.primal_weak_duality {Q : QOLOracleData} (h : Q.Valid)
    {g : Fin Q.qolM → ℝ} (hg : (Q.toSqOverLinData h).toNetData.Feasible g)
    (z' : Fin Q.n → Fin Q.k → ℝ) :
    (∑ v : Fin Q.n, Q.probMeasure h v * ∑ j : Fin Q.k, Q.fHat v j * z' v j) -
        (1 / 2 : ℝ) * Q.resourceQuadForm h g z' ≤
      (Q.toSqOverLinData h).energy g := by
  let φ : Fin Q.qolN → ℝ := fun w =>
    if hw : w.val < Q.nVertsH then
      let j := w.val / (Q.n + 1)
      let v := w.val % (Q.n + 1)
      if hv : v < Q.n then
        have hj : j < Q.k := by
          unfold nVertsH at hw; exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos Q.n)).mpr hw
        z' ⟨v, hv⟩ ⟨j, hj⟩
      else 0
    else 0
  have hφ_vH : ∀ (j : Fin Q.k) (v : Fin Q.n) (hw : Q.vH j.val v.val < Q.qolN),
      φ ⟨Q.vH j.val v.val, hw⟩ = z' v j := fun j v hw => by
    have hwH : Q.vH j.val v.val < Q.nVertsH := by
      unfold vH nVertsH; have := mul_add_lt_mul j.isLt (Nat.lt_succ_of_lt v.isLt); omega
    have hj : Q.vH j.val v.val / (Q.n + 1) = j.val := by
      unfold vH; rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos Q.n),
        Nat.div_eq_of_lt (Nat.lt_succ_of_lt v.isLt), Nat.add_zero]
    have hv : Q.vH j.val v.val % (Q.n + 1) = v.val := by
      unfold vH; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt v.isLt)]
    have hvlt : Q.vH j.val v.val % (Q.n + 1) < Q.n := by rw [hv]; exact v.isLt
    have hveq : (⟨Q.vH j.val v.val % (Q.n + 1), hvlt⟩ : Fin Q.n) = v := Fin.ext hv
    have hjeq : (⟨Q.vH j.val v.val / (Q.n + 1), by rw [hj]; exact j.isLt⟩ : Fin Q.k) = j := Fin.ext hj
    dsimp only [φ]; rw [dif_pos hwH, dif_pos hvlt]; simp only [hveq, hjeq]
  have hφ_rH : ∀ (j : Fin Q.k) (hw : Q.rH j.val < Q.qolN),
      φ ⟨Q.rH j.val, hw⟩ = 0 := fun j hw => by
    have hwH : Q.rH j.val < Q.nVertsH := by
      unfold rH nVertsH; have := mul_add_lt_mul j.isLt (Nat.lt_succ_self Q.n); omega
    have hv : Q.rH j.val % (Q.n + 1) = Q.n := by
      unfold rH; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self Q.n)]
    dsimp only [φ]; rw [dif_pos hwH, dif_neg (by rw [hv]; omega)]
  have hφ_Gsub : ∀ (w : Fin Q.qolN), Q.nVertsH ≤ w.val → φ w = 0 := fun w hw => by
    dsimp only [φ]; rw [dif_neg (by omega)]
  have hz : ∀ (j : Fin Q.k) (v : Fin Q.n) (hv : Q.vH j.val v.val < Q.qolN) (hr : Q.rH j.val < Q.qolN),
      φ ⟨Q.vH j.val v.val, hv⟩ - φ ⟨Q.rH j.val, hr⟩ = z' v j := fun j v hv hr => by
    rw [hφ_vH j v hv, hφ_rH j hr, sub_zero]
  -- Express linear pairing via `graph.sum_mul_inflow`
  have hlin : ∑ v : Fin Q.n, Q.probMeasure h v * ∑ j : Fin Q.k, Q.fHat v j * z' v j =
      ∑ b : Fin Q.qolK,
        (φ ((Q.toSqOverLinData h).tail (Q.aNum b)) - φ ((Q.toSqOverLinData h).head (Q.aNum b))) *
          g (Q.aNum b) := by
    rw [← h.supply_pairing_eq φ z' hz]
    have h1 : ∑ w : Fin Q.qolN,
        φ w * (-(Q.toSqOverLinData h).toNetData.val ((Q.toSqOverLinData h).demand w)) =
        -(∑ w : Fin Q.qolN, φ w * (Q.toSqOverLinData h).toNetData.graph.inflow g w) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ => by rw [hg.2 w]; ring
    rw [h1]
    erw [(Q.toSqOverLinData h).toNetData.graph.sum_mul_inflow]
    unfold BlockFlow.Digraph.grad
    rw [← Finset.sum_neg_distrib]
    have hsub : ∑ a : Fin Q.qolM, -((φ ((Q.toSqOverLinData h).head a) -
          φ ((Q.toSqOverLinData h).tail a)) * g a) =
        ∑ a ∈ Finset.univ.image Q.aNum, -((φ ((Q.toSqOverLinData h).head a) -
          φ ((Q.toSqOverLinData h).tail a)) * g a) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ hnot
      have haG : Q.qolK ≤ a.val := by
        by_contra hlt; push Not at hlt
        exact hnot (Finset.mem_image.mpr ⟨⟨a.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hge := h.endpoints_Gsub_ge a haG
      change -((φ (Q.qolArcEndpoints h a).2 - φ (Q.qolArcEndpoints h a).1) * g a) = 0
      rw [hφ_Gsub _ hge.2, hφ_Gsub _ hge.1]; ring
    erw [hsub]
    erw [Finset.sum_image (g := Q.aNum) (fun b1 _ b2 _ he =>
      Fin.ext (by have := congrArg Fin.val he; unfold aNum at this; dsimp only at this; exact this))]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hConst := h.feasible_path_const hg
  have hquad := h.dual_quad_sum_eq g hConst.1 hConst.2.1 hConst.2.2 φ z' hz
  rw [hlin, ← hquad, h.energy_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hf_nn : 0 ≤ g (Q.aNum b) := by
    have hb := (hg.1 (Q.aNum b)).1
    have hlow : (Q.toSqOverLinData h).lower (Q.aNum b) = 0 := by
      unfold toSqOverLinData qolBounds aNum; dsimp only; rw [dif_pos b.isLt]; split_ifs <;> rfl
    rw [hlow] at hb; simpa [NetData.val] using hb
  let aDen : Fin Q.qolM := ⟨Q.qolK + b.val, by unfold qolM; omega⟩
  have hg_pos : 0 < g aDen := by
    have hb := (hg.1 aDen).1
    rw [h.lower_denArc b, h.val_scaledDℓ] at hb
    have hpos : (0 : ℝ) < (Q.blockLoDℓ h b : ℝ) / Q.Dℓ :=
      div_pos (by exact_mod_cast h.blockLoDℓ_pos b) (by exact_mod_cast h.Dℓ_pos)
    linarith
  exact scalar_fenchel_half (h.blockWeight_pos b) hg_pos hf_nn

/-! ## 5. Lifting Any `(x', d') ∈ D` to `G_sub` and Dual QOL Bound (`hdual_qol`) -/

/-- Lift any feasible pair `(x', d') ∈ D` to a box-feasible circulation `gDen` on `G_sub`
(`0` on `H`). -/
noncomputable def liftToGSub (h : Q.Valid) (x' : Fin Q.m → ℝ) (d' : Fin Q.n → ℝ) :
    Fin Q.qolM → ℝ := fun a =>
  let θ : ℝ := Q.ε₀Real / 8
  let baseDen : ℝ := (Q.U_c : ℝ) * ((Q.hCircSum : ℝ) + 1)
  if haH : a.val < Q.qolK then 0
  else if haSub : a.val < 2 * Q.qolK then
    let b := a.val - Q.qolK
    if hb1 : b < Q.nPiArcs then 1
    else if hb2 : b < Q.nPiArcs + Q.nEdgeArcs then
      have hm0 : 0 < Q.mIn := by
        unfold nEdgeArcs at hb2; by_contra hc; push Not at hc
        have : Q.mIn = 0 := by omega
        rw [this] at hb2; omega
      let idx : Fin Q.mIn := ⟨((b - Q.nPiArcs) / 2) % Q.mIn, Nat.mod_lt _ hm0⟩
      let e := Q.actEdge idx
      (1 - θ) * x' e + θ * ((Q.hCirc e : ℝ) / baseDen)
    else
      have hn0 : 0 < Q.n := by have := h.n_ge2; omega
      let v : Fin Q.n := ⟨((b - (Q.nPiArcs + Q.nEdgeArcs)) / 2) % Q.n, Nat.mod_lt _ hn0⟩
      (1 - θ) * d' v + θ / (Q.n : ℝ)
  else
    let r := a.val - 2 * Q.qolK
    if hr0 : r = 0 then 1
    else if hr1 : r = 1 then 1 + θ - (1 - θ) * (∑ v : Fin Q.n, d' v)
    else if hr2 : r = 2 then 1 + 2 * θ
    else
      have hi : r - 3 < Q.nAct := by have ha := a.isLt; unfold qolM at ha; omega
      let v := Q.actVert ⟨r - 3, hi⟩
      (1 - θ) * Q.digraph.inFlow x' v + θ * ((Q.hCircOut v : ℝ) / baseDen)

theorem Valid.liftToGSub_eval {Q : QOLOracleData} (h : Q.Valid)
    (x' : Fin Q.m → ℝ) (d' : Fin Q.n → ℝ) :
    let g := Q.liftToGSub h x' d'
    let θ : ℝ := Q.ε₀Real / 8
    let baseDen : ℝ := (Q.U_c : ℝ) * ((Q.hCircSum : ℝ) + 1)
    (∀ b : Fin Q.qolK, g (Q.aNum b) = 0) ∧
    (∀ s : Fin Q.nPiArcs, g (Q.aFixSeg s) = 1) ∧
    (∀ (idx : Fin Q.mIn) (s : Fin (2 * Q.k)),
      g (Q.aEdgeSeg idx s) =
        (1 - θ) * x' (Q.actEdge idx) + θ * ((Q.hCirc (Q.actEdge idx) : ℝ) / baseDen)) ∧
    (∀ (v : Fin Q.n) (s : Fin (2 * Q.k)),
      g (Q.aDSeg v s) = (1 - θ) * d' v + θ / (Q.n : ℝ)) ∧
    g Q.aFixRet = 1 ∧
    g Q.aSlack = 1 + θ - (1 - θ) * (∑ v : Fin Q.n, d' v) ∧
    g Q.aRet = 1 + 2 * θ ∧
    (∀ i : Fin Q.nAct,
      g (Q.aGate i) =
        (1 - θ) * Q.digraph.inFlow x' (Q.actVert i) +
          θ * ((Q.hCircOut (Q.actVert i) : ℝ) / baseDen)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b; unfold liftToGSub aNum; dsimp only; rw [dif_pos b.isLt]
  · intro s; unfold liftToGSub aFixSeg; dsimp only
    have hK := Q.qolK_eq
    rw [dif_neg (by omega), dif_pos (by omega), dif_pos (by omega)]
  · intro idx s
    have hm0 : 0 < Q.mIn := Nat.pos_of_ne_zero (by intro hz; exact Fin.elim0 (hz ▸ idx))
    have h1 := mul_add_lt_mul (show s.val / 2 < Q.k by omega) idx.isLt
    have hK := Q.qolK_eq
    have hed := Q.nEdgeArcs_eq
    have hb2 : (Q.aEdgeSeg idx s).val - Q.qolK < Q.nPiArcs + Q.nEdgeArcs := by
      unfold aEdgeSeg; dsimp only; omega
    have hSub : (Q.aEdgeSeg idx s).val < 2 * Q.qolK := by
      unfold aEdgeSeg; dsimp only; omega
    have hoff : (Q.aEdgeSeg idx s).val - Q.qolK - Q.nPiArcs =
        2 * ((s.val / 2) * Q.mIn + idx.val) + s.val % 2 := by unfold aEdgeSeg; dsimp only; omega
    have hq : ((Q.aEdgeSeg idx s).val - Q.qolK - Q.nPiArcs) / 2 = (s.val / 2) * Q.mIn + idx.val := by
      rw [hoff]; omega
    have hi : ((s.val / 2) * Q.mIn + idx.val) % Q.mIn = idx.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt idx.isLt]
    have hidx : (⟨((Q.aEdgeSeg idx s).val - Q.qolK - Q.nPiArcs) / 2 % Q.mIn,
        Nat.mod_lt _ hm0⟩ : Fin Q.mIn) = idx := Fin.ext (by dsimp only; rw [hq, hi])
    unfold liftToGSub; dsimp only
    rw [dif_neg (by unfold aEdgeSeg; dsimp only; omega), dif_pos hSub,
      dif_neg (by unfold aEdgeSeg; dsimp only; omega), dif_pos hb2]
    simp only [hidx]
  · intro v s
    have hn0 : 0 < Q.n := by have := h.n_ge2; omega
    have h1 := mul_add_lt_mul (show s.val / 2 < Q.k by omega) v.isLt
    have hK := Q.qolK_eq
    have hda := Q.nDArcs_eq
    have hSub : (Q.aDSeg v s).val < 2 * Q.qolK := by
      unfold aDSeg; dsimp only; omega
    have hoff : (Q.aDSeg v s).val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs) =
        2 * ((s.val / 2) * Q.n + v.val) + s.val % 2 := by unfold aDSeg; dsimp only; omega
    have hq : ((Q.aDSeg v s).val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs)) / 2 =
        (s.val / 2) * Q.n + v.val := by rw [hoff]; omega
    have hv : ((s.val / 2) * Q.n + v.val) % Q.n = v.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    have hv_eq : (⟨((Q.aDSeg v s).val - Q.qolK - (Q.nPiArcs + Q.nEdgeArcs)) / 2 % Q.n,
        Nat.mod_lt _ hn0⟩ : Fin Q.n) = v := Fin.ext (by dsimp only; rw [hq, hv])
    unfold liftToGSub; dsimp only
    rw [dif_neg (by unfold aDSeg; dsimp only; omega), dif_pos hSub,
      dif_neg (by unfold aDSeg; dsimp only; omega), dif_neg (by unfold aDSeg; dsimp only; omega)]
    simp only [hv_eq]
  · unfold liftToGSub aFixRet; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  · unfold liftToGSub aSlack; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  · unfold liftToGSub aRet; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_pos (by omega)]
  · intro i; unfold liftToGSub aGate; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    have hi : (⟨2 * Q.qolK + 3 + i.val - 2 * Q.qolK - 3, by omega⟩ : Fin Q.nAct) = i :=
      Fin.ext (by dsimp only; omega)
    simp only [hi]

/-- Helper 1 for `dual_qol_bound`: box feasibility of `liftToGSub` on all `G_sub` arcs. -/
private theorem Valid.liftToGSub_bounds {Q : QOLOracleData} (h : Q.Valid)
    {x' : Fin Q.m → ℝ} {d' : Fin Q.n → ℝ}
    (hxd' : IsInDomainD Q.digraph (Q.capacities h) x' d') :
    let xIn := Q.toSqOverLinInput h
    let gDen := Q.liftToGSub h x' d'
    ∀ a : Fin Q.qolM, (∀ b : Fin Q.qolK, a ≠ Q.aNum b) →
      xIn.1.val (xIn.1.lower a) ≤ gDen a ∧ gDen a ≤ xIn.1.val (xIn.1.upper a) := by
  intro xIn gDen a hnot
  have hev := h.liftToGSub_eval x' d'
  have hθ_pos : (0 : ℝ) < Q.ε₀Real / 8 := by linarith [h.ε₀_pos]
  have hθ_le : Q.ε₀Real / 8 ≤ 1 / 256 := by
    have : Q.ε₀Real ≤ 1 / 32 := by
      unfold ε₀Real
      rw [div_le_div_iff₀ (by exact_mod_cast h.ε₀Den_pos) (by positivity)]
      exact_mod_cast (show Q.ε₀Num * 32 ≤ 1 * Q.ε₀Den by have := h.ε₀_le; omega)
    linarith
  have h1mθ_pos : (0 : ℝ) < 1 - Q.ε₀Real / 8 := by linarith
  have hεD_pos : (0 : ℝ) < Q.ε₀Den := by exact_mod_cast h.ε₀Den_pos
  have hUc_pos : (0 : ℝ) < Q.U_c := by exact_mod_cast h.U_c_pos
  have hn_pos : (0 : ℝ) < Q.n := by exact_mod_cast (show 0 < Q.n by have := h.n_ge2; omega)
  have hhc_pos : (0 : ℝ) < Q.hCircSum + 1 := by positivity
  have hfinCap := h.circ_le_finCap hxd'.circ
  obtain ⟨u, hu⟩ := (Q.qolMEquiv h).surjective a
  subst hu
  rcases u with b | s | ⟨idx, s⟩ | ⟨v, s⟩ | r | i
  · exact absurd rfl (hnot b)
  · dsimp only [qolMEquiv, Equiv.coe_fn_mk]
    have hlo : xIn.1.lower (Q.aFixSeg s) = (Q.fixLoDℓ : ℤ) * Q.scaleDℓ := by
      change (Q.qolBounds h (Q.aFixSeg s)).1 = _; rw [h.bounds_aFixSeg]
    have hhi : xIn.1.upper (Q.aFixSeg s) = (Q.fixHiDℓ : ℤ) * Q.scaleDℓ := by
      change (Q.qolBounds h (Q.aFixSeg s)).2.2 = _; rw [h.bounds_aFixSeg]
    rw [hlo, hhi]; dsimp only [xIn, gDen, toSqOverLinInput]
    rw [h.val_scaledDℓ, h.val_scaledDℓ, hev.2.1 s]
    have h1 : (Q.fixLoDℓ : ℝ) / Q.Dℓ = 1 := by
      unfold fixLoDℓ; exact div_self (by exact_mod_cast Nat.ne_of_gt h.Dℓ_pos)
    have h2 : (Q.fixHiDℓ : ℝ) / Q.Dℓ = 1 + Q.ε₀Real / 4 := by
      unfold fixHiDℓ Dℓ ε₀Real; push_cast
      field_simp [hn_pos.ne', hεD_pos.ne', hUc_pos.ne', hhc_pos.ne']; ring
    rw [h1, h2]; constructor <;> linarith
  · dsimp only [qolMEquiv, Equiv.coe_fn_mk]
    let e := Q.actEdge idx
    have hlo : xIn.1.lower (Q.aEdgeSeg idx s) = (Q.edgeLoDℓ e : ℤ) * Q.scaleDℓ := by
      change (Q.qolBounds h (Q.aEdgeSeg idx s)).1 = _; rw [h.bounds_aEdgeSeg]
    have hhi : xIn.1.upper (Q.aEdgeSeg idx s) = (Q.edgeHiDℓ e : ℤ) * Q.scaleDℓ := by
      change (Q.qolBounds h (Q.aEdgeSeg idx s)).2.2 = _; rw [h.bounds_aEdgeSeg]
    rw [hlo, hhi]; dsimp only [xIn, gDen, toSqOverLinInput]
    rw [h.val_scaledDℓ, h.val_scaledDℓ, hev.2.2.1 idx s]
    have hloR : (Q.edgeLoDℓ e : ℝ) / Q.Dℓ =
        (Q.ε₀Real / 8) * ((Q.hCirc e : ℝ) / ((Q.U_c : ℝ) * ((Q.hCircSum : ℝ) + 1))) := by
      unfold edgeLoDℓ Dℓ ε₀Real; push_cast
      field_simp [hn_pos.ne', hεD_pos.ne', hUc_pos.ne', hhc_pos.ne']; ring
    have hhiR : (Q.edgeHiDℓ e : ℝ) / Q.Dℓ =
        (1 + Q.ε₀Real / 8) * ((Q.cEFinNum e : ℝ) / Q.U_c) := by
      unfold edgeHiDℓ Dℓ ε₀Real; push_cast
      field_simp [hn_pos.ne', hεD_pos.ne', hUc_pos.ne', hhc_pos.ne']; ring
    have hbase_le : (Q.hCirc e : ℝ) / ((Q.U_c : ℝ) * ((Q.hCircSum : ℝ) + 1)) ≤
        (Q.cEFinNum e : ℝ) / Q.U_c := by
      have hhc_le : (Q.hCirc e : ℝ) ≤ (Q.hCircSum : ℝ) + 1 := by
        have : Q.hCirc e ≤ Q.hCircSum :=
          Finset.single_le_sum (f := Q.hCirc) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        exact_mod_cast (show Q.hCirc e ≤ Q.hCircSum + 1 by omega)
      have hcf_ge1 : (1 : ℝ) ≤ Q.cEFinNum e := by
        have : 1 ≤ Q.cEFinNum e := by
          unfold cEFinNum cInfNum; split_ifs with h0
          · nlinarith
          · exact Nat.pos_of_ne_zero h0
        exact_mod_cast this
      rw [div_le_div_iff₀ (by positivity) hUc_pos]
      have h1 : (Q.hCirc e : ℝ) * Q.U_c ≤ ((Q.hCircSum : ℝ) + 1) * Q.U_c :=
        mul_le_mul_of_nonneg_right hhc_le hUc_pos.le
      have h2 : (1 : ℝ) * (Q.U_c * ((Q.hCircSum : ℝ) + 1)) ≤
          (Q.cEFinNum e : ℝ) * (Q.U_c * ((Q.hCircSum : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hcf_ge1 (mul_pos hUc_pos hhc_pos).le
      linarith
    have hxe_le : x' e ≤ (Q.cEFinNum e : ℝ) / Q.U_c := hfinCap.1 e
    have hxe_nn : 0 ≤ x' e := hxd'.circ.nonneg e
    rw [hloR, hhiR]
    constructor
    · nlinarith [mul_nonneg h1mθ_pos.le hxe_nn]
    · have hcvx : (1 - Q.ε₀Real / 8) * x' e +
          (Q.ε₀Real / 8) * ((Q.hCirc e : ℝ) / ((Q.U_c : ℝ) * ((Q.hCircSum : ℝ) + 1))) ≤
          (Q.cEFinNum e : ℝ) / Q.U_c := by nlinarith
      have hcf_nn : 0 ≤ (Q.cEFinNum e : ℝ) / Q.U_c := by positivity
      nlinarith
  · dsimp only [qolMEquiv, Equiv.coe_fn_mk]
    have hlo : xIn.1.lower (Q.aDSeg v s) = (Q.dArcLoDℓ : ℤ) * Q.scaleDℓ := by
      change (Q.qolBounds h (Q.aDSeg v s)).1 = _; rw [h.bounds_aDSeg]
    have hhi : xIn.1.upper (Q.aDSeg v s) = (Q.dArcHiDℓ : ℤ) * Q.scaleDℓ := by
      change (Q.qolBounds h (Q.aDSeg v s)).2.2 = _; rw [h.bounds_aDSeg]
    rw [hlo, hhi]; dsimp only [xIn, gDen, toSqOverLinInput]
    rw [h.val_scaledDℓ, h.val_scaledDℓ, hev.2.2.2.1 v s]
    have hloR : (Q.dArcLoDℓ : ℝ) / Q.Dℓ = (Q.ε₀Real / 8) / Q.n := by
      unfold dArcLoDℓ Dℓ ε₀Real; push_cast
      field_simp [hn_pos.ne', hεD_pos.ne', hUc_pos.ne', hhc_pos.ne']; ring
    have hhiR : (Q.dArcHiDℓ : ℝ) / Q.Dℓ = 1 + (Q.ε₀Real / 8) / Q.n := by
      unfold dArcHiDℓ dArcLoDℓ Dℓ ε₀Real; push_cast
      field_simp [hn_pos.ne', hεD_pos.ne', hUc_pos.ne', hhc_pos.ne']; ring
    have hdv_le : d' v ≤ 1 :=
      (Finset.single_le_sum (fun u _ => hxd'.d_nonneg u) (Finset.mem_univ v)).trans hxd'.d_sum_le
    rw [hloR, hhiR]
    constructor
    · nlinarith [mul_nonneg h1mθ_pos.le (hxd'.d_nonneg v)]
    · nlinarith
  · fin_cases r
    · dsimp only [qolMEquiv, Equiv.coe_fn_mk]
      simp only [↓reduceIte]
      have hlo : xIn.1.lower Q.aFixRet = (Q.fixLoDℓ : ℤ) * Q.scaleDℓ := by
        change (Q.qolBounds h Q.aFixRet).1 = _; rw [h.bounds_aFixRet]
      have hhi : xIn.1.upper Q.aFixRet = (Q.fixHiDℓ : ℤ) * Q.scaleDℓ := by
        change (Q.qolBounds h Q.aFixRet).2.2 = _; rw [h.bounds_aFixRet]
      rw [hlo, hhi]; dsimp only [xIn, gDen, toSqOverLinInput]
      rw [h.val_scaledDℓ, h.val_scaledDℓ, hev.2.2.2.2.1]
      have h1 : (Q.fixLoDℓ : ℝ) / Q.Dℓ = 1 := by
        unfold fixLoDℓ; exact div_self (by exact_mod_cast Nat.ne_of_gt h.Dℓ_pos)
      have h2 : (Q.fixHiDℓ : ℝ) / Q.Dℓ = 1 + Q.ε₀Real / 4 := by
        unfold fixHiDℓ Dℓ ε₀Real; push_cast
        field_simp [hn_pos.ne', hεD_pos.ne', hUc_pos.ne', hhc_pos.ne']; ring
      rw [h1, h2]; constructor <;> linarith
    · dsimp only [qolMEquiv, Equiv.coe_fn_mk]
      simp only [if_neg (by decide : ¬ (1 : ℕ) = 0), ↓reduceIte]
      have hlo : xIn.1.lower Q.aSlack = (Q.slackLoDℓ : ℤ) * Q.scaleDℓ := by
        change (Q.qolBounds h Q.aSlack).1 = _; rw [h.bounds_aSlack]
      have hhi : xIn.1.upper Q.aSlack = (Q.slackHiDℓ : ℤ) * Q.scaleDℓ := by
        change (Q.qolBounds h Q.aSlack).2.2 = _; rw [h.bounds_aSlack]
      rw [hlo, hhi]; dsimp only [xIn, gDen, toSqOverLinInput]
      rw [h.val_scaledDℓ, h.val_scaledDℓ, hev.2.2.2.2.2.1]
      have h1 : (Q.slackLoDℓ : ℝ) / Q.Dℓ = Q.ε₀Real / 8 := by
        unfold slackLoDℓ Dℓ ε₀Real; push_cast
        field_simp [hn_pos.ne', hεD_pos.ne', hUc_pos.ne', hhc_pos.ne']; ring
      have h2 : (Q.slackHiDℓ : ℝ) / Q.Dℓ = 1 + Q.ε₀Real / 8 := by
        unfold slackHiDℓ slackLoDℓ Dℓ ε₀Real; push_cast
        field_simp [hn_pos.ne', hεD_pos.ne', hUc_pos.ne', hhc_pos.ne']; ring
      have hS_nn : 0 ≤ ∑ v : Fin Q.n, d' v := Finset.sum_nonneg fun v _ => hxd'.d_nonneg v
      have hS_le : ∑ v : Fin Q.n, d' v ≤ 1 := hxd'.d_sum_le
      rw [h1, h2]; constructor <;> nlinarith
    · dsimp only [qolMEquiv, Equiv.coe_fn_mk]
      simp only [if_neg (by decide : ¬ (2 : ℕ) = 0), if_neg (by decide : ¬ (2 : ℕ) = 1)]
      have hlo : xIn.1.lower Q.aRet = (Q.retLoDℓ : ℤ) * Q.scaleDℓ := by
        change (Q.qolBounds h Q.aRet).1 = _; rw [h.bounds_aRet]
      have hhi : xIn.1.upper Q.aRet = (Q.retHiDℓ : ℤ) * Q.scaleDℓ := by
        change (Q.qolBounds h Q.aRet).2.2 = _; rw [h.bounds_aRet]
      rw [hlo, hhi]; dsimp only [xIn, gDen, toSqOverLinInput]
      rw [h.val_scaledDℓ, h.val_scaledDℓ, hev.2.2.2.2.2.2.1]
      have h1 : (Q.retLoDℓ : ℝ) / Q.Dℓ = 1 + Q.ε₀Real / 8 := by
        unfold retLoDℓ Dℓ ε₀Real; push_cast
        field_simp [hn_pos.ne', hεD_pos.ne', hUc_pos.ne', hhc_pos.ne']; ring
      have h2 : (Q.retHiDℓ : ℝ) / Q.Dℓ = 1 + Q.ε₀Real / 4 := by
        unfold retHiDℓ Dℓ ε₀Real; push_cast
        field_simp [hn_pos.ne', hεD_pos.ne', hUc_pos.ne', hhc_pos.ne']; ring
      rw [h1, h2]; constructor <;> linarith
  · dsimp only [qolMEquiv, Equiv.coe_fn_mk]
    let v := Q.actVert i
    have hlo : xIn.1.lower (Q.aGate i) = (Q.gateLoDℓ v : ℤ) * Q.scaleDℓ := by
      change (Q.qolBounds h (Q.aGate i)).1 = _; rw [h.bounds_aGate]
    have hhi : xIn.1.upper (Q.aGate i) = (Q.gateHiDℓ v : ℤ) * Q.scaleDℓ := by
      change (Q.qolBounds h (Q.aGate i)).2.2 = _; rw [h.bounds_aGate]
    rw [hlo, hhi]; dsimp only [xIn, gDen, toSqOverLinInput]
    rw [h.val_scaledDℓ, h.val_scaledDℓ, hev.2.2.2.2.2.2.2 i]
    have hloR : (Q.gateLoDℓ v : ℝ) / Q.Dℓ =
        (Q.ε₀Real / 8) * ((Q.hCircOut v : ℝ) / ((Q.U_c : ℝ) * ((Q.hCircSum : ℝ) + 1))) := by
      unfold gateLoDℓ Dℓ ε₀Real; push_cast
      field_simp [hn_pos.ne', hεD_pos.ne', hUc_pos.ne', hhc_pos.ne']; ring
    have hhiR : (Q.gateHiDℓ v : ℝ) / Q.Dℓ =
        (1 + Q.ε₀Real / 8) * ((Q.cVFinNum v : ℝ) / Q.U_c) := by
      unfold gateHiDℓ Dℓ ε₀Real; push_cast
      field_simp [hn_pos.ne', hεD_pos.ne', hUc_pos.ne', hhc_pos.ne']; ring
    have hbase_le : (Q.hCircOut v : ℝ) / ((Q.U_c : ℝ) * ((Q.hCircSum : ℝ) + 1)) ≤
        (Q.cVFinNum v : ℝ) / Q.U_c := by
      have hhc_le : (Q.hCircOut v : ℝ) ≤ (Q.hCircSum : ℝ) + 1 := by
        have := h.hCircOut_le_sum v
        exact_mod_cast (show Q.hCircOut v ≤ Q.hCircSum + 1 by omega)
      have hcf_ge1 : (1 : ℝ) ≤ Q.cVFinNum v := by
        have : 1 ≤ Q.cVFinNum v := by
          unfold cVFinNum cInfNum; split_ifs with h0
          · nlinarith
          · exact Nat.pos_of_ne_zero h0
        exact_mod_cast this
      rw [div_le_div_iff₀ (by positivity) hUc_pos]
      have h1 : (Q.hCircOut v : ℝ) * Q.U_c ≤ ((Q.hCircSum : ℝ) + 1) * Q.U_c :=
        mul_le_mul_of_nonneg_right hhc_le hUc_pos.le
      have h2 : (1 : ℝ) * (Q.U_c * ((Q.hCircSum : ℝ) + 1)) ≤
          (Q.cVFinNum v : ℝ) * (Q.U_c * ((Q.hCircSum : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hcf_ge1 (mul_pos hUc_pos hhc_pos).le
      linarith
    have hin_nn : 0 ≤ Q.digraph.inFlow x' v :=
      Finset.sum_nonneg fun e _ => hxd'.circ.nonneg e
    have hin_le : Q.digraph.inFlow x' v ≤ (Q.cVFinNum v : ℝ) / Q.U_c := hfinCap.2 v
    rw [hloR, hhiR]
    constructor
    · nlinarith [mul_nonneg h1mθ_pos.le hin_nn]
    · have hcvx : (1 - Q.ε₀Real / 8) * Q.digraph.inFlow x' v +
          (Q.ε₀Real / 8) * ((Q.hCircOut v : ℝ) / ((Q.U_c : ℝ) * ((Q.hCircSum : ℝ) + 1))) ≤
          (Q.cVFinNum v : ℝ) / Q.U_c := by nlinarith
      have hcf_nn : 0 ≤ (Q.cVFinNum v : ℝ) / Q.U_c := by positivity
      nlinarith

/-- Helper 2 for `dual_qol_bound`: `liftToGSub` is a circulation (`inflow = 0`). -/
private theorem Valid.liftToGSub_circ {Q : QOLOracleData} (h : Q.Valid)
    {x' : Fin Q.m → ℝ} {d' : Fin Q.n → ℝ}
    (hxd' : IsInDomainD Q.digraph (Q.capacities h) x' d') :
    let xIn := Q.toSqOverLinInput h
    let gDen := Q.liftToGSub h x' d'
    ∀ w : Fin Q.qolN,
      xIn.1.graph.inflow (fun a => if ∃ b : Fin Q.qolK, a = Q.aNum b then (0 : ℝ) else gDen a) w = 0 := by
  intro xIn gDen
  have hev := h.liftToGSub_eval x' d'
  have hn_pos : (0 : ℝ) < Q.n := by exact_mod_cast (show 0 < Q.n by have := h.n_ge2; omega)
  have hgDen_eq_mask : (fun a => if ∃ b : Fin Q.qolK, a = Q.aNum b then (0 : ℝ) else gDen a) = gDen := by
    funext a; split_ifs with hex
    · obtain ⟨b, rfl⟩ := hex; exact (hev.1 b).symm
    · rfl
  erw [hgDen_eq_mask]
  intro w
  change (Q.toSqOverLinData h).toNetData.graph.inflow (Q.liftToGSub h x' d') w = 0
  rcases h.vertex_cases w with ⟨j, v, hw⟩ | ⟨j, hw⟩ | hw | hw | hw | hw |
      ⟨i, hw⟩ | ⟨i, hw⟩ | ⟨s, hs, hw⟩ | ⟨idx, s, hs, hw⟩ | ⟨v, s, hs, hw⟩
  · have hw' : w = ⟨Q.vH j.val v.val, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']; erw [h.inflow_vH]; simp [hev.1]
  · have hw' : w = ⟨Q.rH j.val, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']; erw [h.inflow_rH]; simp [hev.1]
  · have hw' : w = ⟨Q.vS0, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']; erw [h.inflow_vS0]; rw [hev.2.2.2.2.1, hev.2.1]; ring
  · have hw' : w = ⟨Q.vT0, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']; erw [h.inflow_vT0]; rw [hev.2.2.2.2.1, hev.2.1]; ring
  · have hw' : w = ⟨Q.vSd, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']; erw [h.inflow_vSd]; rw [hev.2.2.2.2.2.2.1, hev.2.2.2.2.2.1]
    simp_rw [hev.2.2.2.1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  · have hw' : w = ⟨Q.vTd, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']; erw [h.inflow_vTd]; rw [hev.2.2.2.2.2.2.1, hev.2.2.2.2.2.1]
    simp_rw [hev.2.2.2.1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  · have hw' : w = ⟨Q.vGateIn i.val, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']; erw [h.inflow_vGateIn]; rw [hev.2.2.2.2.2.2.2 i]
    simp_rw [hev.2.2.1]
    have hsplit : (∑ idx : Fin Q.mIn,
        if Q.head (Q.actEdge idx) = Q.actVert i then
          (1 - Q.ε₀Real / 8) * x' (Q.actEdge idx) +
            Q.ε₀Real / 8 * ((Q.hCirc (Q.actEdge idx) : ℝ) / ((Q.U_c : ℝ) * ((Q.hCircSum : ℝ) + 1)))
        else 0) =
        (1 - Q.ε₀Real / 8) * (∑ idx : Fin Q.mIn,
          if Q.head (Q.actEdge idx) = Q.actVert i then x' (Q.actEdge idx) else 0) +
        (Q.ε₀Real / 8) * ((∑ idx : Fin Q.mIn,
          if Q.head (Q.actEdge idx) = Q.actVert i then (Q.hCirc (Q.actEdge idx) : ℝ) else 0) /
          ((Q.U_c : ℝ) * ((Q.hCircSum : ℝ) + 1))) := by
      rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => by split_ifs <;> ring
    rw [hsplit]
    have hx_sum : (∑ idx : Fin Q.mIn,
        if Q.head (Q.actEdge idx) = Q.actVert i then x' (Q.actEdge idx) else 0) =
        Q.digraph.inFlow x' (Q.actVert i) := by
      unfold Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.inFlow
        Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.inArcs digraph
      dsimp only; rw [Finset.sum_filter]
      have himg := Finset.sum_image
        (f := fun e : Fin Q.m => if Q.head e = Q.actVert i then x' e else 0)
        (g := Q.actEdge) (s := Finset.univ) (fun a _ b _ he => h.actEdge_inj he)
      rw [← himg]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ hnot
      by_cases hhe : Q.head e = Q.actVert i
      · rw [if_pos hhe]
        apply h.circ_interSCC_zero hxd'.circ
        intro heq; obtain ⟨idx, hidx⟩ := h.actEdge_surj e heq
        exact hnot (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩)
      · exact if_neg hhe
    have hhc_sum : (∑ idx : Fin Q.mIn,
        if Q.head (Q.actEdge idx) = Q.actVert i then (Q.hCirc (Q.actEdge idx) : ℝ) else 0) =
        (Q.hCircOut (Q.actVert i) : ℝ) := by
      have hnat : (∑ idx : Fin Q.mIn,
          if Q.head (Q.actEdge idx) = Q.actVert i then Q.hCirc (Q.actEdge idx) else 0) =
          Q.hCircOut (Q.actVert i) := by
        rw [← h.hCirc_bal (Q.actVert i)]; unfold hCircIn; rw [Finset.sum_filter]
        have himg := Finset.sum_image
          (f := fun e : Fin Q.m => if Q.head e = Q.actVert i then Q.hCirc e else 0)
          (g := Q.actEdge) (s := Finset.univ) (fun a _ b _ he => h.actEdge_inj he)
        rw [← himg]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ hnot
        by_cases hhe : Q.head e = Q.actVert i
        · rw [if_pos hhe]
          apply h.hCirc_zero
          intro heq; obtain ⟨idx, hidx⟩ := h.actEdge_surj e heq
          exact hnot (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩)
        · exact if_neg hhe
      rw [← hnat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun idx _ => by split_ifs <;> simp
    rw [hx_sum, hhc_sum, sub_self]
  · have hw' : w = ⟨Q.vGateOut i.val, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']; erw [h.inflow_vGateOut]; rw [hev.2.2.2.2.2.2.2 i]
    simp_rw [hev.2.2.1]
    have hsplit : (∑ idx : Fin Q.mIn,
        if Q.tail (Q.actEdge idx) = Q.actVert i then
          (1 - Q.ε₀Real / 8) * x' (Q.actEdge idx) +
            Q.ε₀Real / 8 * ((Q.hCirc (Q.actEdge idx) : ℝ) / ((Q.U_c : ℝ) * ((Q.hCircSum : ℝ) + 1)))
        else 0) =
        (1 - Q.ε₀Real / 8) * (∑ idx : Fin Q.mIn,
          if Q.tail (Q.actEdge idx) = Q.actVert i then x' (Q.actEdge idx) else 0) +
        (Q.ε₀Real / 8) * ((∑ idx : Fin Q.mIn,
          if Q.tail (Q.actEdge idx) = Q.actVert i then (Q.hCirc (Q.actEdge idx) : ℝ) else 0) /
          ((Q.U_c : ℝ) * ((Q.hCircSum : ℝ) + 1))) := by
      rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => by split_ifs <;> ring
    rw [hsplit]
    have hx_sum : (∑ idx : Fin Q.mIn,
        if Q.tail (Q.actEdge idx) = Q.actVert i then x' (Q.actEdge idx) else 0) =
        Q.digraph.inFlow x' (Q.actVert i) := by
      rw [hxd'.circ.balanced (Q.actVert i)]
      unfold Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outFlow
        Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outArcs digraph
      dsimp only; rw [Finset.sum_filter]
      have himg := Finset.sum_image
        (f := fun e : Fin Q.m => if Q.tail e = Q.actVert i then x' e else 0)
        (g := Q.actEdge) (s := Finset.univ) (fun a _ b _ he => h.actEdge_inj he)
      rw [← himg]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ hnot
      by_cases hte : Q.tail e = Q.actVert i
      · rw [if_pos hte]
        apply h.circ_interSCC_zero hxd'.circ
        intro heq; obtain ⟨idx, hidx⟩ := h.actEdge_surj e heq
        exact hnot (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩)
      · exact if_neg hte
    have hhc_sum : (∑ idx : Fin Q.mIn,
        if Q.tail (Q.actEdge idx) = Q.actVert i then (Q.hCirc (Q.actEdge idx) : ℝ) else 0) =
        (Q.hCircOut (Q.actVert i) : ℝ) := by
      have hnat : (∑ idx : Fin Q.mIn,
          if Q.tail (Q.actEdge idx) = Q.actVert i then Q.hCirc (Q.actEdge idx) else 0) =
          Q.hCircOut (Q.actVert i) := by
        unfold hCircOut; rw [Finset.sum_filter]
        have himg := Finset.sum_image
          (f := fun e : Fin Q.m => if Q.tail e = Q.actVert i then Q.hCirc e else 0)
          (g := Q.actEdge) (s := Finset.univ) (fun a _ b _ he => h.actEdge_inj he)
        rw [← himg]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ hnot
        by_cases hte : Q.tail e = Q.actVert i
        · rw [if_pos hte]
          apply h.hCirc_zero
          intro heq; obtain ⟨idx, hidx⟩ := h.actEdge_surj e heq
          exact hnot (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩)
        · exact if_neg hte
      rw [← hnat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun idx _ => by split_ifs <;> simp
    rw [hx_sum, hhc_sum, sub_self]
  · have hw' : w = ⟨Q.vFixInt s, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']; erw [h.inflow_vFixInt _ s hs]; rw [hev.2.1, hev.2.1, sub_self]
  · have hw' : w = ⟨Q.vEdgeInt idx.val s, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']; erw [h.inflow_vEdgeInt _ idx s hs]; rw [hev.2.2.1, hev.2.2.1, sub_self]
  · have hw' : w = ⟨Q.vDInt v.val s, hw ▸ w.isLt⟩ := Fin.ext hw
    rw [hw']; erw [h.inflow_vDInt _ v s hs]; rw [hev.2.2.2.1, hev.2.2.2.1, sub_self]

/-- Helper 3 for `dual_qol_bound`: routing reference `startFlow |_ H` balances all demands. -/
private theorem Valid.fstar_bal {Q : QOLOracleData} (h : Q.Valid) :
    let xIn := Q.toSqOverLinInput h
    let fstar : Fin Q.qolK → ℝ := fun b => xIn.1.toNetData.startFlow (Q.aNum b)
    ∀ w : Fin Q.qolN,
      xIn.1.graph.inflow
        (fun a => if ha : ∃ b : Fin Q.qolK, a = Q.aNum b then fstar ha.choose else 0) w =
        xIn.1.val (xIn.1.demand w) := by
  intro xIn fstar
  let g_star : Fin Q.qolM → ℝ :=
    fun a => if ha : ∃ b : Fin Q.qolK, a = Q.aNum b then fstar ha.choose else 0
  have hgs_num : ∀ b : Fin Q.qolK, g_star (Q.aNum b) = xIn.1.toNetData.startFlow (Q.aNum b) := by
    intro b; dsimp only [g_star]; rw [dif_pos ⟨b, rfl⟩]
    have hs := (⟨b, rfl⟩ : ∃ b', Q.aNum b = Q.aNum b').choose_spec
    have hch : (⟨b, rfl⟩ : ∃ b', Q.aNum b = Q.aNum b').choose = b :=
      Fin.ext (by have := congrArg Fin.val hs; unfold aNum at this; dsimp only at this; exact this.symm)
    rw [hch]
  have hgs_Gsub : ∀ a : Fin Q.qolM, Q.qolK ≤ a.val → g_star a = 0 := by
    intro a ha; dsimp only [g_star]; rw [dif_neg]
    rintro ⟨b, rfl⟩; unfold aNum at ha; dsimp only at ha; omega
  have hst_bal : ∀ w : Fin Q.qolN,
      (Q.toSqOverLinData h).toNetData.graph.inflow (Q.toSqOverLinData h).toNetData.startFlow w =
        (Q.toSqOverLinData h).toNetData.val ((Q.toSqOverLinData h).demand w) := by
    intro w
    have hbalZ := h.qolStart_balance w
    have hcast : (((Q.toSqOverLinData h).toNetData.graph.inflow
        (Q.toSqOverLinData h).start w : ℤ) : ℝ) = ((Q.toSqOverLinData h).demand w : ℝ) := by
      exact_mod_cast hbalZ
    unfold NetData.startFlow BlockFlow.Digraph.inflow at hcast ⊢
    unfold NetData.val
    rw [← hcast]; push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [sub_div]; split_ifs <;> simp
  intro w
  change (Q.toSqOverLinData h).toNetData.graph.inflow g_star w =
    (Q.toSqOverLinData h).toNetData.val ((Q.toSqOverLinData h).demand w)
  by_cases hwH : w.val < Q.nVertsH
  · rw [← hst_bal w]
    unfold BlockFlow.Digraph.inflow
    have hEqHead : ∀ a : Fin Q.qolM,
        (Q.toSqOverLinData h).toNetData.graph.head a = w →
          g_star a = (Q.toSqOverLinData h).toNetData.startFlow a := fun a ha => by
      by_cases hlt : a.val < Q.qolK
      · have heq : a = Q.aNum ⟨a.val, hlt⟩ := Fin.ext rfl
        rw [heq]; exact hgs_num _
      · have hge := h.endpoints_Gsub_ge a (by omega)
        have hval := congrArg Fin.val ha
        change (Q.qolArcEndpoints h a).2.val = w.val at hval
        omega
    have hEqTail : ∀ a : Fin Q.qolM,
        (Q.toSqOverLinData h).toNetData.graph.tail a = w →
          g_star a = (Q.toSqOverLinData h).toNetData.startFlow a := fun a ha => by
      by_cases hlt : a.val < Q.qolK
      · have heq : a = Q.aNum ⟨a.val, hlt⟩ := Fin.ext rfl
        rw [heq]; exact hgs_num _
      · have hge := h.endpoints_Gsub_ge a (by omega)
        have hval := congrArg Fin.val ha
        change (Q.qolArcEndpoints h a).1.val = w.val at hval
        omega
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hh : (Q.toSqOverLinData h).toNetData.graph.head a = w
    · rw [if_pos hh, if_pos hh, hEqHead a hh]
    · rw [if_neg hh, if_neg hh]
      by_cases ht : (Q.toSqOverLinData h).toNetData.graph.tail a = w
      · rw [if_pos ht, if_pos ht, hEqTail a ht]
      · rw [if_neg ht, if_neg ht]
  · have hdem : (Q.toSqOverLinData h).toNetData.val ((Q.toSqOverLinData h).demand w) = 0 := by
      change (Q.toSqOverLinData h).toNetData.val (Q.qolDemand h w) = 0
      rw [h.qolDemand_Gsub w (by omega)]; simp [NetData.val]
    rw [hdem]
    rcases h.vertex_cases w with ⟨j, v, hw⟩ | ⟨j, hw⟩ | hw | hw | hw | hw |
        ⟨i, hw⟩ | ⟨i, hw⟩ | ⟨s, hs, hw⟩ | ⟨idx, s, hs, hw⟩ | ⟨v, s, hs, hw⟩
    · exfalso
      have h1 := mul_add_lt_mul j.isLt (show v.val < Q.n + 1 by omega)
      unfold vH at hw; unfold nVertsH at hwH; omega
    · exfalso
      have h1 := mul_add_lt_mul j.isLt (show Q.n < Q.n + 1 by omega)
      unfold rH at hw; unfold nVertsH at hwH; omega
    · have hw' : w = ⟨Q.vS0, hw ▸ w.isLt⟩ := Fin.ext hw
      rw [hw']; erw [h.inflow_vS0]
      rw [hgs_Gsub _ (by unfold aFixRet; dsimp only; omega),
        hgs_Gsub _ (by unfold aFixSeg; dsimp only; omega)]; ring
    · have hw' : w = ⟨Q.vT0, hw ▸ w.isLt⟩ := Fin.ext hw
      rw [hw']; erw [h.inflow_vT0]
      rw [hgs_Gsub _ (by unfold aFixSeg; dsimp only; omega),
        hgs_Gsub _ (by unfold aFixRet; dsimp only; omega)]; ring
    · have hw' : w = ⟨Q.vSd, hw ▸ w.isLt⟩ := Fin.ext hw
      rw [hw']; erw [h.inflow_vSd]
      rw [hgs_Gsub _ (by unfold aRet; dsimp only; omega),
        hgs_Gsub _ (by unfold aSlack; dsimp only; omega),
        Finset.sum_eq_zero fun _ _ => hgs_Gsub _ (by unfold aDSeg; dsimp only; omega)]; ring
    · have hw' : w = ⟨Q.vTd, hw ▸ w.isLt⟩ := Fin.ext hw
      rw [hw']; erw [h.inflow_vTd]
      rw [hgs_Gsub _ (by unfold aSlack; dsimp only; omega),
        hgs_Gsub _ (by unfold aRet; dsimp only; omega),
        Finset.sum_eq_zero fun _ _ => hgs_Gsub _ (by unfold aDSeg; dsimp only; omega)]; ring
    · have hw' : w = ⟨Q.vGateIn i.val, hw ▸ w.isLt⟩ := Fin.ext hw
      rw [hw']; erw [h.inflow_vGateIn]
      rw [hgs_Gsub _ (by unfold aGate; dsimp only; omega),
        Finset.sum_eq_zero fun _ _ => by
          split_ifs
          · exact hgs_Gsub _ (by unfold aEdgeSeg; dsimp only; omega)
          · rfl]; ring
    · have hw' : w = ⟨Q.vGateOut i.val, hw ▸ w.isLt⟩ := Fin.ext hw
      rw [hw']; erw [h.inflow_vGateOut]
      rw [hgs_Gsub _ (by unfold aGate; dsimp only; omega),
        Finset.sum_eq_zero fun _ _ => by
          split_ifs
          · exact hgs_Gsub _ (by unfold aEdgeSeg; dsimp only; omega)
          · rfl]; ring
    · have hw' : w = ⟨Q.vFixInt s, hw ▸ w.isLt⟩ := Fin.ext hw
      rw [hw']; erw [h.inflow_vFixInt _ s hs]
      rw [hgs_Gsub _ (by unfold aFixSeg; dsimp only; omega),
        hgs_Gsub _ (by unfold aFixSeg; dsimp only; omega)]; ring
    · have hw' : w = ⟨Q.vEdgeInt idx.val s, hw ▸ w.isLt⟩ := Fin.ext hw
      rw [hw']; erw [h.inflow_vEdgeInt _ idx s hs]
      rw [hgs_Gsub _ (by unfold aEdgeSeg; dsimp only; omega),
        hgs_Gsub _ (by unfold aEdgeSeg; dsimp only; omega)]; ring
    · have hw' : w = ⟨Q.vDInt v.val s, hw ▸ w.isLt⟩ := Fin.ext hw
      rw [hw']; erw [h.inflow_vDInt _ v s hs]
      rw [hgs_Gsub _ (by unfold aDSeg; dsimp only; omega),
        hgs_Gsub _ (by unfold aDSeg; dsimp only; omega)]; ring

/-- Helper 4 for `dual_qol_bound`: box upper bound `boxM` is large enough for non-binding QOL dual. -/
private theorem Valid.fstar_M_large {Q : QOLOracleData} (h : Q.Valid)
    {x' : Fin Q.m → ℝ} {d' : Fin Q.n → ℝ}
    (hxd' : IsInDomainD Q.digraph (Q.capacities h) x' d') :
    let xIn := Q.toSqOverLinInput h
    let gDen := Q.liftToGSub h x' d'
    let fstar : Fin Q.qolK → ℝ := fun b => xIn.1.toNetData.startFlow (Q.aNum b)
    (∀ b : Fin Q.qolK, (xIn.1.coeff (Q.aNum b) : ℝ) / xIn.1.U = 1) ∧
    (∀ b : Fin Q.qolK, 0 ≤ fstar b ∧ fstar b ≤ xIn.1.val (xIn.1.upper (Q.aNum b)) / 4) ∧
    (∀ b : Fin Q.qolK,
      let a : Fin Q.qolK → ℝ := fun B' => (xIn.1.coeff (Q.aNum B') : ℝ) / xIn.1.U
      let D : Fin Q.qolK → ℝ := fun B' =>
        xIn.1.load gDen (xIn.1.denGroup B') + (xIn.1.offset B' : ℝ) / xIn.1.U
      let K_0 : ℝ := ∑ B' : Fin Q.qolK, (a B' * fstar B') ^ 2 / D B'
      2 * (K_0 + 1) * D b ≤ (a b) ^ 2 * (xIn.1.val (xIn.1.upper (Q.aNum b))) ^ 2) := by
  intro xIn gDen fstar
  have hden_bounds := h.liftToGSub_bounds hxd'
  have hM_val : ∀ b : Fin Q.qolK, xIn.1.val (xIn.1.upper (Q.aNum b)) = (Q.boxM : ℝ) := fun b => by
    have hu : xIn.1.upper (Q.aNum b) = (Q.boxM : ℤ) * Q.qolU := by
      unfold xIn toSqOverLinInput toSqOverLinData qolBounds aNum; dsimp only
      rw [dif_pos b.isLt]; split_ifs <;> rfl
    rw [hu]; unfold NetData.val; dsimp only [xIn, toSqOverLinInput, toSqOverLinData]
    have hU : (Q.qolU : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.qolU_pos
    push_cast; field_simp [hU]
  have ha_val : ∀ b : Fin Q.qolK, (xIn.1.coeff (Q.aNum b) : ℝ) / xIn.1.U = 1 := fun b => by
    have hc : xIn.1.coeff (Q.aNum b) = Q.qolU := by
      unfold xIn toSqOverLinInput toSqOverLinData aNum; dsimp only; rw [dif_pos b.isLt]
    rw [hc]; exact div_self (by exact_mod_cast Nat.ne_of_gt h.qolU_pos)
  have hfstar_bounds : ∀ b : Fin Q.qolK,
      0 ≤ fstar b ∧ fstar b ≤ xIn.1.val (xIn.1.upper (Q.aNum b)) / 4 := fun b => by
    rw [hM_val b]
    have hst := h.startFlow_num_le b
    have h4 : (4 * (1 + Q.fMaxNum) : ℝ) ≤ Q.boxM :=
      by exact_mod_cast (le_max_left _ _ : 4 * (1 + Q.fMaxNum) ≤ Q.boxM)
    dsimp only [fstar, xIn, toSqOverLinInput]
    exact ⟨hst.1, by linarith⟩
  refine ⟨ha_val, hfstar_bounds, fun b => ?_⟩
  intro a D K_0
  have hDw_pos : (0 : ℝ) < Q.Dw := by exact_mod_cast h.Dw_pos
  have hDℓ_pos : (0 : ℝ) < Q.Dℓ := by exact_mod_cast h.Dℓ_pos
  have hD_bounds : ∀ b' : Fin Q.qolK,
      (1 : ℝ) / (Q.Dw * Q.Dℓ) ≤ D b' ∧ D b' ≤ (Q.DMax : ℝ) := fun b' => by
    let aDen : Fin Q.qolM := ⟨Q.qolK + b'.val, by unfold qolM; omega⟩
    have hDeq : D b' = 2 * Q.blockWeight h b' * gDen aDen := h.den_expr_eq gDen b'
    rw [hDeq]
    have hnot : ∀ b'' : Fin Q.qolK, aDen ≠ Q.aNum b'' := by
      intro b'' he; have := congrArg Fin.val he; unfold aNum at this; dsimp only [aDen] at this; omega
    have hgb := hden_bounds aDen hnot
    have hw_lo : (1 : ℝ) / Q.Dw ≤ 2 * Q.blockWeight h b' := by
      rw [← h.twoWDwAt_eq b']
      exact div_le_div_of_nonneg_right (by exact_mod_cast h.twoWDwAt_pos b') hDw_pos.le
    have hw_hi : 2 * Q.blockWeight h b' ≤ (Q.wMax : ℝ) := by
      rw [← h.twoWDwAt_eq b', div_le_iff₀ hDw_pos]
      exact_mod_cast h.twoWDwAt_le b'
    have hlo_eq : xIn.1.lower aDen = (Q.blockLoDℓ h b' : ℤ) * Q.scaleDℓ := h.lower_denArc b'
    have hg_lo : (1 : ℝ) / Q.Dℓ ≤ gDen aDen := by
      have h1 := hgb.1; rw [hlo_eq] at h1; erw [h.val_scaledDℓ] at h1
      exact (div_le_div_of_nonneg_right (by exact_mod_cast h.blockLoDℓ_pos b') hDℓ_pos.le).trans h1
    have hg_hi : gDen aDen ≤ (2 * Q.cInfNum + 2 : ℝ) := by
      have h2 := hgb.2
      have hu_le : xIn.1.val (xIn.1.upper aDen) ≤ (2 * Q.cInfNum + 2 : ℝ) := by
        have hhiDℓ : xIn.1.upper aDen ≤ ((2 * Q.cInfNum + 2) * Q.Dℓ : ℤ) * Q.scaleDℓ := by
          unfold xIn toSqOverLinInput toSqOverLinData qolBounds; dsimp only [aDen]
          rw [dif_neg (by omega), dif_pos (by omega)]
          have hsc_nn : (0 : ℤ) ≤ Q.scaleDℓ := by positivity
          by_cases hb1 : b'.val < Q.nPiArcs
          · rw [dif_pos (by omega)]
            have : Q.fixHiDℓ ≤ (2 * Q.cInfNum + 2) * Q.Dℓ := by
              unfold fixHiDℓ Dℓ
              have hε : 4 * Q.ε₀Num ≤ 16 * Q.ε₀Den := by have := h.ε₀_le; omega
              have h1 : 4 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) ≤
                  16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) := by
                calc 4 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1)
                    = (4 * Q.ε₀Num) * (Q.n * Q.U_c * (Q.hCircSum + 1)) := by ring
                  _ ≤ (16 * Q.ε₀Den) * (Q.n * Q.U_c * (Q.hCircSum + 1)) :=
                      Nat.mul_le_mul_right _ hε
                  _ = 16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) := by ring
              have h2 : 16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) +
                  4 * Q.n * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) ≤
                  2 * (16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)) := by omega
              exact h2.trans (Nat.mul_le_mul_right _ (by omega))
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hsc_nn
          · rw [dif_neg (by omega)]
            by_cases hb2 : b'.val < Q.nPiArcs + Q.nEdgeArcs
            · rw [dif_pos (by omega)]; dsimp only
              have hm0 : 0 < Q.mIn := by
                unfold nEdgeArcs at hb2; by_contra hc; push Not at hc
                have : Q.mIn = 0 := by omega
                rw [this] at hb2; omega
              let idx : Fin Q.mIn :=
                ⟨((Q.qolK + b'.val - Q.qolK - Q.nPiArcs) / 2) % Q.mIn, Nat.mod_lt _ hm0⟩
              have hcf : Q.cEFinNum (Q.actEdge idx) ≤ Q.cInfNum := by
                unfold cEFinNum cInfNum; split_ifs
                · exact le_rfl
                · have : Q.cENum (Q.actEdge idx) ≤ Q.cMax :=
                    le_trans (Finset.le_sup (f := Q.cENum) (Finset.mem_univ _)) (le_max_right _ _)
                  nlinarith
              have : Q.edgeHiDℓ (Q.actEdge idx) ≤ (2 * Q.cInfNum + 2) * Q.Dℓ := by
                unfold edgeHiDℓ Dℓ
                have hc : 2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num) ≤ 2 * (16 * Q.n * Q.ε₀Den * Q.U_c) := by
                  have h1 : 8 * Q.ε₀Den + Q.ε₀Num ≤ 16 * Q.ε₀Den := by have := h.ε₀_le; omega
                  have h2 : 16 * Q.ε₀Den ≤ 16 * Q.ε₀Den * Q.U_c :=
                    Nat.le_mul_of_pos_right _ h.U_c_pos
                  calc 2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num)
                      ≤ 2 * Q.n * (16 * Q.ε₀Den * Q.U_c) := Nat.mul_le_mul_left _ (h1.trans h2)
                    _ = 2 * (16 * Q.n * Q.ε₀Den * Q.U_c) := by ring
                calc 2 * Q.n * (8 * Q.ε₀Den + Q.ε₀Num) * (Q.hCircSum + 1) * Q.cEFinNum (Q.actEdge idx)
                    ≤ (2 * (16 * Q.n * Q.ε₀Den * Q.U_c)) * (Q.hCircSum + 1) * Q.cInfNum :=
                      Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) hcf
                  _ = (2 * Q.cInfNum) * (16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)) := by ring
                  _ ≤ (2 * Q.cInfNum + 2) * (16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)) :=
                      Nat.mul_le_mul_right _ (by omega)
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hsc_nn
            · rw [dif_neg (by omega)]
              have : Q.dArcHiDℓ ≤ (2 * Q.cInfNum + 2) * Q.Dℓ := by
                unfold dArcHiDℓ dArcLoDℓ Dℓ
                have hε : 2 * Q.ε₀Num ≤ 16 * Q.ε₀Den := by have := h.ε₀_le; omega
                have hn1 : 1 ≤ Q.n := by have := h.n_ge2; omega
                have h1 : 2 * Q.ε₀Num ≤ 16 * Q.n * Q.ε₀Den := by
                  calc 2 * Q.ε₀Num ≤ 16 * Q.ε₀Den := hε
                    _ = 16 * 1 * Q.ε₀Den := by ring
                    _ ≤ 16 * Q.n * Q.ε₀Den := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hn1)
                have h2 : 2 * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) ≤
                    16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
                have h3 : 16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1) +
                    2 * Q.ε₀Num * Q.U_c * (Q.hCircSum + 1) ≤
                    2 * (16 * Q.n * Q.ε₀Den * Q.U_c * (Q.hCircSum + 1)) := by omega
                exact h3.trans (Nat.mul_le_mul_right _ (by omega))
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hsc_nn
        have hval_le : xIn.1.val (xIn.1.upper aDen) ≤
            xIn.1.val (((2 * Q.cInfNum + 2) * Q.Dℓ : ℕ) * (Q.scaleDℓ : ℤ)) := by
          unfold NetData.val
          exact div_le_div_of_nonneg_right (by exact_mod_cast hhiDℓ) (by positivity)
        erw [h.val_scaledDℓ] at hval_le
        have hsimp : (((2 * Q.cInfNum + 2) * Q.Dℓ : ℕ) : ℝ) / Q.Dℓ = (2 * Q.cInfNum + 2 : ℝ) := by
          push_cast; field_simp [hDℓ_pos.ne']
        rwa [hsimp] at hval_le
      exact h2.trans hu_le
    constructor
    · have hprod := mul_le_mul hw_lo hg_lo (by positivity) (by have := h.blockWeight_pos b'; linarith)
      have : (1 : ℝ) / Q.Dw * ((1 : ℝ) / Q.Dℓ) = (1 : ℝ) / (Q.Dw * Q.Dℓ) := by ring
      rwa [this] at hprod
    · have hprod := mul_le_mul hw_hi hg_hi (le_trans (by positivity) hg_lo) (by positivity)
      have hDMax : (Q.wMax : ℝ) * (2 * Q.cInfNum + 2 : ℝ) ≤ (Q.DMax : ℝ) := by
        unfold DMax; push_cast; nlinarith
      exact hprod.trans hDMax
  have hK0_le : K_0 ≤ (Q.K0Bound : ℝ) := by
    calc K_0 = ∑ b' : Fin Q.qolK, (a b' * fstar b') ^ 2 / D b' := rfl
      _ ≤ ∑ _b' : Fin Q.qolK, ((1 + Q.fMaxNum : ℝ) ^ 2 * Q.Dw * Q.Dℓ) := by
          refine Finset.sum_le_sum fun b' _ => ?_
          dsimp only [a]; rw [ha_val b', one_mul]
          have hst := h.startFlow_num_le b'
          have hsq : (fstar b') ^ 2 ≤ (1 + Q.fMaxNum : ℝ) ^ 2 := by
            dsimp only [fstar, xIn, toSqOverLinInput]; nlinarith [hst.1, hst.2]
          have hDlo := (hD_bounds b').1
          have hDpos : 0 < D b' := lt_of_lt_of_le (by positivity) hDlo
          rw [div_le_iff₀ hDpos]
          calc (fstar b') ^ 2 ≤ (1 + Q.fMaxNum : ℝ) ^ 2 := hsq
            _ = ((1 + Q.fMaxNum : ℝ) ^ 2 * Q.Dw * Q.Dℓ) * ((1 : ℝ) / (Q.Dw * Q.Dℓ)) := by
                field_simp [hDw_pos.ne', hDℓ_pos.ne']
            _ ≤ ((1 + Q.fMaxNum : ℝ) ^ 2 * Q.Dw * Q.Dℓ) * D b' :=
                mul_le_mul_of_nonneg_left hDlo (by positivity)
      _ = (Q.K0Bound : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          unfold K0Bound; push_cast; ring
  dsimp only [a]; rw [ha_val b, hM_val b, one_pow, one_mul]
  have hMb : (2 * (Q.K0Bound + 1) * Q.DMax + 2 : ℝ) ≤ (Q.boxM : ℝ) := by
    exact_mod_cast (le_max_right _ _ : 2 * (Q.K0Bound + 1) * Q.DMax + 2 ≤ Q.boxM)
  have hMb1 : (1 : ℝ) ≤ Q.boxM := by
    linarith [show (0 : ℝ) ≤ 2 * (Q.K0Bound + 1) * Q.DMax by positivity]
  have hK0_nn : 0 ≤ K_0 := Finset.sum_nonneg fun b' _ =>
    div_nonneg (sq_nonneg _) (le_trans (by positivity) (hD_bounds b').1)
  have hDb := hD_bounds b
  nlinarith

/-- Dual QOL guarantee (`hdual_qol` of `qol_two_outcome_decoding` with `E = 2 * energy y.flow`,
additive error `1 / qolU ≤ ε₀ / 128`). -/
theorem Valid.dual_qol_bound {Q : QOLOracleData} (h : Q.Valid) {y : Output}
    (hy : (Q.toSqOverLinInput h).acceptsDual y)
    {x' : Fin Q.m → ℝ} {d' : Fin Q.n → ℝ}
    (hxd' : IsInDomainD Q.digraph (Q.capacities h) x' d') :
    let q : Fin Q.qolN → ℝ := fun w => -y.price w
    let z : Fin Q.n → Fin Q.k → ℝ := fun v j =>
      q ⟨Q.vH j.val v.val, Q.vH_lt_qolN j v⟩ - q ⟨Q.rH j.val, Q.rH_lt_qolN j⟩
    (Q.toSqOverLinData h).energy y.flow ≤
      (1 + Q.ε₀Real / 4) *
        ((∑ v : Fin Q.n, Q.probMeasure h v * ∑ j : Fin Q.k, Q.fHat v j * z v j) -
          (1 / 2 : ℝ) *
            (normSq (Q.probMeasure h) z +
              (1 - Q.ε₀Real / 4) *
                (embedQuadForm Q.digraph (Q.probMeasure h) Q.σReal Q.ε₀Real Q.κReal x' d' z -
                  normSq (Q.probMeasure h) z))) +
        (1 : ℝ) / Q.qolU := by
  intro q z
  let xIn := Q.toSqOverLinInput h
  let gDen := Q.liftToGSub h x' d'
  have hev := h.liftToGSub_eval x' d'
  have hden_bounds := h.liftToGSub_bounds hxd'
  have hden_circ := h.liftToGSub_circ hxd'
  have hfstar_bal := h.fstar_bal
  have ⟨ha_val, hfstar_bounds, hM_large⟩ := h.fstar_M_large hxd'
  let fstar : Fin Q.qolK → ℝ := fun b => xIn.1.toNetData.startFlow (Q.aNum b)
  have hdual_lb : -(1 : ℝ) ≤ sqOverLinDual xIn y.price := by
    have he_nn : 0 ≤ xIn.1.energy y.flow := by
      change 0 ≤ (Q.toSqOverLinData h).energy y.flow
      rw [h.energy_eq]
      refine Finset.sum_nonneg fun b _ => div_nonneg (sq_nonneg _) ?_
      have hbw := h.blockWeight_pos b
      let aDen : Fin Q.qolM := ⟨Q.qolK + b.val, by unfold qolM; omega⟩
      have hgb : 0 < y.flow aDen := by
        have hb := (hy.2.2.2.1.1 aDen).1
        dsimp only [toSqOverLinInput] at hb
        rw [h.lower_denArc b, h.val_scaledDℓ] at hb
        change (Q.blockLoDℓ h b : ℝ) / Q.Dℓ ≤ y.flow aDen at hb
        have hpos : (0 : ℝ) < (Q.blockLoDℓ h b : ℝ) / Q.Dℓ :=
          div_pos (by exact_mod_cast h.blockLoDℓ_pos b) (by exact_mod_cast h.Dℓ_pos)
        linarith
      positivity
    have hε_nn : 0 ≤ xIn.1.ε := by unfold NetData.ε; positivity
    have hδ_le1 : xIn.1.δ ≤ 1 := by
      unfold xIn toSqOverLinInput toSqOverLinData NetData.δ; simp only [Nat.cast_one]
      exact div_le_one_of_le₀ (by exact_mod_cast h.qolU_pos) (by positivity)
    have hacc : xIn.1.energy y.flow ≤ (1 + xIn.1.ε) * sqOverLinDual xIn y.price + xIn.1.δ :=
      hy.2.2.2.2
    nlinarith
  have hsup := sqOverLinDual_qol_supply_form xIn y.price Q.aNum
    (fun b1 b2 he => Fin.ext (by
      have := congrArg Fin.val he; unfold aNum at this; dsimp only at this; exact this))
    (fun b => ⟨by
        have hb : b.val < Q.qolK := b.isLt
        unfold xIn toSqOverLinInput toSqOverLinData aNum; dsimp only; rw [dif_pos hb],
      fun a ha => by
        have hb : b.val < Q.qolK := b.isLt
        unfold xIn toSqOverLinInput toSqOverLinData at ha; dsimp only at ha
        have hv := congrArg Fin.val ha; dsimp only at hv
        split_ifs at hv <;> dsimp only at hv
        · exact Fin.ext (by unfold aNum; dsimp only; exact hv)
        · omega
        · omega⟩)
    (fun b => by
      have hb : b.val < Q.qolK := b.isLt
      unfold xIn toSqOverLinInput toSqOverLinData qolBounds aNum; dsimp only
      rw [dif_pos hb]; split_ifs <;> rfl)
    (fun b1 b2 he => by
      have hb1 : b1.val < Q.qolK := b1.isLt
      unfold xIn toSqOverLinInput toSqOverLinData aNum at he; dsimp only at he
      rw [dif_pos hb1] at he
      have := congrArg Fin.val he; dsimp only at this; omega)
    gDen hden_bounds hden_circ 1 hdual_lb fstar hfstar_bal hfstar_bounds hM_large
  dsimp only at hsup
  have hlin_eq : (∑ w : Fin Q.qolN, q w * (-xIn.1.val (xIn.1.demand w))) =
      ∑ v : Fin Q.n, Q.probMeasure h v * ∑ j : Fin Q.k, Q.fHat v j * z v j :=
    h.supply_pairing_eq q z (fun j v hv hr => rfl)
  have hquad_eq : ∑ b : Fin Q.qolK,
      ((xIn.1.load gDen (xIn.1.denGroup b) + (xIn.1.offset b : ℝ) / xIn.1.U) /
        (4 * ((xIn.1.coeff (Q.aNum b) : ℝ) / xIn.1.U) ^ 2)) *
        (max 0 (q (xIn.1.tail (Q.aNum b)) - q (xIn.1.head (Q.aNum b)))) ^ 2 =
      (1 / 2 : ℝ) * Q.resourceQuadForm h gDen z := by
    rw [← h.dual_quad_sum_eq gDen
      (fun s => by dsimp only [gDen]; rw [hev.2.1 s, hev.2.1])
      (fun idx s => by dsimp only [gDen]; rw [hev.2.2.1 idx s, hev.2.2.1 idx])
      (fun v s => by dsimp only [gDen]; rw [hev.2.2.2.1 v s, hev.2.2.2.1 v])
      q z (fun j v hv hr => rfl)]
    refine Finset.sum_congr rfl fun b _ => ?_
    erw [h.den_expr_eq gDen b, ha_val b]
    dsimp only [xIn, toSqOverLinInput]
    ring
  erw [hlin_eq, hquad_eq] at hsup
  have hQ_ge : normSq (Q.probMeasure h) z +
      (1 - Q.ε₀Real / 4) *
        (embedQuadForm Q.digraph (Q.probMeasure h) Q.σReal Q.ε₀Real Q.κReal x' d' z -
          normSq (Q.probMeasure h) z) ≤
      Q.resourceQuadForm h gDen z := by
    have hε := h.ε₀_pos
    unfold resourceQuadForm embedQuadForm; dsimp only [gDen]
    rw [hev.2.1, one_mul]
    have hE_ge : (1 - Q.ε₀Real / 4) *
        (∑ e : Fin Q.m, x' e * sqDist z (Q.digraph.tail e) (Q.digraph.head e)) ≤
        ∑ idx : Fin Q.mIn,
          Q.liftToGSub h x' d' (Q.aEdgeSeg idx ⟨0, by have := h.k_pos; omega⟩) *
            sqDist z (Q.tail (Q.actEdge idx)) (Q.head (Q.actEdge idx)) := by
      have himg := Finset.sum_image
        (f := fun e : Fin Q.m => x' e * sqDist z (Q.tail e) (Q.head e))
        (g := Q.actEdge) (s := Finset.univ) (fun a _ b _ he => h.actEdge_inj he)
      have hsub : ∑ e : Fin Q.m, x' e * sqDist z (Q.digraph.tail e) (Q.digraph.head e) =
          ∑ idx : Fin Q.mIn, x' (Q.actEdge idx) * sqDist z (Q.tail (Q.actEdge idx)) (Q.head (Q.actEdge idx)) := by
        rw [← himg]; symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ hnot
        have hne : Q.comp (Q.tail e) ≠ Q.comp (Q.head e) := by
          intro heq; obtain ⟨idx, hidx⟩ := h.actEdge_surj e heq
          exact hnot (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩)
        rw [h.circ_interSCC_zero hxd'.circ hne, zero_mul]
      rw [hsub, Finset.mul_sum]
      refine Finset.sum_le_sum fun idx _ => ?_
      rw [hev.2.2.1 idx]
      have hbase_nn : 0 ≤ (Q.ε₀Real / 8) *
          ((Q.hCirc (Q.actEdge idx) : ℝ) / ((Q.U_c : ℝ) * ((Q.hCircSum : ℝ) + 1))) := by positivity
      have hle : (1 - Q.ε₀Real / 4) * x' (Q.actEdge idx) ≤
          (1 - Q.ε₀Real / 8) * x' (Q.actEdge idx) +
            Q.ε₀Real / 8 * ((Q.hCirc (Q.actEdge idx) : ℝ) / ((Q.U_c : ℝ) * ((Q.hCircSum : ℝ) + 1))) := by
        nlinarith [hxd'.circ.nonneg (Q.actEdge idx), h.ε₀_pos]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle (sqDist_nonneg _ _ _)
    have hD_ge : (1 - Q.ε₀Real / 4) * (∑ v : Fin Q.n, d' v * vecNormSq (z v)) ≤
        ∑ v : Fin Q.n, Q.liftToGSub h x' d' (Q.aDSeg v ⟨0, by have := h.k_pos; omega⟩) * vecNormSq (z v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [hev.2.2.2.1 v]
      have hle : (1 - Q.ε₀Real / 4) * d' v ≤ (1 - Q.ε₀Real / 8) * d' v + Q.ε₀Real / 8 / Q.n := by
        have : 0 ≤ Q.ε₀Real / 8 / Q.n := by positivity
        nlinarith [hxd'.d_nonneg v, h.ε₀_pos]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle (vecNormSq_nonneg _)
    have hσ := h.σ_pos; have hκ := h.κ_pos; have hε := h.ε₀_pos
    have hE' := mul_le_mul_of_nonneg_left hE_ge (show (0 : ℝ) ≤ 1 / Q.σReal by positivity)
    have hD' := mul_le_mul_of_nonneg_left hD_ge (show (0 : ℝ) ≤ Q.ε₀Real / Q.κReal by positivity)
    linarith
  have hacc : xIn.1.energy y.flow ≤ (1 + xIn.1.ε) * sqOverLinDual xIn y.price + xIn.1.δ :=
    hy.2.2.2.2
  have hε_eq : xIn.1.ε = Q.ε₀Real / 4 := h.qolEps_eq_real
  have hδ_eq : xIn.1.δ = (1 : ℝ) / Q.qolU := by
    unfold xIn toSqOverLinInput toSqOverLinData NetData.δ; simp
  rw [hε_eq, hδ_eq] at hacc
  change (Q.toSqOverLinData h).energy y.flow ≤
    (1 + Q.ε₀Real / 4) * sqOverLinDual xIn y.price + (1 : ℝ) / Q.qolU at hacc
  have h1e_pos : (0 : ℝ) ≤ 1 + Q.ε₀Real / 4 := by linarith [h.ε₀_pos]
  nlinarith

/-! ## 6. Zero-LCM Integer Energy Upper-Rounding & Exact Rational Dual Embedding -/

/-- Common integer denominator `D_E = 128 * qolK * ε₀Den` for upper-rounding `2 * energy`. -/
def energyUpperDen : ℕ := 128 * Q.qolK * Q.ε₀Den

/-- Integer upper-rounded numerator for `2 * energy(y.flow)` over `energyUpperDen`. -/
def energyUpperNum (h : Q.Valid) (y : Output) : ℕ :=
  ∑ b : Fin Q.qolK,
    let pf := y.2.2.1.getD b.val (0, 0)
    let pg := y.2.2.1.getD (Q.qolK + b.val) (0, 0)
    let fNat := pf.1 - pf.2
    let gNat := pg.1 - pg.2
    (Q.energyUpperDen * 2 * Q.Dw * (fNat * fNat)) /
      (y.2.1 * Q.twoWDwAt h b * gNat) + 1

/-- Upper-rounded real energy `E' = energyUpperNum / energyUpperDen` satisfies
`2 * energy y.flow ≤ E' ≤ 2 * energy y.flow + ε₀ / 128`. -/
theorem Valid.energyUpper_bounds {Q : QOLOracleData} (h : Q.Valid) {y : Output}
    (hy : (Q.toSqOverLinInput h).acceptsDual y) :
    let E' : ℝ := (Q.energyUpperNum h y : ℝ) / Q.energyUpperDen
    2 * (Q.toSqOverLinData h).energy y.flow ≤ E' ∧
    E' ≤ 2 * (Q.toSqOverLinData h).energy y.flow + Q.ε₀Real / 128 := by
  intro E'
  have hS_pos : 0 < y.2.1 := hy.1
  have hS_posR : (0 : ℝ) < y.2.1 := by exact_mod_cast hS_pos
  have hDw_pos : (0 : ℝ) < Q.Dw := by exact_mod_cast h.Dw_pos
  have hK_pos : 0 < Q.qolK := h.qolK_pos
  have hDE_pos : 0 < Q.energyUpperDen :=
    Nat.mul_pos (Nat.mul_pos (by decide) hK_pos) h.ε₀Den_pos
  have hDE_posR : (0 : ℝ) < Q.energyUpperDen := by exact_mod_cast hDE_pos
  have hFeas : (Q.toSqOverLinData h).toNetData.Feasible y.flow := hy.2.2.2.1
  let aDen : Fin Q.qolK → Fin Q.qolM := fun b => ⟨Q.qolK + b.val, by unfold qolM; omega⟩
  have hblock : ∀ b : Fin Q.qolK,
      let pf := y.2.2.1.getD b.val (0, 0)
      let pg := y.2.2.1.getD (Q.qolK + b.val) (0, 0)
      let fNat := pf.1 - pf.2
      let gNat := pg.1 - pg.2
      let qTerm := (Q.energyUpperDen * 2 * Q.Dw * (fNat * fNat)) /
        (y.2.1 * Q.twoWDwAt h b * gNat) + 1
      2 * ((y.flow (Q.aNum b)) ^ 2 /
          (2 * Q.blockWeight h b * y.flow (aDen b))) ≤
        (qTerm : ℝ) / Q.energyUpperDen ∧
      (qTerm : ℝ) / Q.energyUpperDen ≤
        2 * ((y.flow (Q.aNum b)) ^ 2 /
          (2 * Q.blockWeight h b * y.flow (aDen b))) +
          1 / (Q.energyUpperDen : ℝ) := fun b => by
    intro pf pg fNat gNat qTerm
    have hf_nn : 0 ≤ y.flow (Q.aNum b) := by
      have hb := (hFeas.1 (Q.aNum b)).1
      have hlow : (Q.toSqOverLinData h).lower (Q.aNum b) = 0 := by
        unfold toSqOverLinData qolBounds aNum; dsimp only; rw [dif_pos b.isLt]; split_ifs <;> rfl
      rw [hlow] at hb
      have h0 : (Q.toSqOverLinData h).toNetData.val 0 = 0 := by simp [NetData.val]
      rw [h0] at hb; exact hb
    have hg_pos : 0 < y.flow (aDen b) := by
      have hb := (hFeas.1 (aDen b)).1
      rw [h.lower_denArc b, h.val_scaledDℓ] at hb
      change (Q.blockLoDℓ h b : ℝ) / Q.Dℓ ≤ y.flow (aDen b) at hb
      have hpos : (0 : ℝ) < (Q.blockLoDℓ h b : ℝ) / Q.Dℓ :=
        div_pos (by exact_mod_cast h.blockLoDℓ_pos b) (by exact_mod_cast h.Dℓ_pos)
      linarith
    have hrf := readNumber_eq_nat_div_of_nonneg hS_pos hf_nn
    have hrg := readNumber_eq_nat_div_of_nonneg hS_pos hg_pos.le
    have hgNat_pos : 0 < gNat := by
      by_contra h0; push Not at h0
      have hz : gNat = 0 := by omega
      have hfl0 : y.flow (aDen b) = 0 := by
        change readNumber y.2.1 pg = 0
        dsimp only [pg]; erw [hrg.2]; dsimp only [gNat] at hz; rw [hz]; simp
      linarith
    have hden_pos : 0 < y.2.1 * Q.twoWDwAt h b * gNat :=
      Nat.mul_pos (Nat.mul_pos hS_pos (h.twoWDwAt_pos b)) hgNat_pos
    have hden_posR : (0 : ℝ) < (y.2.1 * Q.twoWDwAt h b * gNat : ℕ) := by exact_mod_cast hden_pos
    set num := Q.energyUpperDen * 2 * Q.Dw * (fNat * fNat)
    set den := y.2.1 * Q.twoWDwAt h b * gNat
    have hexact : 2 * ((y.flow (Q.aNum b)) ^ 2 /
        (2 * Q.blockWeight h b * y.flow (aDen b))) =
        ((num : ℝ) / den) / Q.energyUpperDen := by
      rw [← h.twoWDwAt_eq b]
      change 2 * ((readNumber y.2.1 pf) ^ 2 /
        (((Q.twoWDwAt h b : ℝ) / Q.Dw) * readNumber y.2.1 pg)) = _
      dsimp only [pf, pg]; erw [hrf.2, hrg.2]
      have hw_ne : (Q.twoWDwAt h b : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (h.twoWDwAt_pos b)
      have hg_ne : (gNat : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hgNat_pos
      dsimp only [num, den, fNat, gNat, pf, pg, aNum, aDen]; push_cast
      field_simp [hS_posR.ne', hDw_pos.ne', hw_ne, hg_ne, hDE_posR.ne']
    have hdiv_lo : (num : ℝ) / den ≤ (qTerm : ℝ) := by
      rw [div_le_iff₀ hden_posR]
      have hnat : num ≤ (num / den + 1) * den := by
        have := Nat.lt_div_mul_add hden_pos (a := num)
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact_mod_cast hnat
    have hdiv_hi : (qTerm : ℝ) ≤ (num : ℝ) / den + 1 := by
      have hnat : (num / den) * den ≤ num := Nat.div_mul_le_self num den
      have h1 : ((num / den : ℕ) : ℝ) ≤ (num : ℝ) / den :=
        (le_div_iff₀ hden_posR).mpr (by exact_mod_cast hnat)
      dsimp only [qTerm]; push_cast; linarith
    rw [hexact]
    constructor
    · exact div_le_div_of_nonneg_right hdiv_lo hDE_posR.le
    · rw [← add_div]; exact div_le_div_of_nonneg_right hdiv_hi hDE_posR.le
  rw [h.energy_eq, Finset.mul_sum]
  dsimp only [E']; unfold energyUpperNum
  rw [Nat.cast_sum, Finset.sum_div]
  constructor
  · exact Finset.sum_le_sum fun b _ => (hblock b).1
  · calc ∑ b : Fin Q.qolK, _
        ≤ ∑ b : Fin Q.qolK,
            (2 * ((y.flow (Q.aNum b)) ^ 2 /
                (2 * Q.blockWeight h b * y.flow (aDen b))) +
              1 / (Q.energyUpperDen : ℝ)) :=
          Finset.sum_le_sum fun b _ => (hblock b).2
      _ = (∑ b : Fin Q.qolK, 2 * ((y.flow (Q.aNum b)) ^ 2 /
            (2 * Q.blockWeight h b * y.flow (aDen b)))) +
          (Q.qolK : ℝ) / Q.energyUpperDen := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one_div]
      _ ≤ (∑ b : Fin Q.qolK, 2 * ((y.flow (Q.aNum b)) ^ 2 /
            (2 * Q.blockWeight h b * y.flow (aDen b)))) +
          Q.ε₀Real / 128 := by
          have hle : (Q.qolK : ℝ) / Q.energyUpperDen ≤ Q.ε₀Real / 128 := by
            unfold energyUpperDen ε₀Real
            have hεD : (0 : ℝ) < Q.ε₀Den := by exact_mod_cast h.ε₀Den_pos
            have hK' : (0 : ℝ) < Q.qolK := by exact_mod_cast hK_pos
            have hεN : (1 : ℝ) ≤ Q.ε₀Num := by exact_mod_cast h.ε₀Num_pos
            rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast
            have hprod : (0 : ℝ) < (Q.qolK : ℝ) * (Q.ε₀Den : ℝ) := mul_pos hK' hεD
            nlinarith
          linarith

/-- Exact integer denominator `D_out = D_π * y.2.1` for the centred dual embedding `fTilde`. -/
def decodeDualDen (y : Output) : ℕ := Q.D_π * y.2.1

/-- Exact signed integer numerator for the uncentred dual embedding `z(v, j)` over `y.2.1`. -/
def decodeZInt (y : Output) (v : Fin Q.n) (j : Fin Q.k) : ℤ :=
  let pv := y.2.2.2.getD (Q.vH j.val v.val) (0, 0)
  let pr := y.2.2.2.getD (Q.rH j.val) (0, 0)
  ((pv.2 : ℤ) - (pv.1 : ℤ)) - ((pr.2 : ℤ) - (pr.1 : ℤ))

/-- Exact signed integer numerator for the `π`-centred dual embedding `fTilde(v, j)`
over `decodeDualDen y = D_π * y.2.1`. -/
def decodeFTildeNum (y : Output) (v : Fin Q.n) (j : Fin Q.k) : ℤ :=
  (Q.D_π : ℤ) * Q.decodeZInt y v j - ∑ u : Fin Q.n, (Q.piNum u : ℤ) * Q.decodeZInt y u j

/-- Decoded real centred dual embedding `fTilde(v, j) = decodeFTildeNum / (D_π * y.2.1)`. -/
noncomputable def decodeFTilde (y : Output) (v : Fin Q.n) (j : Fin Q.k) : ℝ :=
  (Q.decodeFTildeNum y v j : ℝ) / Q.decodeDualDen y

theorem Valid.decodeFTilde_eq {Q : QOLOracleData} (h : Q.Valid) {y : Output} (hS : 0 < y.2.1) :
    let q : Fin Q.qolN → ℝ := fun w => -y.price w
    let z : Fin Q.n → Fin Q.k → ℝ := fun v j =>
      q ⟨Q.vH j.val v.val, Q.vH_lt_qolN j v⟩ - q ⟨Q.rH j.val, Q.rH_lt_qolN j⟩
    let zBar : Fin Q.k → ℝ := fun j => ∑ u : Fin Q.n, Q.probMeasure h u * z u j
    ∀ (v : Fin Q.n) (j : Fin Q.k), Q.decodeFTilde y v j = z v j - zBar j := by
  intro q z zBar v j
  have hS' : (y.2.1 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
  have hDπ : (Q.D_π : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.D_π_pos
  have hz_eq : ∀ u : Fin Q.n, z u j = (Q.decodeZInt y u j : ℝ) / y.2.1 := fun u => by
    dsimp only [z, q]; unfold Output.price readNumber decodeZInt
    push_cast; field_simp [hS']; ring
  unfold decodeFTilde decodeFTildeNum decodeDualDen
  dsimp only [zBar]; simp_rw [hz_eq]; unfold probMeasure
  push_cast
  rw [sub_div, Finset.sum_div]
  have h1 : (Q.D_π : ℝ) * (Q.decodeZInt y v j : ℝ) / ((Q.D_π : ℝ) * y.2.1) =
      (Q.decodeZInt y v j : ℝ) / y.2.1 := by field_simp [hDπ, hS']
  have h2 : ∑ u : Fin Q.n, (Q.piNum u : ℝ) * (Q.decodeZInt y u j : ℝ) / ((Q.D_π : ℝ) * y.2.1) =
      ∑ u : Fin Q.n, ((Q.piNum u : ℝ) / Q.D_π) * ((Q.decodeZInt y u j : ℝ) / y.2.1) :=
    Finset.sum_congr rfl fun u _ => by ring
  rw [h1, h2]

/-! ## 7. Master Two-Outcome QOL Decoding Theorem -/

/-- **Master Two-Outcome QOL Oracle Theorem**:
Given ANY output `y : Output` satisfying `(Q.toSqOverLinInput h).acceptsDual y`, branching on the
exact integer threshold `2 * ε₀Den * energyUpperNum h y ≤ (ε₀Den - 3 * ε₀Num) * energyUpperDen`:
- **Outcome 1 (`≤`)**: the exact rational pair `(x, d) = (decodeXNum, decodeDNum) / decodeXDDen`
  lies in `D(G, c)` and satisfies `⟨H_{x,d}, F̂⟩ > 1/2 + (3/4) ε₀`.
- **Outcome 2 (`>`)**: the exact rational `π`-centred map
  `fTilde = decodeFTildeNum / (D_π * y.2.1)` is nonzero (`0 < ‖fTilde‖_π²`), and its
  normalization `f := fTilde / √(‖fTilde‖_π²)` is `(8 κ / ε₀)`-balanced with
  `embedCost G c f ≤ (1 + 11 ε₀) σ`. -/
theorem Valid.qol_two_outcome_from_acceptsDual {Q : QOLOracleData} (h : Q.Valid)
    (hnorm_lo : 1 - Q.ε₀Real / 4 ≤ normSq (Q.probMeasure h) Q.fHat)
    (hnorm_hi : normSq (Q.probMeasure h) Q.fHat ≤ 1 + Q.ε₀Real / 4)
    {y : Output} (hy : (Q.toSqOverLinInput h).acceptsDual y) :
    let E_num := Q.energyUpperNum h y
    let D_E := Q.energyUpperDen
    let x := Q.decodeX h y
    let d := Q.decodeD h y
    let fTilde := Q.decodeFTilde y
    (2 * Q.ε₀Den * E_num ≤ (Q.ε₀Den - 3 * Q.ε₀Num) * D_E →
      IsInDomainD Q.digraph (Q.capacities h) x d ∧
      1 / 2 + (3 / 4 : ℝ) * Q.ε₀Real <
        (compressedLoss Q.digraph (Q.probMeasure h) Q.σReal Q.ε₀Real Q.κReal x d *
          gramMatrix Q.fHat).trace) ∧
    ((Q.ε₀Den - 3 * Q.ε₀Num) * D_E < 2 * Q.ε₀Den * E_num →
      let f : Fin Q.n → Fin Q.k → ℝ :=
        fun v j => fTilde v j / Real.sqrt (normSq (Q.probMeasure h) fTilde)
      IsCentred (Q.probMeasure h) fTilde ∧
      0 < normSq (Q.probMeasure h) fTilde ∧
      IsBalanced (Q.probMeasure h) (8 * Q.κReal / Q.ε₀Real) f ∧
      embedCost Q.digraph (Q.capacities h) f ≤ (1 + 11 * Q.ε₀Real) * Q.σReal) := by
  intro E_num D_E x d fTilde
  set E' : ℝ := (E_num : ℝ) / D_E
  have hDE_pos : (0 : ℝ) < D_E := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide) h.qolK_pos) h.ε₀Den_pos
  have hεD_pos : (0 : ℝ) < Q.ε₀Den := by exact_mod_cast h.ε₀Den_pos
  have hε_le : Q.ε₀Real ≤ 1 / 32 := by
    unfold ε₀Real; rw [div_le_div_iff₀ hεD_pos (by positivity)]
    exact_mod_cast (show Q.ε₀Num * 32 ≤ 1 * Q.ε₀Den by have := h.ε₀_le; omega)
  have hE_b : 2 * (Q.toSqOverLinData h).energy y.flow ≤ E' ∧
      E' ≤ 2 * (Q.toSqOverLinData h).energy y.flow + Q.ε₀Real / 128 := h.energyUpper_bounds hy
  have hXD := h.decodeXD_spec hy
  dsimp only at hXD
  let q : Fin Q.qolN → ℝ := fun w => -y.price w
  let z : Fin Q.n → Fin Q.k → ℝ := fun v j =>
    q ⟨Q.vH j.val v.val, Q.vH_lt_qolN j v⟩ - q ⟨Q.rH j.val, Q.rH_lt_qolN j⟩
  have hdec := qol_two_outcome_decoding Q.digraph (Q.probMeasure h) (Q.capacities h)
    (σ := Q.σReal) (ε₀ := Q.ε₀Real) (ζ := Q.ε₀Real / 4) (κ := Q.κReal) (E := E') (z := z)
    h.σ_pos h.ε₀_pos hε_le le_rfl h.κ_pos
    h.fHat_isCentred hnorm_lo hnorm_hi
    hXD.1 (Q.resourceQuadForm h y.flow) hXD.2
    (fun z' => by
      have hw : (∑ v : Fin Q.n, Q.probMeasure h v * ∑ j : Fin Q.k, Q.fHat v j * z' v j) -
          (1 / 2 : ℝ) * Q.resourceQuadForm h y.flow z' ≤
          (Q.toSqOverLinData h).energy y.flow := h.primal_weak_duality hy.2.2.2.1 z'
      linarith [hE_b.1])
    (fun x' d' hxd' => by
      have hd : (Q.toSqOverLinData h).energy y.flow ≤
          (1 + Q.ε₀Real / 4) *
            ((∑ v : Fin Q.n, Q.probMeasure h v * ∑ j : Fin Q.k, Q.fHat v j * z v j) -
              (1 / 2 : ℝ) *
                (normSq (Q.probMeasure h) z +
                  (1 - Q.ε₀Real / 4) *
                    (embedQuadForm Q.digraph (Q.probMeasure h) Q.σReal Q.ε₀Real Q.κReal x' d' z -
                      normSq (Q.probMeasure h) z))) +
            (1 : ℝ) / Q.qolU := h.dual_qol_bound hy hxd'
      have hinv := h.qol_inv_U_le
      linarith [hE_b.2])
  have hthresh_iff : E' ≤ 1 / 2 - (3 / 2 : ℝ) * Q.ε₀Real ↔
      2 * Q.ε₀Den * E_num ≤ (Q.ε₀Den - 3 * Q.ε₀Num) * D_E := by
    have hsub_eq : ((Q.ε₀Den - 3 * Q.ε₀Num : ℕ) : ℝ) = (Q.ε₀Den : ℝ) - 3 * (Q.ε₀Num : ℝ) := by
      rw [Nat.cast_sub (by have := h.ε₀_le; omega)]; push_cast; rfl
    have hrhs : 1 / 2 - (3 / 2 : ℝ) * Q.ε₀Real =
        ((Q.ε₀Den - 3 * Q.ε₀Num : ℕ) : ℝ) / (2 * Q.ε₀Den) := by
      rw [hsub_eq]; unfold ε₀Real; field_simp [hεD_pos.ne']
    rw [hrhs]; dsimp only [E']
    rw [div_le_div_iff₀ hDE_pos (by positivity)]
    have h1 : (E_num : ℝ) * (2 * (Q.ε₀Den : ℝ)) = ((2 * Q.ε₀Den * E_num : ℕ) : ℝ) := by
      push_cast; ring
    have h2 : ((Q.ε₀Den - 3 * Q.ε₀Num : ℕ) : ℝ) * (D_E : ℝ) =
        (((Q.ε₀Den - 3 * Q.ε₀Num) * D_E : ℕ) : ℝ) := by push_cast; ring
    rw [h1, h2]; exact_mod_cast Iff.rfl
  constructor
  · intro hle
    exact ⟨hXD.1, hdec.1 (hthresh_iff.mpr hle)⟩
  · intro hgt
    have hE_gt : 1 / 2 - (3 / 2 : ℝ) * Q.ε₀Real < E' := by
      by_contra hle; push Not at hle
      have := hthresh_iff.mp hle; omega
    have h2 := hdec.2 hE_gt
    have hfT_eq : fTilde = fun v j => z v j - ∑ u : Fin Q.n, Q.probMeasure h u * z u j := by
      funext v j; exact h.decodeFTilde_eq hy.1 v j
    rw [hfT_eq]
    exact h2

end QOLOracleData

end BlockFlow.Word.DirectedSpectral
