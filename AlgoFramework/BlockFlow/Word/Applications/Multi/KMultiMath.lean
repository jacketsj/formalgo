import BlockFlow.Word.Applications.Multi.KMultiFlow
import BlockFlow.Word.Applications.High

/-! # Mathematical Reduction for `T-k-multiflow`

Given a `KMultiflowInput` `x = ⟨d, hv⟩` and its `O(k · (n + m))` preprocessing output
`prep := prepAllComms (Code.encode d.sections)` satisfying `MultiPrepSpec d prep`:

1. **Cut & Trivial Shortcut (`kMulti_trivial_accepts`)**:
   If `A_cnt = 0 ∨ d.m = 0`, every feasible multiflow has `totalValue g ≤ 0`, so the zero
   output `(1, 1, replicate (k * m) (0, 0), [])` is immediately accepted.

2. **Restriction Lemma (`kMulti_restrict_feasible`)**:
   For any feasible `g`, zeroing inactive commodities, zeroing commodities with
   `inflow (g i) (sink i) ≤ 0`, and zeroing edges outside `E_i` preserves feasibility,
   keeps every commodity's net sink inflow nonnegative, and does not decrease `totalValue`.

3. **Single-Call High Reduction (`kMultiToHigh`)**:
   When `1 ≤ A_cnt` and `1 ≤ d.m`, construct `h : HighInput` with:
   - `n_h = k * n + 2` (`S = k * n`, `T = k * n + 1`),
   - `m_h = M_keep + 2 * A_cnt` (`M_keep` kept graph edges + `A_cnt` source terminal edges +
     `A_cnt` sink terminal edges),
   - `J_h = K_h = K_act + 1` (`K_act` active edge blocks with `divBlockCost` `z / (cap e / U)`
     and 1 dummy terminal block with `zeroBlockCost` `0`),
   - total `S → T` demand `M_keep / U`, strictly interior starting flow `sf / U`,
   - polynomial scale `U_h = 8 * (k + 1) * (2 * m + 2) * U ^ 3`, `h.ε = 1 / 2`, `p = d.pExp`
     (giving `Õ(k · (n + m) / ε)` total time).

4. **Exact Rescaling Post-Processor (`kMultiPost_accepts`)**:
   Given `y` accepted by `kMultiToHigh`, let `num_t = pos_t - neg_t ≥ 0` on kept edges,
   `S_e = ∑_{t : e} num_t`, and `e*` maximizing `S_e / cap e` via cross-multiplication
   `S_{e1} * cap e2 ≤ S_{e2} * cap e1`. Outputting denominator `S_{e*} * U` and numerators
   `(num_t * cap e*, 0)` on kept edges cancels `denom_y` identically and satisfies
   `KMultiflowInput.accepts x y_out`.

5. **PublicInput Regularity**: `size_pos`, `R_two`, `dims_le_size`, `size_le_R`,
   `encode_len_bound`, `encode_metric_bound`, `R_ge`, `R_poly`, `size_le`.
-/

namespace BlockFlow.Word.Applications.Multi

open Engine Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow
open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.BlockConvexFlow.Word.HighData
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Word.Setup BlockFlow.Word.Applications.Direct

/-! ## 1. Basic Positivity & Helper Lemmas -/

theorem kMulti_n_ge_two {d : KMultiflowData} (hv : d.Valid) : 2 ≤ d.n := by
  have hk := hv.k_pos
  let i0 : Fin d.k := ⟨0, hk⟩
  have hne := hv.distinct i0
  have hs := (d.src i0).isLt
  have ht := (d.sink i0).isLt
  by_contra hlt
  have : (d.src i0).val = (d.sink i0).val := by omega
  exact hne (Fin.ext this)

theorem kMulti_U_pos {d : KMultiflowData} (hv : d.Valid) : 1 ≤ d.U :=
  hv.eps_pos.trans hv.eps_le

theorem kMulti_flat_lt {a b A B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h1 : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem kMulti_div_lt {t A B : ℕ} (hB : 1 ≤ B) (ht : t < A * B) : t / B < A :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)

/-! ## 2. Cut Lemma & Trivial Shortcut -/

/-- Sum of `inflow f v` over a vertex set `S : Fin n → Prop` equals the net flow entering `S`. -/
theorem digraph_sum_inflow {n m : ℕ} (G : Digraph n m) (f : Fin m → ℝ)
    (S : Fin n → Prop) [DecidablePred S] :
    (∑ v ∈ Finset.univ.filter S, G.inflow f v) =
      ∑ e : Fin m, ((if S (G.head e) then f e else 0) - (if S (G.tail e) then f e else 0)) := by
  unfold Digraph.inflow
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_sub_distrib]
  congr 1
  · by_cases hh : S (G.head e)
    · rw [if_pos hh, Finset.sum_eq_single (G.head e)]
      · simp
      · intro v _ hne; exact if_neg (Ne.symm hne)
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩) hnot
    · rw [if_neg hh]
      refine Finset.sum_eq_zero fun v hv => ?_
      have hSv := (Finset.mem_filter.mp hv).2
      exact if_neg (fun hEq => hh (by rwa [hEq]))
  · by_cases ht : S (G.tail e)
    · rw [if_pos ht, Finset.sum_eq_single (G.tail e)]
      · simp
      · intro v _ hne; exact if_neg (Ne.symm hne)
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩) hnot
    · rw [if_neg ht]
      refine Finset.sum_eq_zero fun v hv => ?_
      have hSv := (Finset.mem_filter.mp hv).2
      exact if_neg (fun hEq => ht (by rwa [hEq]))

/-- If `R` separates `src` from `sink` with no outgoing edges, any nonnegative flow conserving
at interior vertices has `inflow f sink ≤ 0`. -/
theorem kMulti_cut_inflow_le_zero {n m : ℕ} (G : Digraph n m) (src sink : Fin n)
    (f : Fin m → ℝ) (hf_nn : ∀ e, 0 ≤ f e)
    (hf_cons : ∀ v, v ≠ src → v ≠ sink → G.inflow f v = 0)
    (hf_bal : G.inflow f src = -G.inflow f sink)
    (R : Fin n → Prop) (hRs : R src) (hRt : ¬ R sink)
    (hRcl : ∀ e : Fin m, R (G.tail e) → R (G.head e)) :
    G.inflow f sink ≤ 0 := by
  classical
  have hsum_lhs : (∑ v ∈ Finset.univ.filter R, G.inflow f v) = G.inflow f src := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRs⟩)]
    have hrest : ∑ v ∈ (Finset.univ.filter R).erase src, G.inflow f v = 0 :=
      Finset.sum_eq_zero fun v hv => by
        have hne_s : v ≠ src := (Finset.mem_erase.mp hv).1
        have hRv : R v := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
        have hne_t : v ≠ sink := fun hEq => hRt (hEq ▸ hRv)
        exact hf_cons v hne_s hne_t
    rw [hrest, add_zero]
  have hsum_nn : 0 ≤ ∑ v ∈ Finset.univ.filter R, G.inflow f v := by
    rw [digraph_sum_inflow]
    refine Finset.sum_nonneg fun e _ => ?_
    by_cases ht : R (G.tail e)
    · rw [if_pos (hRcl e ht), if_pos ht, sub_self]
    · rw [if_neg ht, sub_zero]
      split_ifs
      · exact hf_nn e
      · exact le_rfl
  rw [hsum_lhs, hf_bal] at hsum_nn
  linarith

/-- Trivial shortcut: if `m = 0` or `A_cnt = 0`, the zero flow output is accepted. -/
theorem kMulti_trivial_accepts (x : KMultiflowInput)
    (hprep : MultiPrepSpec x.1 (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)))
    (htriv : (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)).1.1 = 0 ∨ x.1.m = 0) :
    KMultiflowInput.accepts x (1, 1, List.replicate (x.1.k * x.1.m) (0, 0), []) := by
  rcases x with ⟨d, hv⟩
  dsimp only at hprep htriv ⊢
  have hU : (0 : ℝ) < (d.U : ℝ) := by exact_mod_cast kMulti_U_pos hv
  have hcomm_zero : ∀ i e,
      Output.commFlow (k := d.k) (m := d.m) ((1, 1, List.replicate (d.k * d.m) (0, 0), []) : Output) i e = 0 := by
    intro i e
    unfold Output.commFlow
    have hlt : i.val * d.m + e.val < (List.replicate (d.k * d.m) (0, 0)).length := by
      rw [List.length_replicate]; exact kMulti_flat_lt i.isLt e.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    simp [readNumber]
  have hfn_zero : Output.commFlow (k := d.k) (m := d.m)
      ((1, 1, List.replicate (d.k * d.m) (0, 0), []) : Output) = fun _ _ => 0 := by
    funext i e; exact hcomm_zero i e
  have hinflow_zero : ∀ v : Fin d.n, d.graph.inflow (fun _ : Fin d.m => (0 : ℝ)) v = 0 := by
    intro v; unfold Digraph.inflow; simp
  refine ⟨Nat.zero_lt_one, by simp, ?_, ?_⟩
  · rw [hfn_zero]
    refine ⟨fun _ _ => le_rfl, fun e => ?_, fun _ v _ _ => hinflow_zero v,
      fun i => by rw [hinflow_zero, hinflow_zero, neg_zero]⟩
    simp only [Finset.sum_const_zero]
    positivity
  · intro g hg
    rw [hfn_zero]
    have htv0 : d.totalValue (fun _ _ => 0) = 0 := by
      unfold KMultiflowData.totalValue
      exact Finset.sum_eq_zero fun i _ => hinflow_zero (d.sink i)
    rw [htv0]
    have h1me : 0 ≤ 1 - d.ε := by
      unfold KMultiflowData.ε
      have : (d.eps : ℝ) ≤ (d.U : ℝ) := by exact_mod_cast hv.eps_le
      have : (d.eps : ℝ) / (d.U : ℝ) ≤ 1 := (div_le_one hU).mpr this
      linarith
    have hg_le : d.totalValue g ≤ 0 := by
      unfold KMultiflowData.totalValue
      refine Finset.sum_nonpos fun i _ => ?_
      rcases htriv with ha0 | hm0
      · obtain ⟨_, R, hRs, hRt, hRcl⟩ := hprep.inactive_cut i (fun a ha => by omega)
        exact kMulti_cut_inflow_le_zero d.graph (d.src i) (d.sink i) (g i)
          (hg.1 i) (hg.2.2.1 i) (hg.2.2.2 i) R hRs hRt hRcl
      · unfold Digraph.inflow
        refine Finset.sum_nonpos fun e _ => by have := e.isLt; omega
    exact mul_nonpos_of_nonneg_of_nonpos h1me hg_le

/-! ## 3. Restriction Lemma for Active Commodities -/

/-- Restricting a nonnegative flow to `E = {e | R (tail e) ∧ B (head e)}` preserves inflow on
`R ∩ B` (including `src` and `sink`) and gives `0` inflow outside, when `R` is forward-closed
containing `src, sink` and `B` is backward-closed containing `src, sink`. -/
theorem kMulti_restrict_comm {n m : ℕ} (G : Digraph n m) (src sink : Fin n)
    (f : Fin m → ℝ) (hf_nn : ∀ e, 0 ≤ f e)
    (hf_cons : ∀ v, v ≠ src → v ≠ sink → G.inflow f v = 0)
    (R B : Fin n → Prop) [DecidablePred R] [DecidablePred B]
    (hRs : R src) (hRt : R sink) (hBs : B src) (hBt : B sink)
    (hRcl : ∀ e : Fin m, R (G.tail e) → R (G.head e))
    (hBcl : ∀ e : Fin m, B (G.head e) → B (G.tail e)) :
    let f' : Fin m → ℝ := fun e => if R (G.tail e) ∧ B (G.head e) then f e else 0
    (∀ e, 0 ≤ f' e ∧ f' e ≤ f e) ∧
    (∀ v, v ≠ src → v ≠ sink → G.inflow f' v = 0) ∧
    G.inflow f' src = G.inflow f src ∧
    G.inflow f' sink = G.inflow f sink := by
  intro f'
  -- Step 1: `f e = 0` on every edge entering `R` from `Rᶜ`
  have hzero_R : ∀ e : Fin m, ¬ R (G.tail e) → R (G.head e) → f e = 0 := by
    have hsum0 : (∑ v ∈ Finset.univ.filter (fun v => ¬ R v), G.inflow f v) = 0 :=
      Finset.sum_eq_zero fun v hv => by
        have hnR : ¬ R v := (Finset.mem_filter.mp hv).2
        exact hf_cons v (fun h => hnR (h ▸ hRs)) (fun h => hnR (h ▸ hRt))
    rw [digraph_sum_inflow] at hsum0
    have hnonpos : ∀ e : Fin m,
        ((if ¬ R (G.head e) then f e else 0) - (if ¬ R (G.tail e) then f e else 0)) ≤ 0 := fun e => by
      by_cases ht : R (G.tail e)
      · rw [if_neg (not_not.mpr (hRcl e ht)), if_neg (not_not.mpr ht), sub_self]
      · rw [if_pos ht]
        by_cases hh : R (G.head e)
        · rw [if_neg (not_not.mpr hh), zero_sub]; linarith [hf_nn e]
        · rw [if_pos hh, sub_self]
    have hneg_zero : ∀ e : Fin m,
        ((if ¬ R (G.head e) then f e else 0) - (if ¬ R (G.tail e) then f e else 0)) = 0 := by
      have hpos_sum : (∑ e : Fin m,
          -(((if ¬ R (G.head e) then f e else 0) - (if ¬ R (G.tail e) then f e else 0)))) = 0 := by
        rw [Finset.sum_neg_distrib, hsum0, neg_zero]
      intro e
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ =>
        neg_nonneg.mpr (hnonpos e')).mp hpos_sum e (Finset.mem_univ e)
      linarith
    intro e hnt hhh
    have h := hneg_zero e
    rw [if_neg (not_not.mpr hhh), if_pos hnt] at h
    linarith
  -- Step 2: `f e = 0` on every edge leaving `B` to `Bᶜ`
  have hzero_B : ∀ e : Fin m, B (G.tail e) → ¬ B (G.head e) → f e = 0 := by
    have hsum0 : (∑ v ∈ Finset.univ.filter (fun v => ¬ B v), G.inflow f v) = 0 :=
      Finset.sum_eq_zero fun v hv => by
        have hnB : ¬ B v := (Finset.mem_filter.mp hv).2
        exact hf_cons v (fun h => hnB (h ▸ hBs)) (fun h => hnB (h ▸ hBt))
    rw [digraph_sum_inflow] at hsum0
    have hnonneg : ∀ e : Fin m,
        0 ≤ ((if ¬ B (G.head e) then f e else 0) - (if ¬ B (G.tail e) then f e else 0)) := fun e => by
      by_cases hh : B (G.head e)
      · rw [if_neg (not_not.mpr hh), if_neg (not_not.mpr (hBcl e hh)), sub_self]
      · rw [if_pos hh]
        by_cases ht : B (G.tail e)
        · rw [if_neg (not_not.mpr ht), sub_zero]; exact hf_nn e
        · rw [if_pos ht, sub_self]
    have hterm_zero : ∀ e : Fin m,
        ((if ¬ B (G.head e) then f e else 0) - (if ¬ B (G.tail e) then f e else 0)) = 0 := fun e =>
      (Finset.sum_eq_zero_iff_of_nonneg fun e' _ => hnonneg e').mp hsum0 e (Finset.mem_univ e)
    intro e hbt hnh
    have h := hterm_zero e
    rw [if_pos hnh, if_neg (not_not.mpr hbt)] at h
    linarith
  -- Step 3: Exact inflow formula for `f'`
  have hin_RB : ∀ v, R v → B v → G.inflow f' v = G.inflow f v := by
    intro v hRv hBv
    unfold Digraph.inflow
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    · by_cases hh : G.head e = v
      · rw [if_pos hh, if_pos hh]
        dsimp only [f']
        have hBh : B (G.head e) := hh.symm ▸ hBv
        by_cases hRt' : R (G.tail e)
        · rw [if_pos ⟨hRt', hBh⟩]
        · rw [if_neg (fun h => hRt' h.1)]
          exact (hzero_R e hRt' (hh.symm ▸ hRv)).symm
      · rw [if_neg hh, if_neg hh]
    · by_cases ht : G.tail e = v
      · rw [if_pos ht, if_pos ht]
        dsimp only [f']
        have hRt' : R (G.tail e) := ht.symm ▸ hRv
        by_cases hBh : B (G.head e)
        · rw [if_pos ⟨hRt', hBh⟩]
        · rw [if_neg (fun h => hBh h.2)]
          exact (hzero_B e (ht.symm ▸ hBv) hBh).symm
      · rw [if_neg ht, if_neg ht]
  have hin_out : ∀ v, (¬ R v ∨ ¬ B v) → G.inflow f' v = 0 := by
    intro v hout
    unfold Digraph.inflow
    refine Finset.sum_eq_zero fun e _ => ?_
    rcases hout with hnR | hnB
    · have h1 : (if G.head e = v then f' e else 0) = 0 := by
        split_ifs with hh
        · dsimp only [f']
          rw [if_neg]; rintro ⟨hRt', _⟩; exact hnR (hh ▸ hRcl e hRt')
        · rfl
      have h2 : (if G.tail e = v then f' e else 0) = 0 := by
        split_ifs with ht
        · dsimp only [f']
          rw [if_neg]; rintro ⟨hRt', _⟩; exact hnR (ht ▸ hRt')
        · rfl
      rw [h1, h2, sub_self]
    · have h1 : (if G.head e = v then f' e else 0) = 0 := by
        split_ifs with hh
        · dsimp only [f']
          rw [if_neg]; rintro ⟨_, hBh⟩; exact hnB (hh ▸ hBh)
        · rfl
      have h2 : (if G.tail e = v then f' e else 0) = 0 := by
        split_ifs with ht
        · dsimp only [f']
          rw [if_neg]; rintro ⟨_, hBh⟩; exact hnB (ht ▸ hBcl e hBh)
        · rfl
      rw [h1, h2, sub_self]
  refine ⟨fun e => ?_, fun v hvs hvt => ?_, hin_RB src hRs hBs, hin_RB sink hRt hBt⟩
  · dsimp only [f']; split_ifs
    · exact ⟨hf_nn e, le_rfl⟩
    · exact ⟨le_rfl, hf_nn e⟩
  · by_cases hR : R v
    · by_cases hB : B v
      · rw [hin_RB v hR hB, hf_cons v hvs hvt]
      · exact hin_out v (Or.inr hB)
    · exact hin_out v (Or.inl hR)

/-! ## 4. High Reduction Parameters & `HighData` Construction -/

def kMultiMult (d : KMultiflowData) : ℕ := (d.k + 1) * (2 * d.m + 2) * d.U ^ 2
def kMultiScale (d : KMultiflowData) : ℕ := 8 * kMultiMult d
def kMultiUh (d : KMultiflowData) : ℕ := kMultiScale d * d.U

theorem kMultiMult_pos {d : KMultiflowData} (hv : d.Valid) : 1 ≤ kMultiMult d := by
  have hU := kMulti_U_pos hv
  unfold kMultiMult
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.pow_pos hU)

theorem kMultiScale_pos {d : KMultiflowData} (hv : d.Valid) : 1 ≤ kMultiScale d := by
  have := kMultiMult_pos hv
  unfold kMultiScale; omega

theorem kMultiUh_pos {d : KMultiflowData} (hv : d.Valid) : 1 ≤ kMultiUh d :=
  Nat.mul_pos (kMultiScale_pos hv) (kMulti_U_pos hv)

/-- Given active preprocessing `prep` (`1 ≤ A_cnt` and `1 ≤ d.m`), deduce `1 ≤ M_keep` and `1 ≤ K_act`. -/
theorem kMulti_active_dims {d : KMultiflowData} {prep : MultiPrepResult}
    (hspec : MultiPrepSpec d prep) (hA : 1 ≤ prep.1.1) (hm : 1 ≤ d.m) :
    1 ≤ prep.1.2.1 ∧ 1 ≤ prep.1.2.2 := by
  have hM : 1 ≤ prep.1.2.1 := by
    rw [← hspec.mKeep_sum]
    have h0 : 0 ∈ Finset.range prep.1.1 := Finset.mem_range.mpr hA
    have h1 := (hspec.kepts_pos 0 hA).1
    exact h1.trans (Finset.single_le_sum (f := fun a => prep.2.2.1.getD a 0)
      (fun _ _ => Nat.zero_le _) h0)
  have hK : 1 ≤ prep.1.2.2 := by
    have hlt0 : prep.2.2.2.2.2.1.getD 0 0 < d.k * d.m := hspec.koi_lt 0 hM
    have hpos0 : 0 < prep.2.2.2.2.2.2.getD (prep.2.2.2.2.2.1.getD 0 0) 0 := hspec.koi_pos 0 hM
    let idx := prep.2.2.2.2.2.1.getD 0 0
    let i0 : Fin d.k := ⟨idx / d.m, kMulti_div_lt hm hlt0⟩
    let e0 : Fin d.m := ⟨idx % d.m, Nat.mod_lt _ hm⟩
    have hflat : i0.val * d.m + e0.val = idx := by
      dsimp only [i0, e0]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx d.m
    dsimp only [idx] at hflat
    rw [← hflat] at hpos0
    have hgrp := (hspec.active_in_grp i0 e0 hpos0).1
    omega
  exact ⟨hM, hK⟩

/-- Construct the `HighData` instance for `KMultiflow` in the active case (`1 ≤ A_cnt ∧ 1 ≤ d.m`). -/
noncomputable def kMultiHighData (d : KMultiflowData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d prep)
    (hA : 1 ≤ prep.1.1) (hm : 1 ≤ d.m) : HighData :=
  let A_cnt := prep.1.1
  let M_keep := prep.1.2.1
  let K_act := prep.1.2.2
  let ids := prep.2.1
  let kepts := prep.2.2.1
  let gOfE := prep.2.2.2.1
  let eOfG := prep.2.2.2.2.1
  let koi := prep.2.2.2.2.2.1
  let sf := prep.2.2.2.2.2.2
  let S := kMultiScale d
  let U_h := kMultiUh d
  let hUh : 1 ≤ U_h := kMultiUh_pos hv
  let hn : 1 ≤ d.n := by have := kMulti_n_ge_two hv; omega
  let S_node : Fin (d.k * d.n + 2) := ⟨d.k * d.n, by omega⟩
  let T_node : Fin (d.k * d.n + 2) := ⟨d.k * d.n + 1, by omega⟩
  let m_h := M_keep + 2 * A_cnt
  { n := d.k * d.n + 2
    m := m_h
    U := U_h
    eps := 4 * kMultiMult d * d.U
    delta := 1
    tail := fun e' =>
      if h1 : e'.val < M_keep then
        let orig := koi.getD e'.val 0
        have horig : orig < d.k * d.m := hspec.koi_lt e'.val h1
        let i : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
        let e : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
        ⟨i.val * d.n + (d.tail e).val, by have := kMulti_flat_lt i.isLt (d.tail e).isLt; omega⟩
      else if h2 : e'.val < M_keep + A_cnt then
        S_node
      else
        let a := e'.val - (M_keep + A_cnt)
        have ha : a < A_cnt := by have := e'.isLt; omega
        let i : Fin d.k := ⟨ids.getD a 0, hspec.ids_lt a ha⟩
        ⟨i.val * d.n + (d.sink i).val, by have := kMulti_flat_lt i.isLt (d.sink i).isLt; omega⟩
    head := fun e' =>
      if h1 : e'.val < M_keep then
        let orig := koi.getD e'.val 0
        have horig : orig < d.k * d.m := hspec.koi_lt e'.val h1
        let i : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
        let e : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
        ⟨i.val * d.n + (d.head e).val, by have := kMulti_flat_lt i.isLt (d.head e).isLt; omega⟩
      else if h2 : e'.val < M_keep + A_cnt then
        let a := e'.val - M_keep
        have ha : a < A_cnt := by omega
        let i : Fin d.k := ⟨ids.getD a 0, hspec.ids_lt a ha⟩
        ⟨i.val * d.n + (d.src i).val, by have := kMulti_flat_lt i.isLt (d.src i).isLt; omega⟩
      else
        T_node
    lower := fun _ => 0
    upper := fun _ => (2 * d.k * (2 * d.m + 1) * d.U * U_h : ℤ)
    start := fun e' =>
      if h1 : e'.val < M_keep then
        ((sf.getD (koi.getD e'.val 0) 0 * S : ℕ) : ℤ)
      else if h2 : e'.val < M_keep + A_cnt then
        ((kepts.getD (e'.val - M_keep) 0 * S : ℕ) : ℤ)
      else
        ((kepts.getD (e'.val - (M_keep + A_cnt)) 0 * S : ℕ) : ℤ)
    demand := fun v =>
      if v.val = d.k * d.n then -((M_keep * S : ℕ) : ℤ)
      else if v.val = d.k * d.n + 1 then ((M_keep * S : ℕ) : ℤ)
      else 0
    J := K_act + 1
    K := K_act + 1
    group := fun e' =>
      if h1 : e'.val < M_keep then
        let orig := koi.getD e'.val 0
        have horig : orig < d.k * d.m := hspec.koi_lt e'.val h1
        let i : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
        let e : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
        have hpos : 0 < sf.getD (i.val * d.m + e.val) 0 := by
          have hfl : i.val * d.m + e.val = orig := by
            dsimp only [i, e]; rw [Nat.mul_comm]; exact Nat.div_add_mod orig d.m
          rw [hfl]; exact hspec.koi_pos e'.val h1
        ⟨gOfE.getD e.val 0, by
          have := (hspec.active_in_grp i e hpos).1
          dsimp only [K_act, gOfE] at *; omega⟩
      else
        ⟨K_act, by omega⟩
    coeff := fun _ => U_h
    block := id
    cost := fun b =>
      if hb : b.val < K_act then
        let e : Fin d.m := ⟨eOfG.getD b.val 0, hspec.eOfG_lt b.val hb⟩
        divBlockCost id b b rfl (((d.cap e * S : ℕ) : ℝ) / U_h)
          (div_pos (by exact_mod_cast Nat.mul_pos (hv.cap_pos e) (kMultiScale_pos hv))
            (by exact_mod_cast hUh))
      else
        zeroBlockCost id b
    p := d.pExp
    lo := 1
    hi := 2 * d.k * (2 * d.m + 1) * U_h }

/-! ## 5. Exact Flow Algebra on `kMultiHighData` -/

/-- Helper: extract the `(i, e)` flow vector from a high flow `f` on `kMultiHighData`. -/
def kMultiExtractFlow (d : KMultiflowData) (prep : MultiPrepResult)
    (f : Fin (prep.1.2.1 + 2 * prep.1.1) → ℝ) : Fin d.k → Fin d.m → ℝ :=
  fun i e =>
    ∑ t : Fin prep.1.2.1,
      if prep.2.2.2.2.2.1.getD t.val 0 = i.val * d.m + e.val then
        f ⟨t.val, by omega⟩
      else 0

/-- Since `koi` is strictly increasing, `kMultiExtractFlow` picks out the unique `t` with
`koi[t] = i * m + e` (if `sf[i*m + e] > 0`) and `0` otherwise. -/
theorem kMultiExtractFlow_at_koi {d : KMultiflowData} {prep : MultiPrepResult}
    (hspec : MultiPrepSpec d prep) (hm : 1 ≤ d.m)
    (f : Fin (prep.1.2.1 + 2 * prep.1.1) → ℝ)
    (t : Fin prep.1.2.1) :
    let orig := prep.2.2.2.2.2.1.getD t.val 0
    have horig : orig < d.k * d.m := hspec.koi_lt t.val t.isLt
    let i : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
    let e : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
    kMultiExtractFlow d prep f i e = f ⟨t.val, by omega⟩ := by
  intro orig horig i e
  have hflat : i.val * d.m + e.val = orig := by
    dsimp only [i, e]; rw [Nat.mul_comm]; exact Nat.div_add_mod orig d.m
  unfold kMultiExtractFlow
  rw [hflat, Finset.sum_eq_single t]
  · simp [orig]
  · intro t' _ hne
    rw [if_neg]
    intro hEq
    have : t'.val ≠ t.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne this with hlt | hgt
    · have := hspec.koi_strict t'.val t.val hlt t.isLt; omega
    · have := hspec.koi_strict t.val t'.val hgt t'.isLt; omega
  · intro h; exact absurd (Finset.mem_univ t) h

theorem kMultiExtractFlow_zero_of_unkept {d : KMultiflowData} {prep : MultiPrepResult}
    (hspec : MultiPrepSpec d prep)
    (f : Fin (prep.1.2.1 + 2 * prep.1.1) → ℝ) (i : Fin d.k) (e : Fin d.m)
    (h0 : prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 = 0) :
    kMultiExtractFlow d prep f i e = 0 := by
  unfold kMultiExtractFlow
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [if_neg]
  intro hEq
  have := hspec.koi_pos t.val t.isLt
  rw [hEq] at this; omega

/-- Helper: split a sum over `Fin (M + 2 * A)` into kept edges (`0..M-1`),
source terminal edges (`M..M+A-1`), and sink terminal edges (`M+A..M+2A-1`). -/
theorem sum_fin_split3 {M A : ℕ} (g : Fin (M + 2 * A) → ℝ) :
    (∑ e' : Fin (M + 2 * A), g e') =
      (∑ t : Fin M, g ⟨t.val, by omega⟩) +
      (∑ a : Fin A, g ⟨M + a.val, by omega⟩) +
      (∑ a : Fin A, g ⟨M + A + a.val, by omega⟩) := by
  have h1 : (∑ e' : Fin (M + 2 * A), g e') =
      (∑ t : Fin M, g ⟨t.val, by omega⟩) +
      (∑ r : Fin (2 * A), g ⟨M + r.val, by omega⟩) := by
    rw [Fin.sum_univ_add]
    rfl
  have h2 : (∑ r : Fin (2 * A), g ⟨M + r.val, by omega⟩) =
      (∑ a : Fin A, g ⟨M + a.val, by omega⟩) +
      (∑ a : Fin A, g ⟨M + A + a.val, by omega⟩) := by
    let g' : Fin (A + A) → ℝ := fun r => g ⟨M + r.val, by omega⟩
    have hcast : (∑ r : Fin (2 * A), g ⟨M + r.val, by omega⟩) = ∑ r : Fin (A + A), g' r := by
      refine Finset.sum_bij (fun r _ => (⟨r.val, by have := r.isLt; omega⟩ : Fin (A + A)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (A + A) → ℕ) h))
        (fun r _ => ⟨⟨r.val, by have := r.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [hcast, Fin.sum_univ_add]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [g']
    congr 1; apply Fin.ext; simp [Fin.natAdd]; omega
  rw [h1, h2, add_assoc]

/-- Exact load formula for `kMultiHighData` on active block `b < K_act`. -/
theorem kMultiHighData_load_active (d : KMultiflowData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d prep)
    (hA : 1 ≤ prep.1.1) (hm : 1 ≤ d.m)
    (f : Fin (prep.1.2.1 + 2 * prep.1.1) → ℝ)
    (b : Fin (prep.1.2.2 + 1)) (hb : b.val < prep.1.2.2) :
    let e : Fin d.m := ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val hb⟩
    (kMultiHighData d hv prep hspec hA hm).load f b =
      ∑ i : Fin d.k, kMultiExtractFlow d prep f i e := by
  intro e
  have hUh_pos : (0 : ℝ) < (kMultiUh d : ℝ) := by exact_mod_cast kMultiUh_pos hv
  unfold CircData.load
  rw [Finset.sum_filter]
  have hcoef : ∀ e' : Fin (kMultiHighData d hv prep hspec hA hm).m,
      ((kMultiHighData d hv prep hspec hA hm).coeff e' : ℝ) /
        ((kMultiHighData d hv prep hspec hA hm).U : ℝ) = 1 := fun _ => by
    dsimp only [kMultiHighData]; exact div_self (ne_of_gt hUh_pos)
  have hlow : ∀ e' : Fin (kMultiHighData d hv prep hspec hA hm).m,
      (kMultiHighData d hv prep hspec hA hm).toNetData.val
        ((kMultiHighData d hv prep hspec hA hm).lower e') = 0 := fun _ => by
    unfold NetData.val; dsimp only [kMultiHighData]; simp
  change (∑ e' : Fin (prep.1.2.1 + 2 * prep.1.1),
    if (kMultiHighData d hv prep hspec hA hm).group e' = b then
      (((kMultiHighData d hv prep hspec hA hm).coeff e' : ℝ) /
        ((kMultiHighData d hv prep hspec hA hm).U : ℝ)) *
        (f e' - (kMultiHighData d hv prep hspec hA hm).toNetData.val
          ((kMultiHighData d hv prep hspec hA hm).lower e')) else 0) = _
  simp_rw [hcoef, hlow, one_mul, sub_zero]
  rw [sum_fin_split3]
  -- Terminal edges have group `K_act ≠ b`
  have hterm1 : (∑ a : Fin prep.1.1,
      if (kMultiHighData d hv prep hspec hA hm).group ⟨prep.1.2.1 + a.val, by dsimp only [kMultiHighData]; omega⟩ = b then
        f ⟨prep.1.2.1 + a.val, by omega⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => by
      rw [if_neg]; intro hEq
      have hv_eq := congrArg Fin.val hEq
      dsimp only [kMultiHighData] at hv_eq
      rw [dif_neg (by omega)] at hv_eq
      dsimp only at hv_eq; omega
  have hterm2 : (∑ a : Fin prep.1.1,
      if (kMultiHighData d hv prep hspec hA hm).group ⟨prep.1.2.1 + prep.1.1 + a.val, by dsimp only [kMultiHighData]; omega⟩ = b then
        f ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => by
      rw [if_neg]; intro hEq
      have hv_eq := congrArg Fin.val hEq
      dsimp only [kMultiHighData] at hv_eq
      rw [dif_neg (by omega)] at hv_eq
      dsimp only at hv_eq; omega
  have htsum : (∑ t : Fin prep.1.2.1,
      if (kMultiHighData d hv prep hspec hA hm).group ⟨t.val, by dsimp only [kMultiHighData]; omega⟩ = b then
        f ⟨t.val, by omega⟩ else 0) =
      ∑ i : Fin d.k, kMultiExtractFlow d prep f i e →
      (∑ t : Fin prep.1.2.1,
        if (kMultiHighData d hv prep hspec hA hm).group ⟨t.val, by dsimp only [kMultiHighData]; omega⟩ = b then
          f ⟨t.val, by omega⟩ else 0) +
      (∑ a : Fin prep.1.1,
        if (kMultiHighData d hv prep hspec hA hm).group ⟨prep.1.2.1 + a.val, by dsimp only [kMultiHighData]; omega⟩ = b then
          f ⟨prep.1.2.1 + a.val, by omega⟩ else 0) +
      (∑ a : Fin prep.1.1,
        if (kMultiHighData d hv prep hspec hA hm).group ⟨prep.1.2.1 + prep.1.1 + a.val, by dsimp only [kMultiHighData]; omega⟩ = b then
          f ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0) =
      ∑ i : Fin d.k, kMultiExtractFlow d prep f i e := by
    intro hmain; rw [hmain, hterm1, hterm2, add_zero, add_zero]
  refine htsum ?_
  -- Match kept edges with `∑ i, kMultiExtractFlow d prep f i e`
  unfold kMultiExtractFlow
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  set orig := prep.2.2.2.2.2.1.getD t.val 0
  have horig : orig < d.k * d.m := hspec.koi_lt t.val t.isLt
  let i0 : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
  let e0 : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
  have hflat : i0.val * d.m + e0.val = orig := by
    dsimp only [i0, e0]; rw [Nat.mul_comm]; exact Nat.div_add_mod orig d.m
  have hpos0 : 0 < prep.2.2.2.2.2.2.getD (i0.val * d.m + e0.val) 0 := by
    rw [hflat]; exact hspec.koi_pos t.val t.isLt
  have hgrp_eq : ((kMultiHighData d hv prep hspec hA hm).group ⟨t.val, by dsimp only [kMultiHighData]; omega⟩ = b) ↔ e0 = e := by
    constructor
    · intro hEq
      have hv_eq := congrArg Fin.val hEq
      dsimp only [kMultiHighData] at hv_eq
      rw [dif_pos t.isLt] at hv_eq
      dsimp only at hv_eq
      have hinv := (hspec.active_in_grp i0 e0 hpos0).2
      apply Fin.ext
      change e0.val = prep.2.2.2.2.1.getD b.val 0
      rw [← hinv, hv_eq]
    · intro hEq
      apply Fin.ext
      dsimp only [kMultiHighData]
      rw [dif_pos t.isLt]
      dsimp only
      have hev : orig % d.m = prep.2.2.2.2.1.getD b.val 0 := congrArg Fin.val hEq
      rw [hev]
      exact hspec.gOfE_inv b.val hb
  by_cases he : e0 = e
  · rw [if_pos (hgrp_eq.mpr he)]
    symm
    rw [Finset.sum_eq_single i0]
    · rw [if_pos]; rw [← he, hflat]
    · intro i _ hne
      rw [if_neg]; intro hEq
      have hq : orig / d.m = i.val := by
        rw [hEq, Nat.mul_comm i.val d.m, Nat.mul_add_div hm, Nat.div_eq_of_lt e.isLt, Nat.add_zero]
      exact hne (Fin.ext hq.symm)
    · intro h; exact absurd (Finset.mem_univ i0) h
  · rw [if_neg (fun h => he (hgrp_eq.mp h))]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]; intro hEq
    have hr : orig % d.m = e.val := by
      rw [hEq, Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
    exact he (Fin.ext hr)

/-- Exact inflow of a flow `f` on `kMultiHighData` at `S_node`, `T_node`, and copy vertices `(i, v)`. -/
theorem kMultiHighData_inflow (d : KMultiflowData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d prep)
    (hA : 1 ≤ prep.1.1) (hm : 1 ≤ d.m)
    (f : Fin (prep.1.2.1 + 2 * prep.1.1) → ℝ) :
    let h := kMultiHighData d hv prep hspec hA hm
    let g := kMultiExtractFlow d prep f
    h.toNetData.graph.inflow f ⟨d.k * d.n, by dsimp only [h, kMultiHighData]; omega⟩ =
      -(∑ a : Fin prep.1.1, f ⟨prep.1.2.1 + a.val, by omega⟩) ∧
    h.toNetData.graph.inflow f ⟨d.k * d.n + 1, by dsimp only [h, kMultiHighData]; omega⟩ =
      (∑ a : Fin prep.1.1, f ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩) ∧
    (∀ (i : Fin d.k) (v : Fin d.n),
      h.toNetData.graph.inflow f
          ⟨i.val * d.n + v.val, by dsimp only [h, kMultiHighData]; have := kMulti_flat_lt i.isLt v.isLt; omega⟩ =
        d.graph.inflow (g i) v +
        (∑ a : Fin prep.1.1,
          if prep.2.1.getD a.val 0 = i.val ∧ d.src i = v then f ⟨prep.1.2.1 + a.val, by omega⟩ else 0) -
        (∑ a : Fin prep.1.1,
          if prep.2.1.getD a.val 0 = i.val ∧ d.sink i = v then
            f ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0)) := by
  intro h g
  have hm_h : h.toNetData.m = prep.1.2.1 + 2 * prep.1.1 := rfl
  have hn_h : h.toNetData.n = d.k * d.n + 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · -- At `S_node = k * n`
    unfold Digraph.inflow
    change (∑ e' : Fin (prep.1.2.1 + 2 * prep.1.1), _) = _
    rw [sum_fin_split3]
    have h1 : (∑ t : Fin prep.1.2.1,
        ((if h.toNetData.graph.head ⟨t.val, by omega⟩ = ⟨d.k * d.n, by omega⟩ then f ⟨t.val, by omega⟩ else 0) -
         (if h.toNetData.graph.tail ⟨t.val, by omega⟩ = ⟨d.k * d.n, by omega⟩ then f ⟨t.val, by omega⟩ else 0))) = 0 :=
      Finset.sum_eq_zero fun t _ => by
        have hlt1 : (h.toNetData.graph.head ⟨t.val, by omega⟩).val < d.k * d.n := by
          dsimp only [h, kMultiHighData, NetData.graph]; rw [dif_pos t.isLt]
          exact kMulti_flat_lt (kMulti_div_lt hm (hspec.koi_lt t.val t.isLt)) (d.head _).isLt
        have hlt2 : (h.toNetData.graph.tail ⟨t.val, by omega⟩).val < d.k * d.n := by
          dsimp only [h, kMultiHighData, NetData.graph]; rw [dif_pos t.isLt]
          exact kMulti_flat_lt (kMulti_div_lt hm (hspec.koi_lt t.val t.isLt)) (d.tail _).isLt
        rw [if_neg (fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega),
          if_neg (fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega), sub_self]
    have h2 : (∑ a : Fin prep.1.1,
        ((if h.toNetData.graph.head ⟨prep.1.2.1 + a.val, by omega⟩ = ⟨d.k * d.n, by omega⟩ then
            f ⟨prep.1.2.1 + a.val, by omega⟩ else 0) -
         (if h.toNetData.graph.tail ⟨prep.1.2.1 + a.val, by omega⟩ = ⟨d.k * d.n, by omega⟩ then
            f ⟨prep.1.2.1 + a.val, by omega⟩ else 0))) =
        -(∑ a : Fin prep.1.1, f ⟨prep.1.2.1 + a.val, by omega⟩) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hhead_lt : (h.toNetData.graph.head ⟨prep.1.2.1 + a.val, by omega⟩).val < d.k * d.n := by
        dsimp only [h, kMultiHighData, NetData.graph]
        rw [dif_neg (by omega), dif_pos (by omega)]
        exact kMulti_flat_lt (hspec.ids_lt _ (by omega)) (d.src _).isLt
      have htail_eq : h.toNetData.graph.tail ⟨prep.1.2.1 + a.val, by omega⟩ = ⟨d.k * d.n, by omega⟩ := by
        apply Fin.ext; dsimp only [h, kMultiHighData, NetData.graph]
        rw [dif_neg (by omega), dif_pos (by omega)]
      rw [if_neg (fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega),
        if_pos htail_eq, zero_sub]
    have h3 : (∑ a : Fin prep.1.1,
        ((if h.toNetData.graph.head ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ = ⟨d.k * d.n, by omega⟩ then
            f ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0) -
         (if h.toNetData.graph.tail ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ = ⟨d.k * d.n, by omega⟩ then
            f ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0))) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        have hhead_eq : (h.toNetData.graph.head ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩).val = d.k * d.n + 1 := by
          dsimp only [h, kMultiHighData, NetData.graph]
          rw [dif_neg (by omega), dif_neg (by omega)]
        have htail_lt : (h.toNetData.graph.tail ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩).val < d.k * d.n := by
          dsimp only [h, kMultiHighData, NetData.graph]
          rw [dif_neg (by omega), dif_neg (by omega)]
          exact kMulti_flat_lt (hspec.ids_lt _ (by omega)) (d.sink _).isLt
        rw [if_neg (fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega),
          if_neg (fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega), sub_self]
    have h123 : (0 : ℝ) + -(∑ a : Fin prep.1.1, f ⟨prep.1.2.1 + a.val, by omega⟩) + 0 =
        -(∑ a : Fin prep.1.1, f ⟨prep.1.2.1 + a.val, by omega⟩) := by ring
    refine Eq.trans ?_ h123
    congr 1; congr 1
  · -- At `T_node = k * n + 1`
    unfold Digraph.inflow
    change (∑ e' : Fin (prep.1.2.1 + 2 * prep.1.1), _) = _
    rw [sum_fin_split3]
    have h1 : (∑ t : Fin prep.1.2.1,
        ((if h.toNetData.graph.head ⟨t.val, by omega⟩ = ⟨d.k * d.n + 1, by omega⟩ then f ⟨t.val, by omega⟩ else 0) -
         (if h.toNetData.graph.tail ⟨t.val, by omega⟩ = ⟨d.k * d.n + 1, by omega⟩ then f ⟨t.val, by omega⟩ else 0))) = 0 :=
      Finset.sum_eq_zero fun t _ => by
        have hlt1 : (h.toNetData.graph.head ⟨t.val, by omega⟩).val < d.k * d.n := by
          dsimp only [h, kMultiHighData, NetData.graph]; rw [dif_pos t.isLt]
          exact kMulti_flat_lt (kMulti_div_lt hm (hspec.koi_lt t.val t.isLt)) (d.head _).isLt
        have hlt2 : (h.toNetData.graph.tail ⟨t.val, by omega⟩).val < d.k * d.n := by
          dsimp only [h, kMultiHighData, NetData.graph]; rw [dif_pos t.isLt]
          exact kMulti_flat_lt (kMulti_div_lt hm (hspec.koi_lt t.val t.isLt)) (d.tail _).isLt
        rw [if_neg (fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega),
          if_neg (fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega), sub_self]
    have h2 : (∑ a : Fin prep.1.1,
        ((if h.toNetData.graph.head ⟨prep.1.2.1 + a.val, by omega⟩ = ⟨d.k * d.n + 1, by omega⟩ then
            f ⟨prep.1.2.1 + a.val, by omega⟩ else 0) -
         (if h.toNetData.graph.tail ⟨prep.1.2.1 + a.val, by omega⟩ = ⟨d.k * d.n + 1, by omega⟩ then
            f ⟨prep.1.2.1 + a.val, by omega⟩ else 0))) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        have hhead_lt : (h.toNetData.graph.head ⟨prep.1.2.1 + a.val, by omega⟩).val < d.k * d.n := by
          dsimp only [h, kMultiHighData, NetData.graph]
          rw [dif_neg (by omega), dif_pos (by omega)]
          exact kMulti_flat_lt (hspec.ids_lt _ (by omega)) (d.src _).isLt
        have htail_eq : (h.toNetData.graph.tail ⟨prep.1.2.1 + a.val, by omega⟩).val = d.k * d.n := by
          dsimp only [h, kMultiHighData, NetData.graph]
          rw [dif_neg (by omega), dif_pos (by omega)]
        rw [if_neg (fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega),
          if_neg (fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega), sub_self]
    have h3 : (∑ a : Fin prep.1.1,
        ((if h.toNetData.graph.head ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ = ⟨d.k * d.n + 1, by omega⟩ then
            f ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0) -
         (if h.toNetData.graph.tail ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ = ⟨d.k * d.n + 1, by omega⟩ then
            f ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0))) =
        ∑ a : Fin prep.1.1, f ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ :=
      Finset.sum_congr rfl fun a _ => by
        have hhead_eq : h.toNetData.graph.head ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ = ⟨d.k * d.n + 1, by omega⟩ := by
          apply Fin.ext; dsimp only [h, kMultiHighData, NetData.graph]
          rw [dif_neg (by omega), dif_neg (by omega)]
        have htail_lt : (h.toNetData.graph.tail ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩).val < d.k * d.n := by
          dsimp only [h, kMultiHighData, NetData.graph]
          rw [dif_neg (by omega), dif_neg (by omega)]
          exact kMulti_flat_lt (hspec.ids_lt _ (by omega)) (d.sink _).isLt
        rw [if_pos hhead_eq,
          if_neg (fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega), sub_zero]
    have h123 : (0 : ℝ) + 0 + (∑ a : Fin prep.1.1, f ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩) =
        ∑ a : Fin prep.1.1, f ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ := by ring
    refine Eq.trans ?_ h123
    congr 1; congr 1
  · -- At copy vertex `(i, v)`
    intro i v
    have hn : 1 ≤ d.n := by have := kMulti_n_ge_two hv; omega
    let w : Fin (d.k * d.n + 2) := ⟨i.val * d.n + v.val, by have := kMulti_flat_lt i.isLt v.isLt; omega⟩
    unfold Digraph.inflow
    change (∑ e' : Fin (prep.1.2.1 + 2 * prep.1.1), _) = _
    rw [sum_fin_split3]
    -- Part 1: kept graph edges sum to `d.graph.inflow (g i) v`
    have h1 : (∑ t : Fin prep.1.2.1,
        ((if h.toNetData.graph.head ⟨t.val, by omega⟩ = w then f ⟨t.val, by omega⟩ else 0) -
         (if h.toNetData.graph.tail ⟨t.val, by omega⟩ = w then f ⟨t.val, by omega⟩ else 0))) =
        d.graph.inflow (g i) v := by
      unfold Digraph.inflow g kMultiExtractFlow
      dsimp only [KMultiflowData.graph]
      have hcomm : (∑ e : Fin d.m,
          ((if d.head e = v then ∑ t : Fin prep.1.2.1,
              if prep.2.2.2.2.2.1.getD t.val 0 = i.val * d.m + e.val then f ⟨t.val, by omega⟩ else 0 else 0) -
           (if d.tail e = v then ∑ t : Fin prep.1.2.1,
              if prep.2.2.2.2.2.1.getD t.val 0 = i.val * d.m + e.val then f ⟨t.val, by omega⟩ else 0 else 0))) =
          ∑ t : Fin prep.1.2.1, ∑ e : Fin d.m,
            ((if d.head e = v ∧ prep.2.2.2.2.2.1.getD t.val 0 = i.val * d.m + e.val then f ⟨t.val, by omega⟩ else 0) -
             (if d.tail e = v ∧ prep.2.2.2.2.2.1.getD t.val 0 = i.val * d.m + e.val then f ⟨t.val, by omega⟩ else 0)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_sub_distrib]
        congr 1
        · by_cases hh : d.head e = v
          · simp [hh]
          · simp [hh]
        · by_cases ht : d.tail e = v
          · simp [ht]
          · simp [ht]
      refine Eq.trans ?_ hcomm.symm
      refine Finset.sum_congr rfl fun t _ => ?_
      set orig := prep.2.2.2.2.2.1.getD t.val 0
      have horig : orig < d.k * d.m := hspec.koi_lt t.val t.isLt
      let i0 : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
      let e0 : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
      have hflat : i0.val * d.m + e0.val = orig := by
        dsimp only [i0, e0]; rw [Nat.mul_comm]; exact Nat.div_add_mod orig d.m
      have hhd_iff : (h.toNetData.graph.head ⟨t.val, by omega⟩ = w) ↔ (i0 = i ∧ d.head e0 = v) := by
        constructor
        · intro hEq
          have hv_eq := congrArg Fin.val hEq
          dsimp only [h, kMultiHighData, NetData.graph, w] at hv_eq
          rw [dif_pos t.isLt] at hv_eq; dsimp only at hv_eq
          have hq : i0.val = i.val := by
            have h1 := congrArg (· / d.n) hv_eq
            rw [Nat.mul_comm i0.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt (d.head e0).isLt, Nat.add_zero,
              Nat.mul_comm i.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero] at h1
            exact h1
          have hr : (d.head e0).val = v.val := by
            have h1 := congrArg (· % d.n) hv_eq
            rw [Nat.mul_comm i0.val d.n, Nat.mul_add_mod, Nat.mod_eq_of_lt (d.head e0).isLt,
              Nat.mul_comm i.val d.n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt] at h1
            exact h1
          exact ⟨Fin.ext hq, Fin.ext hr⟩
        · rintro ⟨rfl, hh⟩
          apply Fin.ext; dsimp only [h, kMultiHighData, NetData.graph, w]
          rw [dif_pos t.isLt]; dsimp only
          have : (d.head e0).val = v.val := congrArg Fin.val hh
          exact congrArg (i0.val * d.n + ·) this
      have htl_iff : (h.toNetData.graph.tail ⟨t.val, by omega⟩ = w) ↔ (i0 = i ∧ d.tail e0 = v) := by
        constructor
        · intro hEq
          have hv_eq := congrArg Fin.val hEq
          dsimp only [h, kMultiHighData, NetData.graph, w] at hv_eq
          rw [dif_pos t.isLt] at hv_eq; dsimp only at hv_eq
          have hq : i0.val = i.val := by
            have h1 := congrArg (· / d.n) hv_eq
            rw [Nat.mul_comm i0.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt (d.tail e0).isLt, Nat.add_zero,
              Nat.mul_comm i.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero] at h1
            exact h1
          have hr : (d.tail e0).val = v.val := by
            have h1 := congrArg (· % d.n) hv_eq
            rw [Nat.mul_comm i0.val d.n, Nat.mul_add_mod, Nat.mod_eq_of_lt (d.tail e0).isLt,
              Nat.mul_comm i.val d.n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt] at h1
            exact h1
          exact ⟨Fin.ext hq, Fin.ext hr⟩
        · rintro ⟨rfl, ht⟩
          apply Fin.ext; dsimp only [h, kMultiHighData, NetData.graph, w]
          rw [dif_pos t.isLt]; dsimp only
          have : (d.tail e0).val = v.val := congrArg Fin.val ht
          exact congrArg (i0.val * d.n + ·) this
      symm
      rw [Finset.sum_eq_single e0]
      · simp only [hhd_iff, htl_iff]
        have hi_iff : (orig = i.val * d.m + e0.val) ↔ (i0 = i) := by
          constructor
          · intro hEq
            have : orig / d.m = i.val := by
              rw [hEq, Nat.mul_comm i.val d.m, Nat.mul_add_div hm, Nat.div_eq_of_lt e0.isLt, Nat.add_zero]
            exact Fin.ext this
          · rintro rfl; exact hflat.symm
        simp only [hi_iff, and_comm]
      · intro e _ hne
        have hneq : orig ≠ i.val * d.m + e.val := by
          intro hEq
          have : orig % d.m = e.val := by
            rw [hEq, Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
          exact hne (Fin.ext this.symm)
        simp [hneq]
      · intro hmem; exact absurd (Finset.mem_univ e0) hmem
    -- Part 2: source terminal edges
    have h2 : (∑ a : Fin prep.1.1,
        ((if h.toNetData.graph.head ⟨prep.1.2.1 + a.val, by omega⟩ = w then
            f ⟨prep.1.2.1 + a.val, by omega⟩ else 0) -
         (if h.toNetData.graph.tail ⟨prep.1.2.1 + a.val, by omega⟩ = w then
            f ⟨prep.1.2.1 + a.val, by omega⟩ else 0))) =
        ∑ a : Fin prep.1.1,
          if prep.2.1.getD a.val 0 = i.val ∧ d.src i = v then f ⟨prep.1.2.1 + a.val, by omega⟩ else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have htl_ne : h.toNetData.graph.tail ⟨prep.1.2.1 + a.val, by omega⟩ ≠ w := fun hEq => by
        have hv_eq := congrArg Fin.val hEq
        dsimp only [h, kMultiHighData, NetData.graph, w] at hv_eq
        rw [dif_neg (by omega), dif_pos (by omega)] at hv_eq
        dsimp only at hv_eq
        have := kMulti_flat_lt i.isLt v.isLt; omega
      rw [if_neg htl_ne, sub_zero]
      have hhd_iff : (h.toNetData.graph.head ⟨prep.1.2.1 + a.val, by omega⟩ = w) ↔
          (prep.2.1.getD a.val 0 = i.val ∧ d.src i = v) := by
        let ja : Fin d.k := ⟨prep.2.1.getD a.val 0, hspec.ids_lt a.val a.isLt⟩
        constructor
        · intro hEq
          have hv_eq := congrArg Fin.val hEq
          dsimp only [h, kMultiHighData, NetData.graph, w] at hv_eq
          rw [dif_neg (by omega), dif_pos (by omega)] at hv_eq
          have hsub : prep.1.2.1 + a.val - prep.1.2.1 = a.val := by omega
          simp only [hsub] at hv_eq
          have hq : ja.val = i.val := by
            have h1 := congrArg (· / d.n) hv_eq
            rw [Nat.mul_comm ja.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt (d.src ja).isLt, Nat.add_zero,
              Nat.mul_comm i.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero] at h1
            exact h1
          have hji : ja = i := Fin.ext hq
          have hr : (d.src ja).val = v.val := by
            have h1 := congrArg (· % d.n) hv_eq
            rw [Nat.mul_comm ja.val d.n, Nat.mul_add_mod, Nat.mod_eq_of_lt (d.src ja).isLt,
              Nat.mul_comm i.val d.n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt] at h1
            exact h1
          exact ⟨hq, hji ▸ Fin.ext hr⟩
        · rintro ⟨hq, hs⟩
          have hji : ja = i := Fin.ext hq
          apply Fin.ext; dsimp only [h, kMultiHighData, NetData.graph, w]
          rw [dif_neg (by omega), dif_pos (by omega)]
          have hsub : prep.1.2.1 + a.val - prep.1.2.1 = a.val := by omega
          simp only [hsub]
          change ja.val * d.n + (d.src ja).val = i.val * d.n + v.val
          rw [hji, hs]
      simp only [hhd_iff]
    -- Part 3: sink terminal edges
    have h3 : (∑ a : Fin prep.1.1,
        ((if h.toNetData.graph.head ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ = w then
            f ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0) -
         (if h.toNetData.graph.tail ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ = w then
            f ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0))) =
        -(∑ a : Fin prep.1.1,
          if prep.2.1.getD a.val 0 = i.val ∧ d.sink i = v then
            f ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hhd_ne : h.toNetData.graph.head ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ ≠ w := fun hEq => by
        have hv_eq := congrArg Fin.val hEq
        dsimp only [h, kMultiHighData, NetData.graph, w] at hv_eq
        rw [dif_neg (by omega), dif_neg (by omega)] at hv_eq
        dsimp only at hv_eq
        have := kMulti_flat_lt i.isLt v.isLt; omega
      rw [if_neg hhd_ne, zero_sub]
      congr 1
      have htl_iff : (h.toNetData.graph.tail ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ = w) ↔
          (prep.2.1.getD a.val 0 = i.val ∧ d.sink i = v) := by
        let ja : Fin d.k := ⟨prep.2.1.getD a.val 0, hspec.ids_lt a.val a.isLt⟩
        constructor
        · intro hEq
          have hv_eq := congrArg Fin.val hEq
          dsimp only [h, kMultiHighData, NetData.graph, w] at hv_eq
          rw [dif_neg (by omega), dif_neg (by omega)] at hv_eq
          have hsub : prep.1.2.1 + prep.1.1 + a.val - (prep.1.2.1 + prep.1.1) = a.val := by omega
          simp only [hsub] at hv_eq
          have hq : ja.val = i.val := by
            have h1 := congrArg (· / d.n) hv_eq
            rw [Nat.mul_comm ja.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt (d.sink ja).isLt, Nat.add_zero,
              Nat.mul_comm i.val d.n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero] at h1
            exact h1
          have hji : ja = i := Fin.ext hq
          have hr : (d.sink ja).val = v.val := by
            have h1 := congrArg (· % d.n) hv_eq
            rw [Nat.mul_comm ja.val d.n, Nat.mul_add_mod, Nat.mod_eq_of_lt (d.sink ja).isLt,
              Nat.mul_comm i.val d.n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt] at h1
            exact h1
          exact ⟨hq, hji ▸ Fin.ext hr⟩
        · rintro ⟨hq, ht⟩
          have hji : ja = i := Fin.ext hq
          apply Fin.ext; dsimp only [h, kMultiHighData, NetData.graph, w]
          rw [dif_neg (by omega), dif_neg (by omega)]
          have hsub : prep.1.2.1 + prep.1.1 + a.val - (prep.1.2.1 + prep.1.1) = a.val := by omega
          simp only [hsub]
          change ja.val * d.n + (d.sink ja).val = i.val * d.n + v.val
          rw [hji, ht]
      simp only [htl_iff]
    have h123 : d.graph.inflow (g i) v +
        (∑ a : Fin prep.1.1,
          if prep.2.1.getD a.val 0 = i.val ∧ d.src i = v then f ⟨prep.1.2.1 + a.val, by omega⟩ else 0) +
        -(∑ a : Fin prep.1.1,
          if prep.2.1.getD a.val 0 = i.val ∧ d.sink i = v then
            f ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0) =
        d.graph.inflow (g i) v +
        (∑ a : Fin prep.1.1,
          if prep.2.1.getD a.val 0 = i.val ∧ d.src i = v then f ⟨prep.1.2.1 + a.val, by omega⟩ else 0) -
        (∑ a : Fin prep.1.1,
          if prep.2.1.getD a.val 0 = i.val ∧ d.sink i = v then
            f ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0) := by ring
    refine Eq.trans ?_ h123
    congr 1; congr 1

/-- Block cost values of `kMultiHighData`: active blocks evaluate to `load / (cap e / U)` and
the dummy terminal block evaluates to `0`. -/
theorem kMultiHighData_values (d : KMultiflowData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d prep)
    (hA : 1 ≤ prep.1.1) (hm : 1 ≤ d.m)
    (f : Fin (prep.1.2.1 + 2 * prep.1.1) → ℝ)
    (b : Fin (prep.1.2.2 + 1)) :
    (kMultiHighData d hv prep hspec hA hm).values f b =
      if hb : b.val < prep.1.2.2 then
        let e : Fin d.m := ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val hb⟩
        (∑ i : Fin d.k, kMultiExtractFlow d prep f i e) / ((d.cap e : ℝ) / (d.U : ℝ))
      else 0 := by
  have hUh_pos : (0 : ℝ) < (kMultiUh d : ℝ) := by exact_mod_cast kMultiUh_pos hv
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := by exact_mod_cast kMulti_U_pos hv
  have hS_pos : (0 : ℝ) < (kMultiScale d : ℝ) := by exact_mod_cast kMultiScale_pos hv
  unfold CircData.values
  dsimp only [kMultiHighData]
  split_ifs with hb
  · set e : Fin d.m := ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val hb⟩
    dsimp only [divBlockCost]
    rw [divCircuit_cost]
    have hload := kMultiHighData_load_active d hv prep hspec hA hm f b hb
    change ((kMultiHighData d hv prep hspec hA hm).load f b) / _ = _
    rw [hload]
    congr 1
    have hUh_eq : (kMultiUh d : ℝ) = (kMultiScale d : ℝ) * (d.U : ℝ) := by
      unfold kMultiUh; push_cast; ring
    rw [hUh_eq]; push_cast
    field_simp [ne_of_gt hS_pos, ne_of_gt hU_pos]
  · dsimp only [zeroBlockCost]
    rw [zeroCircuit_cost]

theorem kMultiHighData_eps (d : KMultiflowData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d prep)
    (hA : 1 ≤ prep.1.1) (hm : 1 ≤ d.m) :
    (kMultiHighData d hv prep hspec hA hm).ε = 1 / 2 := by
  have hM_pos : (0 : ℝ) < (kMultiMult d : ℝ) := by exact_mod_cast kMultiMult_pos hv
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := by exact_mod_cast kMulti_U_pos hv
  unfold NetData.ε
  dsimp only [kMultiHighData, kMultiUh, kMultiScale]
  push_cast
  field_simp [hM_pos.ne', hU_pos.ne']
  ring

theorem kMultiHighData_degree (d : KMultiflowData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d prep)
    (hA : 1 ≤ prep.1.1) (hm : 1 ≤ d.m) :
    (kMultiHighData d hv prep hspec hA hm).degree = 2 := by
  obtain ⟨_, hK⟩ := kMulti_active_dims hspec hA hm
  unfold CircData.degree
  have hsup : (Finset.univ.sup fun B : Fin (kMultiHighData d hv prep hspec hA hm).K =>
      ((kMultiHighData d hv prep hspec hA hm).cost B).circuit.formalDegree) = 2 := by
    apply le_antisymm
    · refine Finset.sup_le fun B _ => ?_
      dsimp only [kMultiHighData]
      split_ifs
      · dsimp only [divBlockCost]; rw [divCircuit_formalDegree]
      · dsimp only [zeroBlockCost]; rw [zeroCircuit_formalDegree]; omega
    · have hle := Finset.le_sup
        (f := fun B : Fin (kMultiHighData d hv prep hspec hA hm).K =>
          ((kMultiHighData d hv prep hspec hA hm).cost B).circuit.formalDegree)
        (Finset.mem_univ (⟨0, by dsimp only [kMultiHighData]; omega⟩ :
          Fin (kMultiHighData d hv prep hspec hA hm).K))
      dsimp only [kMultiHighData] at hle
      rw [dif_pos (by omega : 0 < prep.1.2.2)] at hle
      dsimp only [divBlockCost] at hle
      rwa [divCircuit_formalDegree] at hle
  rw [hsup]; rfl

theorem kMultiHighData_size (d : KMultiflowData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d prep)
    (hA : 1 ≤ prep.1.1) (hm : 1 ≤ d.m) :
    (kMultiHighData d hv prep hspec hA hm).size = 3 := by
  obtain ⟨_, hK⟩ := kMulti_active_dims hspec hA hm
  unfold CircData.size
  apply le_antisymm
  · refine Finset.sup_le fun B _ => ?_
    dsimp only [kMultiHighData]
    split_ifs
    · dsimp only [divBlockCost, divCircuit]; omega
    · dsimp only [zeroBlockCost, zeroCircuit]; omega
  · have hle := Finset.le_sup
      (f := fun B : Fin (kMultiHighData d hv prep hspec hA hm).K =>
        ((kMultiHighData d hv prep hspec hA hm).cost B).circuit.size)
      (Finset.mem_univ (⟨0, by dsimp only [kMultiHighData]; omega⟩ :
        Fin (kMultiHighData d hv prep hspec hA hm).K))
    dsimp only [kMultiHighData] at hle
    rw [dif_pos (by omega : 0 < prep.1.2.2)] at hle
    exact hle

/-! ## 6. Validity of `kMultiHighData` (`kMultiToHigh`) -/

set_option maxHeartbeats 1600000 in
theorem kMultiHighData_valid (d : KMultiflowData) (hv : d.Valid)
    (prep : MultiPrepResult) (hspec : MultiPrepSpec d prep)
    (hA : 1 ≤ prep.1.1) (hm : 1 ≤ d.m) :
    (kMultiHighData d hv prep hspec hA hm).Valid := by
  set h := kMultiHighData d hv prep hspec hA hm
  have hm_h : h.toNetData.m = prep.1.2.1 + 2 * prep.1.1 := rfl
  have hn_h : h.toNetData.n = d.k * d.n + 2 := rfl
  have hU : 1 ≤ d.U := kMulti_U_pos hv
  have hk : 1 ≤ d.k := hv.k_pos
  have hn : 2 ≤ d.n := kMulti_n_ge_two hv
  obtain ⟨hM, hK⟩ := kMulti_active_dims hspec hA hm
  have hM_le : prep.1.2.1 ≤ d.k * d.m := hspec.mKeep_le
  have hA_le : prep.1.1 ≤ d.k := hspec.aCnt_le
  have hK_le : prep.1.2.2 ≤ d.m := hspec.kAct_le
  have hMult : 1 ≤ kMultiMult d := kMultiMult_pos hv
  have hS : 1 ≤ kMultiScale d := kMultiScale_pos hv
  have hUh : 1 ≤ kMultiUh d := kMultiUh_pos hv
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := by exact_mod_cast hU
  have hS_pos : (0 : ℝ) < (kMultiScale d : ℝ) := by exact_mod_cast hS
  have hUh_pos : (0 : ℝ) < (kMultiUh d : ℝ) := by exact_mod_cast hUh
  have hSU : (kMultiScale d : ℝ) / (kMultiUh d : ℝ) = 1 / (d.U : ℝ) := by
    have : (kMultiUh d : ℝ) = (kMultiScale d : ℝ) * (d.U : ℝ) := by
      unfold kMultiUh; push_cast; ring
    rw [this]; field_simp [ne_of_gt hS_pos, ne_of_gt hU_pos]
  have hUh_eq : 8 * (d.k + 1) * (2 * d.m + 2) * d.U ^ 3 = kMultiUh d := by
    unfold kMultiUh kMultiScale kMultiMult; ring
  have h2k2mU_le : 2 * d.k * (2 * d.m + 1) * d.U ≤ kMultiUh d := by
    rw [← hUh_eq]
    have h1 : 2 * d.k * (2 * d.m + 1) ≤ 8 * (d.k + 1) * (2 * d.m + 2) := by nlinarith
    have h2 : d.U ≤ d.U ^ 3 := by
      have : 1 ≤ d.U ^ 2 := Nat.one_le_pow 2 _ hU
      have hcube : d.U ^ 3 = d.U * d.U ^ 2 := by ring
      rw [hcube]; exact Nat.le_mul_of_pos_right d.U this
    exact Nat.mul_le_mul h1 h2
  have hU2_le_Uh : d.U ^ 2 ≤ kMultiUh d := by
    rw [← hUh_eq]
    have h1 : 1 ≤ 8 * (d.k + 1) * (2 * d.m + 2) * d.U :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)) hU
    have : 8 * (d.k + 1) * (2 * d.m + 2) * d.U ^ 3 =
        d.U ^ 2 * (8 * (d.k + 1) * (2 * d.m + 2) * d.U) := by ring
    rw [this]; exact Nat.le_mul_of_pos_right _ h1
  have hS_le_Uh : kMultiScale d ≤ kMultiUh d := by
    unfold kMultiUh; exact Nat.le_mul_of_pos_right _ hU
  have hU2S_le : d.U ^ 2 * kMultiScale d ≤ kMultiUh d ^ 2 := by
    calc d.U ^ 2 * kMultiScale d ≤ kMultiUh d * kMultiUh d := Nat.mul_le_mul hU2_le_Uh hS_le_Uh
      _ = kMultiUh d ^ 2 := by ring
  -- `startFlow` extracted values
  have hsf_extract : ∀ (i : Fin d.k) (e : Fin d.m),
      kMultiExtractFlow d prep h.startFlow i e =
        (prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 : ℝ) / (d.U : ℝ) := by
    intro i e
    by_cases hpos : 0 < prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0
    · obtain ⟨t, ht, hkoi⟩ := hspec.koi_surj i e hpos
      have hflat : (⟨prep.2.2.2.2.2.1.getD t 0 / d.m, kMulti_div_lt hm (hspec.koi_lt t ht)⟩ : Fin d.k) = i ∧
          (⟨prep.2.2.2.2.2.1.getD t 0 % d.m, Nat.mod_lt _ hm⟩ : Fin d.m) = e :=
        ⟨Fin.ext (by
          dsimp only; rw [hkoi, Nat.mul_comm i.val d.m, Nat.mul_add_div hm,
            Nat.div_eq_of_lt e.isLt, Nat.add_zero]),
         Fin.ext (by
          dsimp only; rw [hkoi, Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt])⟩
      have h1 := kMultiExtractFlow_at_koi hspec hm h.startFlow ⟨t, ht⟩
      dsimp only at h1
      rw [hflat.1, hflat.2] at h1
      rw [h1]
      unfold NetData.startFlow NetData.val
      dsimp only [h, kMultiHighData]
      rw [dif_pos ht, hkoi]; push_cast
      rw [mul_div_assoc, hSU]; ring
    · have h0 : prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 = 0 := by omega
      rw [kMultiExtractFlow_zero_of_unkept hspec h.startFlow i e h0, h0]
      simp
  -- `startFlow` real demand balance
  have hstart_dem : ∀ w : Fin h.n, h.toNetData.graph.inflow h.startFlow w = h.toNetData.val (h.demand w) := by
    intro w
    by_cases hwS : w.val = d.k * d.n
    · have hw_eq : w = ⟨d.k * d.n, by dsimp only [h, kMultiHighData]; omega⟩ := Fin.ext hwS
      rw [hw_eq, (kMultiHighData_inflow d hv prep hspec hA hm h.startFlow).1]
      have hsum : (∑ a : Fin prep.1.1, h.startFlow ⟨prep.1.2.1 + a.val, by omega⟩) =
          (prep.1.2.1 : ℝ) / (d.U : ℝ) := by
        have hterm : ∀ a : Fin prep.1.1,
            h.startFlow ⟨prep.1.2.1 + a.val, by omega⟩ = (prep.2.2.1.getD a.val 0 : ℝ) / (d.U : ℝ) := by
          intro a
          unfold NetData.startFlow NetData.val; dsimp only [h, kMultiHighData]
          rw [dif_neg (by omega), dif_pos (by omega)]
          have hsub : prep.1.2.1 + a.val - prep.1.2.1 = a.val := by omega
          rw [hsub]; push_cast; rw [mul_div_assoc, hSU]; ring
        simp_rw [hterm, ← Finset.sum_div]
        congr 1
        rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun a => prep.2.2.1.getD a 0)]
        exact_mod_cast hspec.mKeep_sum
      have hrhs : h.toNetData.val (h.demand ⟨d.k * d.n, by dsimp only [h, kMultiHighData]; omega⟩) =
          -((prep.1.2.1 : ℝ) / (d.U : ℝ)) := by
        unfold NetData.val; dsimp only [h, kMultiHighData]
        rw [if_pos rfl]; push_cast; rw [neg_div, mul_div_assoc, hSU]; ring
      rw [hrhs]; congr 1
    · by_cases hwT : w.val = d.k * d.n + 1
      · have hw_eq : w = ⟨d.k * d.n + 1, by dsimp only [h, kMultiHighData]; omega⟩ := Fin.ext hwT
        rw [hw_eq, (kMultiHighData_inflow d hv prep hspec hA hm h.startFlow).2.1]
        have hsum : (∑ a : Fin prep.1.1, h.startFlow ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩) =
            (prep.1.2.1 : ℝ) / (d.U : ℝ) := by
          have hterm : ∀ a : Fin prep.1.1,
              h.startFlow ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ =
                (prep.2.2.1.getD a.val 0 : ℝ) / (d.U : ℝ) := by
            intro a
            unfold NetData.startFlow NetData.val; dsimp only [h, kMultiHighData]
            rw [dif_neg (by omega), dif_neg (by omega)]
            have hsub : prep.1.2.1 + prep.1.1 + a.val - (prep.1.2.1 + prep.1.1) = a.val := by omega
            rw [hsub]; push_cast; rw [mul_div_assoc, hSU]; ring
          simp_rw [hterm, ← Finset.sum_div]
          congr 1
          rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun a => prep.2.2.1.getD a 0)]
          exact_mod_cast hspec.mKeep_sum
        have hrhs : h.toNetData.val (h.demand ⟨d.k * d.n + 1, by dsimp only [h, kMultiHighData]; omega⟩) =
            (prep.1.2.1 : ℝ) / (d.U : ℝ) := by
          unfold NetData.val; dsimp only [h, kMultiHighData]
          rw [if_neg (by omega), if_pos rfl]; push_cast; rw [mul_div_assoc, hSU]; ring
        rw [hrhs]; exact hsum
      · have hw_lt : w.val < d.k * d.n := by
          have := w.isLt; dsimp only [h, kMultiHighData] at this; omega
        have hn1 : 1 ≤ d.n := by omega
        let i : Fin d.k := ⟨w.val / d.n, kMulti_div_lt hn1 hw_lt⟩
        let v : Fin d.n := ⟨w.val % d.n, Nat.mod_lt _ hn1⟩
        have hw_eq : w = ⟨i.val * d.n + v.val,
            by dsimp only [h, kMultiHighData]; have := kMulti_flat_lt i.isLt v.isLt; omega⟩ :=
          Fin.ext (by dsimp only [i, v]; rw [Nat.mul_comm]; exact (Nat.div_add_mod w.val d.n).symm)
        have hdem0 : h.toNetData.val (h.demand w) = 0 := by
          unfold NetData.val; dsimp only [h, kMultiHighData]; rw [if_neg hwS, if_neg hwT]; simp
        rw [hdem0, hw_eq, (kMultiHighData_inflow d hv prep hspec hA hm h.startFlow).2.2 i v]
        have hg_eq : kMultiExtractFlow d prep h.startFlow i =
            fun e => ((prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 : ℤ) : ℝ) / (d.U : ℝ) := by
          funext e; rw [hsf_extract i e]; push_cast; rfl
        have hin_div : d.graph.inflow (kMultiExtractFlow d prep h.startFlow i) v =
            ((d.graph.inflow (fun e => (prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 : ℤ)) v : ℤ) : ℝ) /
              (d.U : ℝ) := by
          rw [hg_eq]; unfold Digraph.inflow
          rw [Int.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp [sub_div, neg_div]
        rw [hin_div]
        by_cases hact_i : ∃ a < prep.1.1, prep.2.1.getD a 0 = i.val
        · obtain ⟨a0, ha0, hida0⟩ := hact_i
          obtain ⟨_, _, _, _, _, _, _, _, hcons, hsrc_in, hsink_in⟩ := hspec.active_flow a0 ha0
          have hi_eq : (⟨prep.2.1.getD a0 0, hspec.ids_lt a0 ha0⟩ : Fin d.k) = i := Fin.ext hida0
          rw [hi_eq] at hcons hsrc_in hsink_in
          have huniq : ∀ a : Fin prep.1.1, prep.2.1.getD a.val 0 = i.val ↔ a = ⟨a0, ha0⟩ := by
            intro a; constructor
            · intro hEq
              by_contra hne
              have hne' : a.val ≠ a0 := fun h => hne (Fin.ext h)
              rcases lt_or_gt_of_ne hne' with hlt | hgt
              · have := hspec.ids_strict a.val a0 hlt ha0; omega
              · have := hspec.ids_strict a0 a.val hgt a.isLt; omega
            · rintro rfl; exact hida0
          have hts : (∑ a : Fin prep.1.1,
              if prep.2.1.getD a.val 0 = i.val ∧ d.src i = v then
                h.startFlow ⟨prep.1.2.1 + a.val, by omega⟩ else 0) =
              if d.src i = v then (prep.2.2.1.getD a0 0 : ℝ) / (d.U : ℝ) else 0 := by
            rw [Finset.sum_eq_single (⟨a0, ha0⟩ : Fin prep.1.1)]
            · simp only [hida0, true_and]
              split_ifs
              · unfold NetData.startFlow NetData.val; dsimp only [h, kMultiHighData]
                rw [dif_neg (by omega), dif_pos (by omega)]
                have hsub : prep.1.2.1 + a0 - prep.1.2.1 = a0 := by omega
                rw [hsub]; push_cast; rw [mul_div_assoc, hSU]; ring
              · rfl
            · intro a _ hne; rw [if_neg]; rintro ⟨h1, _⟩; exact hne ((huniq a).mp h1)
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have htt : (∑ a : Fin prep.1.1,
              if prep.2.1.getD a.val 0 = i.val ∧ d.sink i = v then
                h.startFlow ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0) =
              if d.sink i = v then (prep.2.2.1.getD a0 0 : ℝ) / (d.U : ℝ) else 0 := by
            rw [Finset.sum_eq_single (⟨a0, ha0⟩ : Fin prep.1.1)]
            · simp only [hida0, true_and]
              split_ifs
              · unfold NetData.startFlow NetData.val; dsimp only [h, kMultiHighData]
                rw [dif_neg (by omega), dif_neg (by omega)]
                have hsub : prep.1.2.1 + prep.1.1 + a0 - (prep.1.2.1 + prep.1.1) = a0 := by omega
                rw [hsub]; push_cast; rw [mul_div_assoc, hSU]; ring
              · rfl
            · intro a _ hne; rw [if_neg]; rintro ⟨h1, _⟩; exact hne ((huniq a).mp h1)
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hsub_eq :
              ((d.graph.inflow (fun e => (prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 : ℤ)) v : ℤ) : ℝ) / (d.U : ℝ) +
              (if d.src i = v then (prep.2.2.1.getD a0 0 : ℝ) / (d.U : ℝ) else 0) -
              (if d.sink i = v then (prep.2.2.1.getD a0 0 : ℝ) / (d.U : ℝ) else 0) = 0 := by
            by_cases hvs : v = d.src i
            · rw [hvs, hsrc_in, if_pos rfl, if_neg (hv.distinct i).symm]; push_cast; ring
            · by_cases hvt : v = d.sink i
              · rw [hvt, hsink_in, if_neg (hv.distinct i), if_pos rfl]; push_cast; ring
              · rw [hcons v hvs hvt, if_neg (Ne.symm hvs), if_neg (Ne.symm hvt)]; simp
          refine Eq.trans ?_ hsub_eq
          congr 1; congr 1
        · push Not at hact_i
          have hzero_i := (hspec.inactive_cut i hact_i).1
          have hin0 : d.graph.inflow (fun e => (prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 : ℤ)) v = 0 := by
            unfold Digraph.inflow
            refine Finset.sum_eq_zero fun e _ => by
              dsimp only; rw [hzero_i e]; simp
          have hts0 : (∑ a : Fin prep.1.1,
              if prep.2.1.getD a.val 0 = i.val ∧ d.src i = v then
                h.startFlow ⟨prep.1.2.1 + a.val, by omega⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun a _ => by rw [if_neg]; rintro ⟨h1, _⟩; exact hact_i a.val a.isLt h1
          have htt0 : (∑ a : Fin prep.1.1,
              if prep.2.1.getD a.val 0 = i.val ∧ d.sink i = v then
                h.startFlow ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun a _ => by rw [if_neg]; rintro ⟨h1, _⟩; exact hact_i a.val a.isLt h1
          have hsub0 : ((0 : ℤ) : ℝ) / (d.U : ℝ) + (0 : ℝ) - (0 : ℝ) = 0 := by simp
          rw [hin0]
          refine Eq.trans ?_ hsub0
          congr 1; congr 1
  -- Strict interiority of `h.start`
  have hstart_int : ∀ e' : Fin h.m, h.lower e' < h.start e' ∧ h.start e' < h.upper e' := by
    intro e'
    dsimp only [h, kMultiHighData]
    split_ifs with h1 h2
    · have horig := hspec.koi_lt e'.val h1
      have hpos := hspec.koi_pos e'.val h1
      let i0 : Fin d.k := ⟨prep.2.2.2.2.2.1.getD e'.val 0 / d.m, kMulti_div_lt hm horig⟩
      let e0 : Fin d.m := ⟨prep.2.2.2.2.2.1.getD e'.val 0 % d.m, Nat.mod_lt _ hm⟩
      have hfl : i0.val * d.m + e0.val = prep.2.2.2.2.2.1.getD e'.val 0 := by
        dsimp only [i0, e0]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      rw [← hfl] at hpos
      obtain ⟨a, ha, hida⟩ := (hspec.comm_active i0).mpr ⟨e0, hpos⟩
      obtain ⟨R, B, _, _, _, _, _, hfl_b, _, _, _⟩ := hspec.active_flow a ha
      have hi_eq : (⟨prep.2.1.getD a 0, hspec.ids_lt a ha⟩ : Fin d.k) = i0 := Fin.ext hida
      rw [hi_eq] at hfl_b
      have hsf_le : prep.2.2.2.2.2.2.getD (prep.2.2.2.2.2.1.getD e'.val 0) 0 ≤ 2 * d.m + 1 := by
        rw [← hfl]
        by_cases hRB : R (d.tail e0) ∧ B (d.head e0)
        · exact ((hfl_b e0).1 hRB).2
        · have := (hfl_b e0).2 hRB; omega
      have hnat : prep.2.2.2.2.2.2.getD (prep.2.2.2.2.2.1.getD e'.val 0) 0 * kMultiScale d <
          2 * d.k * (2 * d.m + 1) * d.U * kMultiUh d := by
        have hlt1 : 2 * d.m + 1 < 2 * d.k * (2 * d.m + 1) * d.U := by
          have h2 : 2 ≤ 2 * d.k * d.U := by nlinarith only [hk, hU]
          have h3 : 1 ≤ 2 * d.m + 1 := by omega
          have h4 : 2 * d.k * (2 * d.m + 1) * d.U = (2 * d.k * d.U) * (2 * d.m + 1) := by ring
          nlinarith only [h2, h3, h4]
        calc prep.2.2.2.2.2.2.getD (prep.2.2.2.2.2.1.getD e'.val 0) 0 * kMultiScale d
            ≤ (2 * d.m + 1) * kMultiScale d := Nat.mul_le_mul_right _ hsf_le
          _ ≤ (2 * d.m + 1) * kMultiUh d := Nat.mul_le_mul_left _ hS_le_Uh
          _ < (2 * d.k * (2 * d.m + 1) * d.U) * kMultiUh d := Nat.mul_lt_mul_of_pos_right hlt1 hUh
      exact ⟨by exact_mod_cast Nat.mul_pos (hspec.koi_pos e'.val h1) hS, by exact_mod_cast hnat⟩
    · have hkp := hspec.kepts_pos (e'.val - prep.1.2.1) (by omega)
      have hnat : prep.2.2.1.getD (e'.val - prep.1.2.1) 0 * kMultiScale d <
          2 * d.k * (2 * d.m + 1) * d.U * kMultiUh d := by
        have hlt1 : d.m < 2 * d.k * (2 * d.m + 1) * d.U := by
          have h2 : 2 ≤ 2 * d.k * d.U := by nlinarith only [hk, hU]
          have h4 : 2 * d.k * (2 * d.m + 1) * d.U = (2 * d.k * d.U) * (2 * d.m + 1) := by ring
          nlinarith only [h2, h4, hm]
        calc prep.2.2.1.getD (e'.val - prep.1.2.1) 0 * kMultiScale d
            ≤ d.m * kMultiScale d := Nat.mul_le_mul_right _ hkp.2
          _ ≤ d.m * kMultiUh d := Nat.mul_le_mul_left _ hS_le_Uh
          _ < (2 * d.k * (2 * d.m + 1) * d.U) * kMultiUh d := Nat.mul_lt_mul_of_pos_right hlt1 hUh
      exact ⟨by exact_mod_cast Nat.mul_pos hkp.1 hS, by exact_mod_cast hnat⟩
    · have hkp := hspec.kepts_pos (e'.val - (prep.1.2.1 + prep.1.1))
        (by have := e'.isLt; dsimp only [h, kMultiHighData] at this; omega)
      have hnat : prep.2.2.1.getD (e'.val - (prep.1.2.1 + prep.1.1)) 0 * kMultiScale d <
          2 * d.k * (2 * d.m + 1) * d.U * kMultiUh d := by
        have hlt1 : d.m < 2 * d.k * (2 * d.m + 1) * d.U := by
          have h2 : 2 ≤ 2 * d.k * d.U := by nlinarith only [hk, hU]
          have h4 : 2 * d.k * (2 * d.m + 1) * d.U = (2 * d.k * d.U) * (2 * d.m + 1) := by ring
          nlinarith only [h2, h4, hm]
        calc prep.2.2.1.getD (e'.val - (prep.1.2.1 + prep.1.1)) 0 * kMultiScale d
            ≤ d.m * kMultiScale d := Nat.mul_le_mul_right _ hkp.2
          _ ≤ d.m * kMultiUh d := Nat.mul_le_mul_left _ hS_le_Uh
          _ < (2 * d.k * (2 * d.m + 1) * d.U) * kMultiUh d := Nat.mul_lt_mul_of_pos_right hlt1 hUh
      exact ⟨by exact_mod_cast Nat.mul_pos hkp.1 hS, by exact_mod_cast hnat⟩
  have hstart_feas : h.toNetData.Feasible h.startFlow :=
    ⟨fun e' => ⟨div_le_div_of_nonneg_right (by exact_mod_cast (hstart_int e').1.le) hUh_pos.le,
       div_le_div_of_nonneg_right (by exact_mod_cast (hstart_int e').2.le) hUh_pos.le⟩,
     hstart_dem⟩
  -- Value bound on `startFlow`: `F_b(startFlow) ≤ d.k * (2 * d.m + 1)`
  have hstart_val_le : ∀ b : Fin h.K, h.values h.startFlow b ≤ (d.k * (2 * d.m + 1) : ℝ) := by
    intro b
    rw [kMultiHighData_values d hv prep hspec hA hm h.startFlow b]
    split_ifs with hb
    · set e : Fin d.m := ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val hb⟩
      have hcap1 : (1 : ℝ) ≤ (d.cap e : ℝ) := by exact_mod_cast hv.cap_pos e
      have hsum_le : (∑ i : Fin d.k, kMultiExtractFlow d prep h.startFlow i e) ≤
          ((d.k * (2 * d.m + 1) : ℕ) : ℝ) / (d.U : ℝ) := by
        simp_rw [hsf_extract, ← Finset.sum_div]
        apply div_le_div_of_nonneg_right _ (le_of_lt hU_pos)
        rw [← Nat.cast_sum]
        have hnat : (∑ i : Fin d.k, prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0) ≤
            d.k * (2 * d.m + 1) := by
          calc (∑ i : Fin d.k, prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0)
              ≤ ∑ _i : Fin d.k, (2 * d.m + 1) := by
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases hpos : 0 < prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0
                · obtain ⟨a, ha, hida⟩ := (hspec.comm_active i).mpr ⟨e, hpos⟩
                  obtain ⟨R, B, _, _, _, _, _, hfl_b, _, _, _⟩ := hspec.active_flow a ha
                  have hi_eq : (⟨prep.2.1.getD a 0, hspec.ids_lt a ha⟩ : Fin d.k) = i := Fin.ext hida
                  rw [hi_eq] at hfl_b
                  by_cases hRB : R (d.tail e) ∧ B (d.head e)
                  · exact ((hfl_b e).1 hRB).2
                  · have := (hfl_b e).2 hRB; omega
                · omega
            _ = d.k * (2 * d.m + 1) := by simp
        exact_mod_cast hnat
      calc (∑ i : Fin d.k, kMultiExtractFlow d prep h.startFlow i e) / ((d.cap e : ℝ) / (d.U : ℝ))
          ≤ (((d.k * (2 * d.m + 1) : ℕ) : ℝ) / (d.U : ℝ)) / ((1 : ℝ) / (d.U : ℝ)) := by
            apply div_le_div₀ (by positivity) hsum_le (by positivity)
            exact div_le_div_of_nonneg_right hcap1 (le_of_lt hU_pos)
        _ = (d.k * (2 * d.m + 1) : ℝ) := by
            push_cast; field_simp [ne_of_gt hU_pos]
    · positivity
  -- Assemble `NetData.Valid`
  have hup_small : 2 * d.k * (2 * d.m + 1) * d.U * kMultiUh d ≤ kMultiUh d ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right _ h2k2mU_le
  have hnet_valid : h.toNetData.Valid :=
    { eps_pos := Nat.mul_pos (Nat.mul_pos (by decide) hMult) hU
      eps_le := by
        change 4 * kMultiMult d * d.U ≤ 8 * kMultiMult d * d.U
        exact Nat.mul_le_mul_right d.U (by omega)
      delta_pos := le_rfl
      delta_le := hUh
      lower_small := fun _ => Nat.zero_le _
      upper_small := fun _ => by
        change ((2 * d.k * (2 * d.m + 1) * d.U * kMultiUh d : ℕ) : ℤ).natAbs ≤ kMultiUh d ^ 2
        rw [Int.natAbs_natCast]; exact hup_small
      start_small := fun e' => by
        have hi := hstart_int e'
        have h0 : (0 : ℤ) ≤ h.start e' := by
          have : h.lower e' = 0 := rfl; omega
        have hle : h.start e' ≤ ((2 * d.k * (2 * d.m + 1) * d.U * kMultiUh d : ℕ) : ℤ) := hi.2.le
        have hnat : (h.start e').natAbs ≤ 2 * d.k * (2 * d.m + 1) * d.U * kMultiUh d := by omega
        exact hnat.trans hup_small
      demand_small := fun w => by
        have hms : prep.1.2.1 * kMultiScale d ≤ kMultiUh d ^ 2 := by
          have hkm_le : d.k * d.m ≤ kMultiUh d := by
            have : d.k * d.m ≤ 2 * d.k * (2 * d.m + 1) * d.U := by nlinarith
            exact this.trans h2k2mU_le
          calc prep.1.2.1 * kMultiScale d
              ≤ (d.k * d.m) * kMultiUh d := Nat.mul_le_mul hM_le hS_le_Uh
            _ ≤ kMultiUh d * kMultiUh d := Nat.mul_le_mul_right _ hkm_le
            _ = kMultiUh d ^ 2 := by ring
        change (h.demand w).natAbs ≤ kMultiUh d ^ 2
        dsimp only [h, kMultiHighData]
        split_ifs
        · rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hms
        · rw [Int.natAbs_natCast]; exact hms
        · exact Nat.zero_le _
      interior := hstart_int
      balance := fun w => by
        have hreal := hstart_dem w
        unfold Digraph.inflow NetData.startFlow NetData.val at hreal
        have hsum : (∑ e' : Fin h.m,
            ((if h.toNetData.graph.head e' = w then (h.start e' : ℝ) / (h.U : ℝ) else 0) -
             (if h.toNetData.graph.tail e' = w then (h.start e' : ℝ) / (h.U : ℝ) else 0))) =
            ((h.toNetData.graph.inflow h.start w : ℤ) : ℝ) / (h.U : ℝ) := by
          unfold Digraph.inflow
          rw [Int.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun e' _ => by split_ifs <;> simp [sub_div, neg_div]
        rw [hsum] at hreal
        have hcast : ((h.toNetData.graph.inflow h.start w : ℤ) : ℝ) = (h.demand w : ℝ) :=
          (div_left_inj' (ne_of_gt hUh_pos)).mp hreal
        exact_mod_cast hcast }
  -- Assemble `CircData.Shape`
  have hshape : h.toCircData.Shape :=
    { net := hnet_valid
      onto := fun b => by
        by_cases hb : b.val < prep.1.2.2
        · obtain ⟨i0, hpos⟩ := hspec.eOfG_active b.val hb
          let e0 : Fin d.m := ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val hb⟩
          obtain ⟨t, ht, hkoi⟩ := hspec.koi_surj i0 e0 hpos
          refine ⟨⟨t, by dsimp only [h, kMultiHighData]; omega⟩, ?_⟩
          apply Fin.ext
          dsimp only [h, kMultiHighData]
          rw [dif_pos ht]
          dsimp only
          rw [hkoi]
          have hr : (i0.val * d.m + e0.val) % d.m = e0.val := by
            rw [Nat.mul_comm i0.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e0.isLt]
          rw [hr]
          exact hspec.gOfE_inv b.val hb
        · have hbeq : b.val = prep.1.2.2 := by
            have := b.isLt; dsimp only [h, kMultiHighData] at this; omega
          refine ⟨⟨prep.1.2.1, by dsimp only [h, kMultiHighData]; omega⟩, ?_⟩
          apply Fin.ext
          dsimp only [h, kMultiHighData]
          rw [dif_neg (by omega)]; exact hbeq.symm
      coeff_pos := fun _ => hUh
      coeff_le := fun _ => by change kMultiUh d ≤ kMultiUh d ^ 2; rw [sq]; exact Nat.le_mul_of_pos_right _ hUh
      constants := fun b => by
        dsimp only [h, kMultiHighData]
        by_cases hb : b.val < prep.1.2.2
        · rw [dif_pos hb]; dsimp only [divBlockCost]
          exact divCircuit_gridConstants (kMultiUh d) (prep.1.2.2 + 1) b _
            ((Nat.mul_le_mul_right _ (hv.cap_le _)).trans hU2S_le)
        · rw [dif_neg hb]; dsimp only [zeroBlockCost]
          exact zeroCircuit_gridConstants (kMultiUh d) (prep.1.2.2 + 1)
      gates := fun b => by
        rw [kMultiHighData_degree d hv prep hspec hA hm]
        have haux : ∀ {c1 c2 : BlockCost (kMultiHighData d hv prep hspec hA hm).block b},
            c1 = c2 → (∀ i : Fin c2.circuit.size, c2.circuit.dag.degrees[i.val] ≤ 2) →
            ∀ i : Fin c1.circuit.size, c1.circuit.dag.degrees[i.val] ≤ 2 := by
          intro c1 c2 hEq h2; subst hEq; exact h2
        by_cases hb : b.val < prep.1.2.2
        · refine haux (c2 := divBlockCost id b b rfl
            (((d.cap ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val hb⟩ * kMultiScale d : ℕ) : ℝ) /
              (kMultiUh d : ℝ))
            (div_pos (by exact_mod_cast Nat.mul_pos (hv.cap_pos _) hS) hUh_pos)) ?_
            (fun i => divCircuit_degrees_le (prep.1.2.2 + 1) b _ _ i)
          dsimp only [h, kMultiHighData]; rw [dif_pos hb]
        · refine haux (c2 := zeroBlockCost id b) ?_ (fun i => zeroCircuit_degrees_le (prep.1.2.2 + 1) i)
          dsimp only [h, kMultiHighData]; rw [dif_neg hb] }
  have hp1 : 1 ≤ d.pExp := by
    unfold KMultiflowData.pExp
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hp_pos : (0 : ℝ) < (d.pExp : ℝ) := by exact_mod_cast hp1
  have hp_ge_clog : Nat.clog 2 (d.m + 2) ≤ d.pExp := by
    unfold KMultiflowData.pExp
    have h1 : 1 ≤ 8 * (d.U / d.eps + 1) := Nat.mul_pos (by decide) (Nat.succ_pos _)
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ h1)
  refine
    { shape := hshape
      exponent := hp1
      start_value := fun b => by
        calc h.values h.startFlow b
            ≤ (d.k * (2 * d.m + 1) : ℝ) := hstart_val_le b
          _ ≤ (kMultiUh d : ℝ) := by
              have : d.k * (2 * d.m + 1) ≤ kMultiUh d := by
                have h1 : 1 ≤ 2 * d.U := by omega
                have hle : d.k * (2 * d.m + 1) ≤ 2 * d.k * (2 * d.m + 1) * d.U := by
                  calc d.k * (2 * d.m + 1) = d.k * (2 * d.m + 1) * 1 := (Nat.mul_one _).symm
                    _ ≤ d.k * (2 * d.m + 1) * (2 * d.U) := Nat.mul_le_mul_left _ h1
                    _ = 2 * d.k * (2 * d.m + 1) * d.U := by ring
                exact hle.trans h2k2mU_le
              exact_mod_cast this
      lo_pos := le_rfl
      hi_le := by
        change 2 * d.k * (2 * d.m + 1) * kMultiUh d ≤ kMultiUh d ^ 2
        have hle : 2 * d.k * (2 * d.m + 1) ≤ kMultiUh d := by
          have : 2 * d.k * (2 * d.m + 1) ≤ 2 * d.k * (2 * d.m + 1) * d.U :=
            Nat.le_mul_of_pos_right _ hU
          exact this.trans h2k2mU_le
        rw [sq]; exact Nat.mul_le_mul_right _ hle
      bracket := ?_ }
  have hne : (Scaling.Search.costSet h.toNetData.Feasible h.values d.pExp).Nonempty :=
    ⟨Scaling.energy d.pExp (h.values h.startFlow), h.startFlow, hstart_feas, rfl⟩
  have hbdd : BddBelow (Scaling.Search.costSet h.toNetData.Feasible h.values d.pExp) := by
    refine ⟨0, ?_⟩
    rintro c ⟨f, hf, rfl⟩
    refine Finset.sum_nonneg fun b _ => pow_nonneg ?_ _
    rw [kMultiHighData_values d hv prep hspec hA hm f b]
    split_ifs
    · refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (by positivity)
      unfold kMultiExtractFlow
      refine Finset.sum_nonneg fun t _ => by
        split_ifs
        · have := (hf.1 ⟨t.val, by omega⟩).1; dsimp only [h, kMultiHighData, NetData.val] at this; simpa using this
        · exact le_rfl
    · exact le_rfl
  constructor
  · -- Lower bound: `1 / U_h ≤ (sInf costSet) ^ (1 / p)`
    have hinf_ge : (1 / (kMultiUh d : ℝ)) ^ d.pExp ≤
        sInf (Scaling.Search.costSet h.toNetData.Feasible h.values d.pExp) := by
      refine le_csInf hne ?_
      rintro c ⟨f, hf, rfl⟩
      have hS_in := (kMultiHighData_inflow d hv prep hspec hA hm f).1
      have hS_dem := hf.2 ⟨d.k * d.n, by dsimp only [h, kMultiHighData]; omega⟩
      have hsum_S : (∑ a : Fin prep.1.1, f ⟨prep.1.2.1 + a.val, by omega⟩) =
          (prep.1.2.1 : ℝ) / (d.U : ℝ) := by
        rw [hS_in] at hS_dem
        have hneg : -(∑ a : Fin prep.1.1, f ⟨prep.1.2.1 + a.val, by omega⟩) =
            -((prep.1.2.1 : ℝ) / (d.U : ℝ)) := by
          refine hS_dem.trans ?_
          unfold NetData.val; dsimp only [h, kMultiHighData]
          rw [if_pos rfl]; push_cast
          rw [neg_div, mul_div_assoc, hSU, mul_one_div]
        exact neg_inj.mp hneg
      have hex_a : ∃ a : Fin prep.1.1, (1 : ℝ) / ((d.k : ℝ) * (d.U : ℝ)) ≤
          f ⟨prep.1.2.1 + a.val, by omega⟩ := by
        by_contra hall
        push Not at hall
        have hlt : (∑ a : Fin prep.1.1, f ⟨prep.1.2.1 + a.val, by omega⟩) <
            ∑ _a : Fin prep.1.1, (1 : ℝ) / ((d.k : ℝ) * (d.U : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hA⟩, Finset.mem_univ _⟩ (fun a _ => hall a)
        rw [hsum_S, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
        have hle1 : (prep.1.1 : ℝ) * (1 / ((d.k : ℝ) * (d.U : ℝ))) ≤ (1 : ℝ) / (d.U : ℝ) := by
          have hAkR : (prep.1.1 : ℝ) ≤ (d.k : ℝ) := by exact_mod_cast hA_le
          have hk_pos : (0 : ℝ) < (d.k : ℝ) := by exact_mod_cast hk
          rw [mul_one_div, div_le_div_iff₀ (mul_pos hk_pos hU_pos) hU_pos]
          nlinarith only [hAkR, hU_pos]
        have hge1 : (1 : ℝ) / (d.U : ℝ) ≤ (prep.1.2.1 : ℝ) / (d.U : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hM) (le_of_lt hU_pos)
        linarith
      obtain ⟨a0, ha0_ge⟩ := hex_a
      let i0 : Fin d.k := ⟨prep.2.1.getD a0.val 0, hspec.ids_lt a0.val a0.isLt⟩
      have hsrc_dem := hf.2 ⟨i0.val * d.n + (d.src i0).val,
        by dsimp only [h, kMultiHighData]; have := kMulti_flat_lt i0.isLt (d.src i0).isLt; omega⟩
      have hdem0 : h.toNetData.val (h.demand ⟨i0.val * d.n + (d.src i0).val,
          by dsimp only [h, kMultiHighData]; have := kMulti_flat_lt i0.isLt (d.src i0).isLt; omega⟩) = 0 := by
        unfold NetData.val; dsimp only [h, kMultiHighData]
        have hlt := kMulti_flat_lt i0.isLt (d.src i0).isLt
        rw [if_neg (by omega), if_neg (by omega)]; simp
      rw [hdem0, (kMultiHighData_inflow d hv prep hspec hA hm f).2.2 i0 (d.src i0)] at hsrc_dem
      have hterm_s : (∑ a : Fin prep.1.1,
          if prep.2.1.getD a.val 0 = i0.val ∧ d.src i0 = d.src i0 then
            f ⟨prep.1.2.1 + a.val, by omega⟩ else 0) = f ⟨prep.1.2.1 + a0.val, by omega⟩ := by
        rw [Finset.sum_eq_single a0]
        · simp [i0]
        · intro a _ hne
          rw [if_neg]; rintro ⟨hEq, _⟩
          have hne' : a.val ≠ a0.val := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · have := hspec.ids_strict a.val a0.val hlt a0.isLt; dsimp only [i0] at hEq; omega
          · have := hspec.ids_strict a0.val a.val hgt a.isLt; dsimp only [i0] at hEq; omega
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hterm_t : (∑ a : Fin prep.1.1,
          if prep.2.1.getD a.val 0 = i0.val ∧ d.sink i0 = d.src i0 then
            f ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [if_neg]; rintro ⟨_, hEq⟩; exact (hv.distinct i0).symm hEq
      have hsrc_dem' : d.graph.inflow (kMultiExtractFlow d prep f i0) (d.src i0) +
          f ⟨prep.1.2.1 + a0.val, by omega⟩ - 0 = 0 :=
        (congrArg₂ (· - ·) (congrArg₂ (· + ·) rfl hterm_s.symm) hterm_t.symm).trans hsrc_dem
      have hnn_f : ∀ e', 0 ≤ f e' := fun e' => by
        have hlow := (hf.1 e').1
        unfold NetData.val at hlow; dsimp only [h, kMultiHighData] at hlow; simpa using hlow
      have hnn_g : ∀ i e, 0 ≤ kMultiExtractFlow d prep f i e := fun i e => by
        unfold kMultiExtractFlow
        refine Finset.sum_nonneg fun t _ => ?_
        split_ifs
        · exact hnn_f _
        · exact le_rfl
      have hout_ge : f ⟨prep.1.2.1 + a0.val, by omega⟩ ≤
          ∑ e : Fin d.m, kMultiExtractFlow d prep f i0 e := by
        have h1 : -d.graph.inflow (kMultiExtractFlow d prep f i0) (d.src i0) =
            f ⟨prep.1.2.1 + a0.val, by omega⟩ := by linarith [hsrc_dem']
        rw [← h1]; unfold Digraph.inflow; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun e _ => by have := hnn_g i0 e; split_ifs <;> linarith
      have hex_e : ∃ e : Fin d.m,
          (1 : ℝ) / ((d.k : ℝ) * (d.m : ℝ) * (d.U : ℝ)) ≤ kMultiExtractFlow d prep f i0 e := by
        by_contra hall
        push Not at hall
        have hlt : (∑ e : Fin d.m, kMultiExtractFlow d prep f i0 e) <
            ∑ _e : Fin d.m, (1 : ℝ) / ((d.k : ℝ) * (d.m : ℝ) * (d.U : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun e _ => hall e)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
        have hm_pos : (0 : ℝ) < (d.m : ℝ) := by exact_mod_cast hm
        have hsimp : (d.m : ℝ) * (1 / ((d.k : ℝ) * (d.m : ℝ) * (d.U : ℝ))) =
            1 / ((d.k : ℝ) * (d.U : ℝ)) := by field_simp [ne_of_gt hm_pos]
        rw [hsimp] at hlt; linarith
      obtain ⟨e0, he0_ge⟩ := hex_e
      have he0_pos : 0 < kMultiExtractFlow d prep f i0 e0 := lt_of_lt_of_le (by positivity) he0_ge
      have hsf_pos : 0 < prep.2.2.2.2.2.2.getD (i0.val * d.m + e0.val) 0 := by
        by_contra h0
        have hz : prep.2.2.2.2.2.2.getD (i0.val * d.m + e0.val) 0 = 0 := by omega
        rw [kMultiExtractFlow_zero_of_unkept hspec f i0 e0 hz] at he0_pos
        exact lt_irrefl 0 he0_pos
      obtain ⟨hgb_lt, hgb_inv⟩ := hspec.active_in_grp i0 e0 hsf_pos
      let b0 : Fin h.K := ⟨prep.2.2.2.1.getD e0.val 0, by dsimp only [h, kMultiHighData]; omega⟩
      have hb0_val : (1 : ℝ) / (kMultiUh d : ℝ) ≤ h.values f b0 := by
        rw [kMultiHighData_values d hv prep hspec hA hm f b0, dif_pos hgb_lt]
        have he_eq : (⟨prep.2.2.2.2.1.getD b0.val 0, hspec.eOfG_lt b0.val hgb_lt⟩ : Fin d.m) = e0 :=
          Fin.ext hgb_inv
        rw [he_eq]
        have hload_ge : kMultiExtractFlow d prep f i0 e0 ≤
            ∑ i : Fin d.k, kMultiExtractFlow d prep f i e0 :=
          Finset.single_le_sum (fun i _ => hnn_g i e0) (Finset.mem_univ i0)
        have hcap_le : (d.cap e0 : ℝ) / (d.U : ℝ) ≤ (d.U : ℝ) := by
          rw [div_le_iff₀ hU_pos]
          have : d.cap e0 ≤ d.U ^ 2 := hv.cap_le e0
          exact_mod_cast (by simpa [sq] using this : d.cap e0 ≤ d.U * d.U)
        have h1 : (1 : ℝ) / ((d.k : ℝ) * (d.m : ℝ) * (d.U : ℝ) ^ 2) ≤
            (∑ i : Fin d.k, kMultiExtractFlow d prep f i e0) / ((d.cap e0 : ℝ) / (d.U : ℝ)) := by
          calc (1 : ℝ) / ((d.k : ℝ) * (d.m : ℝ) * (d.U : ℝ) ^ 2)
              = ((1 : ℝ) / ((d.k : ℝ) * (d.m : ℝ) * (d.U : ℝ))) / (d.U : ℝ) := by
                field_simp [ne_of_gt hU_pos]
            _ ≤ (∑ i : Fin d.k, kMultiExtractFlow d prep f i e0) / ((d.cap e0 : ℝ) / (d.U : ℝ)) :=
                div_le_div₀ (Finset.sum_nonneg fun i _ => hnn_g i e0) (he0_ge.trans hload_ge)
                  (div_pos (by exact_mod_cast hv.cap_pos e0) hU_pos) hcap_le
        have h2 : (d.k : ℝ) * (d.m : ℝ) * (d.U : ℝ) ^ 2 ≤ (kMultiUh d : ℝ) := by
          have : d.k * d.m * d.U ^ 2 ≤ kMultiUh d := by
            rw [← hUh_eq]
            have h1' : d.k * d.m ≤ 8 * (d.k + 1) * (2 * d.m + 2) := by nlinarith only [hk, hm]
            have h2' : d.U ^ 2 ≤ d.U ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hU
            exact Nat.mul_le_mul h1' h2'
          exact_mod_cast this
        have hkmU_pos : (0 : ℝ) < (d.k : ℝ) * (d.m : ℝ) * (d.U : ℝ) ^ 2 :=
          mul_pos (mul_pos (by exact_mod_cast hk) (by exact_mod_cast hm)) (pow_pos hU_pos 2)
        exact (one_div_le_one_div_of_le hkmU_pos h2).trans h1
      calc (1 / (kMultiUh d : ℝ)) ^ d.pExp
          ≤ (h.values f b0) ^ d.pExp := pow_le_pow_left₀ (by positivity) hb0_val _
        _ ≤ ∑ b : Fin h.K, (h.values f b) ^ d.pExp :=
            Finset.single_le_sum (f := fun b : Fin h.K => (h.values f b) ^ d.pExp) (fun b _ => pow_nonneg (by
              rw [kMultiHighData_values d hv prep hspec hA hm f b]
              split_ifs
              · exact div_nonneg (Finset.sum_nonneg fun i _ => hnn_g i _)
                  (div_pos (by exact_mod_cast hv.cap_pos _) hU_pos).le
              · exact le_rfl) _) (Finset.mem_univ b0)
    have hpow := Real.rpow_le_rpow (by positivity) hinf_ge (by positivity : (0 : ℝ) ≤ 1 / (d.pExp : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne',
      Real.rpow_one] at hpow
    simpa [h, kMultiHighData] using hpow
  · -- Upper bound: `(sInf costSet) ^ (1 / p) ≤ hi / U_h`
    have hobj_le : Scaling.energy d.pExp (h.values h.startFlow) ≤
        (d.m : ℝ) * ((d.k * (2 * d.m + 1) : ℝ)) ^ d.pExp := by
      unfold Scaling.energy
      calc ∑ b : Fin h.K, (h.values h.startFlow b) ^ d.pExp
          = ∑ b : Fin (prep.1.2.2 + 1),
              if b.val < prep.1.2.2 then (h.values h.startFlow b) ^ d.pExp else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs with hb
            · rfl
            · rw [kMultiHighData_values d hv prep hspec hA hm h.startFlow b, dif_neg hb,
                zero_pow (by omega)]
        _ ≤ ∑ b : Fin (prep.1.2.2 + 1),
              if b.val < prep.1.2.2 then ((d.k * (2 * d.m + 1) : ℝ)) ^ d.pExp else 0 := by
            refine Finset.sum_le_sum fun b _ => ?_
            split_ifs with hb
            · have hnn : 0 ≤ h.values h.startFlow b := by
                rw [kMultiHighData_values d hv prep hspec hA hm h.startFlow b, dif_pos hb]
                exact div_nonneg (Finset.sum_nonneg fun i _ => by rw [hsf_extract]; positivity)
                  (by positivity)
              exact pow_le_pow_left₀ hnn (hstart_val_le b) _
            · exact le_rfl
        _ = (prep.1.2.2 : ℝ) * ((d.k * (2 * d.m + 1) : ℝ)) ^ d.pExp := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hcard : (Finset.univ.filter fun b : Fin (prep.1.2.2 + 1) =>
                b.val < prep.1.2.2).card = prep.1.2.2 := by
              have : (Finset.univ.filter fun b : Fin (prep.1.2.2 + 1) =>
                  b.val < prep.1.2.2) =
                  (Finset.range prep.1.2.2).attach.image
                    (fun t => ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩) := by
                ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
                constructor
                · intro hlt; exact ⟨b.val, hlt, Fin.ext rfl⟩
                · rintro ⟨t, ht, hEq⟩; rw [← hEq]; exact ht
              rw [this, Finset.card_image_of_injective]
              · rw [Finset.card_attach, Finset.card_range]
              · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
            exact_mod_cast hcard
        _ ≤ (d.m : ℝ) * ((d.k * (2 * d.m + 1) : ℝ)) ^ d.pExp :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hK_le) (by positivity)
    have hinf_le : sInf (Scaling.Search.costSet h.toNetData.Feasible h.values d.pExp) ≤
        (d.m : ℝ) * ((d.k * (2 * d.m + 1) : ℝ)) ^ d.pExp :=
      (csInf_le hbdd ⟨h.startFlow, hstart_feas, rfl⟩).trans hobj_le
    have hinf_nn : 0 ≤ sInf (Scaling.Search.costSet h.toNetData.Feasible h.values d.pExp) :=
      le_csInf hne (by
        rintro c ⟨f, hf, rfl⟩
        exact Finset.sum_nonneg fun b _ => pow_nonneg (by
          rw [kMultiHighData_values d hv prep hspec hA hm f b]
          split_ifs
          · refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (by positivity)
            unfold kMultiExtractFlow
            refine Finset.sum_nonneg fun t _ => by
              split_ifs
              · have := (hf.1 ⟨t.val, by omega⟩).1; dsimp only [h, kMultiHighData, NetData.val] at this; simpa using this
              · exact le_rfl
          · exact le_rfl) _)
    have hm_pow : (d.m : ℝ) ^ (1 / (d.pExp : ℝ)) ≤ 2 := rpow_inv_le_two hp1 hp_ge_clog
    calc (sInf (Scaling.Search.costSet h.toNetData.Feasible h.values d.pExp)) ^ (1 / (d.pExp : ℝ))
        ≤ ((d.m : ℝ) * ((d.k * (2 * d.m + 1) : ℝ)) ^ d.pExp) ^ (1 / (d.pExp : ℝ)) :=
          Real.rpow_le_rpow hinf_nn hinf_le (by positivity)
      _ = (d.m : ℝ) ^ (1 / (d.pExp : ℝ)) * (((d.k * (2 * d.m + 1) : ℝ)) ^ (d.pExp : ℝ)) ^ (1 / (d.pExp : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_natCast]
      _ = (d.m : ℝ) ^ (1 / (d.pExp : ℝ)) * (d.k * (2 * d.m + 1) : ℝ) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ 2 * (d.k * (2 * d.m + 1) : ℝ) := mul_le_mul_of_nonneg_right hm_pow (by positivity)
      _ = (h.hi : ℝ) / (h.U : ℝ) := by
          dsimp only [h, kMultiHighData]; push_cast; field_simp [ne_of_gt hUh_pos]

/-- Packaged `HighInput` for active `KMultiflowInput`. -/
noncomputable def kMultiToHigh (x : KMultiflowInput)
    (hspec : MultiPrepSpec x.1 (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)))
    (hA : 1 ≤ (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)).1.1)
    (hm : 1 ≤ x.1.m) : HighInput :=
  ⟨kMultiHighData x.1 x.2 _ hspec hA hm, kMultiHighData_valid x.1 x.2 _ hspec hA hm⟩

/-! ## 7. Exact Post-Processor Soundness & `(1 - ε)`-Optimality -/

/-- Bernoulli bound for constant-factor `ℓ_p` smoothing: with `p = 8 * (U / eps + 1) * (clog 2 (m + 2) + 1)`,
`((3 / 2) * m) ^ (1 / p) ≤ 1 + eps / U`. -/
private theorem kMulti_lp_const_factor_le {m U eps : ℕ} (heps : 1 ≤ eps) (hle : eps ≤ U) :
    let p := 8 * (U / eps + 1) * (Nat.clog 2 (m + 2) + 1)
    ((3 / 2 : ℝ) * (m : ℝ)) ^ (1 / (p : ℝ)) ≤ 1 + (eps : ℝ) / U := by
  intro p
  set ε : ℝ := (eps : ℝ) / U
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast le_trans heps hle
  have hε_pos : 0 < ε := div_pos (by exact_mod_cast heps) hU_pos
  let q := 8 * (U / eps + 1)
  let L := Nat.clog 2 (m + 2) + 1
  have hp_eq : p = q * L := rfl
  have hp1 : 1 ≤ p :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hdiv_gt : (U : ℝ) < ((U / eps + 1 : ℕ) : ℝ) * (eps : ℝ) := by
    have hmod : U < (U / eps + 1) * eps := by
      have h1 := Nat.div_add_mod U eps
      have h2 : U % eps < eps := Nat.mod_lt U (by omega)
      have h3 : (U / eps + 1) * eps = eps * (U / eps) + eps := by ring
      omega
    exact_mod_cast hmod
  have hqε : (1 : ℝ) ≤ (q : ℝ) * ε := by
    have h1 : (1 : ℝ) < ((U / eps + 1 : ℕ) : ℝ) * ε := by
      dsimp only [ε]
      rw [← mul_div_assoc, one_lt_div hU_pos]
      exact hdiv_gt
    have hq_cast : (q : ℝ) = 8 * ((U / eps + 1 : ℕ) : ℝ) := by
      dsimp only [q]; push_cast; rfl
    rw [hq_cast]
    linarith
  have hbern : (2 : ℝ) ≤ (1 + ε) ^ q := by
    have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ε) q
    linarith
  have h2L : (3 / 2 : ℝ) * (m : ℝ) ≤ (2 : ℝ) ^ L := by
    have hcl : m + 2 ≤ 2 ^ Nat.clog 2 (m + 2) := Nat.le_pow_clog (by decide) (m + 2)
    have hnat : 2 * (m + 2) ≤ 2 ^ L := by
      dsimp only [L]
      rw [pow_succ]
      omega
    have hreal : (2 : ℝ) * ((m + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hnat
    push_cast at hreal
    linarith
  have hpow : (3 / 2 : ℝ) * (m : ℝ) ≤ (1 + ε) ^ p := by
    calc (3 / 2 : ℝ) * (m : ℝ)
        ≤ (2 : ℝ) ^ L := h2L
      _ ≤ ((1 + ε) ^ q) ^ L := pow_le_pow_left₀ (by positivity) hbern L
      _ = (1 + ε) ^ p := by rw [← pow_mul, hp_eq]
  calc ((3 / 2 : ℝ) * (m : ℝ)) ^ (1 / (p : ℝ))
      ≤ ((1 + ε) ^ p) ^ (1 / (p : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = ((1 + ε) ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by rw [Real.rpow_natCast]
    _ = (1 + ε) ^ ((p : ℝ) * (1 / (p : ℝ))) := by rw [← Real.rpow_mul (by positivity)]
    _ = 1 + ε := by rw [mul_one_div_cancel hp_pos.ne', Real.rpow_one]

set_option maxHeartbeats 2400000 in
/-- Mathematical acceptance of the rescaled post-processor output from any accepted high-solver
output `y` for `kMultiToHigh x hspec hA hm`.

If `num_t = pos_t - neg_t` are the exact nonnegative numerators of `y` on kept edges `t < M_keep`,
`S_e = ∑_{t : e} num_t`, and `eStar` maximizes `S_e / cap e` (i.e. `S_e * cap eStar ≤ S_{eStar} * cap e`
for all `e`), then outputting denominator `D_out = S_{eStar} * d.U` and numerators
`(num_t * cap eStar, 0)` on kept edges (and `(0, 0)` on unkept edges) satisfies
`KMultiflowInput.accepts x y_out`. -/
theorem kMultiPost_accepts (x : KMultiflowInput)
    (hspec : MultiPrepSpec x.1 (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)))
    (hA : 1 ≤ (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)).1.1)
    (hm : 1 ≤ x.1.m)
    (y : Output) (hy : HighInput.accepts (kMultiToHigh x hspec hA hm) y)
    (eStar : Fin x.1.m)
    (S_edge : Fin x.1.m → ℕ)
    (hS_edge : ∀ e : Fin x.1.m,
      (S_edge e : ℝ) / (y.2.1 : ℝ) =
        ∑ i : Fin x.1.k, kMultiExtractFlow x.1
          (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections))
          (Output.flow (m := (kMultiToHigh x hspec hA hm).1.m) y) i e)
    (heStar_max : ∀ e : Fin x.1.m, S_edge e * x.1.cap eStar ≤ S_edge eStar * x.1.cap e)
    (y_out : Output)
    (hyout_den : y_out.2.1 = S_edge eStar * x.1.U)
    (hyout_len : y_out.2.2.1.length = x.1.k * x.1.m)
    (hyout_flow : ∀ (i : Fin x.1.k) (e : Fin x.1.m),
      Output.commFlow (k := x.1.k) (m := x.1.m) y_out i e =
        kMultiExtractFlow x.1
          (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections))
          (Output.flow (m := (kMultiToHigh x hspec hA hm).1.m) y) i e *
        ((y.2.1 : ℝ) * (x.1.cap eStar : ℝ)) / ((S_edge eStar : ℝ) * (x.1.U : ℝ))) :
    KMultiflowInput.accepts x y_out := by
  rcases x with ⟨d, hv⟩
  dsimp only at hspec hA hm hy eStar S_edge hS_edge heStar_max hyout_den hyout_len hyout_flow
  set prep := prepAllComms (Formalgo.Code.encode (Value := ℕ) d.sections)
  set h := kMultiHighData d hv prep hspec hA hm
  have hm_h : h.toNetData.m = prep.1.2.1 + 2 * prep.1.1 := rfl
  have hn_h : h.toNetData.n = d.k * d.n + 2 := rfl
  obtain ⟨hden_y, _hlen_y, hfy_feas, hfy_opt⟩ := hy
  set fy := Output.flow (m := h.m) y
  set gy := kMultiExtractFlow d prep fy
  change h.toNetData.Feasible fy at hfy_feas
  change ∀ f : Fin h.m → ℝ, h.toNetData.Feasible f →
    (∑ B : Fin h.K, h.values fy B ^ d.pExp) ≤
      (1 + h.ε) * (∑ B : Fin h.K, h.values f B ^ d.pExp) + 0 at hfy_opt
  change ∀ e : Fin d.m, (S_edge e : ℝ) / (y.2.1 : ℝ) = ∑ i : Fin d.k, gy i e at hS_edge
  change ∀ (i : Fin d.k) (e : Fin d.m), Output.commFlow (k := d.k) (m := d.m) y_out i e =
    gy i e * ((y.2.1 : ℝ) * (d.cap eStar : ℝ)) / ((S_edge eStar : ℝ) * (d.U : ℝ)) at hyout_flow
  have hU : 1 ≤ d.U := kMulti_U_pos hv
  have hk : 1 ≤ d.k := hv.k_pos
  have hU_pos : (0 : ℝ) < (d.U : ℝ) := by exact_mod_cast hU
  have hden_pos : (0 : ℝ) < (y.2.1 : ℝ) := by exact_mod_cast hden_y
  have hS_pos : (0 : ℝ) < (kMultiScale d : ℝ) := by exact_mod_cast kMultiScale_pos hv
  have hUh_pos : (0 : ℝ) < (kMultiUh d : ℝ) := by exact_mod_cast kMultiUh_pos hv
  have hSU : (kMultiScale d : ℝ) / (kMultiUh d : ℝ) = 1 / (d.U : ℝ) := by
    have : (kMultiUh d : ℝ) = (kMultiScale d : ℝ) * (d.U : ℝ) := by
      unfold kMultiUh; push_cast; ring
    rw [this]; field_simp [ne_of_gt hS_pos, ne_of_gt hU_pos]
  obtain ⟨hM, hK⟩ := kMulti_active_dims hspec hA hm
  have hfy_nn : ∀ e', 0 ≤ fy e' := fun e' => by
    have hlow := (hfy_feas.1 e').1
    unfold NetData.val at hlow
    dsimp only [h, kMultiHighData] at hlow
    simpa using hlow
  have hgy_nn : ∀ i e, 0 ≤ gy i e := fun i e => by
    unfold gy kMultiExtractFlow
    refine Finset.sum_nonneg fun t _ => ?_
    split_ifs
    · exact hfy_nn _
    · exact le_rfl
  -- Step 1: Total routed value of `gy` equals `M_keep / d.U > 0`
  have hgy_cons : ∀ (i : Fin d.k) (v : Fin d.n),
      v ≠ d.src i → v ≠ d.sink i → d.graph.inflow (gy i) v = 0 := by
    intro i v hvs hvt
    have hdem := hfy_feas.2 ⟨i.val * d.n + v.val,
      by have := kMulti_flat_lt i.isLt v.isLt; omega⟩
    have hdem0 : h.toNetData.val (h.demand ⟨i.val * d.n + v.val,
        by have := kMulti_flat_lt i.isLt v.isLt; omega⟩) = 0 := by
      unfold NetData.val; dsimp only [h, kMultiHighData]
      have hlt := kMulti_flat_lt i.isLt v.isLt
      rw [if_neg (by omega), if_neg (by omega)]; simp
    rw [hdem0, (kMultiHighData_inflow d hv prep hspec hA hm fy).2.2 i v] at hdem
    have hs0 : (∑ a : Fin prep.1.1,
        if prep.2.1.getD a.val 0 = i.val ∧ d.src i = v then fy ⟨prep.1.2.1 + a.val, by omega⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [if_neg]; rintro ⟨_, hEq⟩; exact hvs hEq.symm
    have ht0 : (∑ a : Fin prep.1.1,
        if prep.2.1.getD a.val 0 = i.val ∧ d.sink i = v then
          fy ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [if_neg]; rintro ⟨_, hEq⟩; exact hvt hEq.symm
    have hdem' : d.graph.inflow (gy i) v + 0 - 0 = 0 :=
      (congrArg₂ (· - ·) (congrArg₂ (· + ·) rfl hs0.symm) ht0.symm).trans hdem
    linarith
  have hgy_bal : ∀ i : Fin d.k, d.graph.inflow (gy i) (d.src i) = -d.graph.inflow (gy i) (d.sink i) := by
    intro i
    have hsum0 : (∑ v : Fin d.n, d.graph.inflow (gy i) v) = 0 := by
      have h1 := digraph_sum_inflow d.graph (gy i) (fun _ => True)
      simp only [Finset.filter_true, ↓reduceIte, sub_self, Finset.sum_const_zero] at h1
      exact h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (d.src i)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨(hv.distinct i).symm, Finset.mem_univ (d.sink i)⟩)] at hsum0
    have hrest : ∑ v ∈ (Finset.univ.erase (d.src i)).erase (d.sink i), d.graph.inflow (gy i) v = 0 :=
      Finset.sum_eq_zero fun v hv' => by
        have h1 := Finset.mem_erase.mp hv'
        have h2 := Finset.mem_erase.mp h1.2
        exact hgy_cons i v h2.1 h1.1
    rw [hrest, add_zero] at hsum0
    linarith
  have hgy_total : d.totalValue gy = (prep.1.2.1 : ℝ) / (d.U : ℝ) := by
    unfold KMultiflowData.totalValue
    have hsink_eq : ∀ i : Fin d.k, d.graph.inflow (gy i) (d.sink i) =
        ∑ a : Fin prep.1.1,
          if prep.2.1.getD a.val 0 = i.val then fy ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0 := by
      intro i
      have hdem := hfy_feas.2 ⟨i.val * d.n + (d.sink i).val,
        by have := kMulti_flat_lt i.isLt (d.sink i).isLt; omega⟩
      have hdem0 : h.toNetData.val (h.demand ⟨i.val * d.n + (d.sink i).val,
          by have := kMulti_flat_lt i.isLt (d.sink i).isLt; omega⟩) = 0 := by
        unfold NetData.val; dsimp only [h, kMultiHighData]
        have hlt := kMulti_flat_lt i.isLt (d.sink i).isLt
        rw [if_neg (by omega), if_neg (by omega)]; simp
      rw [hdem0, (kMultiHighData_inflow d hv prep hspec hA hm fy).2.2 i (d.sink i)] at hdem
      have hs0 : (∑ a : Fin prep.1.1,
          if prep.2.1.getD a.val 0 = i.val ∧ d.src i = d.sink i then
            fy ⟨prep.1.2.1 + a.val, by omega⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [if_neg]; rintro ⟨_, hEq⟩; exact hv.distinct i hEq
      have ht_simp : (∑ a : Fin prep.1.1,
          if prep.2.1.getD a.val 0 = i.val ∧ d.sink i = d.sink i then
            fy ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0) =
          ∑ a : Fin prep.1.1,
            if prep.2.1.getD a.val 0 = i.val then fy ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0 :=
        Finset.sum_congr rfl fun a _ => by simp
      have hdem' : d.graph.inflow (gy i) (d.sink i) + 0 -
          (∑ a : Fin prep.1.1,
            if prep.2.1.getD a.val 0 = i.val then fy ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0) = 0 :=
        (congrArg₂ (· - ·) (congrArg₂ (· + ·) rfl hs0.symm) ht_simp.symm).trans hdem
      linarith
    simp_rw [hsink_eq]
    rw [Finset.sum_comm]
    have hcollapse : (∑ a : Fin prep.1.1, ∑ i : Fin d.k,
        if prep.2.1.getD a.val 0 = i.val then fy ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0) =
        ∑ a : Fin prep.1.1, fy ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      let ia : Fin d.k := ⟨prep.2.1.getD a.val 0, hspec.ids_lt a.val a.isLt⟩
      rw [Finset.sum_eq_single ia]
      · simp [ia]
      · intro i _ hne; rw [if_neg]; intro hEq; exact hne (Fin.ext hEq.symm)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hcollapse]
    have hT_dem := hfy_feas.2 ⟨d.k * d.n + 1, by omega⟩
    rw [(kMultiHighData_inflow d hv prep hspec hA hm fy).2.1] at hT_dem
    refine Eq.trans hT_dem ?_
    unfold NetData.val; dsimp only [h, kMultiHighData]
    rw [if_neg (by omega), if_pos rfl]; push_cast; rw [mul_div_assoc, hSU]; ring
  -- Step 2: `S_edge eStar > 0` and exact congestion `λ = (S_edge eStar / y.2.1) / (cap eStar / U)`
  have hSstar_pos : 0 < S_edge eStar := by
    by_contra h0
    have hz : S_edge eStar = 0 := by omega
    have hall0 : ∀ e : Fin d.m, S_edge e = 0 := fun e => by
      have h1 := heStar_max e
      rw [hz, Nat.zero_mul] at h1
      have hcp := hv.cap_pos eStar
      nlinarith only [h1, hcp]
    have hgy0 : ∀ i e, gy i e = 0 := fun i e => by
      have hs := hS_edge e
      rw [hall0 e, Nat.cast_zero, zero_div] at hs
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => hgy_nn i' e).mp hs.symm i (Finset.mem_univ i)
    have htv0 : d.totalValue gy = 0 := by
      unfold KMultiflowData.totalValue Digraph.inflow
      simp [hgy0]
    rw [hgy_total] at htv0
    have : (0 : ℝ) < (prep.1.2.1 : ℝ) / (d.U : ℝ) := by
      have : (0 : ℝ) < (prep.1.2.1 : ℝ) := by exact_mod_cast hM
      positivity
    linarith
  have hSstar_posR : (0 : ℝ) < (S_edge eStar : ℝ) := by exact_mod_cast hSstar_pos
  have hcapStar_posR : (0 : ℝ) < (d.cap eStar : ℝ) := by exact_mod_cast hv.cap_pos eStar
  set lam : ℝ := ((S_edge eStar : ℝ) / (y.2.1 : ℝ)) / ((d.cap eStar : ℝ) / (d.U : ℝ))
  have hlam_pos : 0 < lam := div_pos (div_pos hSstar_posR hden_pos) (div_pos hcapStar_posR hU_pos)
  have hscale_eq : ∀ i e, Output.commFlow (k := d.k) (m := d.m) y_out i e = gy i e / lam := by
    intro i e
    rw [hyout_flow i e]
    dsimp only [lam]
    field_simp [ne_of_gt hden_pos, ne_of_gt hU_pos, ne_of_gt hSstar_posR, ne_of_gt hcapStar_posR]
  -- Step 3: Check `y_out` feasibility and total value `= (M_keep / U) / lam`
  have hyout_feas : d.Feasible (Output.commFlow (k := d.k) (m := d.m) y_out) := by
    refine ⟨fun i e => ?_, fun e => ?_, fun i v hvs hvt => ?_, fun i => ?_⟩
    · rw [hscale_eq i e]; exact div_nonneg (hgy_nn i e) (le_of_lt hlam_pos)
    · simp_rw [hscale_eq, ← Finset.sum_div, ← hS_edge e]
      have hcap_pos : (0 : ℝ) < (d.cap e : ℝ) := by exact_mod_cast hv.cap_pos e
      have hcross : (S_edge e : ℝ) * (d.cap eStar : ℝ) ≤ (S_edge eStar : ℝ) * (d.cap e : ℝ) := by
        exact_mod_cast heStar_max e
      rw [div_le_iff₀ hlam_pos]
      have hrhs : (d.cap e : ℝ) / (d.U : ℝ) * lam =
          ((S_edge eStar : ℝ) * (d.cap e : ℝ)) / ((y.2.1 : ℝ) * (d.cap eStar : ℝ)) := by
        dsimp only [lam]
        field_simp [ne_of_gt hden_pos, ne_of_gt hU_pos, ne_of_gt hcapStar_posR]
      rw [hrhs, div_le_div_iff₀ hden_pos (mul_pos hden_pos hcapStar_posR)]
      nlinarith only [hcross, hden_pos]
    · have hin : d.graph.inflow (fun e => gy i e / lam) v = d.graph.inflow (gy i) v / lam := by
        unfold Digraph.inflow; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      have hfn : Output.commFlow (k := d.k) (m := d.m) y_out i = fun e => gy i e / lam :=
        funext (hscale_eq i)
      rw [hfn, hin, hgy_cons i v hvs hvt, zero_div]
    · have hin : ∀ v, d.graph.inflow (fun e => gy i e / lam) v = d.graph.inflow (gy i) v / lam := by
        intro v; unfold Digraph.inflow; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      have hfn : Output.commFlow (k := d.k) (m := d.m) y_out i = fun e => gy i e / lam :=
        funext (hscale_eq i)
      rw [hfn, hin, hin, hgy_bal i, neg_div]
  have hyout_total : d.totalValue (Output.commFlow (k := d.k) (m := d.m) y_out) =
      ((prep.1.2.1 : ℝ) / (d.U : ℝ)) / lam := by
    rw [← hgy_total]
    unfold KMultiflowData.totalValue
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfn : Output.commFlow (k := d.k) (m := d.m) y_out i = fun e => gy i e / lam :=
      funext (hscale_eq i)
    rw [hfn]; unfold Digraph.inflow; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  have hp1 : 1 ≤ d.pExp := by
    unfold KMultiflowData.pExp
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hp_pos : (0 : ℝ) < (d.pExp : ℝ) := by exact_mod_cast hp1
  have hε_eq : h.ε = 1 / 2 := kMultiHighData_eps d hv prep hspec hA hm
  have h32_nn : (0 : ℝ) ≤ 1 + 1 / 2 := by norm_num
  -- Step 4: Relate `lam` to `∑ b, (h.values fy b) ^ d.pExp`
  have hlam_le_obj : lam ≤ (∑ b : Fin h.K, h.values fy b ^ d.pExp) ^ (1 / (d.pExp : ℝ)) := by
    have hsum_pos : 0 < ∑ i : Fin d.k, gy i eStar := by
      rw [← hS_edge eStar]; positivity
    have ⟨i0, _, hi0_pos⟩ : ∃ i0 ∈ (Finset.univ : Finset (Fin d.k)), 0 < gy i0 eStar := by
      by_contra hall; push Not at hall
      have hle : ∑ i : Fin d.k, gy i eStar ≤ 0 :=
        Finset.sum_nonpos fun i _ => hall i (Finset.mem_univ i)
      linarith
    have hsf_pos : 0 < prep.2.2.2.2.2.2.getD (i0.val * d.m + eStar.val) 0 := by
      by_contra h0
      have hz : prep.2.2.2.2.2.2.getD (i0.val * d.m + eStar.val) 0 = 0 := by omega
      dsimp only [gy] at hi0_pos
      rw [kMultiExtractFlow_zero_of_unkept hspec fy i0 eStar hz] at hi0_pos
      exact lt_irrefl 0 hi0_pos
    obtain ⟨hgb_lt, hgb_inv⟩ := hspec.active_in_grp i0 eStar hsf_pos
    let bStar : Fin h.K := ⟨prep.2.2.2.1.getD eStar.val 0, by dsimp only [h, kMultiHighData]; omega⟩
    have hval_eq : h.values fy bStar = lam := by
      rw [kMultiHighData_values d hv prep hspec hA hm fy bStar, dif_pos hgb_lt]
      have he_eq : (⟨prep.2.2.2.2.1.getD bStar.val 0, hspec.eOfG_lt bStar.val hgb_lt⟩ : Fin d.m) = eStar :=
        Fin.ext hgb_inv
      rw [he_eq]
      change (∑ i : Fin d.k, gy i eStar) / ((d.cap eStar : ℝ) / (d.U : ℝ)) = lam
      rw [← hS_edge eStar]
    have hle_sum : lam ^ d.pExp ≤ ∑ b : Fin h.K, h.values fy b ^ d.pExp := by
      rw [← hval_eq]
      exact Finset.single_le_sum (f := fun b : Fin h.K => h.values fy b ^ d.pExp) (fun b _ => pow_nonneg (by
        rw [kMultiHighData_values d hv prep hspec hA hm fy b]
        split_ifs
        · exact div_nonneg (Finset.sum_nonneg fun i _ => hgy_nn i _) (by positivity)
        · exact le_rfl) _) (Finset.mem_univ bStar)
    have hlam_p_nn : 0 ≤ lam ^ d.pExp := pow_nonneg (le_of_lt hlam_pos) _
    calc lam = ((lam ^ d.pExp : ℝ)) ^ (1 / (d.pExp : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlam_pos),
              mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ (∑ b : Fin h.K, h.values fy b ^ d.pExp) ^ (1 / (d.pExp : ℝ)) :=
            Real.rpow_le_rpow hlam_p_nn hle_sum (by positivity)
  have happrox : ((3 / 2 : ℝ) * (d.m : ℝ)) ^ (1 / (d.pExp : ℝ)) ≤ 1 + d.ε :=
    kMulti_lp_const_factor_le (m := d.m) hv.eps_pos hv.eps_le
  have h1me_le : (1 - d.ε) * (1 + d.ε) ≤ 1 := by
    have : 0 ≤ d.ε ^ 2 := sq_nonneg d.ε
    nlinarith
  have hstart_feas : h.toNetData.Feasible h.startFlow := by
    have hnet := (kMultiHighData_valid d hv prep hspec hA hm).shape.net
    refine ⟨fun e' => ?_, fun w => ?_⟩
    · have hi := hnet.interior e'
      exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hi.1.le) hUh_pos.le,
        div_le_div_of_nonneg_right (by exact_mod_cast hi.2.le) hUh_pos.le⟩
    · unfold NetData.startFlow NetData.val Digraph.inflow
      have hsum : ∑ e' : Fin h.m,
          ((if h.toNetData.graph.head e' = w then (h.start e' : ℝ) / h.U else 0) -
           (if h.toNetData.graph.tail e' = w then (h.start e' : ℝ) / h.U else 0)) =
          ((h.toNetData.graph.inflow h.start w : ℤ) : ℝ) / h.U := by
        unfold Digraph.inflow; rw [Int.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun e' _ => by split_ifs <;> simp [sub_div, neg_div]
      rw [hsum, hnet.balance w]
  -- Step 5: Prove `(1 - d.ε) * totalValue g ≤ totalValue y_out` for EVERY feasible `g`
  refine ⟨by rw [hyout_den]; exact Nat.mul_pos hSstar_pos hU, hyout_len, hyout_feas, ?_⟩
  intro g hg
  rw [hyout_total]
  set V_base : ℝ := ((prep.1.2.1 : ℝ) / (d.U : ℝ)) / ((d.k * (2 * d.m + 1) : ℝ))
  have hV_base_pos : 0 < V_base := by
    have : (0 : ℝ) < (prep.1.2.1 : ℝ) := by exact_mod_cast hM
    dsimp only [V_base]; positivity
  by_cases hsmall : d.totalValue g ≤ V_base
  · -- Case A: `totalValue g ≤ V_base` — compare directly against `h.startFlow`!
    have hobj_start : (∑ b : Fin h.K, h.values h.startFlow b ^ d.pExp) ≤
        (d.m : ℝ) * ((d.k * (2 * d.m + 1) : ℝ)) ^ d.pExp := by
      have hstart_le : ∀ b : Fin h.K, h.values h.startFlow b ≤ (d.k * (2 * d.m + 1) : ℝ) := by
        intro b
        rw [kMultiHighData_values d hv prep hspec hA hm h.startFlow b]
        split_ifs with hb
        · set e : Fin d.m := ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val hb⟩
          have hsf_ex : ∀ i : Fin d.k, kMultiExtractFlow d prep h.startFlow i e =
              (prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 : ℝ) / (d.U : ℝ) := by
            intro i
            by_cases hpos : 0 < prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0
            · obtain ⟨t, ht, hkoi⟩ := hspec.koi_surj i e hpos
              have h1 := kMultiExtractFlow_at_koi hspec hm h.startFlow ⟨t, ht⟩
              dsimp only at h1
              have hflat : (⟨prep.2.2.2.2.2.1.getD t 0 / d.m, kMulti_div_lt hm (hspec.koi_lt t ht)⟩ : Fin d.k) = i ∧
                  (⟨prep.2.2.2.2.2.1.getD t 0 % d.m, Nat.mod_lt _ hm⟩ : Fin d.m) = e :=
                ⟨Fin.ext (by dsimp only; rw [hkoi, Nat.mul_comm i.val d.m, Nat.mul_add_div hm,
                    Nat.div_eq_of_lt e.isLt, Nat.add_zero]),
                 Fin.ext (by dsimp only; rw [hkoi, Nat.mul_comm i.val d.m, Nat.mul_add_mod,
                    Nat.mod_eq_of_lt e.isLt])⟩
              rw [hflat.1, hflat.2] at h1
              rw [h1]; unfold NetData.startFlow NetData.val; dsimp only [h, kMultiHighData]
              rw [dif_pos ht, hkoi]; push_cast; rw [mul_div_assoc, hSU]; ring
            · have hz : prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 = 0 := by omega
              rw [kMultiExtractFlow_zero_of_unkept hspec h.startFlow i e hz, hz]; simp
          simp_rw [hsf_ex, ← Finset.sum_div]
          have hsum_le : (∑ i : Fin d.k, (prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 : ℝ)) ≤
              (d.k * (2 * d.m + 1) : ℝ) := by
            rw [← Nat.cast_sum]
            have hnat : (∑ i : Fin d.k, prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0) ≤
                d.k * (2 * d.m + 1) := by
              calc _ ≤ ∑ _i : Fin d.k, (2 * d.m + 1) := by
                    refine Finset.sum_le_sum fun i _ => ?_
                    by_cases hpos : 0 < prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0
                    · obtain ⟨a, ha, hida⟩ := (hspec.comm_active i).mpr ⟨e, hpos⟩
                      obtain ⟨R, B, _, _, _, _, _, hfl_b, _, _, _⟩ := hspec.active_flow a ha
                      have hi_eq : (⟨prep.2.1.getD a 0, hspec.ids_lt a ha⟩ : Fin d.k) = i := Fin.ext hida
                      rw [hi_eq] at hfl_b
                      by_cases hRB : R (d.tail e) ∧ B (d.head e)
                      · exact ((hfl_b e).1 hRB).2
                      · have := (hfl_b e).2 hRB; omega
                    · omega
                _ = d.k * (2 * d.m + 1) := by simp
            exact_mod_cast hnat
          have hcap1 : (1 : ℝ) ≤ (d.cap e : ℝ) := by exact_mod_cast hv.cap_pos e
          calc ((∑ i : Fin d.k, (prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 : ℝ)) / (d.U : ℝ)) /
                ((d.cap e : ℝ) / (d.U : ℝ))
              ≤ ((d.k * (2 * d.m + 1) : ℝ) / (d.U : ℝ)) / ((1 : ℝ) / (d.U : ℝ)) :=
                div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hsum_le (le_of_lt hU_pos))
                  (by positivity) (div_le_div_of_nonneg_right hcap1 (le_of_lt hU_pos))
            _ = (d.k * (2 * d.m + 1) : ℝ) := by field_simp [ne_of_gt hU_pos]
        · positivity
      calc ∑ b : Fin h.K, (h.values h.startFlow b) ^ d.pExp
          = ∑ b : Fin (prep.1.2.2 + 1),
              if b.val < prep.1.2.2 then (h.values h.startFlow b) ^ d.pExp else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs with hb
            · rfl
            · rw [kMultiHighData_values d hv prep hspec hA hm h.startFlow b, dif_neg hb,
                zero_pow (by omega)]
        _ ≤ ∑ b : Fin (prep.1.2.2 + 1),
              if b.val < prep.1.2.2 then ((d.k * (2 * d.m + 1) : ℝ)) ^ d.pExp else 0 := by
            refine Finset.sum_le_sum fun b _ => ?_
            split_ifs with hb
            · have hnn : 0 ≤ h.values h.startFlow b := by
                rw [kMultiHighData_values d hv prep hspec hA hm h.startFlow b, dif_pos hb]
                exact div_nonneg (Finset.sum_nonneg fun i _ => by
                  unfold kMultiExtractFlow; refine Finset.sum_nonneg fun t _ => by
                    split_ifs
                    · have hlow := (hstart_feas.1 ⟨t.val, by omega⟩).1
                      have h0 : h.toNetData.val (h.lower ⟨t.val, by omega⟩) = 0 := by
                        unfold NetData.val; dsimp only [h, kMultiHighData]; simp
                      rwa [h0] at hlow
                    · exact le_rfl) (by positivity)
              exact pow_le_pow_left₀ hnn (hstart_le b) _
            · exact le_rfl
        _ ≤ (d.m : ℝ) * ((d.k * (2 * d.m + 1) : ℝ)) ^ d.pExp := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.univ.filter fun b : Fin (prep.1.2.2 + 1) =>
                b.val < prep.1.2.2).card = prep.1.2.2 := by
              have : (Finset.univ.filter fun b : Fin (prep.1.2.2 + 1) =>
                  b.val < prep.1.2.2) =
                  (Finset.range prep.1.2.2).attach.image
                    (fun t => ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩) := by
                ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
                constructor
                · intro hlt; exact ⟨b.val, hlt, Fin.ext rfl⟩
                · rintro ⟨t, ht, hEq⟩; rw [← hEq]; exact ht
              rw [this, Finset.card_image_of_injective]
              · rw [Finset.card_attach, Finset.card_range]
              · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
            rw [hcard]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hspec.kAct_le) (by positivity)
    have hopt_start := hfy_opt h.startFlow hstart_feas
    change (∑ b : Fin h.K, h.values fy b ^ d.pExp) ≤
      (1 + h.ε) * (∑ b : Fin h.K, h.values h.startFlow b ^ d.pExp) + 0 at hopt_start
    rw [add_zero, hε_eq] at hopt_start
    have hfy_le : (∑ b : Fin h.K, h.values fy b ^ d.pExp) ≤
        ((3 / 2 : ℝ) * (d.m : ℝ)) * ((d.k * (2 * d.m + 1) : ℝ)) ^ d.pExp := by
      calc (∑ b : Fin h.K, h.values fy b ^ d.pExp)
          ≤ (1 + 1 / 2 : ℝ) * (∑ b : Fin h.K, h.values h.startFlow b ^ d.pExp) := hopt_start
        _ ≤ (1 + 1 / 2 : ℝ) * ((d.m : ℝ) * ((d.k * (2 * d.m + 1) : ℝ)) ^ d.pExp) :=
            mul_le_mul_of_nonneg_left hobj_start h32_nn
        _ = ((3 / 2 : ℝ) * (d.m : ℝ)) * ((d.k * (2 * d.m + 1) : ℝ)) ^ d.pExp := by ring
    have hlam_ub : lam ≤ (1 + d.ε) * (d.k * (2 * d.m + 1) : ℝ) := by
      calc lam ≤ (∑ b : Fin h.K, h.values fy b ^ d.pExp) ^ (1 / (d.pExp : ℝ)) := hlam_le_obj
        _ ≤ (((3 / 2 : ℝ) * (d.m : ℝ)) * ((d.k * (2 * d.m + 1) : ℝ)) ^ d.pExp) ^ (1 / (d.pExp : ℝ)) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun b _ => pow_nonneg (by
              rw [kMultiHighData_values d hv prep hspec hA hm fy b]
              split_ifs
              · exact div_nonneg (Finset.sum_nonneg fun i _ => hgy_nn i _) (by positivity)
              · exact le_rfl) _) hfy_le (by positivity)
        _ = ((3 / 2 : ℝ) * (d.m : ℝ)) ^ (1 / (d.pExp : ℝ)) * (d.k * (2 * d.m + 1) : ℝ) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        _ ≤ (1 + d.ε) * (d.k * (2 * d.m + 1) : ℝ) :=
            mul_le_mul_of_nonneg_right happrox (by positivity)
    have h1me_nn : 0 ≤ 1 - d.ε := by
      unfold KMultiflowData.ε
      have : (d.eps : ℝ) / (d.U : ℝ) ≤ 1 := (div_le_one hU_pos).mpr (by exact_mod_cast hv.eps_le)
      linarith
    calc (1 - d.ε) * d.totalValue g
        ≤ (1 - d.ε) * V_base := mul_le_mul_of_nonneg_left hsmall h1me_nn
      _ = ((prep.1.2.1 : ℝ) / (d.U : ℝ)) * ((1 - d.ε) / (d.k * (2 * d.m + 1) : ℝ)) := by
          dsimp only [V_base]; ring
      _ ≤ ((prep.1.2.1 : ℝ) / (d.U : ℝ)) / lam := by
          rw [le_div_iff₀ hlam_pos]
          have h1 : ((1 - d.ε) / (d.k * (2 * d.m + 1) : ℝ)) * lam ≤ 1 := by
            calc ((1 - d.ε) / (d.k * (2 * d.m + 1) : ℝ)) * lam
                ≤ ((1 - d.ε) / (d.k * (2 * d.m + 1) : ℝ)) * ((1 + d.ε) * (d.k * (2 * d.m + 1) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlam_ub (by positivity)
              _ = (1 - d.ε) * (1 + d.ε) := by field_simp
              _ ≤ 1 := h1me_le
          calc ((prep.1.2.1 : ℝ) / (d.U : ℝ)) * ((1 - d.ε) / (d.k * (2 * d.m + 1) : ℝ)) * lam
              = ((prep.1.2.1 : ℝ) / (d.U : ℝ)) * (((1 - d.ε) / (d.k * (2 * d.m + 1) : ℝ)) * lam) := by ring
            _ ≤ ((prep.1.2.1 : ℝ) / (d.U : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (prep.1.2.1 : ℝ) / (d.U : ℝ) := mul_one _
  · -- Case B: `V_base < totalValue g` — restrict `g`, scale by `α`, embed into `h`!
    push Not at hsmall
    classical
    -- Construct restricted flow `g''` supported on active commodities with positive net flow & kept edges
    let g'' : Fin d.k → Fin d.m → ℝ := fun i e =>
      if (∃ a < prep.1.1, prep.2.1.getD a 0 = i.val) ∧
         0 < d.graph.inflow (g i) (d.sink i) ∧
         0 < prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0
      then g i e else 0
    have hg'' :
        (∀ i e, 0 ≤ g'' i e ∧ g'' i e ≤ g i e) ∧
        (∀ i v, v ≠ d.src i → v ≠ d.sink i → d.graph.inflow (g'' i) v = 0) ∧
        (∀ i, d.graph.inflow (g'' i) (d.src i) = -d.graph.inflow (g'' i) (d.sink i)) ∧
        (∀ i, 0 ≤ d.graph.inflow (g'' i) (d.sink i)) ∧
        (∀ i, (∀ a < prep.1.1, prep.2.1.getD a 0 ≠ i.val) → d.graph.inflow (g'' i) (d.sink i) = 0) ∧
        d.totalValue g ≤ d.totalValue g'' := by
      -- Per-commodity properties using `kMulti_restrict_comm`
      have hcomm_p : ∀ i : Fin d.k,
          (∀ e, 0 ≤ g'' i e ∧ g'' i e ≤ g i e) ∧
          (∀ v, v ≠ d.src i → v ≠ d.sink i → d.graph.inflow (g'' i) v = 0) ∧
          d.graph.inflow (g'' i) (d.src i) = -d.graph.inflow (g'' i) (d.sink i) ∧
          0 ≤ d.graph.inflow (g'' i) (d.sink i) ∧
          ((∀ a < prep.1.1, prep.2.1.getD a 0 ≠ i.val) → d.graph.inflow (g'' i) (d.sink i) = 0) ∧
          d.graph.inflow (g i) (d.sink i) ≤ d.graph.inflow (g'' i) (d.sink i) := by
        intro i
        by_cases hact_i : ∃ a < prep.1.1, prep.2.1.getD a 0 = i.val
        · obtain ⟨a, ha, hida⟩ := hact_i
          by_cases hpos_i : 0 < d.graph.inflow (g i) (d.sink i)
          · obtain ⟨R, B, hRs, hRt, hBt, hRcl, hBcl, hfl_b, _, hsrc_s, _⟩ := hspec.active_flow a ha
            have hi_eq : (⟨prep.2.1.getD a 0, hspec.ids_lt a ha⟩ : Fin d.k) = i := Fin.ext hida
            rw [hi_eq] at hRs hRt hBt hfl_b hsrc_s
            -- Show `B (d.src i)` from `inflow s_i (src i) = -kepts[a] < 0`
            have hBs : B (d.src i) := by
              by_contra hnBs
              have h0 : d.graph.inflow (fun e => (prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 : ℤ))
                  (d.src i) = 0 := by
                unfold Digraph.inflow
                dsimp only [KMultiflowData.graph]
                refine Finset.sum_eq_zero fun e _ => ?_
                have h1 : (if d.head e = d.src i then (prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 : ℤ) else 0) = 0 := by
                  split_ifs with hh
                  · have hnot : ¬ (R (d.tail e) ∧ B (d.head e)) := fun h => hnBs (hh ▸ h.2)
                    rw [(hfl_b e).2 hnot]; rfl
                  · rfl
                have h2 : (if d.tail e = d.src i then (prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 : ℤ) else 0) = 0 := by
                  split_ifs with ht
                  · have hnot : ¬ (R (d.tail e) ∧ B (d.head e)) := fun h => hnBs (ht ▸ hBcl e h.2)
                    rw [(hfl_b e).2 hnot]; rfl
                  · rfl
                exact (congrArg₂ (· - ·) h1 h2).trans (sub_self 0)
              rw [h0] at hsrc_s
              have hk1 := (hspec.kepts_pos a ha).1
              omega
            have hfn_eq : g'' i = fun e => if R (d.graph.tail e) ∧ B (d.graph.head e) then g i e else 0 := by
              funext e
              dsimp only [g'']
              have hiff : ((∃ a < prep.1.1, prep.2.1.getD a 0 = i.val) ∧
                  0 < d.graph.inflow (g i) (d.sink i) ∧
                  0 < prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0) ↔ (R (d.graph.tail e) ∧ B (d.graph.head e)) := by
                change _ ↔ (R (d.tail e) ∧ B (d.head e))
                constructor
                · rintro ⟨_, _, hp⟩
                  by_contra hnot; have := (hfl_b e).2 hnot; omega
                · intro hRB
                  exact ⟨⟨a, ha, hida⟩, hpos_i, by have := ((hfl_b e).1 hRB).1; omega⟩
              exact if_congr hiff rfl rfl
            have hres := kMulti_restrict_comm d.graph (d.src i) (d.sink i) (g i)
              (hg.1 i) (hg.2.2.1 i) R B hRs hRt hBs hBt hRcl hBcl
            rw [hfn_eq]
            refine ⟨hres.1, hres.2.1, by rw [hres.2.2.1, hres.2.2.2, hg.2.2.2 i],
              by rw [hres.2.2.2]; exact le_of_lt hpos_i,
              fun hnot => absurd hida (hnot a ha),
              by rw [hres.2.2.2]⟩
          · have hfn_eq : g'' i = fun _ => 0 := by
              funext e; dsimp only [g'']; rw [if_neg]; rintro ⟨_, hp, _⟩; exact hpos_i hp
            have hin0 : ∀ v, d.graph.inflow (g'' i) v = 0 := fun v => by
              rw [hfn_eq]; unfold Digraph.inflow; simp
            refine ⟨fun e => by rw [hfn_eq]; exact ⟨le_rfl, hg.1 i e⟩,
              fun v _ _ => hin0 v, by simp [hin0], by simp [hin0],
              fun _ => hin0 _, by rw [hin0]; linarith⟩
        · have hfn_eq : g'' i = fun _ => 0 := by
            funext e; dsimp only [g'']; rw [if_neg]; rintro ⟨ha', _, _⟩; exact hact_i ha'
          have hin0 : ∀ v, d.graph.inflow (g'' i) v = 0 := fun v => by
            rw [hfn_eq]; unfold Digraph.inflow; simp
          push Not at hact_i
          obtain ⟨_, R, hRs, hRt, hRcl⟩ := hspec.inactive_cut i hact_i
          have hle0 := kMulti_cut_inflow_le_zero d.graph (d.src i) (d.sink i) (g i)
            (hg.1 i) (hg.2.2.1 i) (hg.2.2.2 i) R hRs hRt hRcl
          refine ⟨fun e => by rw [hfn_eq]; exact ⟨le_rfl, hg.1 i e⟩,
            fun v _ _ => hin0 v, by simp [hin0], by simp [hin0],
            fun _ => hin0 _, by rw [hin0]; exact hle0⟩
      exact ⟨fun i => (hcomm_p i).1, fun i => (hcomm_p i).2.1, fun i => (hcomm_p i).2.2.1,
        fun i => (hcomm_p i).2.2.2.1, fun i => (hcomm_p i).2.2.2.2.1,
        Finset.sum_le_sum fun i _ => (hcomm_p i).2.2.2.2.2⟩
    have hV_gt : V_base < d.totalValue g'' := lt_of_lt_of_le hsmall hg''.2.2.2.2.2
    have hV_pos : 0 < d.totalValue g'' := lt_trans hV_base_pos hV_gt
    set α : ℝ := ((prep.1.2.1 : ℝ) / (d.U : ℝ)) / d.totalValue g''
    have hα_pos : 0 < α := by
      have : (0 : ℝ) < (prep.1.2.1 : ℝ) := by exact_mod_cast hM
      dsimp only [α]; positivity
    have hα_lt : α < (d.k * (2 * d.m + 1) : ℝ) := by
      dsimp only [α]
      rw [div_lt_iff₀ hV_pos]
      have h1 : (prep.1.2.1 : ℝ) / (d.U : ℝ) = (d.k * (2 * d.m + 1) : ℝ) * V_base := by
        dsimp only [V_base]; field_simp
      rw [h1]
      exact mul_lt_mul_of_pos_left hV_gt (by positivity)
    -- Embed `α • g''` into `h.m` edges
    let fg : Fin h.m → ℝ := fun e' =>
      if h1 : e'.val < prep.1.2.1 then
        let orig := prep.2.2.2.2.2.1.getD e'.val 0
        have horig : orig < d.k * d.m := hspec.koi_lt e'.val h1
        let i : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
        let e : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
        α * g'' i e
      else if h2 : e'.val < prep.1.2.1 + prep.1.1 then
        let a := e'.val - prep.1.2.1
        let i : Fin d.k := ⟨prep.2.1.getD a 0, hspec.ids_lt a (by omega)⟩
        α * d.graph.inflow (g'' i) (d.sink i)
      else
        let a := e'.val - (prep.1.2.1 + prep.1.1)
        let i : Fin d.k := ⟨prep.2.1.getD a 0, hspec.ids_lt a (by have := e'.isLt; omega)⟩
        α * d.graph.inflow (g'' i) (d.sink i)
    -- Extracted flow of `fg` is `α • g''`
    have hfg_ext : ∀ (i : Fin d.k) (e : Fin d.m), kMultiExtractFlow d prep fg i e = α * g'' i e := by
      intro i e
      by_cases hpos : 0 < prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0
      · obtain ⟨t, ht, hkoi⟩ := hspec.koi_surj i e hpos
        have h1 := kMultiExtractFlow_at_koi hspec hm fg ⟨t, ht⟩
        dsimp only at h1
        have hflat : (⟨prep.2.2.2.2.2.1.getD t 0 / d.m, kMulti_div_lt hm (hspec.koi_lt t ht)⟩ : Fin d.k) = i ∧
            (⟨prep.2.2.2.2.2.1.getD t 0 % d.m, Nat.mod_lt _ hm⟩ : Fin d.m) = e :=
          ⟨Fin.ext (by dsimp only; rw [hkoi, Nat.mul_comm i.val d.m, Nat.mul_add_div hm,
              Nat.div_eq_of_lt e.isLt, Nat.add_zero]),
           Fin.ext (by dsimp only; rw [hkoi, Nat.mul_comm i.val d.m, Nat.mul_add_mod,
              Nat.mod_eq_of_lt e.isLt])⟩
        rw [hflat.1, hflat.2] at h1
        rw [h1]; dsimp only [fg]; rw [dif_pos ht]
        rw [hflat.1, hflat.2]
      · have hz : prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 = 0 := by omega
        rw [kMultiExtractFlow_zero_of_unkept hspec fg i e hz]
        have hg0 : g'' i e = 0 := by dsimp only [g'']; rw [if_neg]; rintro ⟨_, _, hp⟩; omega
        rw [hg0, mul_zero]
    -- Sum of active commodities' `inflow (g'' i) (sink i)` equals `totalValue g''`
    have hsum_act : (∑ a : Fin prep.1.1,
        d.graph.inflow (g'' ⟨prep.2.1.getD a.val 0, hspec.ids_lt a.val a.isLt⟩)
          (d.sink ⟨prep.2.1.getD a.val 0, hspec.ids_lt a.val a.isLt⟩)) = d.totalValue g'' := by
      unfold KMultiflowData.totalValue
      let actSet : Finset (Fin d.k) := Finset.univ.filter fun i : Fin d.k =>
        ∃ a < prep.1.1, prep.2.1.getD a 0 = i.val
      have hsub : (∑ i : Fin d.k, d.graph.inflow (g'' i) (d.sink i)) =
          ∑ i ∈ actSet, d.graph.inflow (g'' i) (d.sink i) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot => ?_
        apply hg''.2.2.2.2.1 i
        intro a ha hida
        apply hnot; simp only [actSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨a, ha, hida⟩
      rw [hsub]
      refine Finset.sum_nbij (fun a : Fin prep.1.1 => ⟨prep.2.1.getD a.val 0, hspec.ids_lt a.val a.isLt⟩)
        ?_ ?_ ?_ ?_
      · intro a _
        simp only [actSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨a.val, a.isLt, rfl⟩
      · intro a1 _ a2 _ hEq
        have hv_eq := congrArg Fin.val hEq; dsimp only at hv_eq
        by_contra hne
        have hne' : a1.val ≠ a2.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have := hspec.ids_strict a1.val a2.val hlt a2.isLt; omega
        · have := hspec.ids_strict a2.val a1.val hgt a1.isLt; omega
      · intro i hi
        simp only [Finset.mem_coe, actSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨a, ha, hida⟩ := hi
        exact ⟨⟨a, ha⟩, Finset.mem_univ _, Fin.ext hida⟩
      · intro _ _; rfl
    -- `fg` is feasible in `h`
    have hfg_feas : h.toNetData.Feasible fg := by
      refine ⟨fun e' => ⟨?_, ?_⟩, fun w => ?_⟩
      · -- Lower bound `0 ≤ fg`
        unfold NetData.val; dsimp only [h, kMultiHighData, fg]
        rw [Int.cast_zero, zero_div]
        split_ifs
        · exact mul_nonneg (le_of_lt hα_pos) (hg''.1 _ _).1
        · exact mul_nonneg (le_of_lt hα_pos) (hg''.2.2.2.1 _)
        · exact mul_nonneg (le_of_lt hα_pos) (hg''.2.2.2.1 _)
      · -- Upper bound `fg ≤ 2 * k * (2 * m + 1) * U`
        have hup_eq : h.toNetData.val (h.upper e') = (2 * d.k * (2 * d.m + 1) * d.U : ℝ) := by
          unfold NetData.val; dsimp only [h, kMultiHighData]; push_cast; field_simp [ne_of_gt hUh_pos]
        rw [hup_eq]
        dsimp only [fg]
        split_ifs with h1 h2
        · set orig := prep.2.2.2.2.2.1.getD e'.val 0
          have horig := hspec.koi_lt e'.val h1
          let i : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
          let e : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
          have hge_le : g'' i e ≤ (d.U : ℝ) := by
            calc g'' i e ≤ g i e := (hg''.1 i e).2
              _ ≤ ∑ i' : Fin d.k, g i' e :=
                  Finset.single_le_sum (fun i' _ => hg.1 i' e) (Finset.mem_univ i)
              _ ≤ (d.cap e : ℝ) / (d.U : ℝ) := hg.2.1 e
              _ ≤ (d.U : ℝ) := by
                  rw [div_le_iff₀ hU_pos]
                  have : d.cap e ≤ d.U ^ 2 := hv.cap_le e
                  exact_mod_cast (by simpa [sq] using this : d.cap e ≤ d.U * d.U)
          calc α * g'' i e
              ≤ (d.k * (2 * d.m + 1) : ℝ) * (d.U : ℝ) :=
                mul_le_mul (le_of_lt hα_lt) hge_le (hg''.1 i e).1 (by positivity)
            _ ≤ 2 * (d.k : ℝ) * (2 * (d.m : ℝ) + 1) * (d.U : ℝ) := by
                have hnn : 0 ≤ (d.k : ℝ) * (2 * (d.m : ℝ) + 1) * (d.U : ℝ) := by positivity
                linarith
            _ = (2 * d.k * (2 * d.m + 1) * d.U : ℝ) := by ring
        · let a := e'.val - prep.1.2.1
          let i : Fin d.k := ⟨prep.2.1.getD a 0, hspec.ids_lt a (by omega)⟩
          have hval_le : d.graph.inflow (g'' i) (d.sink i) ≤ d.totalValue g'' :=
            Finset.single_le_sum (fun i' _ => hg''.2.2.2.1 i') (Finset.mem_univ i)
          calc α * d.graph.inflow (g'' i) (d.sink i)
              ≤ α * d.totalValue g'' := mul_le_mul_of_nonneg_left hval_le (le_of_lt hα_pos)
            _ = (prep.1.2.1 : ℝ) / (d.U : ℝ) := by dsimp only [α]; field_simp [ne_of_gt hV_pos]
            _ ≤ (d.k * d.m : ℝ) := by
                have h1 : (prep.1.2.1 : ℝ) / (d.U : ℝ) ≤ (prep.1.2.1 : ℝ) :=
                  div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hU)
                have h2 : (prep.1.2.1 : ℝ) ≤ (d.k * d.m : ℝ) := by exact_mod_cast hspec.mKeep_le
                exact h1.trans h2
            _ ≤ (2 * d.k * (2 * d.m + 1) * d.U : ℝ) := by
                have h1 : d.k * d.m ≤ 2 * d.k * (2 * d.m + 1) := by nlinarith only [hk, hm]
                exact_mod_cast h1.trans (Nat.le_mul_of_pos_right _ hU)
        · let a := e'.val - (prep.1.2.1 + prep.1.1)
          let i : Fin d.k := ⟨prep.2.1.getD a 0,
            hspec.ids_lt a (by have := e'.isLt; dsimp only [h, kMultiHighData] at this; omega)⟩
          have hval_le : d.graph.inflow (g'' i) (d.sink i) ≤ d.totalValue g'' :=
            Finset.single_le_sum (fun i' _ => hg''.2.2.2.1 i') (Finset.mem_univ i)
          calc α * d.graph.inflow (g'' i) (d.sink i)
              ≤ α * d.totalValue g'' := mul_le_mul_of_nonneg_left hval_le (le_of_lt hα_pos)
            _ = (prep.1.2.1 : ℝ) / (d.U : ℝ) := by dsimp only [α]; field_simp [ne_of_gt hV_pos]
            _ ≤ (d.k * d.m : ℝ) := by
                have h1 : (prep.1.2.1 : ℝ) / (d.U : ℝ) ≤ (prep.1.2.1 : ℝ) :=
                  div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hU)
                have h2 : (prep.1.2.1 : ℝ) ≤ (d.k * d.m : ℝ) := by exact_mod_cast hspec.mKeep_le
                exact h1.trans h2
            _ ≤ (2 * d.k * (2 * d.m + 1) * d.U : ℝ) := by
                have h1 : d.k * d.m ≤ 2 * d.k * (2 * d.m + 1) := by nlinarith only [hk, hm]
                exact_mod_cast h1.trans (Nat.le_mul_of_pos_right _ hU)
      · -- Demand
        by_cases hwS : w.val = d.k * d.n
        · have hw_eq : w = ⟨d.k * d.n, by dsimp only [h, kMultiHighData]; omega⟩ := Fin.ext hwS
          rw [hw_eq, (kMultiHighData_inflow d hv prep hspec hA hm fg).1]
          have hsum : (∑ a : Fin prep.1.1, fg ⟨prep.1.2.1 + a.val, by omega⟩) =
              (prep.1.2.1 : ℝ) / (d.U : ℝ) := by
            have hterm : ∀ a : Fin prep.1.1, fg ⟨prep.1.2.1 + a.val, by omega⟩ =
                α * d.graph.inflow (g'' ⟨prep.2.1.getD a.val 0, hspec.ids_lt a.val a.isLt⟩)
                  (d.sink ⟨prep.2.1.getD a.val 0, hspec.ids_lt a.val a.isLt⟩) := by
              intro a; dsimp only [fg]; rw [dif_neg (by omega), dif_pos (by omega)]
              have hsub : prep.1.2.1 + a.val - prep.1.2.1 = a.val := by omega
              simp only [hsub]
            simp_rw [hterm, ← Finset.mul_sum, hsum_act]
            dsimp only [α]; field_simp [ne_of_gt hV_pos]
          have hrhs : h.toNetData.val (h.demand ⟨d.k * d.n, by dsimp only [h, kMultiHighData]; omega⟩) =
              -((prep.1.2.1 : ℝ) / (d.U : ℝ)) := by
            unfold NetData.val; dsimp only [h, kMultiHighData]; rw [if_pos rfl]
            push_cast; rw [neg_div, mul_div_assoc, hSU]; ring
          rw [hrhs]; exact congrArg Neg.neg hsum
        · by_cases hwT : w.val = d.k * d.n + 1
          · have hw_eq : w = ⟨d.k * d.n + 1, by dsimp only [h, kMultiHighData]; omega⟩ := Fin.ext hwT
            rw [hw_eq, (kMultiHighData_inflow d hv prep hspec hA hm fg).2.1]
            have hsum : (∑ a : Fin prep.1.1, fg ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩) =
                (prep.1.2.1 : ℝ) / (d.U : ℝ) := by
              have hterm : ∀ a : Fin prep.1.1, fg ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ =
                  α * d.graph.inflow (g'' ⟨prep.2.1.getD a.val 0, hspec.ids_lt a.val a.isLt⟩)
                    (d.sink ⟨prep.2.1.getD a.val 0, hspec.ids_lt a.val a.isLt⟩) := by
                intro a; dsimp only [fg]; rw [dif_neg (by omega), dif_neg (by omega)]
                have hsub : prep.1.2.1 + prep.1.1 + a.val - (prep.1.2.1 + prep.1.1) = a.val := by omega
                simp only [hsub]
              simp_rw [hterm, ← Finset.mul_sum, hsum_act]
              dsimp only [α]; field_simp [ne_of_gt hV_pos]
            have hrhs : h.toNetData.val (h.demand ⟨d.k * d.n + 1, by dsimp only [h, kMultiHighData]; omega⟩) =
                (prep.1.2.1 : ℝ) / (d.U : ℝ) := by
              unfold NetData.val; dsimp only [h, kMultiHighData]; rw [if_neg (by omega), if_pos rfl]
              push_cast; rw [mul_div_assoc, hSU]; ring
            rw [hrhs]; exact hsum
          · have hw_lt : w.val < d.k * d.n := by
              have := w.isLt; dsimp only [h, kMultiHighData] at this; omega
            have hn1 : 1 ≤ d.n := by have := kMulti_n_ge_two hv; omega
            let i : Fin d.k := ⟨w.val / d.n, kMulti_div_lt hn1 hw_lt⟩
            let v : Fin d.n := ⟨w.val % d.n, Nat.mod_lt _ hn1⟩
            have hw_eq : w = ⟨i.val * d.n + v.val,
                by dsimp only [h, kMultiHighData]; have := kMulti_flat_lt i.isLt v.isLt; omega⟩ :=
              Fin.ext (by dsimp only [i, v]; rw [Nat.mul_comm]; exact (Nat.div_add_mod w.val d.n).symm)
            have hdem0 : h.toNetData.val (h.demand w) = 0 := by
              unfold NetData.val; dsimp only [h, kMultiHighData]; rw [if_neg hwS, if_neg hwT]; simp
            rw [hdem0, hw_eq, (kMultiHighData_inflow d hv prep hspec hA hm fg).2.2 i v]
            have hin_sc : d.graph.inflow (kMultiExtractFlow d prep fg i) v =
                α * d.graph.inflow (g'' i) v := by
              have hfn : kMultiExtractFlow d prep fg i = fun e => α * g'' i e := funext (hfg_ext i)
              rw [hfn]; unfold Digraph.inflow; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
            rw [hin_sc]
            by_cases hact_i : ∃ a < prep.1.1, prep.2.1.getD a 0 = i.val
            · obtain ⟨a0, ha0, hida0⟩ := hact_i
              have huniq : ∀ a : Fin prep.1.1, prep.2.1.getD a.val 0 = i.val ↔ a = ⟨a0, ha0⟩ := by
                intro a; constructor
                · intro hEq
                  by_contra hne
                  have hne' : a.val ≠ a0 := fun h => hne (Fin.ext h)
                  rcases lt_or_gt_of_ne hne' with hlt | hgt
                  · have := hspec.ids_strict a.val a0 hlt ha0; omega
                  · have := hspec.ids_strict a0 a.val hgt a.isLt; omega
                · rintro rfl; exact hida0
              have hi_eq : (⟨prep.2.1.getD a0 0, hspec.ids_lt a0 ha0⟩ : Fin d.k) = i := Fin.ext hida0
              have hts : (∑ a : Fin prep.1.1,
                  if prep.2.1.getD a.val 0 = i.val ∧ d.src i = v then
                    fg ⟨prep.1.2.1 + a.val, by omega⟩ else 0) =
                  if d.src i = v then α * d.graph.inflow (g'' i) (d.sink i) else 0 := by
                rw [Finset.sum_eq_single (⟨a0, ha0⟩ : Fin prep.1.1)]
                · simp only [hida0, true_and]
                  split_ifs
                  · dsimp only [fg]; rw [dif_neg (by omega), dif_pos (by omega)]
                    have hsub : prep.1.2.1 + a0 - prep.1.2.1 = a0 := by omega
                    simp only [hsub, hi_eq]
                  · rfl
                · intro a _ hne; rw [if_neg]; rintro ⟨h1, _⟩; exact hne ((huniq a).mp h1)
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              have htt : (∑ a : Fin prep.1.1,
                  if prep.2.1.getD a.val 0 = i.val ∧ d.sink i = v then
                    fg ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0) =
                  if d.sink i = v then α * d.graph.inflow (g'' i) (d.sink i) else 0 := by
                rw [Finset.sum_eq_single (⟨a0, ha0⟩ : Fin prep.1.1)]
                · simp only [hida0, true_and]
                  split_ifs
                  · dsimp only [fg]; rw [dif_neg (by omega), dif_neg (by omega)]
                    have hsub : prep.1.2.1 + prep.1.1 + a0 - (prep.1.2.1 + prep.1.1) = a0 := by omega
                    simp only [hsub, hi_eq]
                  · rfl
                · intro a _ hne; rw [if_neg]; rintro ⟨h1, _⟩; exact hne ((huniq a).mp h1)
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              refine Eq.trans (congrArg₂ (· - ·) (congrArg₂ (· + ·) rfl hts) htt) ?_
              by_cases hvs : v = d.src i
              · rw [hvs, hg''.2.2.1 i, if_pos rfl, if_neg (hv.distinct i).symm]; ring
              · by_cases hvt : v = d.sink i
                · rw [hvt, if_neg (hv.distinct i), if_pos rfl]; ring
                · rw [hg''.2.1 i v hvs hvt, if_neg (Ne.symm hvs), if_neg (Ne.symm hvt)]; ring
            · push Not at hact_i
              have hts0 : (∑ a : Fin prep.1.1,
                  if prep.2.1.getD a.val 0 = i.val ∧ d.src i = v then
                    fg ⟨prep.1.2.1 + a.val, by omega⟩ else 0) = 0 :=
                Finset.sum_eq_zero fun a _ => by rw [if_neg]; rintro ⟨h1, _⟩; exact hact_i a.val a.isLt h1
              have htt0 : (∑ a : Fin prep.1.1,
                  if prep.2.1.getD a.val 0 = i.val ∧ d.sink i = v then
                    fg ⟨prep.1.2.1 + prep.1.1 + a.val, by omega⟩ else 0) = 0 :=
                Finset.sum_eq_zero fun a _ => by rw [if_neg]; rintro ⟨h1, _⟩; exact hact_i a.val a.isLt h1
              have hg0 : g'' i = fun _ => 0 := by
                funext e; dsimp only [g'']; rw [if_neg]; rintro ⟨⟨a, ha, hida⟩, _, _⟩; exact hact_i a ha hida
              have hin0 : d.graph.inflow (g'' i) v = 0 := by rw [hg0]; unfold Digraph.inflow; simp
              have h0 : α * d.graph.inflow (g'' i) v = 0 := by rw [hin0, mul_zero]
              exact (congrArg₂ (· - ·) (congrArg₂ (· + ·) h0 hts0) htt0).trans (by ring)
    -- Bound `∑ b, h.values fg b ^ d.pExp ≤ d.m * α ^ d.pExp`
    have hobj_fg : (∑ b : Fin h.K, h.values fg b ^ d.pExp) ≤ (d.m : ℝ) * α ^ d.pExp := by
      have hval_fg : ∀ b : Fin h.K, h.values fg b ≤ if b.val < prep.1.2.2 then α else 0 := by
        intro b
        rw [kMultiHighData_values d hv prep hspec hA hm fg b]
        split_ifs with hb
        · set e : Fin d.m := ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val hb⟩
          simp_rw [hfg_ext, ← Finset.mul_sum]
          have hsum_le : (∑ i : Fin d.k, g'' i e) ≤ (d.cap e : ℝ) / (d.U : ℝ) :=
            (Finset.sum_le_sum fun i _ => (hg''.1 i e).2).trans (hg.2.1 e)
          have hcap_pos : (0 : ℝ) < (d.cap e : ℝ) / (d.U : ℝ) :=
            div_pos (by exact_mod_cast hv.cap_pos e) hU_pos
          calc (α * ∑ i : Fin d.k, g'' i e) / ((d.cap e : ℝ) / (d.U : ℝ))
              ≤ (α * ((d.cap e : ℝ) / (d.U : ℝ))) / ((d.cap e : ℝ) / (d.U : ℝ)) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (le_of_lt hα_pos))
                  (le_of_lt hcap_pos)
            _ = α := mul_div_cancel_right₀ α (ne_of_gt hcap_pos)
        · exact le_rfl
      calc ∑ b : Fin h.K, (h.values fg b) ^ d.pExp
          ≤ ∑ b : Fin (prep.1.2.2 + 1), (if b.val < prep.1.2.2 then α else 0) ^ d.pExp := by
            refine Finset.sum_le_sum fun b _ => pow_le_pow_left₀ ?_ (hval_fg b) _
            rw [kMultiHighData_values d hv prep hspec hA hm fg b]
            split_ifs
            · exact div_nonneg (Finset.sum_nonneg fun i _ => by
                rw [hfg_ext]; exact mul_nonneg (le_of_lt hα_pos) (hg''.1 i _).1)
                (div_pos (by exact_mod_cast hv.cap_pos _) hU_pos).le
            · exact le_rfl
        _ = ∑ b : Fin (prep.1.2.2 + 1), if b.val < prep.1.2.2 then α ^ d.pExp else 0 := by
            refine Finset.sum_congr rfl fun b _ => by
              split_ifs
              · rfl
              · exact zero_pow (by omega)
        _ ≤ (d.m : ℝ) * α ^ d.pExp := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.univ.filter fun b : Fin (prep.1.2.2 + 1) =>
                b.val < prep.1.2.2).card = prep.1.2.2 := by
              have : (Finset.univ.filter fun b : Fin (prep.1.2.2 + 1) =>
                  b.val < prep.1.2.2) =
                  (Finset.range prep.1.2.2).attach.image
                    (fun t => ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩) := by
                ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
                constructor
                · intro hlt; exact ⟨b.val, hlt, Fin.ext rfl⟩
                · rintro ⟨t, ht, hEq⟩; rw [← hEq]; exact ht
              rw [this, Finset.card_image_of_injective]
              · rw [Finset.card_attach, Finset.card_range]
              · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
            rw [hcard]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hspec.kAct_le)
              (pow_nonneg (le_of_lt hα_pos) _)
    -- Conclude `lam ≤ (1 + d.ε) * α`, hence `(1 - d.ε) * totalValue g ≤ (M_keep / U) / lam`
    have hopt_fg := hfy_opt fg hfg_feas
    change (∑ b : Fin h.K, h.values fy b ^ d.pExp) ≤
      (1 + h.ε) * (∑ b : Fin h.K, h.values fg b ^ d.pExp) + 0 at hopt_fg
    rw [add_zero, hε_eq] at hopt_fg
    have hlam_ub : lam ≤ (1 + d.ε) * α := by
      have hfy_le : (∑ b : Fin h.K, h.values fy b ^ d.pExp) ≤
          ((3 / 2 : ℝ) * (d.m : ℝ)) * α ^ d.pExp := by
        calc (∑ b : Fin h.K, h.values fy b ^ d.pExp)
            ≤ (1 + 1 / 2 : ℝ) * (∑ b : Fin h.K, h.values fg b ^ d.pExp) := hopt_fg
          _ ≤ (1 + 1 / 2 : ℝ) * ((d.m : ℝ) * α ^ d.pExp) := mul_le_mul_of_nonneg_left hobj_fg h32_nn
          _ = ((3 / 2 : ℝ) * (d.m : ℝ)) * α ^ d.pExp := by ring
      calc lam ≤ (∑ b : Fin h.K, h.values fy b ^ d.pExp) ^ (1 / (d.pExp : ℝ)) := hlam_le_obj
        _ ≤ (((3 / 2 : ℝ) * (d.m : ℝ)) * α ^ d.pExp) ^ (1 / (d.pExp : ℝ)) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun b _ => pow_nonneg (by
              rw [kMultiHighData_values d hv prep hspec hA hm fy b]
              split_ifs
              · exact div_nonneg (Finset.sum_nonneg fun i _ => hgy_nn i _)
                  (div_pos (by exact_mod_cast hv.cap_pos _) hU_pos).le
              · exact le_rfl) _) hfy_le (div_nonneg zero_le_one hp_pos.le)
        _ = ((3 / 2 : ℝ) * (d.m : ℝ)) ^ (1 / (d.pExp : ℝ)) * α := by
            rw [Real.mul_rpow (by positivity) (pow_nonneg (le_of_lt hα_pos) _),
              ← Real.rpow_natCast,
              ← Real.rpow_mul (le_of_lt hα_pos), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        _ ≤ (1 + d.ε) * α := mul_le_mul_of_nonneg_right happrox (le_of_lt hα_pos)
    have h1me_nn : 0 ≤ 1 - d.ε := by
      unfold KMultiflowData.ε
      have : (d.eps : ℝ) / (d.U : ℝ) ≤ 1 := (div_le_one hU_pos).mpr (by exact_mod_cast hv.eps_le)
      linarith
    calc (1 - d.ε) * d.totalValue g
        ≤ (1 - d.ε) * d.totalValue g'' := mul_le_mul_of_nonneg_left hg''.2.2.2.2.2 h1me_nn
      _ = ((prep.1.2.1 : ℝ) / (d.U : ℝ)) * ((1 - d.ε) / α) := by
          dsimp only [α]; field_simp [ne_of_gt hV_pos]
      _ ≤ ((prep.1.2.1 : ℝ) / (d.U : ℝ)) / lam := by
          rw [le_div_iff₀ hlam_pos]
          have h1 : ((1 - d.ε) / α) * lam ≤ 1 := by
            calc ((1 - d.ε) / α) * lam
                ≤ ((1 - d.ε) / α) * ((1 + d.ε) * α) :=
                  mul_le_mul_of_nonneg_left hlam_ub (by positivity)
              _ = (1 - d.ε) * (1 + d.ε) := by field_simp [ne_of_gt hα_pos]
              _ ≤ 1 := h1me_le
          calc ((prep.1.2.1 : ℝ) / (d.U : ℝ)) * ((1 - d.ε) / α) * lam
              = ((prep.1.2.1 : ℝ) / (d.U : ℝ)) * (((1 - d.ε) / α) * lam) := by ring
            _ ≤ ((prep.1.2.1 : ℝ) / (d.U : ℝ)) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (prep.1.2.1 : ℝ) / (d.U : ℝ) := mul_one _

/-! ## 8. Scale, Size, and Encoding Regularity Bounds for `KMultiflowInput` -/

theorem kMulti_size_pos (x : KMultiflowInput) : 1 ≤ PublicInput.size x := by
  change 1 ≤ solverSize _ _ _ _ _ _ _ _
  unfold solverSize
  have hp : 1 ≤ x.1.pExp := by
    unfold KMultiflowData.pExp
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hp) (Nat.succ_pos _)

theorem kMulti_R_two (x : KMultiflowInput) : 2 ≤ PublicInput.R x := by
  change 2 ≤ 2 * max x.1.N x.1.pExp
  have : 2 ≤ x.1.N := by unfold KMultiflowData.N; omega
  have : 2 ≤ max x.1.N x.1.pExp := le_trans this (le_max_left _ _)
  omega

theorem kMulti_dims_le_size (x : KMultiflowInput) :
    x.1.k + x.1.n + x.1.m + x.1.k * x.1.n + x.1.k * x.1.m + 1 ≤ PublicInput.size x := by
  change _ ≤ solverSize _ _ _ _ _ _ _ _
  unfold solverSize
  have hk := x.2.k_pos
  have hp : 8 ≤ x.1.pExp := by
    unfold KMultiflowData.pExp
    have h1 : 1 ≤ x.1.U / x.1.eps + 1 := Nat.succ_pos _
    have h2 : 1 ≤ Nat.clog 2 (x.1.m + 2) + 1 := Nat.succ_pos _
    have h3 : 1 ≤ (x.1.U / x.1.eps + 1) * (Nat.clog 2 (x.1.m + 2) + 1) := Nat.mul_pos h1 h2
    have h4 : 8 * (x.1.U / x.1.eps + 1) * (Nat.clog 2 (x.1.m + 2) + 1) =
        8 * ((x.1.U / x.1.eps + 1) * (Nat.clog 2 (x.1.m + 2) + 1)) := by ring
    omega
  have hn_le : x.1.n ≤ x.1.k * x.1.n := Nat.le_mul_of_pos_left _ hk
  have hm1 : x.1.k * x.1.m + 2 * x.1.k ≤
      (x.1.k * x.1.m + 2 * x.1.k) * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 x.1.pExp + 4)) := by
    have : 1 ≤ 1 ^ 2 + (Nat.clog 2 x.1.pExp + 4) := by omega
    simpa only [one_pow, Nat.mul_one] using Nat.le_mul_of_pos_right (x.1.k * x.1.m + 2 * x.1.k) this
  have hm2 : x.1.m ≤ x.1.m * (1 + (Nat.clog 2 x.1.pExp + 4)) :=
    Nat.le_mul_of_pos_right x.1.m (by omega)
  have h1 : x.1.k + x.1.m + x.1.k * x.1.n + x.1.k * x.1.m + 1 ≤
      (x.1.k * x.1.n + 2) + (x.1.k * x.1.m + 2 * x.1.k) * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 x.1.pExp + 4)) +
        x.1.m * (1 + (Nat.clog 2 x.1.pExp + 4)) + 1 := by omega
  have h2 : 8 ≤ x.1.pExp * (Nat.sqrt (1 / 1) + 1) := by
    calc 8 ≤ x.1.pExp := hp
      _ = x.1.pExp * 1 := (Nat.mul_one _).symm
      _ ≤ x.1.pExp * (Nat.sqrt (1 / 1) + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos _)
  rw [Nat.mul_assoc]
  have h3 := Nat.mul_le_mul h1 h2
  omega

theorem kMulti_size_le_R (x : KMultiflowInput) :
    PublicInput.size x ≤ (PublicInput.R x + 2) ^ 5 := by
  rcases x with ⟨d, hv⟩
  set R := PublicInput.R (⟨d, hv⟩ : KMultiflowInput)
  have hN : d.N ≤ R :=
    le_trans (le_max_left d.N d.pExp) (Nat.le_mul_of_pos_left _ (by decide))
  have hp : d.pExp ≤ R :=
    le_trans (le_max_right d.N d.pExp) (Nat.le_mul_of_pos_left _ (by decide))
  have hkn : d.k * d.n ≤ R := by unfold KMultiflowData.N at hN; omega
  have hkm : d.k * d.m ≤ R := by unfold KMultiflowData.N at hN; omega
  have hk : d.k ≤ R := by
    have hn := kMulti_n_ge_two hv
    have : d.k ≤ d.k * d.n := Nat.le_mul_of_pos_right _ (by omega); omega
  have hm : d.m ≤ R := by
    have : d.m ≤ d.k * d.m := Nat.le_mul_of_pos_left _ hv.k_pos; omega
  have hclog : Nat.clog 2 d.pExp ≤ d.pExp :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hsq : Nat.sqrt (1 / 1) + 1 ≤ R + 2 := by
    have : Nat.sqrt (1 / 1) = 1 := by decide
    have := kMulti_R_two ⟨d, hv⟩
    omega
  have hA : (d.k * d.n + 2) + (d.k * d.m + 2 * d.k) * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) +
      d.m * (1 + (Nat.clog 2 d.pExp + 4)) + 1 ≤ (R + 2) ^ 3 := by
    have hR2 : 2 ≤ R := kMulti_R_two ⟨d, hv⟩
    have hm1 : (d.k * d.m + 2 * d.k) * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) ≤ 3 * R * (R + 5) := by
      simp only [one_pow, Nat.mul_one]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hm2 : d.m * (1 + (Nat.clog 2 d.pExp + 4)) ≤ R * (R + 5) :=
      Nat.mul_le_mul hm (by omega)
    have hcube : (R + 2) ^ 3 = R * R * R + 6 * (R * R) + 12 * R + 8 := by ring
    have h3R : 3 * R * (R + 5) = 3 * (R * R) + 15 * R := by ring
    have h1R : R * (R + 5) = R * R + 5 * R := by ring
    have hR3 : 2 * (R * R) ≤ R * R * R := by nlinarith only [hR2]
    have hR2ge : 2 * R ≤ R * R := by nlinarith only [hR2]
    nlinarith only [hkn, hm1, hm2, hcube, h3R, h1R, hR3, hR2ge, hR2]
  change solverSize (d.k * d.n + 2) (d.k * d.m + 2 * d.k) d.m 1 (Nat.clog 2 d.pExp + 4) d.pExp 1 1 ≤
    (R + 2) ^ 5
  unfold solverSize
  calc _ ≤ (R + 2) ^ 3 * (R + 2) * (R + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hA (by omega)) hsq
    _ = (R + 2) ^ 5 := by ring

theorem kMulti_encode_length (d : KMultiflowData) :
    (Formalgo.Code.encode (Value := ℕ) d.sections).length = 9 + 4 * d.m + 1 + 3 * d.k := by
  rw [code_encode_sections]
  unfold KMultiflowData.sections
  simp only [List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.length_append, encodeSec]
  have hE : ((List.ofFn fun e : Fin d.m => [(d.tail e).val, (d.head e).val, d.cap e]).flatMap
      (fun r => r.length :: r)).length = d.m * 4 :=
    flatMap_ofFn_uniform_length (w := 3) _ (fun _ => rfl)
  have hT : ((List.ofFn fun i : Fin d.k => [(d.src i).val, (d.sink i).val]).flatMap
      (fun r => r.length :: r)).length = d.k * 3 :=
    flatMap_ofFn_uniform_length (w := 2) _ (fun _ => rfl)
  rw [hE, hT]; omega

theorem kMulti_encode_len_bound (x : KMultiflowInput) :
    (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
      20 * (PublicInput.size x + 1) * (logScale x) ^ 0 := by
  change (Formalgo.Code.encode (Value := ℕ) x.1.sections).length ≤ _
  rw [kMulti_encode_length, pow_zero, Nat.mul_one]
  have hdims := kMulti_dims_le_size x
  omega

theorem kMulti_encode_metric_bound (x : KMultiflowInput) :
    inputMetric (PublicInput.encode x) ≤
      20 * (PublicInput.R x + PublicInput.size x + 2) ^ 2 := by
  rcases x with ⟨d, hv⟩
  set R := PublicInput.R (⟨d, hv⟩ : KMultiflowInput)
  set sz := PublicInput.size (⟨d, hv⟩ : KMultiflowInput)
  set cap := 20 * (R + sz + 2) ^ 2
  have hN : d.N ≤ R :=
    le_trans (le_max_left d.N d.pExp) (Nat.le_mul_of_pos_left _ (by decide))
  have hkn : d.k * d.n ≤ R := by unfold KMultiflowData.N at hN; omega
  have hkm : d.k * d.m ≤ R := by unfold KMultiflowData.N at hN; omega
  have hk : d.k ≤ R := by
    have hn := kMulti_n_ge_two hv
    have : d.k ≤ d.k * d.n := Nat.le_mul_of_pos_right _ (by omega); omega
  have hn : d.n ≤ R := by
    have : d.n ≤ d.k * d.n := Nat.le_mul_of_pos_left _ hv.k_pos; omega
  have hm : d.m ≤ R := by
    have : d.m ≤ d.k * d.m := Nat.le_mul_of_pos_left _ hv.k_pos; omega
  have hU : d.U ≤ R := by unfold KMultiflowData.N at hN; omega
  have heps : d.eps ≤ R := hv.eps_le.trans hU
  have hU2 : d.U ^ 2 ≤ cap := by
    have : d.U ^ 2 ≤ (R + sz + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    dsimp only [cap]; omega
  have hR_le : R + 10 ≤ cap := by
    have : (R + sz + 2) ≤ (R + sz + 2) ^ 2 := by nlinarith
    dsimp only [cap]; omega
  have hlen : (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (⟨d, hv⟩ : KMultiflowInput))).length ≤ cap := by
    have h1 := kMulti_encode_len_bound ⟨d, hv⟩
    rw [pow_zero, Nat.mul_one] at h1
    have h2 : sz + 1 ≤ (R + sz + 2) ^ 2 := by nlinarith
    exact h1.trans (Nat.mul_le_mul_left 20 h2)
  refine WordMetric.metric_le ?_ hlen
  change WordMetric.Fits cap d.sections
  have hseclen : d.sections.length ≤ cap := by
    unfold KMultiflowData.sections; simp; omega
  refine WordMetric.list hseclen fun sec hsec => ?_
  unfold KMultiflowData.sections at hsec
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsec
  rcases hsec with rfl | rfl | rfl
  · refine WordMetric.list (by simp; omega) fun r hr => ?_
    simp only [List.mem_singleton] at hr; subst hr
    refine WordMetric.list (by simp; omega) fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact WordMetric.nat (by omega)
  · refine WordMetric.list (by simp; omega) fun r hr => ?_
    rw [List.mem_ofFn] at hr; obtain ⟨e, rfl⟩ := hr
    refine WordMetric.list (by simp; omega) fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have ht : (d.tail e).val ≤ cap := (d.tail e).isLt.le.trans (by omega)
    have hh : (d.head e).val ≤ cap := (d.head e).isLt.le.trans (by omega)
    have hc : d.cap e ≤ cap := (hv.cap_le e).trans hU2
    rcases hw with rfl | rfl | rfl <;> exact WordMetric.nat (by omega)
  · refine WordMetric.list (by simp; omega) fun r hr => ?_
    rw [List.mem_ofFn] at hr; obtain ⟨i, rfl⟩ := hr
    refine WordMetric.list (by simp; omega) fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have hs : (d.src i).val ≤ cap := (d.src i).isLt.le.trans (by omega)
    have ht : (d.sink i).val ≤ cap := (d.sink i).isLt.le.trans (by omega)
    rcases hw with rfl | rfl <;> exact WordMetric.nat (by omega)

theorem kMultiToHigh_R_ge (x : KMultiflowInput)
    (hspec : MultiPrepSpec x.1 (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)))
    (hA : 1 ≤ (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)).1.1)
    (hm : 1 ≤ x.1.m) :
    PublicInput.R x ≤ PublicInput.R (kMultiToHigh x hspec hA hm) := by
  rcases x with ⟨d, hv⟩
  set h := kMultiHighData d hv _ hspec hA hm
  change 2 * max d.N d.pExp ≤ 2 * max h.N h.powerDegree
  refine Nat.mul_le_mul_left 2 (max_le_max ?_ ?_)
  · unfold KMultiflowData.N CircData.N
    have hU_le : d.k * d.m + d.U ≤ kMultiUh d := by
      unfold kMultiUh kMultiScale kMultiMult
      have hU := kMulti_U_pos hv
      have hU2 : 1 ≤ d.U ^ 2 := Nat.one_le_pow 2 _ hU
      have h1 : d.k * d.m ≤ (d.k + 1) * (2 * d.m + 2) := by nlinarith
      have h2 : (d.k + 1) * (2 * d.m + 2) ≤ (d.k + 1) * (2 * d.m + 2) * d.U ^ 2 :=
        Nat.le_mul_of_pos_right _ hU2
      have hpos : 1 ≤ (d.k + 1) * (2 * d.m + 2) * d.U ^ 2 :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hU2
      have h3 : (d.k + 1) * (2 * d.m + 2) * d.U ^ 2 ≤
          4 * ((d.k + 1) * (2 * d.m + 2) * d.U ^ 2) * d.U := by
        have : 1 ≤ 4 * d.U := by omega
        calc (d.k + 1) * (2 * d.m + 2) * d.U ^ 2
            = ((d.k + 1) * (2 * d.m + 2) * d.U ^ 2) * 1 := (Nat.mul_one _).symm
          _ ≤ ((d.k + 1) * (2 * d.m + 2) * d.U ^ 2) * (4 * d.U) := Nat.mul_le_mul_left _ this
          _ = 4 * ((d.k + 1) * (2 * d.m + 2) * d.U ^ 2) * d.U := by ring
      have h4 : d.U ≤ 4 * ((d.k + 1) * (2 * d.m + 2) * d.U ^ 2) * d.U := by
        have : 1 ≤ 4 * ((d.k + 1) * (2 * d.m + 2) * d.U ^ 2) := by omega
        calc d.U = 1 * d.U := (Nat.one_mul _).symm
          _ ≤ 4 * ((d.k + 1) * (2 * d.m + 2) * d.U ^ 2) * d.U := Nat.mul_le_mul_right _ this
      have hjk : 8 * ((d.k + 1) * (2 * d.m + 2) * d.U ^ 2) * d.U =
          4 * ((d.k + 1) * (2 * d.m + 2) * d.U ^ 2) * d.U +
          4 * ((d.k + 1) * (2 * d.m + 2) * d.U ^ 2) * d.U := by ring
      omega
    dsimp only [h, kMultiHighData]
    omega
  · unfold HighData.powerDegree
    rw [kMultiHighData_degree d hv _ hspec hA hm]
    dsimp only [h, kMultiHighData]
    omega

theorem kMultiToHigh_R_poly (x : KMultiflowInput)
    (hspec : MultiPrepSpec x.1 (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)))
    (hA : 1 ≤ (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)).1.1)
    (hm : 1 ≤ x.1.m) :
    PublicInput.R (kMultiToHigh x hspec hA hm) ≤ 64 * (PublicInput.R x + 2) ^ 5 := by
  rcases x with ⟨d, hv⟩
  dsimp only at hspec hA hm
  set R := PublicInput.R (⟨d, hv⟩ : KMultiflowInput)
  set h := kMultiHighData d hv _ hspec hA hm
  have hN_le : d.N ≤ R :=
    le_trans (le_max_left d.N d.pExp) (Nat.le_mul_of_pos_left _ (by decide))
  have hp_le : d.pExp ≤ R :=
    le_trans (le_max_right d.N d.pExp) (Nat.le_mul_of_pos_left _ (by decide))
  have hkn_le : d.k * d.n ≤ R := by unfold KMultiflowData.N at hN_le; omega
  have hkm_le : d.k * d.m ≤ R := by unfold KMultiflowData.N at hN_le; omega
  have hk_le : d.k ≤ R := by
    have hn := kMulti_n_ge_two hv
    have : d.k ≤ d.k * d.n := Nat.le_mul_of_pos_right _ (by omega); omega
  have hm_le : d.m ≤ R := by
    have : d.m ≤ d.k * d.m := Nat.le_mul_of_pos_left _ hv.k_pos; omega
  have hU_le : d.U ≤ R := by unfold KMultiflowData.N at hN_le; omega
  have hUh_le : kMultiUh d ≤ 16 * (R + 2) ^ 5 := by
    have h1 : d.k + 1 ≤ R + 2 := by omega
    have h2 : 2 * d.m + 2 ≤ 2 * (R + 2) := by omega
    have h3 : d.U ≤ R + 2 := by omega
    calc kMultiUh d = 8 * ((d.k + 1) * (2 * d.m + 2) * d.U ^ 2) * d.U := rfl
      _ = 8 * ((d.k + 1) * (2 * d.m + 2) * d.U ^ 3) := by ring
      _ ≤ 8 * ((R + 2) * (2 * (R + 2)) * (R + 2) ^ 3) :=
          Nat.mul_le_mul_left 8 (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.pow_le_pow_left h3 3))
      _ = 16 * (R + 2) ^ 5 := by ring
  have hNh_le : h.N ≤ 32 * (R + 2) ^ 5 := by
    unfold CircData.N
    rw [kMultiHighData_size d hv _ hspec hA hm]
    dsimp only [h, kMultiHighData]
    have hM := hspec.mKeep_le
    have hAc := hspec.aCnt_le
    have hK := hspec.kAct_le
    have hR1 : R + 2 ≤ (R + 2) ^ 5 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ R + 2) (by decide : 1 ≤ 5)
    omega
  have hdeg_le : h.powerDegree ≤ 32 * (R + 2) ^ 5 := by
    unfold HighData.powerDegree
    rw [kMultiHighData_degree d hv _ hspec hA hm]
    dsimp only [h, kMultiHighData]
    have hR1 : R + 2 ≤ (R + 2) ^ 5 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ R + 2) (by decide : 1 ≤ 5)
    omega
  change 2 * max h.N h.powerDegree ≤ _
  have := max_le hNh_le hdeg_le
  omega

theorem kMultiToHigh_size_le (x : KMultiflowInput)
    (hspec : MultiPrepSpec x.1 (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)))
    (hA : 1 ≤ (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)).1.1)
    (hm : 1 ≤ x.1.m) :
    PublicInput.size (kMultiToHigh x hspec hA hm) ≤ 8 * PublicInput.size x := by
  rcases x with ⟨d, hv⟩
  dsimp only at hspec hA hm
  set h := kMultiHighData d hv _ hspec hA hm
  have hM : 1 ≤ kMultiMult d := kMultiMult_pos hv
  have hbar : blockArity h.block = 1 := by
    unfold blockArity
    have hsup : (Finset.univ.sup fun B : Fin h.K => (members h.block B).card) ≤ 1 := by
      refine Finset.sup_le fun B _ => ?_
      have hsub : members h.block B ⊆ ({⟨B.val, B.isLt⟩} : Finset (Fin h.J)) := by
        intro j hj
        simp only [members, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_singleton.mpr (Fin.ext (congrArg Fin.val hj))
      exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    omega
  have hsz_h : h.size = 3 := kMultiHighData_size d hv _ hspec hA hm
  have hdeg_h : h.powerDegree = 2 * d.pExp := by
    unfold HighData.powerDegree
    rw [kMultiHighData_degree d hv _ hspec hA hm]
    dsimp only [h, kMultiHighData]; ring
  have hdiv_eq : h.U / h.eps = 2 := by
    change (8 * kMultiMult d * d.U) / (4 * kMultiMult d * d.U) = 2
    have h1 : 8 * kMultiMult d * d.U = 2 * (4 * kMultiMult d * d.U) := by ring
    have hpos : 0 < 4 * kMultiMult d * d.U :=
      Nat.mul_pos (Nat.mul_pos (by decide) hM) (kMulti_U_pos hv)
    rw [h1, Nat.mul_div_cancel _ hpos]
  have hsq_eq : Nat.sqrt (h.U / h.eps) + 1 = Nat.sqrt (1 / 1) + 1 := by
    rw [hdiv_eq]
    have h2_ge : 1 ≤ Nat.sqrt 2 := Nat.le_sqrt.mpr (by decide)
    have h2_lt : Nat.sqrt 2 < 2 := Nat.sqrt_lt'.mpr (by decide)
    have h1_eq : Nat.sqrt (1 / 1) = 1 := by simp
    omega
  change solverSize h.n h.m h.K (blockArity h.block) (h.size + blockArity h.block + Nat.clog 2 h.p + 1)
      h.powerDegree h.U h.eps ≤
    8 * solverSize (d.k * d.n + 2) (d.k * d.m + 2 * d.k) d.m 1 (Nat.clog 2 d.pExp + 4) d.pExp 1 1
  rw [hbar, hsz_h, hdeg_h]
  unfold solverSize
  rw [hsq_eq]
  dsimp only [h, kMultiHighData]
  have hT_le : ((d.k * d.n + 2) +
        ((prepAllComms (Formalgo.Code.encode (Value := ℕ) d.sections)).1.2.1 +
          2 * (prepAllComms (Formalgo.Code.encode (Value := ℕ) d.sections)).1.1) *
          1 ^ 2 * (1 ^ 2 + (3 + 1 + Nat.clog 2 d.pExp + 1)) +
        ((prepAllComms (Formalgo.Code.encode (Value := ℕ) d.sections)).1.2.2 + 1) *
          (1 + (3 + 1 + Nat.clog 2 d.pExp + 1)) + 1) ≤
      4 * ((d.k * d.n + 2) + (d.k * d.m + 2 * d.k) * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) +
        d.m * (1 + (Nat.clog 2 d.pExp + 4)) + 1) := by
    have hM_le := hspec.mKeep_le
    have hA_le := hspec.aCnt_le
    have hK_le := hspec.kAct_le
    have h1 : 1 ^ 2 + (3 + 1 + Nat.clog 2 d.pExp + 1) ≤ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) := by omega
    have h2 : 1 + (3 + 1 + Nat.clog 2 d.pExp + 1) ≤ 2 * (1 + (Nat.clog 2 d.pExp + 4)) := by omega
    have hm1 := Nat.mul_le_mul (show (prepAllComms (Formalgo.Code.encode (Value := ℕ) d.sections)).1.2.1 +
        2 * (prepAllComms (Formalgo.Code.encode (Value := ℕ) d.sections)).1.1 ≤ d.k * d.m + 2 * d.k by omega) h1
    have hK2 : (prepAllComms (Formalgo.Code.encode (Value := ℕ) d.sections)).1.2.2 + 1 ≤ 2 * d.m := by omega
    have hm2 := Nat.mul_le_mul hK2 h2
    simp only [one_pow, Nat.mul_one] at hm1 ⊢
    have hdist : 4 * ((d.k * d.n + 2) + (d.k * d.m + 2 * d.k) * (1 + (Nat.clog 2 d.pExp + 4)) +
        d.m * (1 + (Nat.clog 2 d.pExp + 4)) + 1) =
        4 * (d.k * d.n + 2) + 2 * ((d.k * d.m + 2 * d.k) * (2 * (1 + (Nat.clog 2 d.pExp + 4)))) +
        (2 * d.m) * (2 * (1 + (Nat.clog 2 d.pExp + 4))) + 4 := by ring
    omega
  calc _ ≤ (4 * ((d.k * d.n + 2) + (d.k * d.m + 2 * d.k) * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) +
        d.m * (1 + (Nat.clog 2 d.pExp + 4)) + 1)) * (2 * d.pExp) *
        (Nat.sqrt (1 / 1) + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hT_le)
    _ = 8 * (((d.k * d.n + 2) + (d.k * d.m + 2 * d.k) * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 d.pExp + 4)) +
        d.m * (1 + (Nat.clog 2 d.pExp + 4)) + 1) * d.pExp * (Nat.sqrt (1 / 1) + 1)) := by ring

end BlockFlow.Word.Applications.Multi
