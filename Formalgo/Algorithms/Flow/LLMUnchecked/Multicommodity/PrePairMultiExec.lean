import Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PrePairMulti

set_option linter.all false

/-! # Linear-time execution proofs for `prePairProg` and `preMultiProg`

LLM-generated; not checked by a human.
-/

set_option linter.style.longLine false
set_option synthInstance.maxSize 512

namespace Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PrePairMulti

open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word.Applications.Multi
open Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.Codec

private abbrev vN : Var := 0
private abbrev vM : Var := 1
private abbrev vK : Var := 2
private abbrev vVCnt : Var := 3
private abbrev vECnt : Var := 4
private abbrev vLen : Var := 5
private abbrev vLen2 : Var := 6
private abbrev vEpA : Var := 7
private abbrev vCapA : Var := 8
private abbrev vComA : Var := 9
private abbrev vU : Var := 10
private abbrev vEps : Var := 11
private abbrev vEpsSgn : Var := 12
private abbrev vValid : Var := 13
private abbrev vIdx : Var := 14
private abbrev vPos : Var := 15
private abbrev vTmp : Var := 16
private abbrev vA : Var := 17
private abbrev vB : Var := 18
private abbrev vC : Var := 19
private abbrev vArg : Var := 20
private abbrev vClM : Var := 21
private abbrev vPExp : Var := 22
private abbrev vClP : Var := 23
private abbrev vNval : Var := 24
private abbrev vRval : Var := 25
private abbrev vClR : Var := 26
private abbrev vPowR : Var := 27
private abbrev vSize : Var := 28
private abbrev vBits : Var := 29
private abbrev vEpsNum : Var := 30
private abbrev vEpsDen : Var := 31
private abbrev vMval : Var := 32
private abbrev vMeff : Var := 33
private abbrev vMaxV : Var := 34

/-! ## 1. Polynomial workspace bounds `WPrePair` and `WPreMulti` -/

noncomputable def WPrePair (bits : Budget) (x : PairInput) : ℕ :=
  pairBitsOf bits x +
    65536 * (inputMetric x + 2) ^ 6 + 4 * (logScale (pairInputOf x)) ^ bits.degree + 4 * bits.factor + 64

noncomputable def WPreMulti (bits : Budget) (x : MultiflowInput) : ℕ :=
  multiBitsOf bits x +
    65536 * (inputMetric x + 2) ^ 6 + 4 * (logScale (multiInputOf x)) ^ bits.degree + 4 * bits.factor + 64

theorem WPrePair_poly (bits : Budget) :
    ∃ C d : ℕ, ∀ x : PairInput, WPrePair bits x + pairBitsOf bits x ≤ C * (inputMetric x + 2) ^ d := by
  have hdims : ∀ x : PairInput,
      (pairDataOf x).n ≤ inputMetric x + 2 ∧ (pairDataOf x).m ≤ inputMetric x + 2 ∧
      (pairDataOf x).k ≤ inputMetric x + 2 ∧ (pairDataOf x).U ≤ (inputMetric x + 2) ^ 2 ∧
      (pairDataOf x).U / (pairDataOf x).eps ≤ inputMetric x + 2 := by
    intro x
    have hn : x.1 ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_⟩; rw [code_pairInput]; simp)
    have hm : x.2.1 ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_⟩; rw [code_pairInput]; simp)
    have hk : x.2.2.1 ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_⟩; rw [code_pairInput]; simp)
    have hden : x.2.2.2.2.2.2.den ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_⟩; rw [code_pairInput]; simp)
    unfold pairDataOf; split_ifs with h
    · rcases x with ⟨n, m, k, G, cap, comm, eps⟩
      simp only [isValidPair, decide_eq_true_eq] at h
      have hMle : pairMaxM cap comm ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := by
        unfold pairMaxM
        refine max_le (sSup_range_le _ fun e => le_inputMetric _ (by
          rw [code_pairInput]; simp only [List.mem_append, List.mem_cons]
          left; left; right; right; exact List.mem_map_of_mem (by simp)))
          (sSup_range_le _ fun i => le_inputMetric _ (by
            rw [code_pairInput]; simp only [List.mem_append, List.mem_cons]
            left; right; right; rw [List.mem_flatten]
            exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩))
      dsimp only [mkPairData] at *
      have hMeff1 : 0 < max 1 (pairMaxM cap comm) := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
      have hMeffLe : max 1 (pairMaxM cap comm) ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2 := by omega
      have hUle : max 1 (pairMaxM cap comm) * eps.den ≤ (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hMeffLe (by omega)
      have hq : max 1 (pairMaxM cap comm) * eps.den / (eps.num.natAbs * max 1 (pairMaxM cap comm)) ≤
          inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2 := by
        rw [Nat.mul_comm eps.num.natAbs, Nat.mul_div_mul_left _ _ hMeff1]
        exact (Nat.div_le_self _ _).trans (by omega)
      exact ⟨by omega, by omega, by omega, hUle, hq⟩
    · simp only [KCommodityPairData.emptyData]
      have h1 : 1 ≤ (inputMetric x + 2) ^ 2 := Nat.pow_pos (by omega)
      exact ⟨by omega, by omega, by omega, h1, by omega⟩
  have hp_le : ∀ x : PairInput, (pairDataOf x).pExp ≤ 24 * (inputMetric x + 2) ^ 2 := by
    intro x; obtain ⟨_, hm, _, _, hq⟩ := hdims x
    unfold KCommodityPairData.pExp
    have hcl : Nat.clog 2 ((pairDataOf x).m + 2) ≤ (pairDataOf x).m + 2 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    calc 4 * ((pairDataOf x).U / (pairDataOf x).eps + 1) * (Nat.clog 2 ((pairDataOf x).m + 2) + 1)
        ≤ 4 * (2 * (inputMetric x + 2)) * (3 * (inputMetric x + 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
      _ = 24 * (inputMetric x + 2) ^ 2 := by ring
  have hlog_le : ∀ x : PairInput, logScale (pairInputOf x) ≤ 56 * (inputMetric x + 2) ^ 2 := by
    intro x; obtain ⟨hn, hm, hk, hU, _⟩ := hdims x; have hp := hp_le x
    have hN : (pairDataOf x).N ≤ 4 * (inputMetric x + 2) ^ 2 := by
      unfold KCommodityPairData.N
      have hkn : (pairDataOf x).k * (pairDataOf x).n ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hn
      have hkm : (pairDataOf x).k * (pairDataOf x).m ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hm
      have hlin : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 2 := by
        have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 2 by decide)
        simpa only [pow_one] using this
      omega
    have hR : PublicInput.R (pairInputOf x) ≤ 48 * (inputMetric x + 2) ^ 2 := by
      change 2 * max (pairDataOf x).N (pairDataOf x).pExp ≤ _; omega
    have hcl : Nat.clog 2 (PublicInput.R (pairInputOf x)) ≤ PublicInput.R (pairInputOf x) :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    unfold logScale
    have h1 : 1 ≤ (inputMetric x + 2) ^ 2 := Nat.pow_pos (by omega)
    omega
  have hsize_le : ∀ x : PairInput, PublicInput.size (pairInputOf x) ≤ 4096 * (inputMetric x + 2) ^ 6 := by
    intro x; obtain ⟨hn, hm, hk, _, _⟩ := hdims x; have hp := hp_le x
    change ((pairDataOf x).k * (pairDataOf x).n +
        (pairDataOf x).k * (pairDataOf x).m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 (pairDataOf x).pExp + 4)) +
        (pairDataOf x).m * (1 + (Nat.clog 2 (pairDataOf x).pExp + 4)) + 1) * (pairDataOf x).pExp *
        (Nat.sqrt (1 / 1) + 1) ≤ _
    have hclP : Nat.clog 2 (pairDataOf x).pExp ≤ 24 * (inputMetric x + 2) ^ 2 :=
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le).trans hp
    have h1p2 : 1 ≤ (inputMetric x + 2) ^ 2 := Nat.pow_pos (by omega)
    have hkn : (pairDataOf x).k * (pairDataOf x).n ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hn
    have hkm : (pairDataOf x).k * (pairDataOf x).m ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hm
    have hlin : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 2 := by
      have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 2 by decide)
      simpa only [pow_one] using this
    have hbr : (pairDataOf x).k * (pairDataOf x).n +
        (pairDataOf x).k * (pairDataOf x).m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 (pairDataOf x).pExp + 4)) +
        (pairDataOf x).m * (1 + (Nat.clog 2 (pairDataOf x).pExp + 4)) + 1 ≤ 80 * (inputMetric x + 2) ^ 4 := by
      have h1 : (pairDataOf x).k * (pairDataOf x).m * (Nat.clog 2 (pairDataOf x).pExp + 5) ≤
          (inputMetric x + 2) ^ 2 * (29 * (inputMetric x + 2) ^ 2) := Nat.mul_le_mul hkm (by omega)
      have h2 : (pairDataOf x).m * (Nat.clog 2 (pairDataOf x).pExp + 5) ≤
          (inputMetric x + 2) ^ 2 * (29 * (inputMetric x + 2) ^ 2) := Nat.mul_le_mul (by omega) (by omega)
      have h3 : (inputMetric x + 2) ^ 2 ≤ (inputMetric x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have h4 : (inputMetric x + 2) ^ 2 * (29 * (inputMetric x + 2) ^ 2) = 29 * (inputMetric x + 2) ^ 4 := by ring
      have hsq1 : (1 : ℕ) ^ 2 = 1 := rfl
      have h11 : 1 + (Nat.clog 2 (pairDataOf x).pExp + 4) = Nat.clog 2 (pairDataOf x).pExp + 5 := by omega
      rw [hsq1, mul_one, h11]
      omega
    have hsq11 : Nat.sqrt (1 / 1) + 1 = 2 := by decide
    rw [hsq11]
    calc _ ≤ (80 * (inputMetric x + 2) ^ 4) * (24 * (inputMetric x + 2) ^ 2) * 2 :=
          Nat.mul_le_mul_right 2 (Nat.mul_le_mul hbr hp)
      _ = 3840 * (inputMetric x + 2) ^ 6 := by ring
      _ ≤ 4096 * (inputMetric x + 2) ^ 6 := by omega
  let d := 2 * bits.degree + 6
  refine ⟨(8300 * bits.factor + 8) * 56 ^ bits.degree + 66000, d, fun x => ?_⟩
  have h1p : 1 ≤ (inputMetric x + 2) ^ d := Nat.pow_pos (by omega)
  have hpow6 : (inputMetric x + 2) ^ 6 ≤ (inputMetric x + 2) ^ d :=
    Nat.pow_le_pow_right (by omega) (by dsimp only [d]; omega)
  have hpowL : (logScale (pairInputOf x)) ^ bits.degree ≤
      56 ^ bits.degree * (inputMetric x + 2) ^ (2 * bits.degree) := by
    calc _ ≤ (56 * (inputMetric x + 2) ^ 2) ^ bits.degree := Nat.pow_le_pow_left (hlog_le x) _
      _ = 56 ^ bits.degree * ((inputMetric x + 2) ^ 2) ^ bits.degree := mul_pow _ _ _
      _ = 56 ^ bits.degree * (inputMetric x + 2) ^ (2 * bits.degree) := by rw [← pow_mul]
  have hpowL_d : (logScale (pairInputOf x)) ^ bits.degree ≤ 56 ^ bits.degree * (inputMetric x + 2) ^ d :=
    hpowL.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp only [d]; omega)))
  have hbits : pairBitsOf bits x ≤ 4096 * bits.factor * 56 ^ bits.degree * (inputMetric x + 2) ^ d := by
    unfold pairBitsOf; split_ifs
    · unfold Budget.eval
      calc bits.factor * PublicInput.size (pairInputOf x) * (logScale (pairInputOf x)) ^ bits.degree
          ≤ bits.factor * (4096 * (inputMetric x + 2) ^ 6) *
            (56 ^ bits.degree * (inputMetric x + 2) ^ (2 * bits.degree)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (hsize_le x)) hpowL
        _ = 4096 * bits.factor * 56 ^ bits.degree * (inputMetric x + 2) ^ d := by
            dsimp only [d]; rw [pow_add]; ring
    · exact Nat.zero_le _
  have hWle : WPrePair bits x ≤ pairBitsOf bits x + 10 +
      65536 * (inputMetric x + 2) ^ 6 + 4 * (logScale (pairInputOf x)) ^ bits.degree + 4 * bits.factor + 64 := by
    unfold WPrePair; omega
  have h56 : 1 ≤ 56 ^ bits.degree := Nat.pow_pos (by decide)
  have h4f : 4 * bits.factor ≤ 4 * (bits.factor * 56 ^ bits.degree * (inputMetric x + 2) ^ d) := by
    have h1 := (Nat.le_mul_of_pos_right (4 * bits.factor) h56).trans (Nat.le_mul_of_pos_right _ h1p)
    have h2 : 4 * bits.factor * 56 ^ bits.degree * (inputMetric x + 2) ^ d =
        4 * (bits.factor * 56 ^ bits.degree * (inputMetric x + 2) ^ d) := by ring
    omega
  have h4L : 4 * (logScale (pairInputOf x)) ^ bits.degree ≤ 4 * (56 ^ bits.degree * (inputMetric x + 2) ^ d) :=
    Nat.mul_le_mul_left 4 hpowL_d
  have h65 : 65536 * (inputMetric x + 2) ^ 6 ≤ 65536 * (inputMetric x + 2) ^ d := Nat.mul_le_mul_left 65536 hpow6
  have h74 : 74 ≤ 74 * (inputMetric x + 2) ^ d := Nat.le_mul_of_pos_right _ h1p
  have hdist : ((8300 * bits.factor + 8) * 56 ^ bits.degree + 66000) * (inputMetric x + 2) ^ d =
      2 * (4096 * bits.factor * 56 ^ bits.degree * (inputMetric x + 2) ^ d) +
      4 * (bits.factor * 56 ^ bits.degree * (inputMetric x + 2) ^ d) +
      104 * (bits.factor * 56 ^ bits.degree * (inputMetric x + 2) ^ d) +
      4 * (56 ^ bits.degree * (inputMetric x + 2) ^ d) +
      4 * (56 ^ bits.degree * (inputMetric x + 2) ^ d) +
      65536 * (inputMetric x + 2) ^ d + 74 * (inputMetric x + 2) ^ d + 390 * (inputMetric x + 2) ^ d := by ring
  omega

theorem WPreMulti_poly (bits : Budget) :
    ∃ C d : ℕ, ∀ x : MultiflowInput, WPreMulti bits x + multiBitsOf bits x ≤ C * (inputMetric x + 2) ^ d := by
  have hdims : ∀ x : MultiflowInput,
      (multiDataOf x).n ≤ inputMetric x + 2 ∧ (multiDataOf x).m ≤ inputMetric x + 2 ∧
      (multiDataOf x).k ≤ inputMetric x + 2 ∧ (multiDataOf x).U ≤ (inputMetric x + 2) ^ 2 ∧
      (multiDataOf x).U / (multiDataOf x).eps ≤ inputMetric x + 2 := by
    intro x
    have hn : x.1 ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_⟩; rw [code_multiInput]; simp)
    have hm : x.2.1 ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_⟩; rw [code_multiInput]; simp)
    have hk : x.2.2.1 ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_⟩; rw [code_multiInput]; simp)
    have hden : x.2.2.2.2.2.2.den ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_⟩; rw [code_multiInput]; simp)
    unfold multiDataOf; split_ifs with h
    · rcases x with ⟨n, m, k, G, cap, pairs, eps⟩
      simp only [isValidMulti, decide_eq_true_eq] at h
      have hMle : multiMaxM cap ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) :=
        sSup_range_le _ fun e => le_inputMetric _ (by
          rw [code_multiInput]; simp only [List.mem_append, List.mem_cons]
          left; left; right; right; exact List.mem_map_of_mem (by simp))
      dsimp only [mkMultiData] at *
      have hMeff1 : 0 < max 1 (multiMaxM cap) := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
      have hMeffLe : max 1 (multiMaxM cap) ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 2 := by omega
      have hUle : max 1 (multiMaxM cap) * eps.den ≤ (inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 2) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hMeffLe (by omega)
      have hq : max 1 (multiMaxM cap) * eps.den / (eps.num.natAbs * max 1 (multiMaxM cap)) ≤
          inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 2 := by
        rw [Nat.mul_comm eps.num.natAbs, Nat.mul_div_mul_left _ _ hMeff1]
        exact (Nat.div_le_self _ _).trans (by omega)
      exact ⟨by omega, by omega, by omega, hUle, hq⟩
    · simp only [KMultiflowData.emptyData]
      have h1 : 1 ≤ (inputMetric x + 2) ^ 2 := Nat.pow_pos (by omega)
      exact ⟨by omega, by omega, by omega, h1, by omega⟩
  have hp_le : ∀ x : MultiflowInput, (multiDataOf x).pExp ≤ 48 * (inputMetric x + 2) ^ 2 := by
    intro x; obtain ⟨_, hm, _, _, hq⟩ := hdims x
    unfold KMultiflowData.pExp
    have hcl : Nat.clog 2 ((multiDataOf x).m + 2) ≤ (multiDataOf x).m + 2 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    calc 8 * ((multiDataOf x).U / (multiDataOf x).eps + 1) * (Nat.clog 2 ((multiDataOf x).m + 2) + 1)
        ≤ 8 * (2 * (inputMetric x + 2)) * (3 * (inputMetric x + 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) (by omega)
      _ = 48 * (inputMetric x + 2) ^ 2 := by ring
  have hlog_le : ∀ x : MultiflowInput, logScale (multiInputOf x) ≤ 104 * (inputMetric x + 2) ^ 2 := by
    intro x; obtain ⟨hn, hm, hk, hU, _⟩ := hdims x; have hp := hp_le x
    have hN : (multiDataOf x).N ≤ 4 * (inputMetric x + 2) ^ 2 := by
      unfold KMultiflowData.N
      have hkn : (multiDataOf x).k * (multiDataOf x).n ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hn
      have hkm : (multiDataOf x).k * (multiDataOf x).m ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hm
      have hlin : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 2 := by
        have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 2 by decide)
        simpa only [pow_one] using this
      omega
    have hR : PublicInput.R (multiInputOf x) ≤ 96 * (inputMetric x + 2) ^ 2 := by
      change 2 * max (multiDataOf x).N (multiDataOf x).pExp ≤ _; omega
    have hcl : Nat.clog 2 (PublicInput.R (multiInputOf x)) ≤ PublicInput.R (multiInputOf x) :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    unfold logScale
    have h1 : 1 ≤ (inputMetric x + 2) ^ 2 := Nat.pow_pos (by omega)
    omega
  have hsize_le : ∀ x : MultiflowInput, PublicInput.size (multiInputOf x) ≤ 25000 * (inputMetric x + 2) ^ 6 := by
    intro x; obtain ⟨hn, hm, hk, _, _⟩ := hdims x; have hp := hp_le x
    change (((multiDataOf x).k * (multiDataOf x).n + 2) +
        ((multiDataOf x).k * (multiDataOf x).m + 2 * (multiDataOf x).k) * 1 ^ 2 *
          (1 ^ 2 + (Nat.clog 2 (multiDataOf x).pExp + 4)) +
        (multiDataOf x).m * (1 + (Nat.clog 2 (multiDataOf x).pExp + 4)) + 1) *
        (multiDataOf x).pExp * (Nat.sqrt (1 / 1) + 1) ≤ _
    have hclP : Nat.clog 2 (multiDataOf x).pExp ≤ 48 * (inputMetric x + 2) ^ 2 :=
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le).trans hp
    have h1p2 : 1 ≤ (inputMetric x + 2) ^ 2 := Nat.pow_pos (by omega)
    have hkn : (multiDataOf x).k * (multiDataOf x).n ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hn
    have hkm : (multiDataOf x).k * (multiDataOf x).m ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hm
    have hlin : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 2 := by
      have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 2 by decide)
      simpa only [pow_one] using this
    have hbr : ((multiDataOf x).k * (multiDataOf x).n + 2) +
        ((multiDataOf x).k * (multiDataOf x).m + 2 * (multiDataOf x).k) * 1 ^ 2 *
          (1 ^ 2 + (Nat.clog 2 (multiDataOf x).pExp + 4)) +
        (multiDataOf x).m * (1 + (Nat.clog 2 (multiDataOf x).pExp + 4)) + 1 ≤ 240 * (inputMetric x + 2) ^ 4 := by
      have h1 : ((multiDataOf x).k * (multiDataOf x).m + 2 * (multiDataOf x).k) *
          (Nat.clog 2 (multiDataOf x).pExp + 5) ≤ (3 * (inputMetric x + 2) ^ 2) * (53 * (inputMetric x + 2) ^ 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : (multiDataOf x).m * (Nat.clog 2 (multiDataOf x).pExp + 5) ≤
          (inputMetric x + 2) ^ 2 * (53 * (inputMetric x + 2) ^ 2) := Nat.mul_le_mul (by omega) (by omega)
      have h3 : (inputMetric x + 2) ^ 2 ≤ (inputMetric x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have h4 : (3 * (inputMetric x + 2) ^ 2) * (53 * (inputMetric x + 2) ^ 2) = 159 * (inputMetric x + 2) ^ 4 := by ring
      have h5 : (inputMetric x + 2) ^ 2 * (53 * (inputMetric x + 2) ^ 2) = 53 * (inputMetric x + 2) ^ 4 := by ring
      have hsq1 : (1 : ℕ) ^ 2 = 1 := rfl
      have h11 : 1 + (Nat.clog 2 (multiDataOf x).pExp + 4) = Nat.clog 2 (multiDataOf x).pExp + 5 := by omega
      rw [hsq1, mul_one, h11]
      omega
    have hsq11 : Nat.sqrt (1 / 1) + 1 = 2 := by decide
    rw [hsq11]
    calc _ ≤ (240 * (inputMetric x + 2) ^ 4) * (48 * (inputMetric x + 2) ^ 2) * 2 :=
          Nat.mul_le_mul_right 2 (Nat.mul_le_mul hbr hp)
      _ = 23040 * (inputMetric x + 2) ^ 6 := by ring
      _ ≤ 25000 * (inputMetric x + 2) ^ 6 := by omega
  let d := 2 * bits.degree + 6
  refine ⟨(50100 * bits.factor + 8) * 104 ^ bits.degree + 66000, d, fun x => ?_⟩
  have h1p : 1 ≤ (inputMetric x + 2) ^ d := Nat.pow_pos (by omega)
  have hpow6 : (inputMetric x + 2) ^ 6 ≤ (inputMetric x + 2) ^ d :=
    Nat.pow_le_pow_right (by omega) (by dsimp only [d]; omega)
  have hpowL : (logScale (multiInputOf x)) ^ bits.degree ≤
      104 ^ bits.degree * (inputMetric x + 2) ^ (2 * bits.degree) := by
    calc _ ≤ (104 * (inputMetric x + 2) ^ 2) ^ bits.degree := Nat.pow_le_pow_left (hlog_le x) _
      _ = 104 ^ bits.degree * ((inputMetric x + 2) ^ 2) ^ bits.degree := mul_pow _ _ _
      _ = 104 ^ bits.degree * (inputMetric x + 2) ^ (2 * bits.degree) := by rw [← pow_mul]
  have hpowL_d : (logScale (multiInputOf x)) ^ bits.degree ≤ 104 ^ bits.degree * (inputMetric x + 2) ^ d :=
    hpowL.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp only [d]; omega)))
  have hbits : multiBitsOf bits x ≤ 25000 * bits.factor * 104 ^ bits.degree * (inputMetric x + 2) ^ d := by
    unfold multiBitsOf; split_ifs
    · unfold Budget.eval
      calc bits.factor * PublicInput.size (multiInputOf x) * (logScale (multiInputOf x)) ^ bits.degree
          ≤ bits.factor * (25000 * (inputMetric x + 2) ^ 6) *
            (104 ^ bits.degree * (inputMetric x + 2) ^ (2 * bits.degree)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (hsize_le x)) hpowL
        _ = 25000 * bits.factor * 104 ^ bits.degree * (inputMetric x + 2) ^ d := by
            dsimp only [d]; rw [pow_add]; ring
    · exact Nat.zero_le _
  have hWle : WPreMulti bits x ≤ multiBitsOf bits x + 10 +
      65536 * (inputMetric x + 2) ^ 6 + 4 * (logScale (multiInputOf x)) ^ bits.degree + 4 * bits.factor + 64 := by
    unfold WPreMulti; omega
  have h104 : 1 ≤ 104 ^ bits.degree := Nat.pow_pos (by decide)
  have h4f' : 4 * bits.factor ≤ 4 * (bits.factor * 104 ^ bits.degree * (inputMetric x + 2) ^ d) := by
    have h1 := (Nat.le_mul_of_pos_right (4 * bits.factor) h104).trans (Nat.le_mul_of_pos_right _ h1p)
    have h2 : 4 * bits.factor * 104 ^ bits.degree * (inputMetric x + 2) ^ d =
        4 * (bits.factor * 104 ^ bits.degree * (inputMetric x + 2) ^ d) := by ring
    omega
  have h4L : 4 * (logScale (multiInputOf x)) ^ bits.degree ≤ 4 * (104 ^ bits.degree * (inputMetric x + 2) ^ d) :=
    Nat.mul_le_mul_left 4 hpowL_d
  have h65 : 65536 * (inputMetric x + 2) ^ 6 ≤ 65536 * (inputMetric x + 2) ^ d := Nat.mul_le_mul_left 65536 hpow6
  have h74 : 74 ≤ 74 * (inputMetric x + 2) ^ d := Nat.le_mul_of_pos_right _ h1p
  have hdist : ((50100 * bits.factor + 8) * 104 ^ bits.degree + 66000) * (inputMetric x + 2) ^ d =
      2 * (25000 * bits.factor * 104 ^ bits.degree * (inputMetric x + 2) ^ d) +
      4 * (bits.factor * 104 ^ bits.degree * (inputMetric x + 2) ^ d) +
      96 * (bits.factor * 104 ^ bits.degree * (inputMetric x + 2) ^ d) +
      4 * (104 ^ bits.degree * (inputMetric x + 2) ^ d) +
      4 * (104 ^ bits.degree * (inputMetric x + 2) ^ d) +
      65536 * (inputMetric x + 2) ^ d + 74 * (inputMetric x + 2) ^ d + 390 * (inputMetric x + 2) ^ d := by ring
  omega

/-! ## 2. Shared helper execution lemmas (`checkCapsStmt`, `computeScaleStmt`, `emitEdgeSectionStmt`, `computeBitsStmt`) -/

theorem checkCapsStmt_exec {W m : ℕ} {caps : List ℕ} {env0 : Env} {heap : FullHeap}
    (h1W : 1 < W) (hmW : m + 1 < W)
    (hlen : caps.length = m) (hvals : ∀ v ∈ caps, v < W) (hb1 : heap[1]? = some caps.toArray)
    (hM : env0 vM = m) (hCapA : env0 vCapA = 1) (hVal : env0 vValid = 1) :
    ∃ env' steps,
      Exec [] W checkCapsStmt ⟨env0, heap, [], []⟩ ⟨env', heap, [], []⟩ steps ∧
      steps ≤ 8 * m + 5 ∧
      (env' vValid = 0 ∨ env' vValid = 1) ∧
      (env' vValid = 1 ↔ ∀ i (hi : i < m), 1 ≤ caps[i]'(by rw [hlen]; omega)) ∧
      (env' vValid = 1 → env' vMval = caps.foldl max 0) ∧
      (∀ z, z ≠ vMval → z ≠ vValid → z ≠ vIdx → z ≠ vA → env' z = env0 z) := by
  let e1 := env0.set vMval 0
  let e2 := e1.set vIdx 0
  have s1 : Exec [] W (.setVar vMval (.lit 0)) ⟨env0, heap, [], []⟩ ⟨e1, heap, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have s2 : Exec [] W (.setVar vIdx (.lit 0)) ⟨e1, heap, [], []⟩ ⟨e2, heap, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have hlp : ∀ (i : ℕ) (ev : Env),
      (hi : i ≤ m) → ev vM = m → ev vCapA = 1 → ev vIdx = i →
      (ev vValid = 0 ∨ ev vValid = 1) →
      (ev vValid = 1 ↔ ∀ j (hj : j < i), 1 ≤ caps[j]'(by rw [hlen]; omega)) →
      (ev vValid = 1 → ev vMval = (caps.take i).foldl max 0) →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vM)))
          (.seq (.load vA (.var vCapA) (.var vIdx))
            (.seq (.ifThenElse (.bin .le (.lit 1) (.var vA))
                (.ifThenElse (.bin .less (.var vMval) (.var vA)) (.setVar vMval (.var vA)) .skip)
                (.setVar vValid (.lit 0)))
              (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))))))
          ⟨ev, heap, [], []⟩ ⟨ev', heap, [], []⟩ steps ∧
        steps ≤ 8 * (m - i) + 1 ∧
        (ev' vValid = 0 ∨ ev' vValid = 1) ∧
        (ev' vValid = 1 ↔ ∀ j (hj : j < m), 1 ≤ caps[j]'(by rw [hlen]; omega)) ∧
        (ev' vValid = 1 → ev' vMval = caps.foldl max 0) ∧
        (∀ z, z ≠ vMval → z ≠ vValid → z ≠ vIdx → z ≠ vA → ev' z = ev z) := by
    intro i
    induction hrem : m - i generalizing i with
    | zero =>
      intro ev hi hMe _ hie hv01 hvIff hMv
      have hi' : i = m := by omega
      have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vM))) = some 0 := by
        rcases hv01 with h0 | h1
        · simp [evalExpr, evalBinOp, h0, hie, hMe, hi', show m < W by omega, show 0 < W by omega, h1W]
        · simp [evalExpr, evalBinOp, h1, hie, hMe, hi', show m < W by omega, h1W]
      refine ⟨ev, 1, .whileFalse hc, by omega, hv01, ?_, ?_, fun _ _ _ _ _ => rfl⟩
      · subst hi'; exact hvIff
      · intro hv1; rw [hMv hv1, hi', ← hlen, List.take_length]
    | succ d ih =>
      intro ev hi hMe hCAe hie hv01 hvIff hMv
      have hi_lt : i < m := by omega
      rcases hv01 with hv0 | hv1
      · have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vM))) = some 0 := by
          simp [evalExpr, evalBinOp, hv0, hie, hMe, show i < W by omega, show m < W by omega, show 0 < W by omega, h1W, hi_lt]
        have hnot : ¬ ∀ j (hj : j < m), 1 ≤ caps[j]'(by omega) := by
          intro h; have := hvIff.mpr (fun j hj => h j (by omega)); omega
        refine ⟨ev, 1, .whileFalse hc, by omega, Or.inl hv0,
          ⟨fun h => by omega, fun h => absurd h hnot⟩, fun h => by omega, fun _ _ _ _ _ => rfl⟩
      · have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vM))) = some 1 := by
          simp [evalExpr, evalBinOp, hv1, hie, hMe, show i < W by omega, show m < W by omega, h1W, hi_lt]
        let c := caps[i]'(by omega)
        have hcW : c < W := hvals c (List.getElem_mem _)
        let mv := ev vMval
        have hmv_eq : mv = (caps.take i).foldl max 0 := hMv hv1
        have hmvW : mv < W := by
          rw [hmv_eq]
          have : (caps.take i).foldl max 0 < W := by
            have hle : (caps.take i).foldl max 0 ≤ (W - 1) :=
              foldl_max_le (by omega) fun x hx => by
                have := hvals x (List.mem_of_mem_take hx); omega
            omega
          exact this
        let ev1 := ev.set vA c
        have t1 : Exec [] W (.load vA (.var vCapA) (.var vIdx)) ⟨ev, heap, [], []⟩ ⟨ev1, heap, [], []⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := vA) (blkE := .var vCapA) (idxE := .var vIdx)
            (b := 1) (idx := i) (a := caps.toArray) ⟨ev, heap, [], []⟩
            (by simp [evalExpr, hCAe, h1W]) (by simp [evalExpr, hie, show i < W by omega])
            hb1 (by simpa [hlen] using hi_lt) (by simpa [c] using hcW)
          simpa [ev1, c] using h
        by_cases hok : 1 ≤ c
        · have htk : caps.take (i + 1) = caps.take i ++ [c] := List.take_succ_eq_append_getElem (by omega)
          have hfold_step : (caps.take (i + 1)).foldl max 0 = max mv c := by
            rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil, hmv_eq]
          have hupd : ∃ ev2, Exec [] W
              (.ifThenElse (.bin .le (.lit 1) (.var vA))
                (.ifThenElse (.bin .less (.var vMval) (.var vA)) (.setVar vMval (.var vA)) .skip)
                (.setVar vValid (.lit 0)))
              ⟨ev1, heap, [], []⟩ ⟨ev2, heap, [], []⟩ 3 ∧
              ev2 vMval = max mv c ∧ (∀ z, z ≠ vMval → ev2 z = ev1 z) := by
            by_cases hlt : mv < c
            · refine ⟨ev1.set vMval c, .ifTrue (v := 1)
                (by simp [evalExpr, evalBinOp, ev1, hok, h1W, hcW]) (by decide)
                (.ifTrue (v := 1) (by simp [evalExpr, evalBinOp, ev1, mv, hmvW, hcW, h1W, hlt]) (by decide)
                  (.setVar _ (by simp [evalExpr, ev1, hcW]))),
                by simp [Nat.max_eq_right (le_of_lt hlt)], fun z hz => Env.set_ne _ _ hz⟩
            · refine ⟨ev1, .ifTrue (v := 1)
                (by simp [evalExpr, evalBinOp, ev1, hok, h1W, hcW]) (by decide)
                (.ifFalse (by simp [evalExpr, evalBinOp, ev1, mv, hmvW, hcW, h1W, hlt]) (.skip _)),
                by simp [ev1, mv, Nat.max_eq_left (Nat.le_of_not_lt hlt)], fun _ _ => rfl⟩
          obtain ⟨ev2, t2, hev2_mv, hev2_oth⟩ := hupd
          let ev3 := ev2.set vIdx (i + 1)
          have t3 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))) ⟨ev2, heap, [], []⟩ ⟨ev3, heap, [], []⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, hev2_oth vIdx (by decide), ev1, hie,
              show i < W by omega, h1W, show i + 1 < W by omega])
          have hv3 : ev3 vValid = 1 := by simp [ev3, hev2_oth vValid (by decide), ev1, hv1]
          obtain ⟨ev', k', hrec, hk', hv01', hvIff', hMv', hpres'⟩ := ih (i + 1) (by omega) ev3 (by omega)
            (by simp [ev3, hev2_oth vM (by decide), ev1, hMe])
            (by simp [ev3, hev2_oth vCapA (by decide), ev1, hCAe]) (by simp [ev3])
            (Or.inr hv3) (by
              rw [hv3]; simp only [true_iff]; intro j hj
              by_cases hlt : j < i
              · exact hvIff.mp hv1 j hlt
              · have hjeq : j = i := by omega
                subst hjeq; exact hok)
            (fun _ => by simp [ev3, hev2_mv, hfold_step])
          refine ⟨ev', _, .whileTrue hc (by decide) (.seq t1 (.seq t2 t3)) hrec, by omega, hv01', hvIff', hMv',
            fun z h1' h2' h3' h4' => by
              rw [hpres' z h1' h2' h3' h4']
              simp only [ev3, Env.set_ne _ _ h3', hev2_oth z h1', ev1, Env.set_ne _ _ h4']⟩
        · let ev2 := ev1.set vValid 0
          let ev3 := ev2.set vIdx (i + 1)
          have t2 : Exec [] W (.ifThenElse (.bin .le (.lit 1) (.var vA))
              (.ifThenElse (.bin .less (.var vMval) (.var vA)) (.setVar vMval (.var vA)) .skip)
              (.setVar vValid (.lit 0))) ⟨ev1, heap, [], []⟩ ⟨ev2, heap, [], []⟩ 2 :=
            .ifFalse (by simp [evalExpr, evalBinOp, ev1, hok, h1W, hcW])
              (.setVar _ (by simp [evalExpr, show 0 < W by omega]))
          have t3 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))) ⟨ev2, heap, [], []⟩ ⟨ev3, heap, [], []⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, ev2, ev1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
          have hv3 : ev3 vValid = 0 := by simp [ev3, ev2]
          obtain ⟨ev', k', hrec, hk', hv01', hvIff', hMv', hpres'⟩ := ih (i + 1) (by omega) ev3 (by omega)
            (by simp [ev3, ev2, ev1, hMe]) (by simp [ev3, ev2, ev1, hCAe]) (by simp [ev3])
            (Or.inl hv3) (by
              rw [hv3]; constructor
              · intro h; omega
              · intro hall; exact absurd (hall i (by omega)) hok) (fun h => by omega)
          refine ⟨ev', _, .whileTrue hc (by decide) (.seq t1 (.seq t2 t3)) hrec, by omega, hv01', hvIff', hMv',
            fun z h1' h2' h3' h4' => by
              rw [hpres' z h1' h2' h3' h4']
              simp [ev3, ev2, ev1, Env.set_ne _ _ h2', Env.set_ne _ _ h3', Env.set_ne _ _ h4']⟩
  obtain ⟨ev', k', hrec, hk', hv01', hvIff', hMv', hpres'⟩ := hlp 0 e2 (Nat.zero_le _)
    (by simp [e2, e1, hM]) (by simp [e2, e1, hCapA]) (by simp [e2])
    (Or.inr (by simp [e2, e1, hVal])) (by simp [e2, e1, hVal]) (fun _ => by simp [e2, e1])
  refine ⟨ev', _, .seq s1 (.seq s2 hrec), by omega, hv01', hvIff', hMv', fun z h1' h2' h3' h4' => ?_⟩
  rw [hpres' z h1' h2' h3' h4']; simp [e2, e1, Env.set_ne _ _ h3', Env.set_ne _ _ h1']

theorem computeScaleStmt_exec {W M eN eD : ℕ} {env : Env} {heap : FullHeap}
    (h1W : 1 < W) (hMW : M < W) (heNW : eN < W) (heDW : eD < W)
    (hUW : max 1 M * eD < W) (hEW : eN * max 1 M < W)
    (hMv : env vMval = M) (hEN : env vEpsNum = eN) (hED : env vEpsDen = eD) :
    ∃ env',
      Exec [] W computeScaleStmt ⟨env, heap, [], []⟩ ⟨env', heap, [], []⟩ 4 ∧
      env' vMeff = max 1 M ∧ env' vU = max 1 M * eD ∧ env' vEps = eN * max 1 M ∧
      (∀ z, z ≠ vMeff → z ≠ vU → z ≠ vEps → env' z = env z) := by
  set Meff := max 1 M
  have hMeffW : Meff < W := by dsimp only [Meff]; by_cases h : M = 0 <;> simp [h] <;> omega
  let e1 := env.set vMeff Meff
  have s1 : Exec [] W (.ifThenElse (.bin .less (.lit 0) (.var vMval))
      (.setVar vMeff (.var vMval)) (.setVar vMeff (.lit 1)))
      ⟨env, heap, [], []⟩ ⟨e1, heap, [], []⟩ 2 := by
    by_cases hpos : 0 < M
    · have hme : Meff = M := Nat.max_eq_right (by omega)
      have he1 : e1 = env.set vMeff M := by simp [e1, hme]
      rw [he1]
      exact .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, hMv, hMW, show 0 < W by omega, h1W, hpos])
        (by decide) (.setVar _ (by simp [evalExpr, hMv, hMW]))
    · have hm0 : M = 0 := by omega
      have hme : Meff = 1 := by simp [Meff, hm0]
      have he1 : e1 = env.set vMeff 1 := by simp [e1, hme]
      rw [he1]
      exact .ifFalse (by simp [evalExpr, evalBinOp, hMv, hMW, show 0 < W by omega, h1W, hpos])
        (.setVar _ (by simp [evalExpr, h1W]))
  let e2 := e1.set vU (Meff * eD)
  let e3 := e2.set vEps (eN * Meff)
  have s2 : Exec [] W (.setVar vU (.bin .mul (.var vMeff) (.var vEpsDen))) ⟨e1, heap, [], []⟩ ⟨e2, heap, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, e1, hED, hMeffW, heDW, hUW])
  have s3 : Exec [] W (.setVar vEps (.bin .mul (.var vEpsNum) (.var vMeff))) ⟨e2, heap, [], []⟩ ⟨e3, heap, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, e2, e1, hEN, heNW, hMeffW, hEW])
  exact ⟨e3, .seq s1 (.seq s2 s3), by simp [e3, e2, e1], by simp [e3, e2], by simp [e3],
    fun z h1 h2 h3 => by simp [e3, e2, e1, Env.set_ne _ _ h1, Env.set_ne _ _ h2, Env.set_ne _ _ h3]⟩

theorem emitEdgeSectionStmt_exec {W m U : ℕ} {epF capL : List ℕ}
    {tail head : Fin m → ℕ} {cap : Fin m → ℕ} {env : Env} {heap : FullHeap} {pref : List ℕ}
    (hW : 2 * m + 5 < W) (hUW : U < W)
    (hep_eq : epF = (List.ofFn fun e : Fin m => [tail e, head e]).flatten)
    (hcap_eq : capL = List.ofFn cap)
    (hvalsEp : ∀ v ∈ epF, v < W) (hvalsCap : ∀ v ∈ capL, v < W ∧ v * U < W)
    (hb0 : heap[0]? = some epF.toArray) (hb1 : heap[1]? = some capL.toArray)
    (hM : env vM = m) (hEpA : env vEpA = 0) (hCapA : env vCapA = 1) (hU : env vU = U) :
    ∃ env' steps,
      Exec [] W emitEdgeSectionStmt ⟨env, heap, [], pref⟩
        ⟨env', heap, [], pref ++ [m] ++ (List.ofFn fun e : Fin m => [3, tail e, head e, cap e * U]).flatten⟩ steps ∧
      steps = 11 * m + 3 ∧
      (∀ z, z ≠ vIdx → z ≠ vPos → z ≠ vA → z ≠ vB → z ≠ vC → env' z = env z) := by
  have h1W : 1 < W := by omega
  have hlen_ep : epF.length = 2 * m := by
    rw [hep_eq, List.length_flatten, List.map_ofFn]
    have hc : (List.length ∘ fun e : Fin m => [tail e, head e]) = fun _ => 2 := by funext _; rfl
    have hr : (List.ofFn fun _ : Fin m => 2) = List.replicate m 2 := by
      apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
    rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
  have hflat : ∀ (i : ℕ) (hi : i < m),
      epF.length = 2 * m ∧ epF[2 * i]'(by omega) = tail ⟨i, hi⟩ ∧ epF[2 * i + 1]'(by omega) = head ⟨i, hi⟩ := by
    intro i hi
    refine ⟨hlen_ep, ?_, ?_⟩
    · have haux : ∀ (k : ℕ) (t h : Fin k → ℕ) (j : ℕ) (hj : j < k),
          ((List.ofFn fun e : Fin k => [t e, h e]).flatten)[2 * j]'(by
            rw [List.length_flatten, List.map_ofFn]
            have hc : (List.length ∘ fun e : Fin k => [t e, h e]) = fun _ => 2 := by funext _; rfl
            have hr : (List.ofFn fun _ : Fin k => 2) = List.replicate k 2 := by
              apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
            rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega) = t ⟨j, hj⟩ := by
        intro k; induction k with
        | zero => intro _ _ _ hj; omega
        | succ k ih =>
          intro t h j hj
          simp only [List.ofFn_succ, List.flatten_cons, List.cons_append, List.nil_append]
          cases j with
          | zero => simp
          | succ j' =>
            have heq : 2 * (j' + 1) = (2 * j' + 1) + 1 := by omega
            simp only [heq, List.getElem_cons_succ]
            exact ih (fun e => t e.succ) (fun e => h e.succ) j' (by omega)
      simp only [hep_eq]; exact haux m tail head i hi
    · have haux : ∀ (k : ℕ) (t h : Fin k → ℕ) (j : ℕ) (hj : j < k),
          ((List.ofFn fun e : Fin k => [t e, h e]).flatten)[2 * j + 1]'(by
            rw [List.length_flatten, List.map_ofFn]
            have hc : (List.length ∘ fun e : Fin k => [t e, h e]) = fun _ => 2 := by funext _; rfl
            have hr : (List.ofFn fun _ : Fin k => 2) = List.replicate k 2 := by
              apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
            rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega) = h ⟨j, hj⟩ := by
        intro k; induction k with
        | zero => intro _ _ _ hj; omega
        | succ k ih =>
          intro t h j hj
          simp only [List.ofFn_succ, List.flatten_cons, List.cons_append, List.nil_append]
          cases j with
          | zero => simp
          | succ j' =>
            have heq : 2 * (j' + 1) + 1 = ((2 * j' + 1) + 1) + 1 := by omega
            simp only [heq, List.getElem_cons_succ]
            exact ih (fun e => t e.succ) (fun e => h e.succ) j' (by omega)
      simp only [hep_eq]; exact haux m tail head i hi
  let rows := List.ofFn fun e : Fin m => [3, tail e, head e, cap e * U]
  have hlp : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
      i ≤ m → ev vM = m → ev vEpA = 0 → ev vCapA = 1 → ev vU = U → ev vIdx = i →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .less (.var vIdx) (.var vM))
          (.seq (.setVar vPos (.bin .add (.var vIdx) (.var vIdx)))
            (.seq (.load vA (.var vEpA) (.var vPos))
              (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                (.seq (.load vB (.var vEpA) (.var vPos))
                  (.seq (.load vC (.var vCapA) (.var vIdx))
                    (.seq (.writeOut (.lit 3))
                      (.seq (.writeOut (.var vA))
                        (.seq (.writeOut (.var vB))
                          (.seq (.writeOut (.bin .mul (.var vC) (.var vU)))
                            (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))))))
          ⟨ev, heap, [], out⟩ ⟨ev', heap, [], out ++ (rows.drop i).flatten⟩ steps ∧
        steps = 11 * (m - i) + 1 ∧
        (∀ z, z ≠ vIdx → z ≠ vPos → z ≠ vA → z ≠ vB → z ≠ vC → ev' z = ev z) := by
    intro i
    induction hrem : m - i generalizing i with
    | zero =>
      intro ev out hi hMe _ _ _ hie
      have hi' : i = m := by omega
      have hd : rows.drop i = [] := List.drop_eq_nil_iff.mpr (by simp [rows, hi'])
      rw [hd, List.flatten_nil, List.append_nil]
      refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hMe, hie, hi', show m < W by omega, h1W]),
        by simp, fun _ _ _ _ _ _ => rfl⟩
    | succ d ih =>
      intro ev out hi hMe hEp hCA hUe hie
      have hi_lt : i < m := by omega
      have hc : evalExpr W ev (.bin .less (.var vIdx) (.var vM)) = some 1 := by
        simp [evalExpr, evalBinOp, hMe, hie, show i < W by omega, show m < W by omega, h1W, hi_lt]
      have hg := hflat i hi_lt
      let a := tail ⟨i, hi_lt⟩; let b := head ⟨i, hi_lt⟩; let c := cap ⟨i, hi_lt⟩
      have haW : a < W := hvalsEp _ (by dsimp only [a]; rw [← hg.2.1]; exact List.getElem_mem _)
      have hbW : b < W := hvalsEp _ (by dsimp only [b]; rw [← hg.2.2]; exact List.getElem_mem _)
      have hcW := hvalsCap c (by rw [hcap_eq]; exact List.mem_ofFn.mpr ⟨⟨i, hi_lt⟩, rfl⟩)
      let e1 := ev.set vPos (i + i); let e2 := e1.set vA a; let e3 := e2.set vPos (i + i + 1)
      let e4 := e3.set vB b; let e5 := e4.set vC c; let e6 := e5.set vIdx (i + 1)
      have t1 : Exec [] W (.setVar vPos (.bin .add (.var vIdx) (.var vIdx))) ⟨ev, heap, [], out⟩ ⟨e1, heap, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hie, show i < W by omega, show i + i < W by omega])
      have t2 : Exec [] W (.load vA (.var vEpA) (.var vPos)) ⟨e1, heap, [], out⟩ ⟨e2, heap, [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vA) (blkE := .var vEpA) (idxE := .var vPos)
          (b := 0) (idx := 2 * i) (a := epF.toArray) ⟨e1, heap, [], out⟩
          (by simp [evalExpr, e1, hEp, show 0 < W by omega])
          (by simp [evalExpr, e1, show i + i = 2 * i by omega, show 2 * i < W by omega])
          hb0 (by simpa [hg.1] using show 2 * i < 2 * m by omega) (by simpa [hg.2.1] using haW)
        simpa [e2, hg.2.1] using h
      have t3 : Exec [] W (.setVar vPos (.bin .add (.var vPos) (.lit 1))) ⟨e2, heap, [], out⟩ ⟨e3, heap, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e2, e1, show i + i < W by omega, h1W, show i + i + 1 < W by omega])
      have t4 : Exec [] W (.load vB (.var vEpA) (.var vPos)) ⟨e3, heap, [], out⟩ ⟨e4, heap, [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vB) (blkE := .var vEpA) (idxE := .var vPos)
          (b := 0) (idx := 2 * i + 1) (a := epF.toArray) ⟨e3, heap, [], out⟩
          (by simp [evalExpr, e3, e2, e1, hEp, show 0 < W by omega])
          (by simp [evalExpr, e3, show i + i + 1 = 2 * i + 1 by omega, show 2 * i + 1 < W by omega])
          hb0 (by simpa [hg.1] using show 2 * i + 1 < 2 * m by omega) (by simpa [hg.2.2] using hbW)
        simpa [e4, hg.2.2] using h
      have t5 : Exec [] W (.load vC (.var vCapA) (.var vIdx)) ⟨e4, heap, [], out⟩ ⟨e5, heap, [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vC) (blkE := .var vCapA) (idxE := .var vIdx)
          (b := 1) (idx := i) (a := capL.toArray) ⟨e4, heap, [], out⟩
          (by simp [evalExpr, e4, e3, e2, e1, hCA, h1W])
          (by simp [evalExpr, e4, e3, e2, e1, hie, show i < W by omega])
          hb1 (by simpa [hcap_eq] using hi_lt) (by simpa [hcap_eq, c] using hcW.1)
        simpa [e5, hcap_eq, c] using h
      have t6 : Exec [] W (.writeOut (.lit 3)) ⟨e5, heap, [], out⟩ ⟨e5, heap, [], out ++ [3]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 3 < W by omega])
      have t7 : Exec [] W (.writeOut (.var vA)) ⟨e5, heap, [], out ++ [3]⟩ ⟨e5, heap, [], out ++ [3, a]⟩ 1 := by
        have h := Exec.writeOut (procs := []) (W := W) (valE := .var vA) (v := a) ⟨e5, heap, [], out ++ [3]⟩
          (by simp [evalExpr, e5, e4, e3, e2, haW])
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
      have t8 : Exec [] W (.writeOut (.var vB)) ⟨e5, heap, [], out ++ [3, a]⟩ ⟨e5, heap, [], out ++ [3, a, b]⟩ 1 := by
        have h := Exec.writeOut (procs := []) (W := W) (valE := .var vB) (v := b) ⟨e5, heap, [], out ++ [3, a]⟩
          (by simp [evalExpr, e5, e4, hbW])
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
      have t9 : Exec [] W (.writeOut (.bin .mul (.var vC) (.var vU))) ⟨e5, heap, [], out ++ [3, a, b]⟩
          ⟨e5, heap, [], out ++ [3, a, b, c * U]⟩ 1 := by
        have h := Exec.writeOut (procs := []) (W := W) (valE := .bin .mul (.var vC) (.var vU)) (v := c * U)
          ⟨e5, heap, [], out ++ [3, a, b]⟩
          (by simp [evalExpr, evalBinOp, e5, e4, e3, e2, e1, hUe, hcW.1, hUW, hcW.2])
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
      have t10 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
          ⟨e5, heap, [], out ++ [3, a, b, c * U]⟩ ⟨e6, heap, [], out ++ [3, a, b, c * U]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e5, e4, e3, e2, e1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk', hpres'⟩ := ih (i + 1) (by omega) e6 (out ++ [3, a, b, c * U]) (by omega)
        (by simp [e6, e5, e4, e3, e2, e1, hMe]) (by simp [e6, e5, e4, e3, e2, e1, hEp])
        (by simp [e6, e5, e4, e3, e2, e1, hCA]) (by simp [e6, e5, e4, e3, e2, e1, hUe]) (by simp [e6])
      have hout : out ++ [3, a, b, c * U] ++ (rows.drop (i + 1)).flatten = out ++ (rows.drop i).flatten := by
        have hdr := List.drop_eq_getElem_cons (l := rows) (i := i) (by simp [rows]; omega)
        rw [hdr, List.flatten_cons]; simp [rows, a, b, c, List.append_assoc]
      rw [hout] at hrec
      refine ⟨ev', _, .whileTrue hc (by decide)
        (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 (.seq t6 (.seq t7 (.seq t8 (.seq t9 t10))))))))) hrec,
        by omega, fun z h1' h2' h3' h4' h5' => by
          rw [hpres' z h1' h2' h3' h4' h5']
          simp [e6, e5, e4, e3, e2, e1, Env.set_ne _ _ h1', Env.set_ne _ _ h2', Env.set_ne _ _ h3',
            Env.set_ne _ _ h4', Env.set_ne _ _ h5']⟩
  have wM : Exec [] W (.writeOut (.var vM)) ⟨env, heap, [], pref⟩ ⟨env, heap, [], pref ++ [m]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hM, show m < W by omega])
  have s0 : Exec [] W (.setVar vIdx (.lit 0)) ⟨env, heap, [], pref ++ [m]⟩ ⟨env.set vIdx 0, heap, [], pref ++ [m]⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨ev', k', hrec, hk', hpres'⟩ := hlp 0 (env.set vIdx 0) (pref ++ [m]) (Nat.zero_le _)
    (by simp [hM]) (by simp [hEpA]) (by simp [hCapA]) (by simp [hU]) (by simp)
  simp only [List.drop_zero, Nat.sub_zero] at hrec hk'
  exact ⟨ev', _, .seq wM (.seq s0 hrec), by omega, fun z h1' h2' h3' h4' h5' => by
    rw [hpres' z h1' h2' h3' h4' h5']; simp [Env.set_ne _ _ h1']⟩

private theorem computeBitsStmt_exec {W n m k U eps : ℕ} (bits : Budget) (isMulti : Bool)
    {env : Env} {heap : FullHeap}
    (hN : env vN = n) (hM : env vM = m) (hK : env vK = k) (hU : env vU = U) (hEps : env vEps = eps)
    (hn1 : 1 ≤ n) (heps1 : 1 ≤ eps) (hepsU : eps ≤ U) (hk1 : 1 ≤ k)
    (hB : let pMult := if isMulti then 8 else 4
          let pExp := pMult * (U / eps + 1) * (Nat.clog 2 (m + 2) + 1)
          let Nv := 2 + k * n + k * m + U
          let Rv := 2 * max Nv pExp
          let clP := Nat.clog 2 pExp
          let sz := if isMulti then
              (k * n + 2 + (k * m + 2 * k) * (clP + 5) + m * (clP + 5) + 1) * pExp * 2
            else
              (k * n + k * m * (clP + 5) + m * (clP + 5) + 1) * pExp * 2
          let logS := Nat.clog 2 Rv + 1
          let rVal := bits.factor * sz * logS ^ bits.degree
          2 * Rv + 4 * sz + 4 * logS ^ bits.degree + 4 * bits.factor + rVal + 20 < W) :
    let pMult := if isMulti then 8 else 4
    let pExp := pMult * (U / eps + 1) * (Nat.clog 2 (m + 2) + 1)
    let Nv := 2 + k * n + k * m + U
    let Rv := 2 * max Nv pExp
    let clP := Nat.clog 2 pExp
    let sz := if isMulti then
        (k * n + 2 + (k * m + 2 * k) * (clP + 5) + m * (clP + 5) + 1) * pExp * 2
      else
        (k * n + k * m * (clP + 5) + m * (clP + 5) + 1) * pExp * 2
    let logS := Nat.clog 2 Rv + 1
    let rVal := bits.factor * sz * logS ^ bits.degree
    ∃ env' steps,
      Exec [] W (computeBitsStmt bits isMulti) ⟨env, heap, [], []⟩ ⟨env', heap, [], []⟩ steps ∧
      steps ≤ (if bits.factor = 0 then 1 else 4 * (Nat.clog 2 (m + 2) + Nat.clog 2 pExp + Nat.clog 2 Rv) + 2 * bits.degree + 40) ∧
      env' vBits = rVal ∧
      (∀ z, z ≠ vArg → z ≠ vClM → z ≠ vPExp → z ≠ vClP → z ≠ vNval → z ≠ vRval →
        z ≠ vClR → z ≠ vPowR → z ≠ vSize → z ≠ vBits → z ≠ vIdx → z ≠ vTmp → env' z = env z) := by
  dsimp only; dsimp only at hB
  set pMult := if isMulti then 8 else 4
  set pExp := pMult * (U / eps + 1) * (Nat.clog 2 (m + 2) + 1)
  set Nv := 2 + k * n + k * m + U
  set Rv := 2 * max Nv pExp
  set clP := Nat.clog 2 pExp
  set sz := if isMulti then
      (k * n + 2 + (k * m + 2 * k) * (clP + 5) + m * (clP + 5) + 1) * pExp * 2
    else
      (k * n + k * m * (clP + 5) + m * (clP + 5) + 1) * pExp * 2
  set logS := Nat.clog 2 Rv + 1
  set rVal := bits.factor * sz * logS ^ bits.degree
  by_cases hbf : bits.factor = 0
  · unfold computeBitsStmt; rw [if_pos hbf, if_pos hbf]
    refine ⟨env.set vBits 0, 1, .setVar _ (by simp [evalExpr, show 0 < W by omega]), le_rfl,
      by simp [rVal, hbf], fun z _ _ _ _ _ _ _ _ _ h10 _ _ => by simp [Env.set_ne _ _ h10]⟩
  · unfold computeBitsStmt; rw [if_neg hbf, if_neg hbf]
    have h1W : 1 < W := by omega
    have hkn_le : k * n ≤ Nv := by dsimp only [Nv]; omega
    have hkm_le : k * m ≤ Nv := by dsimp only [Nv]; omega
    have hn_le : n ≤ Nv := (Nat.le_mul_of_pos_left n hk1).trans hkn_le
    have hk_le : k ≤ Nv := (Nat.le_mul_of_pos_right k hn1).trans hkn_le
    have hm_le : m ≤ Nv := (Nat.le_mul_of_pos_left m hk1).trans hkm_le
    have hU_le : U ≤ Nv := by dsimp only [Nv]; omega
    have hNv_le : Nv ≤ Rv := by dsimp only [Rv]; omega
    have hp_le : pExp ≤ Rv := by dsimp only [Rv]; omega
    have hclM_le : Nat.clog 2 (m + 2) ≤ m + 2 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    have hclP_le : clP ≤ pExp := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    have hclR_le : Nat.clog 2 Rv ≤ Rv := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    have hp1 : 1 ≤ pExp := by
      dsimp only [pExp, pMult]; cases isMulti <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
      · exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
    have hq_le : U / eps ≤ U := Nat.div_le_self U eps
    have hq1_le : (U / eps + 1) * (Nat.clog 2 (m + 2) + 1) ≤ pExp := by
      dsimp only [pExp, pMult]; split_ifs
      · calc (U / eps + 1) * (Nat.clog 2 (m + 2) + 1)
            = 1 * ((U / eps + 1) * (Nat.clog 2 (m + 2) + 1)) := by ring
          _ ≤ 8 * ((U / eps + 1) * (Nat.clog 2 (m + 2) + 1)) := Nat.mul_le_mul_right _ (by decide)
          _ = 8 * (U / eps + 1) * (Nat.clog 2 (m + 2) + 1) := by ring
      · calc (U / eps + 1) * (Nat.clog 2 (m + 2) + 1)
            = 1 * ((U / eps + 1) * (Nat.clog 2 (m + 2) + 1)) := by ring
          _ ≤ 4 * ((U / eps + 1) * (Nat.clog 2 (m + 2) + 1)) := Nat.mul_le_mul_right _ (by decide)
          _ = 4 * (U / eps + 1) * (Nat.clog 2 (m + 2) + 1) := by ring
    let e1 := env.set vArg (m + 2)
    have s1 : Exec [] W (.setVar vArg (.bin .add (.var vM) (.lit 2))) ⟨env, heap, [], []⟩ ⟨e1, heap, [], []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, hM, show m < W by omega, show 2 < W by omega, show m + 2 < W by omega])
    obtain ⟨e2, k2, s2, hk2, hclM2, hp2⟩ := computeClog2'_exec (procs := []) (W := W)
      (xV := vArg) (resV := vClM) (curV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (x := m + 2)
      (st := ⟨e1, heap, [], []⟩) (by omega) (by simp [e1]) (by omega) (by omega)
    have he2_other : ∀ z, z ≠ vArg → z ≠ vClM → z ≠ vIdx → z ≠ vTmp → e2 z = env z := fun z h1' h2' h3' h4' => by
      rw [hp2 z h2' h3' h4']; simp [e1, Env.set_ne _ _ h1']
    let e3 := e2.set vPExp pExp
    have s3 : Exec [] W (.setVar vPExp (.bin .mul (.lit pMult)
        (.bin .mul (.bin .add (.bin .div (.var vU) (.var vEps)) (.lit 1))
          (.bin .add (.var vClM) (.lit 1))))) ⟨e2, heap, [], []⟩ ⟨e3, heap, [], []⟩ 1 :=
      .setVar _ (by
        have hpmW : pMult < W := by dsimp only [pMult]; split_ifs <;> omega
        have heq_p : pMult * ((U / eps + 1) * (Nat.clog 2 (m + 2) + 1)) = pExp := by dsimp only [pExp]; ring
        simp [evalExpr, evalBinOp, he2_other vU (by decide) (by decide) (by decide) (by decide),
          he2_other vEps (by decide) (by decide) (by decide) (by decide), hU, hEps, hclM2,
          hpmW, h1W, show U < W by omega, show eps < W by omega,
          show U / eps + 1 < W by omega, show Nat.clog 2 (m + 2) < W by omega,
          show Nat.clog 2 (m + 2) + 1 < W by omega,
          show (U / eps + 1) * (Nat.clog 2 (m + 2) + 1) < W by omega, heq_p, show pExp < W by omega])
    obtain ⟨e4, k4, s4, hk4, hclP4, hp4⟩ := computeClog2'_exec (procs := []) (W := W)
      (xV := vPExp) (resV := vClP) (curV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (x := pExp)
      (st := ⟨e3, heap, [], []⟩) (by omega) (by simp [e3]) (by omega) (by omega)
    have he4_other : ∀ z, z ≠ vArg → z ≠ vClM → z ≠ vPExp → z ≠ vClP → z ≠ vIdx → z ≠ vTmp → e4 z = env z :=
      fun z h1' h2' h3' h4' h5' h6' => by
        rw [hp4 z h4' h5' h6']; simp only [e3, Env.set_ne _ _ h3']; exact he2_other z h1' h2' h5' h6'
    have he4_pExp : e4 vPExp = pExp := by rw [hp4 vPExp (by decide) (by decide) (by decide)]; simp [e3]
    let e5 := e4.set vNval Nv
    have s5 : Exec [] W (.setVar vNval (.bin .add (.bin .add (.lit 2) (.bin .mul (.var vK) (.var vN)))
        (.bin .add (.bin .mul (.var vK) (.var vM)) (.var vU)))) ⟨e4, heap, [], []⟩ ⟨e5, heap, [], []⟩ 1 :=
      .setVar _ (by
        have hNv_eq : 2 + k * n + (k * m + U) = Nv := by dsimp only [Nv]; omega
        simp [evalExpr, evalBinOp,
          he4_other vK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          he4_other vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          he4_other vM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          he4_other vU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hK, hN, hM, hU, show 2 < W by omega, show k < W by omega, show n < W by omega,
          show m < W by omega, show U < W by omega, show k * n < W by omega, show k * m < W by omega,
          show 2 + k * n < W by omega, show k * m + U < W by omega, hNv_eq, show Nv < W by omega])
    let e6 := e5.set vRval Rv
    have s6 : Exec [] W (.ifThenElse (.bin .less (.var vNval) (.var vPExp))
        (.setVar vRval (.bin .mul (.lit 2) (.var vPExp)))
        (.setVar vRval (.bin .mul (.lit 2) (.var vNval)))) ⟨e5, heap, [], []⟩ ⟨e6, heap, [], []⟩ 2 := by
      have he5_n : e5 vNval = Nv := by simp [e5]
      have he5_p : e5 vPExp = pExp := by simp [e5, he4_pExp]
      by_cases hlt : Nv < pExp
      · have hR_eq : 2 * pExp = Rv := by dsimp only [Rv]; rw [max_eq_right (by omega)]
        refine .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, he5_n, he5_p, show Nv < W by omega,
          show pExp < W by omega, h1W, hlt]) (by decide)
          (.setVar _ (by simp [evalExpr, evalBinOp, he5_p, show 2 < W by omega, show pExp < W by omega,
            hR_eq, show Rv < W by omega]))
      · have hR_eq : 2 * Nv = Rv := by dsimp only [Rv]; rw [max_eq_left (by omega)]
        refine .ifFalse (by simp [evalExpr, evalBinOp, he5_n, he5_p, show Nv < W by omega,
          show pExp < W by omega, h1W, hlt])
          (.setVar _ (by simp [evalExpr, evalBinOp, he5_n, show 2 < W by omega, show Nv < W by omega,
            hR_eq, show Rv < W by omega]))
    obtain ⟨e7, k7, s7, hk7, hclR7, hp7⟩ := computeClog2'_exec (procs := []) (W := W)
      (xV := vRval) (resV := vClR) (curV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (x := Rv)
      (st := ⟨e6, heap, [], []⟩) (by omega) (by simp [e6]) (by omega) (by omega)
    let e8 := e7.set vArg logS
    have s8 : Exec [] W (.setVar vArg (.bin .add (.var vClR) (.lit 1))) ⟨e7, heap, [], []⟩ ⟨e8, heap, [], []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, hclR7, show Nat.clog 2 Rv < W by omega, h1W,
        show Nat.clog 2 Rv + 1 = logS by rfl, show logS < W by omega])
    obtain ⟨e9, k9, s9, hk9, hpow9, hp9⟩ := computePowConst_exec (procs := []) (W := W)
      (baseV := vArg) (resV := vPowR) (by decide) bits.degree (b := logS)
      (st := ⟨e8, heap, [], []⟩) (by omega) (by simp [e8]) (by omega) (by omega)
    have he9_other : ∀ z, z ≠ vArg → z ≠ vClM → z ≠ vPExp → z ≠ vClP → z ≠ vNval → z ≠ vRval →
        z ≠ vClR → z ≠ vPowR → z ≠ vIdx → z ≠ vTmp → e9 z = env z :=
      fun z h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' => by
        rw [hp9 z h8']; dsimp only
        rw [show e8 z = e7 z by simp [e8, Env.set_ne _ _ h1'], hp7 z h7' h9' h10']; dsimp only
        rw [show e6 z = e5 z by simp [e6, Env.set_ne _ _ h6'], show e5 z = e4 z by simp [e5, Env.set_ne _ _ h5']]
        exact he4_other z h1' h2' h3' h4' h9' h10'
    have he9_pExp : e9 vPExp = pExp := by
      rw [hp9 vPExp (by decide)]; dsimp only; simp only [e8, Env.set_ne _ _ (by decide : vPExp ≠ vArg)]
      rw [hp7 vPExp (by decide) (by decide) (by decide)]; dsimp only; simp [e6, e5, he4_pExp]
    have he9_clP : e9 vClP = clP := by
      rw [hp9 vClP (by decide)]; dsimp only; simp only [e8, Env.set_ne _ _ (by decide : vClP ≠ vArg)]
      rw [hp7 vClP (by decide) (by decide) (by decide)]; dsimp only; simp [e6, e5, hclP4]; rfl
    let e10 := e9.set vSize sz
    have hsz_eval : Exec [] W (.setVar vSize (if isMulti then
          .bin .mul (.bin .mul (.bin .add (.bin .add (.bin .add (.bin .mul (.var vK) (.var vN)) (.lit 2))
            (.bin .mul (.bin .add (.bin .mul (.var vK) (.var vM)) (.bin .mul (.lit 2) (.var vK)))
              (.bin .add (.var vClP) (.lit 5))))
            (.bin .add (.bin .mul (.var vM) (.bin .add (.var vClP) (.lit 5))) (.lit 1))) (.var vPExp)) (.lit 2)
        else
          .bin .mul (.bin .mul (.bin .add (.bin .add (.bin .mul (.var vK) (.var vN))
            (.bin .mul (.bin .mul (.var vK) (.var vM)) (.bin .add (.var vClP) (.lit 5))))
            (.bin .add (.bin .mul (.var vM) (.bin .add (.var vClP) (.lit 5))) (.lit 1))) (.var vPExp)) (.lit 2)))
        ⟨e9, heap, [], []⟩ ⟨e10, heap, [], []⟩ 1 := by
      refine .setVar _ ?_
      have heK : e9 vK = k := by rw [he9_other vK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hK]
      have heN : e9 vN = n := by rw [he9_other vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hN]
      have heM : e9 vM = m := by rw [he9_other vM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hM]
      cases isMulti
      · simp only [Bool.false_eq_true, ↓reduceIte] at sz hB ⊢
        have hbr : k * n + k * m * (clP + 5) + (m * (clP + 5) + 1) ≤ sz := by
          dsimp only [sz]
          have : k * n + k * m * (clP + 5) + (m * (clP + 5) + 1) = k * n + k * m * (clP + 5) + m * (clP + 5) + 1 := by omega
          rw [this]; exact (Nat.le_mul_of_pos_right _ hp1).trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))
        have hmid : (k * n + k * m * (clP + 5) + (m * (clP + 5) + 1)) * pExp ≤ sz := by
          dsimp only [sz]
          have : k * n + k * m * (clP + 5) + (m * (clP + 5) + 1) = k * n + k * m * (clP + 5) + m * (clP + 5) + 1 := by omega
          rw [this]; exact Nat.le_mul_of_pos_right _ (by decide : 0 < 2)
        have hsz_eq : (k * n + k * m * (clP + 5) + (m * (clP + 5) + 1)) * pExp * 2 = sz := by
          dsimp only [sz]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
        simp [evalExpr, evalBinOp, heK, heN, heM, he9_clP, he9_pExp, show k < W by omega,
          show n < W by omega, show m < W by omega, show clP < W by omega, show 5 < W by omega,
          show 1 < W by omega, show 2 < W by omega, show pExp < W by omega, show k * n < W by omega,
          show k * m < W by omega, show clP + 5 < W by omega, show k * m * (clP + 5) < W by omega,
          show k * n + k * m * (clP + 5) < W by omega, show m * (clP + 5) < W by omega,
          show m * (clP + 5) + 1 < W by omega, show k * n + k * m * (clP + 5) + (m * (clP + 5) + 1) < W by omega,
          show (k * n + k * m * (clP + 5) + (m * (clP + 5) + 1)) * pExp < W by omega,
          hsz_eq, show sz < W by omega]
      · simp only [↓reduceIte] at sz hB ⊢
        have hbr : k * n + 2 + (k * m + 2 * k) * (clP + 5) + (m * (clP + 5) + 1) ≤ sz := by
          dsimp only [sz]
          have : k * n + 2 + (k * m + 2 * k) * (clP + 5) + (m * (clP + 5) + 1) =
              k * n + 2 + (k * m + 2 * k) * (clP + 5) + m * (clP + 5) + 1 := by omega
          rw [this]; exact (Nat.le_mul_of_pos_right _ hp1).trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))
        have hmid : (k * n + 2 + (k * m + 2 * k) * (clP + 5) + (m * (clP + 5) + 1)) * pExp ≤ sz := by
          dsimp only [sz]
          have : k * n + 2 + (k * m + 2 * k) * (clP + 5) + (m * (clP + 5) + 1) =
              k * n + 2 + (k * m + 2 * k) * (clP + 5) + m * (clP + 5) + 1 := by omega
          rw [this]; exact Nat.le_mul_of_pos_right _ (by decide : 0 < 2)
        have hsz_eq : (k * n + 2 + (k * m + 2 * k) * (clP + 5) + (m * (clP + 5) + 1)) * pExp * 2 = sz := by
          dsimp only [sz]; simp only [↓reduceIte]; ring
        have h2k_le : 2 * k ≤ (k * m + 2 * k) * (clP + 5) :=
          (by omega : 2 * k ≤ k * m + 2 * k).trans (Nat.le_mul_of_pos_right _ (by omega))
        have hkm2k_le : k * m + 2 * k ≤ (k * m + 2 * k) * (clP + 5) := Nat.le_mul_of_pos_right _ (by omega)
        simp [evalExpr, evalBinOp, heK, heN, heM, he9_clP, he9_pExp, show k < W by omega,
          show n < W by omega, show m < W by omega, show clP < W by omega, show 5 < W by omega,
          show 1 < W by omega, show 2 < W by omega, show pExp < W by omega, show k * n < W by omega,
          show k * n + 2 < W by omega, show k * m < W by omega, show 2 * k < W by omega,
          show k * m + 2 * k < W by omega, show clP + 5 < W by omega,
          show (k * m + 2 * k) * (clP + 5) < W by omega,
          show k * n + 2 + (k * m + 2 * k) * (clP + 5) < W by omega,
          show m * (clP + 5) < W by omega, show m * (clP + 5) + 1 < W by omega,
          show k * n + 2 + (k * m + 2 * k) * (clP + 5) + (m * (clP + 5) + 1) < W by omega,
          show (k * n + 2 + (k * m + 2 * k) * (clP + 5) + (m * (clP + 5) + 1)) * pExp < W by omega,
          hsz_eq, show sz < W by omega]
    let e11 := e10.set vBits rVal
    have hfac_le : bits.factor * sz ≤ rVal := by
      dsimp only [rVal]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by dsimp only [logS]; omega))
    have s11 : Exec [] W (.setVar vBits (.bin .mul (.bin .mul (.lit bits.factor) (.var vSize)) (.var vPowR)))
        ⟨e10, heap, [], []⟩ ⟨e11, heap, [], []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, e10, hpow9, show bits.factor < W by omega,
        show sz < W by omega, show bits.factor * sz < W by omega,
        show logS ^ bits.degree < W by omega, show bits.factor * sz * logS ^ bits.degree = rVal by rfl,
        show rVal < W by omega])
    refine ⟨e11, _, .seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq s5 (.seq s6 (.seq s7 (.seq s8 (.seq s9 (.seq hsz_eval s11))))))))),
      by omega, by simp [e11], fun z h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' h11' h12' => by
        simp only [e11, e10, Env.set_ne _ _ h10', Env.set_ne _ _ h9']
        exact he9_other z h1' h2' h3' h4' h5' h6' h7' h8' h11' h12'⟩

private theorem flat3_ofFn_len (k : ℕ) (g : Fin k → ℕ × ℕ × ℕ) :
    ((List.ofFn fun j : Fin k => [(g j).1, (g j).2.1, (g j).2.2]).flatten).length = 3 * k := by
  rw [List.length_flatten, List.map_ofFn]
  have hc : (List.length ∘ fun j : Fin k => [(g j).1, (g j).2.1, (g j).2.2]) = fun _ => 3 := by funext _; rfl
  have hr : (List.ofFn fun _ : Fin k => 3) = List.replicate k 3 := by
    apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
  rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega

private theorem flat3_ofFn_getElem {k : ℕ} (f : Fin k → ℕ × ℕ × ℕ) (i : ℕ) (hi : i < k) :
    let l := (List.ofFn fun j : Fin k => [(f j).1, (f j).2.1, (f j).2.2]).flatten
    l.length = 3 * k ∧
    l[3 * i]'(by rw [flat3_ofFn_len]; omega) = (f ⟨i, hi⟩).1 ∧
    l[3 * i + 1]'(by rw [flat3_ofFn_len]; omega) = (f ⟨i, hi⟩).2.1 ∧
    l[3 * i + 2]'(by rw [flat3_ofFn_len]; omega) = (f ⟨i, hi⟩).2.2 := by
  refine ⟨flat3_ofFn_len k f, ?_, ?_, ?_⟩
  all_goals
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      simp only [List.ofFn_succ, List.flatten_cons, List.cons_append, List.nil_append]
      cases i with
      | zero => simp
      | succ j =>
        have h := ih (fun r => f r.succ) j (by omega)
        first
        | simpa [show 3 * (j + 1) = (3 * j + 2) + 1 by omega] using h
        | simpa [show 3 * (j + 1) + 1 = (3 * j + 3) + 1 by omega] using h
        | simpa [show 3 * (j + 1) + 2 = (3 * j + 4) + 1 by omega] using h

private theorem flat2_ofFn_len (k : ℕ) (g : Fin k → ℕ × ℕ) :
    ((List.ofFn fun j : Fin k => [(g j).1, (g j).2]).flatten).length = 2 * k := by
  rw [List.length_flatten, List.map_ofFn]
  have hc : (List.length ∘ fun j : Fin k => [(g j).1, (g j).2]) = fun _ => 2 := by funext _; rfl
  have hr : (List.ofFn fun _ : Fin k => 2) = List.replicate k 2 := by
    apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
  rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega

private theorem flat2_ofFn_getElem {k : ℕ} (f : Fin k → ℕ × ℕ) (i : ℕ) (hi : i < k) :
    let l := (List.ofFn fun j : Fin k => [(f j).1, (f j).2]).flatten
    l.length = 2 * k ∧
    l[2 * i]'(by rw [flat2_ofFn_len]; omega) = (f ⟨i, hi⟩).1 ∧
    l[2 * i + 1]'(by rw [flat2_ofFn_len]; omega) = (f ⟨i, hi⟩).2 := by
  refine ⟨flat2_ofFn_len k f, ?_, ?_⟩
  all_goals
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      simp only [List.ofFn_succ, List.flatten_cons, List.cons_append, List.nil_append]
      cases i with
      | zero => simp
      | succ j =>
        have h := ih (fun r => f r.succ) j (by omega)
        first
        | simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using h
        | simpa [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega] using h

private theorem clog_le_logInput {A : Type*} [Code A ℕ] (x : A) {a : ℕ}
    (ha : a ≤ 64 * (inputMetric x + 2) ^ 2) :
    Nat.clog 2 a ≤ 2 * TDMachine.logInputSize x + 10 := by
  change Nat.clog 2 a ≤ 2 * (Nat.log 2 (inputMetric x) + 1) + 10
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (inputMetric x)
  have h2 : (inputMetric x + 2) ^ 2 ≤ (2 * 2 ^ (Nat.log 2 (inputMetric x) + 1)) ^ 2 :=
    Nat.pow_le_pow_left (by have : 1 ≤ 2 ^ (Nat.log 2 (inputMetric x) + 1) := Nat.pow_pos (by decide); omega) 2
  have h3 : (2 * 2 ^ (Nat.log 2 (inputMetric x) + 1)) ^ 2 = 4 * 2 ^ (2 * (Nat.log 2 (inputMetric x) + 1)) := by
    rw [mul_pow, ← pow_mul]; ring
  have h4 : 64 * (4 * 2 ^ (2 * (Nat.log 2 (inputMetric x) + 1))) ≤
      2 ^ (2 * (Nat.log 2 (inputMetric x) + 1) + 10) := by
    rw [pow_add]; have h210 : 2 ^ 10 = 1024 := by decide
    have hmul : 64 * (4 * 2 ^ (2 * (Nat.log 2 (inputMetric x) + 1))) =
        256 * 2 ^ (2 * (Nat.log 2 (inputMetric x) + 1)) := by ring
    omega
  have h5 : 64 * (inputMetric x + 2) ^ 2 ≤ 64 * (4 * 2 ^ (2 * (Nat.log 2 (inputMetric x) + 1))) :=
    Nat.mul_le_mul_left 64 (h2.trans_eq h3)
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (ha.trans (h5.trans h4))

private theorem exec_wl_cons {W : ℕ} {env : Env} {hp : FullHeap} {a : ℕ} {s : Stmt}
    {out rest : List ℕ} {k : ℕ} (ha : a < W)
    (h : Exec [] W s ⟨env, hp, [], out ++ [a]⟩ ⟨env, hp, [], (out ++ [a]) ++ rest⟩ k) :
    Exec [] W (.seq (.writeOut (.lit a)) s) ⟨env, hp, [], out⟩ ⟨env, hp, [], out ++ (a :: rest)⟩ (k + 1) := by
  have h1 : Exec [] W (.seq (.writeOut (.lit a)) s) ⟨env, hp, [], out⟩
      ⟨env, hp, [], (out ++ [a]) ++ rest⟩ (1 + k) :=
    .seq (.writeOut _ (by simp [evalExpr, ha])) h
  simpa only [Nat.add_comm 1 k, List.append_assoc, List.singleton_append] using h1

private theorem exec_wl_last {W : ℕ} {env : Env} {hp : FullHeap} {a : ℕ} {out : List ℕ} (ha : a < W) :
    Exec [] W (.writeOut (.lit a)) ⟨env, hp, [], out⟩ ⟨env, hp, [], out ++ [a]⟩ 1 :=
  .writeOut _ (by simp [evalExpr, ha])

private theorem emitPairInvalidStmt_exec {W : ℕ} {env : Env} {hp : FullHeap} (hW : 16 < W) :
    Exec [] W emitPairInvalidStmt ⟨env, hp, [], []⟩
      ⟨env, hp, [], [0, 4, 0, 0, 0, 0, 16, 4, 1, 5, 2, 0, 1, 1, 1, 0, 1, 2, 0, 1, 1, 1, 1]⟩ 23 := by
  change Exec [] W emitPairInvalidStmt ⟨env, hp, [], []⟩
    ⟨env, hp, [], [] ++ [0, 4, 0, 0, 0, 0, 16, 4, 1, 5, 2, 0, 1, 1, 1, 0, 1, 2, 0, 1, 1, 1, 1]⟩ 23
  unfold emitPairInvalidStmt
  repeat (refine exec_wl_cons (by omega) ?_)
  exact exec_wl_last (by omega)

private theorem emitMultiInvalidStmt_exec {W : ℕ} {env : Env} {hp : FullHeap} (hW : 16 < W) :
    Exec [] W emitMultiInvalidStmt ⟨env, hp, [], []⟩
      ⟨env, hp, [], [0, 4, 0, 0, 0, 0, 13, 3, 1, 5, 2, 0, 1, 1, 1, 0, 1, 2, 0, 1]⟩ 20 := by
  change Exec [] W emitMultiInvalidStmt ⟨env, hp, [], []⟩
    ⟨env, hp, [], [] ++ [0, 4, 0, 0, 0, 0, 13, 3, 1, 5, 2, 0, 1, 1, 1, 0, 1, 2, 0, 1]⟩ 20
  unfold emitMultiInvalidStmt
  repeat (refine exec_wl_cons (by omega) ?_)
  exact exec_wl_last (by omega)

/-! ## 3. `prePairProg_exec` -/

set_option maxHeartbeats 4800000 in
theorem prePairProg_exec (bits : Budget) (x : PairInput) :
    ∃ st steps,
      Exec (prePairProg bits).procs (WPrePair bits x) (prePairProg bits).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st steps ∧
      steps ≤ (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if pairBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (pairBitsOf bits x, (pairMetaOf x, pairInnerInOf x)) := by
  classical
  rcases x with ⟨n, m, k, G, cap, comm, eps⟩
  set x : PairInput := ⟨n, m, k, G, cap, comm, eps⟩
  set W := WPrePair bits x
  have hW_def : W = pairBitsOf bits x + 65536 * (inputMetric x + 2) ^ 6 +
      4 * (logScale (pairInputOf x)) ^ bits.degree + 4 * bits.factor + 64 := rfl
  have h1W : 1 < W := by omega
  have hmet_len : (Code.encode (Value := ℕ) x).length ≤ inputMetric x := length_le_inputMetric x
  have hval_le : ∀ v ∈ Code.encode (Value := ℕ) x, v ≤ inputMetric x := fun v hv => le_inputMetric x hv
  have hpow6 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 6 := by
    have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 6 by decide)
    simpa only [pow_one] using this
  let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
  let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
  let eCard := G.edgeSet.toFinite.toFinset.card
  let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
  let commFlat := (List.ofFn fun i : Fin k => [(comm i).1, (comm i).2.1, (comm i).2.2]).flatten
  let epsSgn := if eps.num < 0 then 1 else 0
  let epsNum := eps.num.natAbs
  let epsDen := eps.den
  have hcode : Code.encode (Value := ℕ) x =
      [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: commFlat) ++ [epsSgn, epsNum, epsDen] := code_pairInput x
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = eCard := by
    rw [Finset.length_sort]; dsimp only [eCard]
    refine Finset.card_bij (fun e _ => e.1) (fun e _ => (Set.Finite.mem_toFinset _).mpr e.2)
      (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (Set.Finite.mem_toFinset _).mp he⟩, by simp, rfl⟩)
  have hepLen : epFlat.length = 2 * eCard := by
    dsimp only [epFlat]; rw [List.length_flatten, List.map_map]
    have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
        (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) = List.replicate eCard 2 := by
      apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hcardSub]); intro i _ _; simp
    rw [hc, List.sum_replicate, smul_eq_mul]; omega
  have hcapLen : capList.length = eCard := by dsimp only [capList]; rw [List.length_map, hcardSub]
  have hcommLen : commFlat.length = 3 * k := flat3_ofFn_len k comm
  have hlen_x : (Code.encode (Value := ℕ) x).length =
      vList.length + eList.length + 3 * eCard + 3 * k + 11 := by
    rw [hcode]; simp [hepLen, hcapLen, hcommLen]; omega
  have hmem : ∀ w, w ∈ [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: commFlat) ++ [epsSgn, epsNum, epsDen] → w ≤ inputMetric x :=
    fun w hw => hval_le w (hcode ▸ hw)
  have hn_le := hmem n (by simp); have hm_le := hmem m (by simp); have hk_le := hmem k (by simp)
  have hES_le := hmem epsSgn (by simp); have hEN_le := hmem epsNum (by simp); have hED_le := hmem epsDen (by simp)
  -- Step 1: parse stream into 3 heap arrays `hp3`
  let hp3 : FullHeap := [epFlat.toArray, capList.toArray, commFlat.toArray]
  have hparse : ∃ envP kP,
      Exec [] W parsePairStmt ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ ⟨envP, hp3, [], []⟩ kP ∧
      kP ≤ 5 * (Code.encode (Value := ℕ) x).length + 30 ∧
      envP vN = n ∧ envP vM = m ∧ envP vK = k ∧ envP vVCnt = vList.length ∧ envP vECnt = eList.length ∧
      envP vEpA = 0 ∧ envP vCapA = 1 ∧ envP vComA = 2 ∧
      envP vEpsSgn = epsSgn ∧ envP vEpsNum = epsNum ∧ envP vEpsDen = epsDen := by
    let r1 := m :: k :: (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: commFlat) ++ [epsSgn, epsNum, epsDen]
    let r2 := k :: (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: commFlat) ++ [epsSgn, epsNum, epsDen]
    let r3 := (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: commFlat) ++ [epsSgn, epsNum, epsDen]
    let r4 := vList ++ ((eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: commFlat) ++ [epsSgn, epsNum, epsDen])
    let r5 := (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: commFlat) ++ [epsSgn, epsNum, epsDen]
    let r6 := eList ++ ((eCard :: epFlat) ++ (eCard :: capList) ++ (k :: commFlat) ++ [epsSgn, epsNum, epsDen])
    let r7 := (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: commFlat) ++ [epsSgn, epsNum, epsDen]
    let r8 := epFlat ++ ((eCard :: capList) ++ (k :: commFlat) ++ [epsSgn, epsNum, epsDen])
    let r9 := (eCard :: capList) ++ (k :: commFlat) ++ [epsSgn, epsNum, epsDen]
    let r10 := capList ++ ((k :: commFlat) ++ [epsSgn, epsNum, epsDen])
    let r11 := (k :: commFlat) ++ [epsSgn, epsNum, epsDen]
    let r12 := commFlat ++ [epsSgn, epsNum, epsDen]
    let p1 := Env.empty.set vN n; let p2 := p1.set vM m; let p3 := p2.set vK k; let p4 := p3.set vVCnt vList.length
    have a1 : Exec [] W (.readIn vN) ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ ⟨p1, [], r1, []⟩ 1 :=
      .readIn _ (by rw [hcode]; simp [r1]) (by omega)
    have a2 : Exec [] W (.readIn vM) ⟨p1, [], r1, []⟩ ⟨p2, [], r2, []⟩ 1 := .readIn _ rfl (by omega)
    have a3 : Exec [] W (.readIn vK) ⟨p2, [], r2, []⟩ ⟨p3, [], r3, []⟩ 1 := .readIn _ rfl (by omega)
    have a4 : Exec [] W (.readIn vVCnt) ⟨p3, [], r3, []⟩ ⟨p4, [], r4, []⟩ 1 := .readIn _ (by simp [r3, r4]) (by omega)
    obtain ⟨p5, k5, a5, hk5, hp5⟩ := skipN_exec (procs := []) (W := W) (cntV := vVCnt) (idxV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (xs := vList) (rest := r5) (st := ⟨p4, [], r4, []⟩) h1W (by simp [p4])
      (by omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
    let p6 := p5.set vECnt eList.length
    have a6 : Exec [] W (.readIn vECnt) ⟨p5, [], r5, []⟩ ⟨p6, [], r6, []⟩ 1 := .readIn _ (by simp [r5, r6]) (by omega)
    obtain ⟨p7, k7, a7, hk7, hp7⟩ := skipN_exec (procs := []) (W := W) (cntV := vECnt) (idxV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (xs := eList) (rest := r7) (st := ⟨p6, [], r6, []⟩) h1W (by simp [p6])
      (by omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
    let p8 := p7.set vLen eCard; let p9 := p8.set vLen2 (eCard + eCard)
    have a8 : Exec [] W (.readIn vLen) ⟨p7, [], r7, []⟩ ⟨p8, [], r8, []⟩ 1 := .readIn _ (by simp [r7, r8]) (by omega)
    have a9 : Exec [] W (.setVar vLen2 (.bin .add (.var vLen) (.var vLen))) ⟨p8, [], r8, []⟩ ⟨p9, [], r8, []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, p8, show eCard < W by omega, show eCard + eCard < W by omega])
    obtain ⟨p10, k10, a10, hk10, hEp10, hp10⟩ := readArray_exec (procs := []) (W := W)
      (arrV := vEpA) (lenV := vLen2) (idxV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (xs := epFlat) (rest := r9) (st := ⟨p9, [], r8, []⟩) h1W (by simp [p9, hepLen]; omega)
      (by omega) (by simp; omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
    let p11 := p10.set vLen eCard
    have a11 : Exec [] W (.readIn vLen) ⟨p10, [epFlat.toArray], r9, []⟩ ⟨p11, [epFlat.toArray], r10, []⟩ 1 :=
      .readIn _ (by simp [r9, r10]) (by omega)
    obtain ⟨p12, k12, a12, hk12, hCap12, hp12⟩ := readArray_exec (procs := []) (W := W)
      (arrV := vCapA) (lenV := vLen) (idxV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (xs := capList) (rest := r11) (st := ⟨p11, [epFlat.toArray], r10, []⟩) h1W (by simp [p11, hcapLen])
      (by omega) (by simp; omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
    let p13 := p12.set vLen k; let p14 := p13.set vLen2 (3 * k)
    have a13 : Exec [] W (.readIn vLen) ⟨p12, [epFlat.toArray, capList.toArray], r11, []⟩
        ⟨p13, [epFlat.toArray, capList.toArray], r12, []⟩ 1 := .readIn _ (by simp [r11, r12]) (by omega)
    have a14 : Exec [] W (.setVar vLen2 (.bin .mul (.lit 3) (.var vLen)))
        ⟨p13, [epFlat.toArray, capList.toArray], r12, []⟩ ⟨p14, [epFlat.toArray, capList.toArray], r12, []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, p13, show 3 < W by omega, show k < W by omega, show 3 * k < W by omega])
    obtain ⟨p15, k15, a15, hk15, hCom15, hp15⟩ := readArray_exec (procs := []) (W := W)
      (arrV := vComA) (lenV := vLen2) (idxV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (xs := commFlat) (rest := [epsSgn, epsNum, epsDen]) (st := ⟨p14, [epFlat.toArray, capList.toArray], r12, []⟩)
      h1W (by simp [p14, hcommLen]) (by omega) (by simp; omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
    let p16 := p15.set vEpsSgn epsSgn; let p17 := p16.set vEpsNum epsNum; let p18 := p17.set vEpsDen epsDen
    have a16 : Exec [] W (.readIn vEpsSgn) ⟨p15, hp3, [epsSgn, epsNum, epsDen], []⟩ ⟨p16, hp3, [epsNum, epsDen], []⟩ 1 :=
      .readIn _ rfl (by omega)
    have a17 : Exec [] W (.readIn vEpsNum) ⟨p16, hp3, [epsNum, epsDen], []⟩ ⟨p17, hp3, [epsDen], []⟩ 1 :=
      .readIn _ rfl (by omega)
    have a18 : Exec [] W (.readIn vEpsDen) ⟨p17, hp3, [epsDen], []⟩ ⟨p18, hp3, [], []⟩ 1 :=
      .readIn _ rfl (by omega)
    have hpre15 : ∀ z, z ≠ vLen → z ≠ vLen2 → z ≠ vEpA → z ≠ vCapA → z ≠ vComA → z ≠ vIdx → z ≠ vTmp →
        z ≠ vECnt → z ≠ vEpsSgn → z ≠ vEpsNum → z ≠ vEpsDen → p18 z = p4 z :=
      fun z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => by
        simp only [p18, p17, p16, Env.set_ne _ _ h11, Env.set_ne _ _ h10, Env.set_ne _ _ h9]
        rw [hp15 z h5 h6 h7]; simp only [p14, p13, Env.set_ne _ _ h2, Env.set_ne _ _ h1]
        rw [hp12 z h4 h6 h7]; simp only [p11, Env.set_ne _ _ h1]
        rw [hp10 z h3 h6 h7]; simp only [p9, p8, Env.set_ne _ _ h2, Env.set_ne _ _ h1]
        rw [hp7 z h6 h7]; simp only [p6, Env.set_ne _ _ h8]; exact hp5 z h6 h7
    refine ⟨p18, _, .seq a1 (.seq a2 (.seq a3 (.seq a4 (.seq a5 (.seq a6 (.seq a7 (.seq a8 (.seq a9
      (.seq a10 (.seq a11 (.seq a12 (.seq a13 (.seq a14 (.seq a15 (.seq a16 (.seq a17 a18)))))))))))))))),
      by omega,
      by rw [hpre15 vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [p4, p3, p2, p1],
      by rw [hpre15 vM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [p4, p3, p2],
      by rw [hpre15 vK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [p4, p3],
      by rw [hpre15 vVCnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [p4],
      by simp only [p18, p17, p16, Env.set_ne _ _ (by decide : vECnt ≠ vEpsDen), Env.set_ne _ _ (by decide : vECnt ≠ vEpsNum), Env.set_ne _ _ (by decide : vECnt ≠ vEpsSgn)]
         rw [hp15 vECnt (by decide) (by decide) (by decide)]; simp only [p14, p13, Env.set_ne _ _ (by decide : vECnt ≠ vLen2), Env.set_ne _ _ (by decide : vECnt ≠ vLen)]
         rw [hp12 vECnt (by decide) (by decide) (by decide)]; simp only [p11, Env.set_ne _ _ (by decide : vECnt ≠ vLen)]
         rw [hp10 vECnt (by decide) (by decide) (by decide)]; simp only [p9, p8, Env.set_ne _ _ (by decide : vECnt ≠ vLen2), Env.set_ne _ _ (by decide : vECnt ≠ vLen)]
         rw [hp7 vECnt (by decide) (by decide)]; simp [p6],
      by simp only [p18, p17, p16, Env.set_ne _ _ (by decide : vEpA ≠ vEpsDen), Env.set_ne _ _ (by decide : vEpA ≠ vEpsNum), Env.set_ne _ _ (by decide : vEpA ≠ vEpsSgn)]
         rw [hp15 vEpA (by decide) (by decide) (by decide)]; simp only [p14, p13, Env.set_ne _ _ (by decide : vEpA ≠ vLen2), Env.set_ne _ _ (by decide : vEpA ≠ vLen)]
         rw [hp12 vEpA (by decide) (by decide) (by decide)]; simp only [p11, Env.set_ne _ _ (by decide : vEpA ≠ vLen)]; exact hEp10,
      by simp only [p18, p17, p16, Env.set_ne _ _ (by decide : vCapA ≠ vEpsDen), Env.set_ne _ _ (by decide : vCapA ≠ vEpsNum), Env.set_ne _ _ (by decide : vCapA ≠ vEpsSgn)]
         rw [hp15 vCapA (by decide) (by decide) (by decide)]; simp only [p14, p13, Env.set_ne _ _ (by decide : vCapA ≠ vLen2), Env.set_ne _ _ (by decide : vCapA ≠ vLen)]
         simpa using hCap12,
      by simp only [p18, p17, p16, Env.set_ne _ _ (by decide : vComA ≠ vEpsDen), Env.set_ne _ _ (by decide : vComA ≠ vEpsNum), Env.set_ne _ _ (by decide : vComA ≠ vEpsSgn)]
         simpa using hCom15,
      by simp [p18, p17, p16], by simp [p18, p17], by simp [p18]⟩
  obtain ⟨envP, kP, hParse, hkP, hN_P, hM_P, hK_P, hVC_P, hEC_P, hEp_P, hCap_P, hCom_P, hES_P, hEN_P, hED_P⟩ := hparse
  -- Step 2: header validity test
  have hV_iff : vList.length = n ↔ G.vertexSet = Set.univ := by
    dsimp only [vList]; rw [List.length_map, Finset.length_sort, code_set_fin_eq_univ_iff]
  have hE_iff : eList.length = m ↔ G.edgeSet = Set.univ := by
    dsimp only [eList]; rw [List.length_map, Finset.length_sort, code_set_fin_eq_univ_iff]
  have hEps_iff : (epsSgn = 0 ∧ 1 ≤ epsNum ∧ epsNum ≤ epsDen) ↔ (0 < eps ∧ eps ≤ 1) := by
    rw [rat_pos_le_one_iff]
    dsimp only [epsSgn, epsNum, epsDen]
    split_ifs with h <;> simp [h]
  let hdrOk : Prop := G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧ 1 ≤ k ∧ 0 < eps ∧ eps ≤ 1
  let vHdr : ℕ := if hdrOk then 1 else 0
  let envV := envP.set vValid vHdr
  have hSetV : Exec [] W (.setVar vValid
      (.bin .and (.bin .eq (.var vVCnt) (.var vN))
        (.bin .and (.bin .eq (.var vECnt) (.var vM))
          (.bin .and (.bin .le (.lit 1) (.var vK))
            (.bin .and (.bin .eq (.var vEpsSgn) (.lit 0))
              (.bin .and (.bin .le (.lit 1) (.var vEpsNum))
                (.bin .le (.var vEpsNum) (.var vEpsDen))))))))
      ⟨envP, hp3, [], []⟩ ⟨envV, hp3, [], []⟩ 1 := by
    refine .setVar _ ?_
    have hev : evalExpr W envP (.bin .and (.bin .eq (.var vVCnt) (.var vN))
        (.bin .and (.bin .eq (.var vECnt) (.var vM))
          (.bin .and (.bin .le (.lit 1) (.var vK))
            (.bin .and (.bin .eq (.var vEpsSgn) (.lit 0))
              (.bin .and (.bin .le (.lit 1) (.var vEpsNum))
                (.bin .le (.var vEpsNum) (.var vEpsDen))))))) = some vHdr := by
      simp only [evalExpr, evalBinOp, hVC_P, hN_P, hEC_P, hM_P, hK_P, hES_P, hEN_P, hED_P, h1W,
        show 0 < W by omega, show vList.length < W by omega, show n < W by omega,
        show eList.length < W by omega, show m < W by omega, show k < W by omega,
        show epsSgn < W by omega, show epsNum < W by omega, show epsDen < W by omega, ↓reduceIte]
      have hok : hdrOk ↔ (vList.length = n ∧ eList.length = m ∧ 1 ≤ k ∧ epsSgn = 0 ∧ 1 ≤ epsNum ∧ epsNum ≤ epsDen) := by
        dsimp only [hdrOk]; rw [hV_iff, hE_iff, ← hEps_iff]
      by_cases h1 : vList.length = n
      · by_cases h2 : eList.length = m
        · by_cases h3 : 1 ≤ k
          · by_cases h4 : epsSgn = 0
            · by_cases h5 : 1 ≤ epsNum
              · by_cases h6 : epsNum ≤ epsDen <;> simp [vHdr, hok, h1, h2, h3, h4, h5, h6]
              · simp [vHdr, hok, h1, h2, h3, h4, h5]
            · simp [vHdr, hok, h1, h2, h3, h4]
          · simp [vHdr, hok, h1, h2, h3]
        · simp [vHdr, hok, h1, h2]
      · simp [vHdr, hok, h1]
    exact hev
  -- Step 3: validate caps & comms (if header valid) while computing `vMval = pairMaxM cap comm`
  have hValidate : ∃ envD kD,
      Exec [] W (.ifThenElse (.var vValid) (.seq checkCapsStmt checkPairCommsStmt) .skip)
        ⟨envV, hp3, [], []⟩ ⟨envD, hp3, [], []⟩ kD ∧
      kD ≤ 8 * eList.length + 12 * k + 15 ∧
      envD vValid = (if isValidPair x then 1 else 0) ∧
      (isValidPair x = true → envD vMval = pairMaxM cap comm) ∧
      (∀ z, z ≠ vMval → z ≠ vValid → z ≠ vIdx → z ≠ vPos → z ≠ vA → z ≠ vB → z ≠ vC → envD z = envP z) := by
    by_cases hH : hdrOk
    · obtain ⟨hV, hE, hk1, hePos, heLe⟩ := hH
      have hv1 : envV vValid = 1 := by simp [envV, vHdr, hdrOk, hV, hE, hk1, hePos, heLe]
      have heL : eList.length = m := hE_iff.mpr hE
      have heC : eCard = m := by dsimp only [eCard]; rw [← code_set_fin_eq_univ_iff]; exact hE
      have hcapLen' : capList.length = m := by omega
      obtain ⟨eC, kC, hCapEx, hkC, hvC01, hvCIff, hMvC, hpresC⟩ := checkCapsStmt_exec (W := W) (m := m) (caps := capList)
        (env0 := envV) (heap := hp3) h1W (by omega) hcapLen'
        (fun v hv => by have := hmem v (by simp [hv]); omega) (by simp [hp3])
        (by simp [envV, hM_P]) (by simp [envV, hCap_P]) hv1
      -- Commodity checking loop
      let commPred : ℕ → Prop := fun j =>
        ∀ (hj : j < k), 1 ≤ (comm ⟨j, hj⟩).2.2 ∧ (comm ⟨j, hj⟩).1 < n ∧
          (comm ⟨j, hj⟩).2.1 < n ∧ (comm ⟨j, hj⟩).1 ≠ (comm ⟨j, hj⟩).2.1
      have hComLoop : ∀ (i : ℕ) (ev : Env),
          (hi : i ≤ k) → ev vN = n → ev vK = k → ev vComA = 2 → ev vIdx = i →
          (ev vValid = 0 ∨ ev vValid = 1) →
          (ev vValid = 1 ↔ (∀ e, 1 ≤ cap e) ∧ ∀ j (hj : j < i), commPred j) →
          (ev vValid = 1 → ev vMval = ((List.ofFn fun j : Fin k => (comm j).2.2).take i).foldl max (capList.foldl max 0)) →
          ∃ ev' steps,
            Exec [] W (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vK)))
              (.seq (.setVar vPos (.bin .mul (.lit 3) (.var vIdx)))
                (.seq (.load vA (.var vComA) (.var vPos))
                  (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                    (.seq (.load vB (.var vComA) (.var vPos))
                      (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                        (.seq (.load vC (.var vComA) (.var vPos))
                          (.seq (.ifThenElse
                              (.bin .and (.bin .le (.lit 1) (.var vC))
                                (.bin .and (.bin .less (.var vA) (.var vN))
                                  (.bin .and (.bin .less (.var vB) (.var vN))
                                    (.bin .ne (.var vA) (.var vB)))))
                              (.ifThenElse (.bin .less (.var vMval) (.var vC)) (.setVar vMval (.var vC)) .skip)
                              (.setVar vValid (.lit 0)))
                            (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))))
              ⟨ev, hp3, [], []⟩ ⟨ev', hp3, [], []⟩ steps ∧
            steps ≤ 12 * (k - i) + 1 ∧
            (ev' vValid = 0 ∨ ev' vValid = 1) ∧
            (ev' vValid = 1 ↔ (∀ e, 1 ≤ cap e) ∧ ∀ j (hj : j < k), commPred j) ∧
            (ev' vValid = 1 → ev' vMval = (List.ofFn fun j : Fin k => (comm j).2.2).foldl max (capList.foldl max 0)) ∧
            (∀ z, z ≠ vMval → z ≠ vValid → z ≠ vIdx → z ≠ vPos → z ≠ vA → z ≠ vB → z ≠ vC → ev' z = ev z) := by
        intro i
        induction hrem : k - i generalizing i with
        | zero =>
          intro ev hi _ hKe _ hie hv01 hvIff hMv
          have hi' : i = k := by omega
          have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vK))) = some 0 := by
            rcases hv01 with h0 | h1
            · simp [evalExpr, evalBinOp, h0, hie, hKe, hi', show k < W by omega, show 0 < W by omega, h1W]
            · simp [evalExpr, evalBinOp, h1, hie, hKe, hi', show k < W by omega, h1W]
          refine ⟨ev, 1, .whileFalse hc, by omega, hv01, ?_, ?_, fun _ _ _ _ _ _ _ _ => rfl⟩
          · subst hi'; exact hvIff
          · intro hv1; rw [hMv hv1, hi', List.take_of_length_le (by simp)]
        | succ d ih =>
          intro ev hi hNe hKe hCoA hie hv01 hvIff hMv
          have hi_lt : i < k := by omega
          rcases hv01 with hv0 | hv1
          · have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vK))) = some 0 := by
              simp [evalExpr, evalBinOp, hv0, hie, hKe, show i < W by omega, show k < W by omega, show 0 < W by omega, h1W, hi_lt]
            have hnot : ¬ ((∀ e, 1 ≤ cap e) ∧ ∀ j (hj : j < k), commPred j) := by
              intro h; have := hvIff.mpr ⟨h.1, fun j hj => h.2 j (by omega)⟩; omega
            refine ⟨ev, 1, .whileFalse hc, by omega, Or.inl hv0,
              ⟨fun h => by omega, fun h => absurd h hnot⟩, fun h => by omega, fun _ _ _ _ _ _ _ _ => rfl⟩
          · have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vK))) = some 1 := by
              simp [evalExpr, evalBinOp, hv1, hie, hKe, show i < W by omega, show k < W by omega, h1W, hi_lt]
            have hg := flat3_ofFn_getElem comm i hi_lt
            let a := (comm ⟨i, hi_lt⟩).1; let b := (comm ⟨i, hi_lt⟩).2.1; let c := (comm ⟨i, hi_lt⟩).2.2
            have haW : a < W := by
              have hm : a ∈ commFlat := by dsimp only [a, commFlat]; rw [← hg.2.1]; exact List.getElem_mem _
              have := hmem a (by simp [hm]); omega
            have hbW : b < W := by
              have hm : b ∈ commFlat := by dsimp only [b, commFlat]; rw [← hg.2.2.1]; exact List.getElem_mem _
              have := hmem b (by simp [hm]); omega
            have hcW : c < W := by
              have hm : c ∈ commFlat := by dsimp only [c, commFlat]; rw [← hg.2.2.2]; exact List.getElem_mem _
              have := hmem c (by simp [hm]); omega
            let mv := ev vMval
            have hmv_eq : mv = ((List.ofFn fun j : Fin k => (comm j).2.2).take i).foldl max (capList.foldl max 0) := hMv hv1
            have hmvW : mv < W := by
              rw [hmv_eq]
              have hcapB : capList.foldl max 0 ≤ inputMetric x :=
                foldl_max_le (Nat.zero_le _) fun v hv => hmem v (by simp [hv])
              have hle : ((List.ofFn fun j : Fin k => (comm j).2.2).take i).foldl max (capList.foldl max 0) ≤ inputMetric x :=
                foldl_max_le hcapB fun v hv => by
                  have hv' := List.mem_of_mem_take hv
                  rw [List.mem_ofFn] at hv'; obtain ⟨j, rfl⟩ := hv'
                  apply hmem; simp only [List.mem_append, List.mem_cons]
                  left; right; right; rw [List.mem_flatten]
                  exact ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, by simp⟩
              omega
            let e1 := ev.set vPos (3 * i); let e2 := e1.set vA a; let e3 := e2.set vPos (3 * i + 1)
            let e4 := e3.set vB b; let e5 := e4.set vPos (3 * i + 2); let e6 := e5.set vC c
            have t1 : Exec [] W (.setVar vPos (.bin .mul (.lit 3) (.var vIdx))) ⟨ev, hp3, [], []⟩ ⟨e1, hp3, [], []⟩ 1 :=
              .setVar _ (by simp [evalExpr, evalBinOp, hie, show 3 < W by omega, show i < W by omega, show 3 * i < W by omega])
            have t2 : Exec [] W (.load vA (.var vComA) (.var vPos)) ⟨e1, hp3, [], []⟩ ⟨e2, hp3, [], []⟩ 1 := by
              have h := Exec.load (procs := []) (W := W) (dst := vA) (blkE := .var vComA) (idxE := .var vPos)
                (b := 2) (idx := 3 * i) (a := commFlat.toArray) ⟨e1, hp3, [], []⟩
                (by simp [evalExpr, e1, hCoA, show 2 < W by omega]) (by simp [evalExpr, e1, show 3 * i < W by omega])
                (by simp [hp3]) (by simpa [hcommLen] using show 3 * i < 3 * k by omega)
                (by simp only [List.getElem_toArray, commFlat]; rw [hg.2.1]; exact haW)
              simpa [e2, commFlat, hg.2.1] using h
            have t3 : Exec [] W (.setVar vPos (.bin .add (.var vPos) (.lit 1))) ⟨e2, hp3, [], []⟩ ⟨e3, hp3, [], []⟩ 1 :=
              .setVar _ (by simp [evalExpr, evalBinOp, e2, e1, show 3 * i < W by omega, h1W, show 3 * i + 1 < W by omega])
            have t4 : Exec [] W (.load vB (.var vComA) (.var vPos)) ⟨e3, hp3, [], []⟩ ⟨e4, hp3, [], []⟩ 1 := by
              have h := Exec.load (procs := []) (W := W) (dst := vB) (blkE := .var vComA) (idxE := .var vPos)
                (b := 2) (idx := 3 * i + 1) (a := commFlat.toArray) ⟨e3, hp3, [], []⟩
                (by simp [evalExpr, e3, e2, e1, hCoA, show 2 < W by omega]) (by simp [evalExpr, e3, show 3 * i + 1 < W by omega])
                (by simp [hp3]) (by simpa [hcommLen] using show 3 * i + 1 < 3 * k by omega)
                (by simp only [List.getElem_toArray, commFlat]; rw [hg.2.2.1]; exact hbW)
              simpa [e4, commFlat, hg.2.2.1] using h
            have t5 : Exec [] W (.setVar vPos (.bin .add (.var vPos) (.lit 1))) ⟨e4, hp3, [], []⟩ ⟨e5, hp3, [], []⟩ 1 :=
              .setVar _ (by simp [evalExpr, evalBinOp, e4, e3, show 3 * i + 1 < W by omega, h1W,
                show 3 * i + 1 + 1 = 3 * i + 2 by omega, show 3 * i + 2 < W by omega])
            have t6 : Exec [] W (.load vC (.var vComA) (.var vPos)) ⟨e5, hp3, [], []⟩ ⟨e6, hp3, [], []⟩ 1 := by
              have h := Exec.load (procs := []) (W := W) (dst := vC) (blkE := .var vComA) (idxE := .var vPos)
                (b := 2) (idx := 3 * i + 2) (a := commFlat.toArray) ⟨e5, hp3, [], []⟩
                (by simp [evalExpr, e5, e4, e3, e2, e1, hCoA, show 2 < W by omega]) (by simp [evalExpr, e5, show 3 * i + 2 < W by omega])
                (by simp [hp3]) (by simpa [hcommLen] using show 3 * i + 2 < 3 * k by omega)
                (by simp only [List.getElem_toArray, commFlat]; rw [hg.2.2.2]; exact hcW)
              simpa [e6, commFlat, hg.2.2.2] using h
            have hcondEv : evalExpr W e6 (.bin .and (.bin .le (.lit 1) (.var vC))
                (.bin .and (.bin .less (.var vA) (.var vN))
                  (.bin .and (.bin .less (.var vB) (.var vN)) (.bin .ne (.var vA) (.var vB))))) =
                some (if 1 ≤ c ∧ a < n ∧ b < n ∧ a ≠ b then 1 else 0) := by
              simp only [evalExpr, evalBinOp, e6, e5, e4, e3, e2, e1, hNe, h1W,
                show 0 < W by omega, haW, hbW, hcW, show n < W by omega,
                Env.set_self, Env.set_ne _ _ (by decide : vA ≠ vC), Env.set_ne _ _ (by decide : vA ≠ vPos),
                Env.set_ne _ _ (by decide : vA ≠ vB), Env.set_ne _ _ (by decide : vB ≠ vC),
                Env.set_ne _ _ (by decide : vB ≠ vPos), Env.set_ne _ _ (by decide : vN ≠ vC),
                Env.set_ne _ _ (by decide : vN ≠ vPos), Env.set_ne _ _ (by decide : vN ≠ vB),
                Env.set_ne _ _ (by decide : vN ≠ vA), ↓reduceIte]
              by_cases h1 : 1 ≤ c <;> by_cases h2 : a < n <;> by_cases h3 : b < n <;> by_cases h4 : a ≠ b <;>
                simp [h1, h2, h3, h4]
            by_cases hok : 1 ≤ c ∧ a < n ∧ b < n ∧ a ≠ b
            · have htk : (List.ofFn fun j : Fin k => (comm j).2.2).take (i + 1) =
                  (List.ofFn fun j : Fin k => (comm j).2.2).take i ++ [c] := by
                have := List.take_succ_eq_append_getElem (l := List.ofFn fun j : Fin k => (comm j).2.2) (i := i) (by simp [hi_lt])
                simpa [c] using this
              have hfold_step : ((List.ofFn fun j : Fin k => (comm j).2.2).take (i + 1)).foldl max (capList.foldl max 0) = max mv c := by
                rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil, hmv_eq]
              have hupd : ∃ e7, Exec [] W
                  (.ifThenElse (.bin .and (.bin .le (.lit 1) (.var vC))
                      (.bin .and (.bin .less (.var vA) (.var vN))
                        (.bin .and (.bin .less (.var vB) (.var vN)) (.bin .ne (.var vA) (.var vB)))))
                    (.ifThenElse (.bin .less (.var vMval) (.var vC)) (.setVar vMval (.var vC)) .skip)
                    (.setVar vValid (.lit 0)))
                  ⟨e6, hp3, [], []⟩ ⟨e7, hp3, [], []⟩ 3 ∧
                  e7 vMval = max mv c ∧ (∀ z, z ≠ vMval → e7 z = e6 z) := by
                have hcond1 : evalExpr W e6 (.bin .and (.bin .le (.lit 1) (.var vC))
                    (.bin .and (.bin .less (.var vA) (.var vN))
                      (.bin .and (.bin .less (.var vB) (.var vN)) (.bin .ne (.var vA) (.var vB))))) = some 1 := by
                  rw [hcondEv, if_pos hok]
                have he6_mv : e6 vMval = mv := by simp [e6, e5, e4, e3, e2, e1, mv]
                have he6_c : e6 vC = c := by simp [e6]
                by_cases hlt : mv < c
                · refine ⟨e6.set vMval c, .ifTrue hcond1 (by decide)
                    (.ifTrue (v := 1) (by simp [evalExpr, evalBinOp, he6_mv, he6_c, hmvW, hcW, h1W, hlt]) (by decide)
                      (.setVar _ (by simp [evalExpr, he6_c, hcW]))),
                    by simp [Nat.max_eq_right (le_of_lt hlt)], fun z hz => Env.set_ne _ _ hz⟩
                · refine ⟨e6, .ifTrue hcond1 (by decide)
                    (.ifFalse (by simp [evalExpr, evalBinOp, he6_mv, he6_c, hmvW, hcW, h1W, hlt]) (.skip _)),
                    by rw [he6_mv, Nat.max_eq_left (Nat.le_of_not_lt hlt)], fun _ _ => rfl⟩
              obtain ⟨e7, t7, he7_mv, he7_oth⟩ := hupd
              let e8 := e7.set vIdx (i + 1)
              have t8 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))) ⟨e7, hp3, [], []⟩ ⟨e8, hp3, [], []⟩ 1 :=
                .setVar _ (by simp [evalExpr, evalBinOp, he7_oth vIdx (by decide), e6, e5, e4, e3, e2, e1, hie,
                  show i < W by omega, h1W, show i + 1 < W by omega])
              have hv8 : e8 vValid = 1 := by simp [e8, he7_oth vValid (by decide), e6, e5, e4, e3, e2, e1, hv1]
              obtain ⟨ev', k', hrec, hk', hv01', hvIff', hMv', hpres'⟩ := ih (i + 1) (by omega) e8 (by omega)
                (by simp [e8, he7_oth vN (by decide), e6, e5, e4, e3, e2, e1, hNe])
                (by simp [e8, he7_oth vK (by decide), e6, e5, e4, e3, e2, e1, hKe])
                (by simp [e8, he7_oth vComA (by decide), e6, e5, e4, e3, e2, e1, hCoA]) (by simp [e8])
                (Or.inr hv8) (by
                  rw [hv8]; simp only [true_iff]
                  refine ⟨(hvIff.mp hv1).1, fun j hj => ?_⟩
                  by_cases hlt : j < i
                  · exact (hvIff.mp hv1).2 j hlt
                  · have hjeq : j = i := by omega
                    subst hjeq; intro _; exact hok)
                (fun _ => by simp [e8, he7_mv, hfold_step])
              refine ⟨ev', _, .whileTrue hc (by decide)
                (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 (.seq t6 (.seq t7 t8))))))) hrec,
                by omega, hv01', hvIff', hMv', fun z h1' h2' h3' h4' h5' h6' h7' => by
                  rw [hpres' z h1' h2' h3' h4' h5' h6' h7']
                  simp only [e8, Env.set_ne _ _ h3', he7_oth z h1', e6, e5, e4, e3, e2, e1,
                    Env.set_ne _ _ h4', Env.set_ne _ _ h5', Env.set_ne _ _ h6', Env.set_ne _ _ h7']⟩
            · let e7 := e6.set vValid 0; let e8 := e7.set vIdx (i + 1)
              have t7 : Exec [] W (.ifThenElse (.bin .and (.bin .le (.lit 1) (.var vC))
                  (.bin .and (.bin .less (.var vA) (.var vN))
                    (.bin .and (.bin .less (.var vB) (.var vN)) (.bin .ne (.var vA) (.var vB)))))
                (.ifThenElse (.bin .less (.var vMval) (.var vC)) (.setVar vMval (.var vC)) .skip)
                (.setVar vValid (.lit 0))) ⟨e6, hp3, [], []⟩ ⟨e7, hp3, [], []⟩ 2 :=
                .ifFalse (by rw [hcondEv, if_neg hok]) (.setVar _ (by simp [evalExpr, show 0 < W by omega]))
              have t8 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))) ⟨e7, hp3, [], []⟩ ⟨e8, hp3, [], []⟩ 1 :=
                .setVar _ (by simp [evalExpr, evalBinOp, e7, e6, e5, e4, e3, e2, e1, hie,
                  show i < W by omega, h1W, show i + 1 < W by omega])
              have hv8 : e8 vValid = 0 := by simp [e8, e7]
              obtain ⟨ev', k', hrec, hk', hv01', hvIff', hMv', hpres'⟩ := ih (i + 1) (by omega) e8 (by omega)
                (by simp [e8, e7, e6, e5, e4, e3, e2, e1, hNe])
                (by simp [e8, e7, e6, e5, e4, e3, e2, e1, hKe])
                (by simp [e8, e7, e6, e5, e4, e3, e2, e1, hCoA]) (by simp [e8])
                (Or.inl hv8) (by
                  rw [hv8]; constructor
                  · intro h; omega
                  · intro hall; exact absurd (hall.2 i (Nat.lt_succ_self i) hi_lt) hok) (fun h => by omega)
              refine ⟨ev', _, .whileTrue hc (by decide)
                (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 (.seq t6 (.seq t7 t8))))))) hrec,
                by omega, hv01', hvIff', hMv', fun z h1' h2' h3' h4' h5' h6' h7' => by
                  rw [hpres' z h1' h2' h3' h4' h5' h6' h7']
                  simp [e8, e7, e6, e5, e4, e3, e2, e1, Env.set_ne _ _ h2', Env.set_ne _ _ h3',
                    Env.set_ne _ _ h4', Env.set_ne _ _ h5', Env.set_ne _ _ h6', Env.set_ne _ _ h7']⟩
      have hcapAll : (∀ i (hi : i < m), 1 ≤ capList[i]'(by omega)) ↔ (∀ e, 1 ≤ cap e) := by
        constructor
        · intro hall e
          have hmemE : e ∈ (Set.finite_univ.toFinset : Finset G.edgeSet).sort := by simp
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmemE
          have hi' : i < m := by omega
          simpa [capList] using hall i hi'
        · intro hall i hi; simp [capList, hall]
      have s0 : Exec [] W (.setVar vIdx (.lit 0)) ⟨eC, hp3, [], []⟩ ⟨eC.set vIdx 0, hp3, [], []⟩ 1 :=
        .setVar _ (by simp [evalExpr, show 0 < W by omega])
      obtain ⟨eD, kCm, hCmEx, hkCm, hvD01, hvDIff, hMvD, hpresCm⟩ := hComLoop 0 (eC.set vIdx 0) (Nat.zero_le _)
        (by simp [hpresC vN (by decide) (by decide) (by decide) (by decide), envV, hN_P])
        (by simp [hpresC vK (by decide) (by decide) (by decide) (by decide), envV, hK_P])
        (by simp [hpresC vComA (by decide) (by decide) (by decide) (by decide), envV, hCom_P]) (by simp)
        (by simp [hvC01])
        (by simp only [Env.set_ne _ _ (by decide : vValid ≠ vIdx), hvCIff, hcapAll]; constructor
            · intro h; exact ⟨h, fun j hj => by omega⟩
            · intro h; exact h.1)
        (fun h => by simp only [Env.set_ne _ _ (by decide : vMval ≠ vIdx), List.take_zero, List.foldl_nil]; exact hMvC (by simpa using h))
      have hIffVal : eD vValid = 1 ↔ isValidPair x = true := by
        rw [hvDIff]; simp only [isValidPair, x, decide_eq_true_eq]
        constructor
        · rintro ⟨hc, hcm⟩
          exact ⟨hV, hE, hk1, hePos, heLe, hc, fun i => (hcm i.val i.isLt i.isLt).1,
            fun i => ⟨(hcm i.val i.isLt i.isLt).2.1, (hcm i.val i.isLt i.isLt).2.2.1, (hcm i.val i.isLt i.isLt).2.2.2⟩⟩
        · rintro ⟨_, _, _, _, _, hc, hdm, hst⟩
          exact ⟨hc, fun j hj _ => ⟨hdm ⟨j, hj⟩, (hst ⟨j, hj⟩).1, (hst ⟨j, hj⟩).2.1, (hst ⟨j, hj⟩).2.2⟩⟩
      have hval_eq : eD vValid = if isValidPair x then 1 else 0 := by
        by_cases h : isValidPair x = true
        · rw [if_pos h]; exact hIffVal.mpr h
        · rw [if_neg h]
          rcases hvD01 with h0 | h1
          · exact h0
          · exact absurd (hIffVal.mp h1) h
      have hMval_eq : isValidPair x = true → eD vMval = pairMaxM cap comm := by
        intro hv
        rw [hMvD (hIffVal.mpr hv)]
        have hcapFold : capList.foldl max 0 = sSup (Set.range cap) := by
          have := foldl_max_eq_max_sSup cap capList 0 (fun w => by
            dsimp only [capList]; simp only [List.mem_map, Finset.mem_sort, Set.Finite.mem_toFinset,
              Set.mem_univ, true_and, Set.mem_range])
          simpa using this
        rw [hcapFold]
        have hcommFold := foldl_max_eq_max_sSup (fun i : Fin k => (comm i).2.2)
          (List.ofFn fun j : Fin k => (comm j).2.2) (sSup (Set.range cap)) (fun w => by
            simp only [List.mem_ofFn, Set.mem_range])
        exact hcommFold
      refine ⟨eD, _, .ifTrue (v := 1) (by simp [evalExpr, hv1, h1W]) (by decide) (.seq hCapEx (.seq s0 hCmEx)),
        by omega, hval_eq, hMval_eq, fun z h1' h2' h3' h4' h5' h6' h7' => ?_⟩
      rw [hpresCm z h1' h2' h3' h4' h5' h6' h7']; simp only [Env.set_ne _ _ h3']
      rw [hpresC z h1' h2' h3' h5']; simp [envV, Env.set_ne _ _ h2']
    · have hv0 : envV vValid = 0 := by simp [envV, vHdr, hH]
      have hnot : isValidPair x ≠ true := by
        intro h; apply hH; simp only [isValidPair, x, decide_eq_true_eq] at h
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
      refine ⟨envV, 2, .ifFalse (by simp [evalExpr, hv0, show 0 < W by omega]) (.skip _),
        by omega, by rw [hv0, if_neg hnot], fun h => absurd h hnot,
        fun z _ h2' _ _ _ _ _ => by simp [envV, Env.set_ne _ _ h2']⟩
  obtain ⟨envD, kD, hValExec, hkD, hvD_eq, hMval_D, hpresD⟩ := hValidate
  -- Step 4: valid vs invalid branch
  by_cases hval : isValidPair x = true
  · have hall := hval; simp only [isValidPair, x, decide_eq_true_eq] at hall
    obtain ⟨hV, hE, hk1, hePos, heLe, hcaps, hdem, hst⟩ := hall
    obtain ⟨_, heN1, heNle⟩ := (rat_pos_le_one_iff eps).mp ⟨hePos, heLe⟩
    have hn1 : 1 ≤ n := by have := (hst ⟨0, by omega⟩).1; omega
    have hsortE := code_edgeSet_sort_full hE
    have heL : eList.length = m := hE_iff.mpr hE
    have heC : eCard = m := by dsimp only [eCard]; rw [← code_set_fin_eq_univ_iff]; exact hE
    have hd_eq : pairDataOf x = mkPairData cap comm eps hE (fun i => (hst i).1) (fun i => (hst i).2.1) := by
      unfold pairDataOf; dsimp only [x]; rw [dif_pos hval]
    set M := pairMaxM cap comm
    set Meff := max 1 M
    set U := Meff * epsDen
    set epsInt := epsNum * Meff
    set maxV := pairMaxVal x
    have hM_le : M ≤ inputMetric x := by
      unfold M pairMaxM
      refine max_le (sSup_range_le _ fun e => hmem _ (by simp only [List.mem_append, List.mem_cons]; left; left; right; right; exact List.mem_map_of_mem (by simp)))
        (sSup_range_le _ fun i => hmem _ (by simp only [List.mem_append, List.mem_cons]; left; right; right; rw [List.mem_flatten]; exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩))
    have hMeff1 : 1 ≤ Meff := le_max_left 1 M
    have hMeff_le : Meff ≤ inputMetric x + 2 := by omega
    have hU_le : U ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hMeff_le (by omega)
    have hepsInt_le : epsInt ≤ U := by
      dsimp only [epsInt, U]
      calc epsNum * Meff ≤ epsDen * Meff := Nat.mul_le_mul_right Meff heNle
        _ = Meff * epsDen := Nat.mul_comm _ _
    have hepsInt1 : 1 ≤ epsInt := Nat.mul_pos heN1 hMeff1
    have hpow26 : (inputMetric x + 2) ^ 2 ≤ (inputMetric x + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hpow36 : (inputMetric x + 2) ^ 3 ≤ (inputMetric x + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hcond1 : evalExpr W envD (.var vValid) = some 1 := by simp [evalExpr, hvD_eq, hval, h1W]
    have hN_D : envD vN = n := by rw [hpresD vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hN_P]
    have hM_D : envD vM = m := by rw [hpresD vM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hM_P]
    have hK_D : envD vK = k := by rw [hpresD vK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hK_P]
    have hEp_D : envD vEpA = 0 := by rw [hpresD vEpA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hEp_P]
    have hCap_D : envD vCapA = 1 := by rw [hpresD vCapA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hCap_P]
    have hCom_D : envD vComA = 2 := by rw [hpresD vComA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hCom_P]
    have hEN_D : envD vEpsNum = epsNum := by rw [hpresD vEpsNum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hEN_P]
    have hED_D : envD vEpsDen = epsDen := by rw [hpresD vEpsDen (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hED_P]
    have hMv_D : envD vMval = M := hMval_D hval
    obtain ⟨eS, hScale, _, hU_S, hEps_S, hpresS⟩ := computeScaleStmt_exec (W := W) (M := M) (eN := epsNum) (eD := epsDen)
      (env := envD) (heap := hp3) h1W (by omega) (by omega) (by omega)
      (show max 1 M * epsDen < W by change U < W; omega)
      (show epsNum * max 1 M < W by change epsInt < W; omega) hMv_D hEN_D hED_D
    let eMV := eS.set vMaxV maxV
    have hMaxV_eq : n + 4 * m + 3 * k + 11 + (M + epsDen) = maxV := by dsimp only [maxV, pairMaxVal, M, epsDen, x]; omega
    have hSetMV : Exec [] W (.setVar vMaxV (.bin .add
        (.bin .add (.bin .add (.bin .add (.var vN) (.bin .mul (.lit 4) (.var vM)))
          (.bin .mul (.lit 3) (.var vK))) (.lit 11))
        (.bin .add (.var vMval) (.var vEpsDen)))) ⟨eS, hp3, [], []⟩ ⟨eMV, hp3, [], []⟩ 1 :=
      .setVar _ (by
        simp [evalExpr, evalBinOp, hpresS vN (by decide) (by decide) (by decide),
          hpresS vM (by decide) (by decide) (by decide), hpresS vK (by decide) (by decide) (by decide),
          hpresS vMval (by decide) (by decide) (by decide), hpresS vEpsDen (by decide) (by decide) (by decide),
          hN_D, hM_D, hK_D, hMv_D, hED_D, show n < W by omega, show m < W by omega, show k < W by omega,
          show 4 < W by omega, show 3 < W by omega, show 11 < W by omega, show M < W by omega,
          show epsDen < W by omega, show 4 * m < W by omega, show n + 4 * m < W by omega,
          show 3 * k < W by omega, show n + 4 * m + 3 * k < W by omega, show n + 4 * m + 3 * k + 11 < W by omega,
          show M + epsDen < W by omega, hMaxV_eq, show maxV < W by omega])
    -- `computeBitsStmt`
    set pExp := 4 * (U / epsInt + 1) * (Nat.clog 2 (m + 2) + 1)
    set Nv := 2 + k * n + k * m + U
    set Rv := 2 * max Nv pExp
    set clP := Nat.clog 2 pExp
    set sz := (k * n + k * m * (clP + 5) + m * (clP + 5) + 1) * pExp * 2
    set logS := Nat.clog 2 Rv + 1
    have hp_eq : (pairDataOf x).pExp = pExp := by rw [hd_eq]; rfl
    have hR_eq : PublicInput.R (pairInputOf x) = Rv := by change (pairDataOf x).R = Rv; rw [hd_eq]; rfl
    have hlog_eq : logScale (pairInputOf x) = logS := by unfold logScale; rw [hR_eq]
    have hsz_eq : PublicInput.size (pairInputOf x) = sz := by
      change ((pairDataOf x).k * (pairDataOf x).n +
        (pairDataOf x).k * (pairDataOf x).m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 (pairDataOf x).pExp + 4)) +
        (pairDataOf x).m * (1 + (Nat.clog 2 (pairDataOf x).pExp + 4)) + 1) * (pairDataOf x).pExp *
        (Nat.sqrt (1 / 1) + 1) = sz
      rw [hd_eq]; dsimp only [mkPairData, KCommodityPairData.pExp, sz, clP, pExp, U, epsInt, Meff, M, epsDen, epsNum]
      have hsq11 : Nat.sqrt (1 / 1) + 1 = 2 := by decide
      rw [hsq11]; ring
    have hr_eq : pairBitsOf bits x = bits.factor * sz * logS ^ bits.degree := by
      unfold pairBitsOf Budget.eval; rw [if_pos hval, hsz_eq, hlog_eq]
    have hq_le : U / epsInt ≤ inputMetric x + 2 := by
      dsimp only [U, epsInt]; rw [Nat.mul_comm epsNum, Nat.mul_div_mul_left _ _ (by omega : 0 < Meff)]
      exact (Nat.div_le_self _ _).trans (by omega)
    have hp_bound : pExp ≤ 16 * (inputMetric x + 2) ^ 2 := by
      have hcl : Nat.clog 2 (m + 2) ≤ m + 2 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
      calc 4 * (U / epsInt + 1) * (Nat.clog 2 (m + 2) + 1)
          ≤ 4 * (2 * (inputMetric x + 2)) * (2 * (inputMetric x + 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
        _ = 16 * (inputMetric x + 2) ^ 2 := by ring
    have hRv_bound : Rv ≤ 32 * (inputMetric x + 2) ^ 2 := by
      have hkn : k * n ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hkm : k * m ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hlin : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 2 := by
        have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 2 by decide)
        simpa only [pow_one] using this
      dsimp only [Rv, Nv]; omega
    have hsz_bound : sz ≤ 2048 * (inputMetric x + 2) ^ 6 := by
      have hclP : clP ≤ 16 * (inputMetric x + 2) ^ 2 :=
        ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le).trans hp_bound
      have h1p2 : 1 ≤ (inputMetric x + 2) ^ 2 := Nat.pow_pos (by omega)
      have hkn : k * n ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hkm : k * m ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hlin : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 2 := by
        have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 2 by decide)
        simpa only [pow_one] using this
      have hbr : k * n + k * m * (clP + 5) + m * (clP + 5) + 1 ≤ 64 * (inputMetric x + 2) ^ 4 := by
        have h1 : k * m * (clP + 5) ≤ (inputMetric x + 2) ^ 2 * (21 * (inputMetric x + 2) ^ 2) := Nat.mul_le_mul hkm (by omega)
        have h2 : m * (clP + 5) ≤ (inputMetric x + 2) ^ 2 * (21 * (inputMetric x + 2) ^ 2) := Nat.mul_le_mul (by omega) (by omega)
        have h3 : (inputMetric x + 2) ^ 2 ≤ (inputMetric x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        have h4 : (inputMetric x + 2) ^ 2 * (21 * (inputMetric x + 2) ^ 2) = 21 * (inputMetric x + 2) ^ 4 := by ring
        omega
      calc sz ≤ (64 * (inputMetric x + 2) ^ 4) * (16 * (inputMetric x + 2) ^ 2) * 2 :=
            Nat.mul_le_mul_right 2 (Nat.mul_le_mul hbr hp_bound)
        _ = 2048 * (inputMetric x + 2) ^ 6 := by ring
    have hB_ok : 2 * Rv + 4 * sz + 4 * logS ^ bits.degree + 4 * bits.factor +
        bits.factor * sz * logS ^ bits.degree + 20 < W := by
      rw [hW_def, hlog_eq, hr_eq]; omega
    obtain ⟨eB, kB, hBExec, hkB, hBitsB, hpresB⟩ :=
      computeBitsStmt_exec (env := eMV) (heap := hp3) bits false
        (by simp [eMV, hpresS vN (by decide) (by decide) (by decide), hN_D])
        (by simp [eMV, hpresS vM (by decide) (by decide) (by decide), hM_D])
        (by simp [eMV, hpresS vK (by decide) (by decide) (by decide), hK_D])
        (by simp [eMV, hU_S, U, Meff]) (by simp [eMV, hEps_S, epsInt, Meff]) hn1 hepsInt1 hepsInt_le hk1 hB_ok
    have hB_N : eB vN = n := by rw [hpresB vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vN (by decide) (by decide) (by decide), hN_D]
    have hB_M : eB vM = m := by rw [hpresB vM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vM (by decide) (by decide) (by decide), hM_D]
    have hB_K : eB vK = k := by rw [hpresB vK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vK (by decide) (by decide) (by decide), hK_D]
    have hB_U : eB vU = U := by rw [hpresB vU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hU_S, U, Meff]
    have hB_Eps : eB vEps = epsInt := by rw [hpresB vEps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hEps_S, epsInt, Meff]
    have hB_MV : eB vMaxV = maxV := by rw [hpresB vMaxV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV]
    have hB_Ep : eB vEpA = 0 := by rw [hpresB vEpA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vEpA (by decide) (by decide) (by decide), hEp_D]
    have hB_Cap : eB vCapA = 1 := by rw [hpresB vCapA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vCapA (by decide) (by decide) (by decide), hCap_D]
    have hB_Com : eB vComA = 2 := by rw [hpresB vComA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vComA (by decide) (by decide) (by decide), hCom_D]
    let rVal := pairBitsOf bits x
    have hrValW : rVal < W := by rw [hW_def]; omega
    have hBitsB' : eB vBits = rVal := by
      simp only [Bool.false_eq_true, ↓reduceIte] at hBitsB; rw [hBitsB]; exact hr_eq.symm
    let pref0 : List ℕ := [rVal, 4, 1, k, m, maxV, 11 + 4 * m + 5 * k, 4, 1, 5, n, m, k, U, epsInt]
    have w1 : Exec [] W (.writeOut (.var vBits)) ⟨eB, hp3, [], []⟩ ⟨eB, hp3, [], [rVal]⟩ 1 := .writeOut _ (by simp [evalExpr, hBitsB', hrValW])
    have w2 : Exec [] W (.writeOut (.lit 4)) ⟨eB, hp3, [], [rVal]⟩ ⟨eB, hp3, [], [rVal, 4]⟩ 1 := .writeOut _ (by simp [evalExpr, show 4 < W by omega])
    have w3 : Exec [] W (.writeOut (.lit 1)) ⟨eB, hp3, [], [rVal, 4]⟩ ⟨eB, hp3, [], [rVal, 4, 1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
    have w4 : Exec [] W (.writeOut (.var vK)) ⟨eB, hp3, [], [rVal, 4, 1]⟩ ⟨eB, hp3, [], [rVal, 4, 1, k]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_K, show k < W by omega])
    have w5 : Exec [] W (.writeOut (.var vM)) ⟨eB, hp3, [], [rVal, 4, 1, k]⟩ ⟨eB, hp3, [], [rVal, 4, 1, k, m]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_M, show m < W by omega])
    have w5' : Exec [] W (.writeOut (.var vMaxV)) ⟨eB, hp3, [], [rVal, 4, 1, k, m]⟩ ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hB_MV, show maxV < W by omega])
    have w6 : Exec [] W (.writeOut (.bin .add (.bin .add (.lit 11) (.bin .mul (.lit 4) (.var vM)))
        (.bin .mul (.lit 5) (.var vK))))
        ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV]⟩ ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 11 + 4 * m + 5 * k]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, evalBinOp, hB_M, hB_K, show 11 < W by omega, show 4 < W by omega,
        show 5 < W by omega, show m < W by omega, show k < W by omega, show 4 * m < W by omega,
        show 11 + 4 * m < W by omega, show 5 * k < W by omega, show 11 + 4 * m + 5 * k < W by omega])
    have w7 : Exec [] W (.writeOut (.lit 4)) ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 11 + 4 * m + 5 * k]⟩
        ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 11 + 4 * m + 5 * k, 4]⟩ 1 := .writeOut _ (by simp [evalExpr, show 4 < W by omega])
    have w8 : Exec [] W (.writeOut (.lit 1)) ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 11 + 4 * m + 5 * k, 4]⟩
        ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 11 + 4 * m + 5 * k, 4, 1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
    have w9 : Exec [] W (.writeOut (.lit 5)) ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 11 + 4 * m + 5 * k, 4, 1]⟩
        ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 11 + 4 * m + 5 * k, 4, 1, 5]⟩ 1 := .writeOut _ (by simp [evalExpr, show 5 < W by omega])
    have w10 : Exec [] W (.writeOut (.var vN)) ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 11 + 4 * m + 5 * k, 4, 1, 5]⟩
        ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 11 + 4 * m + 5 * k, 4, 1, 5, n]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_N, show n < W by omega])
    have w11 : Exec [] W (.writeOut (.var vM)) ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 11 + 4 * m + 5 * k, 4, 1, 5, n]⟩
        ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 11 + 4 * m + 5 * k, 4, 1, 5, n, m]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_M, show m < W by omega])
    have w12 : Exec [] W (.writeOut (.var vK)) ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 11 + 4 * m + 5 * k, 4, 1, 5, n, m]⟩
        ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 11 + 4 * m + 5 * k, 4, 1, 5, n, m, k]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_K, show k < W by omega])
    have w13 : Exec [] W (.writeOut (.var vU)) ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 11 + 4 * m + 5 * k, 4, 1, 5, n, m, k]⟩
        ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 11 + 4 * m + 5 * k, 4, 1, 5, n, m, k, U]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_U, show U < W by omega])
    have w14 : Exec [] W (.writeOut (.var vEps)) ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 11 + 4 * m + 5 * k, 4, 1, 5, n, m, k, U]⟩
        ⟨eB, hp3, [], pref0⟩ 1 := .writeOut _ (by simp [evalExpr, hB_Eps, show epsInt < W by omega])
    -- Edge section with scaled capacities `capFn e * U`
    let tailFn : Fin m → ℕ := fun e => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1.val
    let headFn : Fin m → ℕ := fun e => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2.val
    let capFn : Fin m → ℕ := fun e => cap ⟨e, hE ▸ Set.mem_univ e⟩
    have hep_eq : epFlat = (List.ofFn fun e : Fin m => [tailFn e, headFn e]).flatten := by
      dsimp only [epFlat]; rw [hsortE, List.map_map]; congr 1
      apply List.ext_getElem (by simp); intro i hi _; simp [tailFn, headFn]
    have hcap_eq : capList = List.ofFn capFn := by
      dsimp only [capList]; rw [hsortE, List.map_map]
      apply List.ext_getElem (by simp); intro i hi _; simp [capFn]
    have hcapU : ∀ v ∈ capList, v < W ∧ v * U < W := fun v hv => by
      have hvL := hmem v (by simp [hv])
      have hmul : v * U ≤ (inputMetric x + 2) ^ 3 := by
        calc v * U ≤ (inputMetric x + 2) * (inputMetric x + 2) ^ 2 := Nat.mul_le_mul (by omega) hU_le
          _ = (inputMetric x + 2) ^ 3 := by ring
      exact ⟨by omega, by omega⟩
    obtain ⟨eE, kE, hEdge, hkE, hpresE⟩ := emitEdgeSectionStmt_exec (W := W) (m := m) (U := U) (epF := epFlat)
      (capL := capList) (heap := hp3) (pref := pref0) (by omega) (by omega) hep_eq hcap_eq
      (fun v hv => by have := hmem v (by simp [hv]); omega) hcapU (by simp [hp3]) (by simp [hp3])
      hB_M hB_Ep hB_Cap hB_U
    have hE_K : eE vK = k := by rw [hpresE vK (by decide) (by decide) (by decide) (by decide) (by decide), hB_K]
    have hE_U : eE vU = U := by rw [hpresE vU (by decide) (by decide) (by decide) (by decide) (by decide), hB_U]
    have hE_Com : eE vComA = 2 := by rw [hpresE vComA (by decide) (by decide) (by decide) (by decide) (by decide), hB_Com]
    let pref1 := pref0 ++ [m] ++ (List.ofFn fun e : Fin m => [3, tailFn e, headFn e, capFn e * U]).flatten
    -- Pairs section
    let pairRows := List.ofFn fun i : Fin k => [2, (comm i).1, (comm i).2.1]
    have hPairLoop : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
        i ≤ k → ev vK = k → ev vComA = 2 → ev vIdx = i →
        ∃ ev' steps,
          Exec [] W (.whileLoop (.bin .less (.var vIdx) (.var vK))
            (.seq (.setVar vPos (.bin .mul (.lit 3) (.var vIdx)))
              (.seq (.load vA (.var vComA) (.var vPos))
                (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                  (.seq (.load vB (.var vComA) (.var vPos))
                    (.seq (.writeOut (.lit 2))
                      (.seq (.writeOut (.var vA))
                        (.seq (.writeOut (.var vB))
                          (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))))
            ⟨ev, hp3, [], out⟩ ⟨ev', hp3, [], out ++ (pairRows.drop i).flatten⟩ steps ∧
          steps = 9 * (k - i) + 1 ∧
          (∀ z, z ≠ vIdx → z ≠ vPos → z ≠ vA → z ≠ vB → ev' z = ev z) := by
      intro i
      induction hrem : k - i generalizing i with
      | zero =>
        intro ev out hi hKe _ hie
        have hi' : i = k := by omega
        have hd : pairRows.drop i = [] := List.drop_eq_nil_iff.mpr (by simp [pairRows, hi'])
        rw [hd, List.flatten_nil, List.append_nil]
        refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hKe, hie, hi', show k < W by omega, h1W]),
          by simp, fun _ _ _ _ _ => rfl⟩
      | succ d ih =>
        intro ev out hi hKe hCoA hie
        have hi_lt : i < k := by omega
        have hc : evalExpr W ev (.bin .less (.var vIdx) (.var vK)) = some 1 := by
          simp [evalExpr, evalBinOp, hKe, hie, show i < W by omega, show k < W by omega, h1W, hi_lt]
        have hg := flat3_ofFn_getElem comm i hi_lt
        let a := (comm ⟨i, hi_lt⟩).1; let b := (comm ⟨i, hi_lt⟩).2.1
        have haW : a < W := by
          have hm : a ∈ commFlat := by dsimp only [a, commFlat]; rw [← hg.2.1]; exact List.getElem_mem _
          have := hmem a (by simp [hm]); omega
        have hbW : b < W := by
          have hm : b ∈ commFlat := by dsimp only [b, commFlat]; rw [← hg.2.2.1]; exact List.getElem_mem _
          have := hmem b (by simp [hm]); omega
        let e1 := ev.set vPos (3 * i); let e2 := e1.set vA a; let e3 := e2.set vPos (3 * i + 1)
        let e4 := e3.set vB b; let e5 := e4.set vIdx (i + 1)
        have t1 : Exec [] W (.setVar vPos (.bin .mul (.lit 3) (.var vIdx))) ⟨ev, hp3, [], out⟩ ⟨e1, hp3, [], out⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hie, show 3 < W by omega, show i < W by omega, show 3 * i < W by omega])
        have t2 : Exec [] W (.load vA (.var vComA) (.var vPos)) ⟨e1, hp3, [], out⟩ ⟨e2, hp3, [], out⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := vA) (blkE := .var vComA) (idxE := .var vPos)
            (b := 2) (idx := 3 * i) (a := commFlat.toArray) ⟨e1, hp3, [], out⟩
            (by simp [evalExpr, e1, hCoA, show 2 < W by omega]) (by simp [evalExpr, e1, show 3 * i < W by omega])
            (by simp [hp3]) (by simpa [hcommLen] using show 3 * i < 3 * k by omega)
            (by simp only [List.getElem_toArray, commFlat]; rw [hg.2.1]; exact haW)
          simpa [e2, commFlat, hg.2.1] using h
        have t3 : Exec [] W (.setVar vPos (.bin .add (.var vPos) (.lit 1))) ⟨e2, hp3, [], out⟩ ⟨e3, hp3, [], out⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, e2, e1, show 3 * i < W by omega, h1W, show 3 * i + 1 < W by omega])
        have t4 : Exec [] W (.load vB (.var vComA) (.var vPos)) ⟨e3, hp3, [], out⟩ ⟨e4, hp3, [], out⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := vB) (blkE := .var vComA) (idxE := .var vPos)
            (b := 2) (idx := 3 * i + 1) (a := commFlat.toArray) ⟨e3, hp3, [], out⟩
            (by simp [evalExpr, e3, e2, e1, hCoA, show 2 < W by omega]) (by simp [evalExpr, e3, show 3 * i + 1 < W by omega])
            (by simp [hp3]) (by simpa [hcommLen] using show 3 * i + 1 < 3 * k by omega)
            (by simp only [List.getElem_toArray, commFlat]; rw [hg.2.2.1]; exact hbW)
          simpa [e4, commFlat, hg.2.2.1] using h
        have t5 : Exec [] W (.writeOut (.lit 2)) ⟨e4, hp3, [], out⟩ ⟨e4, hp3, [], out ++ [2]⟩ 1 :=
          .writeOut _ (by simp [evalExpr, show 2 < W by omega])
        have t6 : Exec [] W (.writeOut (.var vA)) ⟨e4, hp3, [], out ++ [2]⟩ ⟨e4, hp3, [], out ++ [2, a]⟩ 1 := by
          have h := Exec.writeOut (procs := []) (W := W) (valE := .var vA) (v := a) ⟨e4, hp3, [], out ++ [2]⟩ (by simp [evalExpr, e4, e3, e2, haW])
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
        have t7 : Exec [] W (.writeOut (.var vB)) ⟨e4, hp3, [], out ++ [2, a]⟩ ⟨e4, hp3, [], out ++ [2, a, b]⟩ 1 := by
          have h := Exec.writeOut (procs := []) (W := W) (valE := .var vB) (v := b) ⟨e4, hp3, [], out ++ [2, a]⟩ (by simp [evalExpr, e4, hbW])
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
        have t8 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
            ⟨e4, hp3, [], out ++ [2, a, b]⟩ ⟨e5, hp3, [], out ++ [2, a, b]⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, e4, e3, e2, e1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
        obtain ⟨ev', k', hrec, hk', hpres'⟩ := ih (i + 1) (by omega) e5 (out ++ [2, a, b]) (by omega)
          (by simp [e5, e4, e3, e2, e1, hKe]) (by simp [e5, e4, e3, e2, e1, hCoA]) (by simp [e5])
        have hout : out ++ [2, a, b] ++ (pairRows.drop (i + 1)).flatten = out ++ (pairRows.drop i).flatten := by
          have hdr := List.drop_eq_getElem_cons (l := pairRows) (i := i) (by simp [pairRows]; omega)
          rw [hdr, List.flatten_cons]; simp [pairRows, a, b, List.append_assoc]
        rw [hout] at hrec
        refine ⟨ev', _, .whileTrue hc (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 (.seq t6 (.seq t7 t8))))))) hrec,
          by omega, fun z h1' h2' h3' h4' => by
            rw [hpres' z h1' h2' h3' h4']; simp [e5, e4, e3, e2, e1, Env.set_ne _ _ h1', Env.set_ne _ _ h2',
              Env.set_ne _ _ h3', Env.set_ne _ _ h4']⟩
    have wK1 : Exec [] W (.writeOut (.var vK)) ⟨eE, hp3, [], pref1⟩ ⟨eE, hp3, [], pref1 ++ [k]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hE_K, show k < W by omega])
    have sIdx1 : Exec [] W (.setVar vIdx (.lit 0)) ⟨eE, hp3, [], pref1 ++ [k]⟩ ⟨eE.set vIdx 0, hp3, [], pref1 ++ [k]⟩ 1 :=
      .setVar _ (by simp [evalExpr, show 0 < W by omega])
    obtain ⟨eP1, kP1, hPL, hkP1, hpresP1⟩ := hPairLoop 0 (eE.set vIdx 0) (pref1 ++ [k]) (Nat.zero_le _)
      (by simp [hE_K]) (by simp [hE_Com]) (by simp)
    simp only [List.drop_zero, Nat.sub_zero] at hPL hkP1
    have hP1_K : eP1 vK = k := by rw [hpresP1 vK (by decide) (by decide) (by decide) (by decide)]; simp [hE_K]
    have hP1_U : eP1 vU = U := by rw [hpresP1 vU (by decide) (by decide) (by decide) (by decide)]; simp [hE_U]
    have hP1_Com : eP1 vComA = 2 := by rw [hpresP1 vComA (by decide) (by decide) (by decide) (by decide)]; simp [hE_Com]
    let pref2 := pref1 ++ [k] ++ pairRows.flatten
    -- Demands section with scaled demands `(comm i).2.2 * U`
    let demRows := List.ofFn fun i : Fin k => [1, (comm i).2.2 * U]
    have hDemLoop : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
        i ≤ k → ev vK = k → ev vU = U → ev vComA = 2 → ev vIdx = i →
        ∃ ev' steps,
          Exec [] W (.whileLoop (.bin .less (.var vIdx) (.var vK))
            (.seq (.setVar vPos (.bin .add (.bin .mul (.lit 3) (.var vIdx)) (.lit 2)))
              (.seq (.load vC (.var vComA) (.var vPos))
                (.seq (.writeOut (.lit 1))
                  (.seq (.writeOut (.bin .mul (.var vC) (.var vU)))
                    (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))))))))
            ⟨ev, hp3, [], out⟩ ⟨ev', hp3, [], out ++ (demRows.drop i).flatten⟩ steps ∧
          steps = 6 * (k - i) + 1 := by
      intro i
      induction hrem : k - i generalizing i with
      | zero =>
        intro ev out hi hKe _ _ hie
        have hi' : i = k := by omega
        have hd : demRows.drop i = [] := List.drop_eq_nil_iff.mpr (by simp [demRows, hi'])
        rw [hd, List.flatten_nil, List.append_nil]
        exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hKe, hie, hi', show k < W by omega, h1W]), by simp⟩
      | succ d ih =>
        intro ev out hi hKe hUe hCoA hie
        have hi_lt : i < k := by omega
        have hc : evalExpr W ev (.bin .less (.var vIdx) (.var vK)) = some 1 := by
          simp [evalExpr, evalBinOp, hKe, hie, show i < W by omega, show k < W by omega, h1W, hi_lt]
        have hg := flat3_ofFn_getElem comm i hi_lt
        let c := (comm ⟨i, hi_lt⟩).2.2
        have hcL : c ≤ inputMetric x := by
          have hm : c ∈ commFlat := by dsimp only [c, commFlat]; rw [← hg.2.2.2]; exact List.getElem_mem _
          exact hmem c (by simp [hm])
        have hcW : c < W := by omega
        have hcUW : c * U < W := by
          have hmul : c * U ≤ (inputMetric x + 2) ^ 3 := by
            calc c * U ≤ (inputMetric x + 2) * (inputMetric x + 2) ^ 2 := Nat.mul_le_mul (by omega) hU_le
              _ = (inputMetric x + 2) ^ 3 := by ring
          omega
        let e1 := ev.set vPos (3 * i + 2); let e2 := e1.set vC c; let e3 := e2.set vIdx (i + 1)
        have t1 : Exec [] W (.setVar vPos (.bin .add (.bin .mul (.lit 3) (.var vIdx)) (.lit 2)))
            ⟨ev, hp3, [], out⟩ ⟨e1, hp3, [], out⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hie, show 3 < W by omega, show 2 < W by omega,
            show i < W by omega, show 3 * i < W by omega, show 3 * i + 2 < W by omega])
        have t2 : Exec [] W (.load vC (.var vComA) (.var vPos)) ⟨e1, hp3, [], out⟩ ⟨e2, hp3, [], out⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := vC) (blkE := .var vComA) (idxE := .var vPos)
            (b := 2) (idx := 3 * i + 2) (a := commFlat.toArray) ⟨e1, hp3, [], out⟩
            (by simp [evalExpr, e1, hCoA, show 2 < W by omega]) (by simp [evalExpr, e1, show 3 * i + 2 < W by omega])
            (by simp [hp3]) (by simpa [hcommLen] using show 3 * i + 2 < 3 * k by omega)
            (by simp only [List.getElem_toArray, commFlat]; rw [hg.2.2.2]; exact hcW)
          simpa [e2, commFlat, hg.2.2.2] using h
        have t3 : Exec [] W (.writeOut (.lit 1)) ⟨e2, hp3, [], out⟩ ⟨e2, hp3, [], out ++ [1]⟩ 1 :=
          .writeOut _ (by simp [evalExpr, h1W])
        have t4 : Exec [] W (.writeOut (.bin .mul (.var vC) (.var vU))) ⟨e2, hp3, [], out ++ [1]⟩
            ⟨e2, hp3, [], out ++ [1, c * U]⟩ 1 := by
          have h := Exec.writeOut (procs := []) (W := W) (valE := .bin .mul (.var vC) (.var vU)) (v := c * U)
            ⟨e2, hp3, [], out ++ [1]⟩ (by simp [evalExpr, evalBinOp, e2, e1, hUe, hcW, show U < W by omega, hcUW])
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
        have t5 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
            ⟨e2, hp3, [], out ++ [1, c * U]⟩ ⟨e3, hp3, [], out ++ [1, c * U]⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, e2, e1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
        obtain ⟨ev', k', hrec, hk'⟩ := ih (i + 1) (by omega) e3 (out ++ [1, c * U]) (by omega)
          (by simp [e3, e2, e1, hKe]) (by simp [e3, e2, e1, hUe]) (by simp [e3, e2, e1, hCoA]) (by simp [e3])
        have hout : out ++ [1, c * U] ++ (demRows.drop (i + 1)).flatten = out ++ (demRows.drop i).flatten := by
          have hdr := List.drop_eq_getElem_cons (l := demRows) (i := i) (by simp [demRows]; omega)
          rw [hdr, List.flatten_cons]; simp [demRows, c, List.append_assoc]
        rw [hout] at hrec
        exact ⟨ev', _, .whileTrue hc (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 t5)))) hrec, by omega⟩
    have wK2 : Exec [] W (.writeOut (.var vK)) ⟨eP1, hp3, [], pref2⟩ ⟨eP1, hp3, [], pref2 ++ [k]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hP1_K, show k < W by omega])
    have sIdx2 : Exec [] W (.setVar vIdx (.lit 0)) ⟨eP1, hp3, [], pref2 ++ [k]⟩ ⟨eP1.set vIdx 0, hp3, [], pref2 ++ [k]⟩ 1 :=
      .setVar _ (by simp [evalExpr, show 0 < W by omega])
    obtain ⟨eEnd, kD2, hDL, hkD2⟩ := hDemLoop 0 (eP1.set vIdx 0) (pref2 ++ [k]) (Nat.zero_le _)
      (by simp [hP1_K]) (by simp [hP1_U]) (by simp [hP1_Com]) (by simp)
    simp only [List.drop_zero, Nat.sub_zero] at hDL hkD2
    have hEmit : Exec [] W (emitPairValidStmt bits) ⟨envD, hp3, [], []⟩
        ⟨eEnd, hp3, [], pref2 ++ [k] ++ demRows.flatten⟩
        (4 + (1 + (kB + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
          (kE + (1 + (1 + (kP1 + (1 + (1 + kD2)))))))))))))))))))))))) :=
      .seq hScale (.seq hSetMV (.seq hBExec (.seq w1 (.seq w2 (.seq w3 (.seq w4 (.seq w5 (.seq w5' (.seq w6
        (.seq w7 (.seq w8 (.seq w9 (.seq w10 (.seq w11 (.seq w12 (.seq w13 (.seq w14 (.seq hEdge
          (.seq wK1 (.seq sIdx1 (.seq hPL (.seq wK2 (.seq sIdx2 hDL)))))))))))))))))))))))
    have hout : pref2 ++ [k] ++ demRows.flatten =
        Code.encode (Value := ℕ) (pairBitsOf bits x, (pairMetaOf x, pairInnerInOf x)) := by
      change _ = [pairBitsOf bits x] ++ (Code.encode (Value := ℕ) (pairMetaOf x) ++ Code.encode (Value := ℕ) (pairInnerInOf x))
      have hm1 : pairMetaOf x = [1, k, m, maxV] := by unfold pairMetaOf; rw [if_pos hval]
      rw [hm1, code_list_nat, code_list_nat]
      unfold pairInnerInOf; rw [code_pairSections_length, code_pairSections, hd_eq]
      simp [pref2, pref1, pref0, pairRows, demRows, tailFn, headFn, capFn, mkPairData, rVal,
        U, epsInt, Meff, M, epsDen, epsNum, List.append_assoc]
    rw [hout] at hEmit
    have hkB_b : kB ≤ 24 * (if pairBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 2 * bits.degree + 160 := by
      by_cases hbf : bits.factor = 0
      · rw [if_pos hbf] at hkB; omega
      · rw [if_neg hbf] at hkB
        have hsz_pos : 0 < sz := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _)
          (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _))) (by decide)
        have hlog_pos : 0 < logS ^ bits.degree := Nat.pow_pos (by dsimp only [logS]; omega)
        have hr_ne : pairBitsOf bits x ≠ 0 := by rw [hr_eq]; exact Nat.mul_ne_zero (Nat.mul_ne_zero hbf hsz_pos.ne') hlog_pos.ne'
        rw [if_neg hr_ne]
        simp only [Bool.false_eq_true, ↓reduceIte] at hkB
        have hc1 : Nat.clog 2 (m + 2) ≤ 2 * TDMachine.logInputSize x + 10 :=
          clog_le_logInput x (by
            have h1 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 2 := by
              have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 2 by decide)
              simpa only [pow_one] using this
            omega)
        have hc2 : Nat.clog 2 pExp ≤ 2 * TDMachine.logInputSize x + 10 := clog_le_logInput x (by omega)
        have hc3 : Nat.clog 2 Rv ≤ 2 * TDMachine.logInputSize x + 10 := clog_le_logInput x (by omega)
        dsimp only [pExp, Rv, Nv] at hc2 hc3
        omega
    refine ⟨_, _, .seq hParse (.seq hSetV (.seq hValExec (.ifTrue hcond1 (by decide) hEmit))), ?_, rfl, rfl⟩
    have hmul : (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if pairBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) ≥
        80 * ((Code.encode (Value := ℕ) x).length +
          (if pairBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) + 10 * bits.degree := by
      have h1 : 1 ≤ (Code.encode (Value := ℕ) x).length +
          (if pairBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1 := by omega
      have h2 := Nat.mul_le_mul_left (10 * bits.degree) h1
      have hdist : (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
          (if pairBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) =
          80 * ((Code.encode (Value := ℕ) x).length +
            (if pairBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) +
          10 * bits.degree * ((Code.encode (Value := ℕ) x).length +
            (if pairBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) := by ring
      omega
    clear * - hkP hkD hkB_b hkE hkP1 hkD2 hlen_x hmul heL heC
    omega
  · have hcond0 : evalExpr W envD (.var vValid) = some 0 := by simp [evalExpr, hvD_eq, hval, show 0 < W by omega]
    have hinv : Exec [] W emitPairInvalidStmt ⟨envD, hp3, [], []⟩
        ⟨envD, hp3, [], [0, 4, 0, 0, 0, 0, 16, 4, 1, 5, 2, 0, 1, 1, 1, 0, 1, 2, 0, 1, 1, 1, 1]⟩ 23 :=
      emitPairInvalidStmt_exec (by omega)
    have hout : [0, 4, 0, 0, 0, 0, 16, 4, 1, 5, 2, 0, 1, 1, 1, 0, 1, 2, 0, 1, 1, 1, 1] =
        Code.encode (Value := ℕ) (pairBitsOf bits x, (pairMetaOf x, pairInnerInOf x)) := by
      change _ = [pairBitsOf bits x] ++ (Code.encode (Value := ℕ) (pairMetaOf x) ++ Code.encode (Value := ℕ) (pairInnerInOf x))
      have hb0 : pairBitsOf bits x = 0 := by unfold pairBitsOf; rw [if_neg hval]
      have hm0 : pairMetaOf x = [0, 0, 0, 0] := by unfold pairMetaOf; rw [if_neg hval]
      have hd0 : pairDataOf x = KCommodityPairData.emptyData := by unfold pairDataOf; rw [dif_neg hval]
      rw [hb0, hm0, code_list_nat, code_list_nat]
      unfold pairInnerInOf; rw [hd0, code_pairSections_length, code_pairSections]
      simp [KCommodityPairData.emptyData]
    rw [hout] at hinv
    refine ⟨_, _, .seq hParse (.seq hSetV (.seq hValExec (.ifFalse hcond0 hinv))), ?_, rfl, rfl⟩
    have hmul : (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if pairBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) ≥
        80 * ((Code.encode (Value := ℕ) x).length + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega

/-! ## 4. `preMultiProg_exec` -/

set_option maxHeartbeats 4800000 in
theorem preMultiProg_exec (bits : Budget) (x : MultiflowInput) :
    ∃ st steps,
      Exec (preMultiProg bits).procs (WPreMulti bits x) (preMultiProg bits).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st steps ∧
      steps ≤ (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if multiBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (multiBitsOf bits x, (multiMetaOf x, multiInnerInOf x)) := by
  classical
  rcases x with ⟨n, m, k, G, cap, pairs, eps⟩
  set x : MultiflowInput := ⟨n, m, k, G, cap, pairs, eps⟩
  set W := WPreMulti bits x
  have hW_def : W = multiBitsOf bits x + 65536 * (inputMetric x + 2) ^ 6 +
      4 * (logScale (multiInputOf x)) ^ bits.degree + 4 * bits.factor + 64 := rfl
  have h1W : 1 < W := by omega
  have hmet_len : (Code.encode (Value := ℕ) x).length ≤ inputMetric x := length_le_inputMetric x
  have hval_le : ∀ v ∈ Code.encode (Value := ℕ) x, v ≤ inputMetric x := fun v hv => le_inputMetric x hv
  have hpow6 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 6 := by
    have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 6 by decide)
    simpa only [pow_one] using this
  let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
  let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
  let eCard := G.edgeSet.toFinite.toFinset.card
  let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
  let pairFlat := (List.ofFn fun i : Fin k => [(pairs i).1, (pairs i).2]).flatten
  let epsSgn := if eps.num < 0 then 1 else 0
  let epsNum := eps.num.natAbs
  let epsDen := eps.den
  have hcode : Code.encode (Value := ℕ) x =
      [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: pairFlat) ++ [epsSgn, epsNum, epsDen] := code_multiInput x
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = eCard := by
    rw [Finset.length_sort]; dsimp only [eCard]
    refine Finset.card_bij (fun e _ => e.1) (fun e _ => (Set.Finite.mem_toFinset _).mpr e.2)
      (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (Set.Finite.mem_toFinset _).mp he⟩, by simp, rfl⟩)
  have hepLen : epFlat.length = 2 * eCard := by
    dsimp only [epFlat]; rw [List.length_flatten, List.map_map]
    have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
        (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) = List.replicate eCard 2 := by
      apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hcardSub]); intro i _ _; simp
    rw [hc, List.sum_replicate, smul_eq_mul]; omega
  have hcapLen : capList.length = eCard := by dsimp only [capList]; rw [List.length_map, hcardSub]
  have hpairLen : pairFlat.length = 2 * k := flat2_ofFn_len k pairs
  have hlen_x : (Code.encode (Value := ℕ) x).length =
      vList.length + eList.length + 3 * eCard + 2 * k + 11 := by
    rw [hcode]; simp [hepLen, hcapLen, hpairLen]; omega
  have hmem : ∀ w, w ∈ [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: pairFlat) ++ [epsSgn, epsNum, epsDen] → w ≤ inputMetric x :=
    fun w hw => hval_le w (hcode ▸ hw)
  have hn_le := hmem n (by simp); have hm_le := hmem m (by simp); have hk_le := hmem k (by simp)
  have hES_le := hmem epsSgn (by simp); have hEN_le := hmem epsNum (by simp); have hED_le := hmem epsDen (by simp)
  -- Step 1: parse stream into `hp3`
  let hp3 : FullHeap := [epFlat.toArray, capList.toArray, pairFlat.toArray]
  have hparse : ∃ envP kP,
      Exec [] W parseMultiStmt ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ ⟨envP, hp3, [], []⟩ kP ∧
      kP ≤ 5 * (Code.encode (Value := ℕ) x).length + 30 ∧
      envP vN = n ∧ envP vM = m ∧ envP vK = k ∧ envP vVCnt = vList.length ∧ envP vECnt = eList.length ∧
      envP vEpA = 0 ∧ envP vCapA = 1 ∧ envP vComA = 2 ∧
      envP vEpsSgn = epsSgn ∧ envP vEpsNum = epsNum ∧ envP vEpsDen = epsDen := by
    let r1 := m :: k :: (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: pairFlat) ++ [epsSgn, epsNum, epsDen]
    let r2 := k :: (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: pairFlat) ++ [epsSgn, epsNum, epsDen]
    let r3 := (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: pairFlat) ++ [epsSgn, epsNum, epsDen]
    let r4 := vList ++ ((eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: pairFlat) ++ [epsSgn, epsNum, epsDen])
    let r5 := (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: pairFlat) ++ [epsSgn, epsNum, epsDen]
    let r6 := eList ++ ((eCard :: epFlat) ++ (eCard :: capList) ++ (k :: pairFlat) ++ [epsSgn, epsNum, epsDen])
    let r7 := (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: pairFlat) ++ [epsSgn, epsNum, epsDen]
    let r8 := epFlat ++ ((eCard :: capList) ++ (k :: pairFlat) ++ [epsSgn, epsNum, epsDen])
    let r9 := (eCard :: capList) ++ (k :: pairFlat) ++ [epsSgn, epsNum, epsDen]
    let r10 := capList ++ ((k :: pairFlat) ++ [epsSgn, epsNum, epsDen])
    let r11 := (k :: pairFlat) ++ [epsSgn, epsNum, epsDen]
    let r12 := pairFlat ++ [epsSgn, epsNum, epsDen]
    let p1 := Env.empty.set vN n; let p2 := p1.set vM m; let p3 := p2.set vK k; let p4 := p3.set vVCnt vList.length
    have a1 : Exec [] W (.readIn vN) ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ ⟨p1, [], r1, []⟩ 1 :=
      .readIn _ (by rw [hcode]; simp [r1]) (by omega)
    have a2 : Exec [] W (.readIn vM) ⟨p1, [], r1, []⟩ ⟨p2, [], r2, []⟩ 1 := .readIn _ rfl (by omega)
    have a3 : Exec [] W (.readIn vK) ⟨p2, [], r2, []⟩ ⟨p3, [], r3, []⟩ 1 := .readIn _ rfl (by omega)
    have a4 : Exec [] W (.readIn vVCnt) ⟨p3, [], r3, []⟩ ⟨p4, [], r4, []⟩ 1 := .readIn _ (by simp [r3, r4]) (by omega)
    obtain ⟨p5, k5, a5, hk5, hp5⟩ := skipN_exec (procs := []) (W := W) (cntV := vVCnt) (idxV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (xs := vList) (rest := r5) (st := ⟨p4, [], r4, []⟩) h1W (by simp [p4])
      (by omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
    let p6 := p5.set vECnt eList.length
    have a6 : Exec [] W (.readIn vECnt) ⟨p5, [], r5, []⟩ ⟨p6, [], r6, []⟩ 1 := .readIn _ (by simp [r5, r6]) (by omega)
    obtain ⟨p7, k7, a7, hk7, hp7⟩ := skipN_exec (procs := []) (W := W) (cntV := vECnt) (idxV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (xs := eList) (rest := r7) (st := ⟨p6, [], r6, []⟩) h1W (by simp [p6])
      (by omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
    let p8 := p7.set vLen eCard; let p9 := p8.set vLen2 (eCard + eCard)
    have a8 : Exec [] W (.readIn vLen) ⟨p7, [], r7, []⟩ ⟨p8, [], r8, []⟩ 1 := .readIn _ (by simp [r7, r8]) (by omega)
    have a9 : Exec [] W (.setVar vLen2 (.bin .add (.var vLen) (.var vLen))) ⟨p8, [], r8, []⟩ ⟨p9, [], r8, []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, p8, show eCard < W by omega, show eCard + eCard < W by omega])
    obtain ⟨p10, k10, a10, hk10, hEp10, hp10⟩ := readArray_exec (procs := []) (W := W)
      (arrV := vEpA) (lenV := vLen2) (idxV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (xs := epFlat) (rest := r9) (st := ⟨p9, [], r8, []⟩) h1W (by simp [p9, hepLen]; omega)
      (by omega) (by simp; omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
    let p11 := p10.set vLen eCard
    have a11 : Exec [] W (.readIn vLen) ⟨p10, [epFlat.toArray], r9, []⟩ ⟨p11, [epFlat.toArray], r10, []⟩ 1 :=
      .readIn _ (by simp [r9, r10]) (by omega)
    obtain ⟨p12, k12, a12, hk12, hCap12, hp12⟩ := readArray_exec (procs := []) (W := W)
      (arrV := vCapA) (lenV := vLen) (idxV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (xs := capList) (rest := r11) (st := ⟨p11, [epFlat.toArray], r10, []⟩) h1W (by simp [p11, hcapLen])
      (by omega) (by simp; omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
    let p13 := p12.set vLen k; let p14 := p13.set vLen2 (k + k)
    have a13 : Exec [] W (.readIn vLen) ⟨p12, [epFlat.toArray, capList.toArray], r11, []⟩
        ⟨p13, [epFlat.toArray, capList.toArray], r12, []⟩ 1 := .readIn _ (by simp [r11, r12]) (by omega)
    have a14 : Exec [] W (.setVar vLen2 (.bin .add (.var vLen) (.var vLen)))
        ⟨p13, [epFlat.toArray, capList.toArray], r12, []⟩ ⟨p14, [epFlat.toArray, capList.toArray], r12, []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, p13, show k < W by omega, show k + k < W by omega])
    obtain ⟨p15, k15, a15, hk15, hCom15, hp15⟩ := readArray_exec (procs := []) (W := W)
      (arrV := vComA) (lenV := vLen2) (idxV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (xs := pairFlat) (rest := [epsSgn, epsNum, epsDen]) (st := ⟨p14, [epFlat.toArray, capList.toArray], r12, []⟩)
      h1W (by simp [p14, hpairLen]; omega) (by omega) (by simp; omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
    let p16 := p15.set vEpsSgn epsSgn; let p17 := p16.set vEpsNum epsNum; let p18 := p17.set vEpsDen epsDen
    have a16 : Exec [] W (.readIn vEpsSgn) ⟨p15, hp3, [epsSgn, epsNum, epsDen], []⟩ ⟨p16, hp3, [epsNum, epsDen], []⟩ 1 := .readIn _ rfl (by omega)
    have a17 : Exec [] W (.readIn vEpsNum) ⟨p16, hp3, [epsNum, epsDen], []⟩ ⟨p17, hp3, [epsDen], []⟩ 1 := .readIn _ rfl (by omega)
    have a18 : Exec [] W (.readIn vEpsDen) ⟨p17, hp3, [epsDen], []⟩ ⟨p18, hp3, [], []⟩ 1 := .readIn _ rfl (by omega)
    have hpre15 : ∀ z, z ≠ vLen → z ≠ vLen2 → z ≠ vEpA → z ≠ vCapA → z ≠ vComA → z ≠ vIdx → z ≠ vTmp →
        z ≠ vECnt → z ≠ vEpsSgn → z ≠ vEpsNum → z ≠ vEpsDen → p18 z = p4 z :=
      fun z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => by
        simp only [p18, p17, p16, Env.set_ne _ _ h11, Env.set_ne _ _ h10, Env.set_ne _ _ h9]
        rw [hp15 z h5 h6 h7]; simp only [p14, p13, Env.set_ne _ _ h2, Env.set_ne _ _ h1]
        rw [hp12 z h4 h6 h7]; simp only [p11, Env.set_ne _ _ h1]
        rw [hp10 z h3 h6 h7]; simp only [p9, p8, Env.set_ne _ _ h2, Env.set_ne _ _ h1]
        rw [hp7 z h6 h7]; simp only [p6, Env.set_ne _ _ h8]; exact hp5 z h6 h7
    refine ⟨p18, _, .seq a1 (.seq a2 (.seq a3 (.seq a4 (.seq a5 (.seq a6 (.seq a7 (.seq a8 (.seq a9
      (.seq a10 (.seq a11 (.seq a12 (.seq a13 (.seq a14 (.seq a15 (.seq a16 (.seq a17 a18)))))))))))))))),
      by omega,
      by rw [hpre15 vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [p4, p3, p2, p1],
      by rw [hpre15 vM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [p4, p3, p2],
      by rw [hpre15 vK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [p4, p3],
      by rw [hpre15 vVCnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [p4],
      by simp only [p18, p17, p16, Env.set_ne _ _ (by decide : vECnt ≠ vEpsDen), Env.set_ne _ _ (by decide : vECnt ≠ vEpsNum), Env.set_ne _ _ (by decide : vECnt ≠ vEpsSgn)]
         rw [hp15 vECnt (by decide) (by decide) (by decide)]; simp only [p14, p13, Env.set_ne _ _ (by decide : vECnt ≠ vLen2), Env.set_ne _ _ (by decide : vECnt ≠ vLen)]
         rw [hp12 vECnt (by decide) (by decide) (by decide)]; simp only [p11, Env.set_ne _ _ (by decide : vECnt ≠ vLen)]
         rw [hp10 vECnt (by decide) (by decide) (by decide)]; simp only [p9, p8, Env.set_ne _ _ (by decide : vECnt ≠ vLen2), Env.set_ne _ _ (by decide : vECnt ≠ vLen)]
         rw [hp7 vECnt (by decide) (by decide)]; simp [p6],
      by simp only [p18, p17, p16, Env.set_ne _ _ (by decide : vEpA ≠ vEpsDen), Env.set_ne _ _ (by decide : vEpA ≠ vEpsNum), Env.set_ne _ _ (by decide : vEpA ≠ vEpsSgn)]
         rw [hp15 vEpA (by decide) (by decide) (by decide)]; simp only [p14, p13, Env.set_ne _ _ (by decide : vEpA ≠ vLen2), Env.set_ne _ _ (by decide : vEpA ≠ vLen)]
         rw [hp12 vEpA (by decide) (by decide) (by decide)]; simp only [p11, Env.set_ne _ _ (by decide : vEpA ≠ vLen)]; exact hEp10,
      by simp only [p18, p17, p16, Env.set_ne _ _ (by decide : vCapA ≠ vEpsDen), Env.set_ne _ _ (by decide : vCapA ≠ vEpsNum), Env.set_ne _ _ (by decide : vCapA ≠ vEpsSgn)]
         rw [hp15 vCapA (by decide) (by decide) (by decide)]; simp only [p14, p13, Env.set_ne _ _ (by decide : vCapA ≠ vLen2), Env.set_ne _ _ (by decide : vCapA ≠ vLen)]
         simpa using hCap12,
      by simp only [p18, p17, p16, Env.set_ne _ _ (by decide : vComA ≠ vEpsDen), Env.set_ne _ _ (by decide : vComA ≠ vEpsNum), Env.set_ne _ _ (by decide : vComA ≠ vEpsSgn)]
         simpa using hCom15,
      by simp [p18, p17, p16], by simp [p18, p17], by simp [p18]⟩
  obtain ⟨envP, kP, hParse, hkP, hN_P, hM_P, hK_P, hVC_P, hEC_P, hEp_P, hCap_P, hCom_P, hES_P, hEN_P, hED_P⟩ := hparse
  -- Step 2: header check
  have hV_iff : vList.length = n ↔ G.vertexSet = Set.univ := by
    dsimp only [vList]; rw [List.length_map, Finset.length_sort, code_set_fin_eq_univ_iff]
  have hE_iff : eList.length = m ↔ G.edgeSet = Set.univ := by
    dsimp only [eList]; rw [List.length_map, Finset.length_sort, code_set_fin_eq_univ_iff]
  have hEps_iff : (epsSgn = 0 ∧ 1 ≤ epsNum ∧ epsNum ≤ epsDen) ↔ (0 < eps ∧ eps ≤ 1) := by
    rw [rat_pos_le_one_iff]; dsimp only [epsSgn, epsNum, epsDen]; split_ifs with h <;> simp [h]
  let hdrOk : Prop := G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧ 1 ≤ k ∧ 0 < eps ∧ eps ≤ 1
  let vHdr : ℕ := if hdrOk then 1 else 0
  let envV := envP.set vValid vHdr
  have hSetV : Exec [] W (.setVar vValid
      (.bin .and (.bin .eq (.var vVCnt) (.var vN))
        (.bin .and (.bin .eq (.var vECnt) (.var vM))
          (.bin .and (.bin .le (.lit 1) (.var vK))
            (.bin .and (.bin .eq (.var vEpsSgn) (.lit 0))
              (.bin .and (.bin .le (.lit 1) (.var vEpsNum))
                (.bin .le (.var vEpsNum) (.var vEpsDen))))))))
      ⟨envP, hp3, [], []⟩ ⟨envV, hp3, [], []⟩ 1 := by
    refine .setVar _ ?_
    simp only [evalExpr, evalBinOp, hVC_P, hN_P, hEC_P, hM_P, hK_P, hES_P, hEN_P, hED_P, h1W,
      show 0 < W by omega, show vList.length < W by omega, show n < W by omega,
      show eList.length < W by omega, show m < W by omega, show k < W by omega,
      show epsSgn < W by omega, show epsNum < W by omega, show epsDen < W by omega, ↓reduceIte]
    have hok : hdrOk ↔ (vList.length = n ∧ eList.length = m ∧ 1 ≤ k ∧ epsSgn = 0 ∧ 1 ≤ epsNum ∧ epsNum ≤ epsDen) := by
      dsimp only [hdrOk]; rw [hV_iff, hE_iff, ← hEps_iff]
    by_cases h1 : vList.length = n
    · by_cases h2 : eList.length = m
      · by_cases h3 : 1 ≤ k
        · by_cases h4 : epsSgn = 0
          · by_cases h5 : 1 ≤ epsNum
            · by_cases h6 : epsNum ≤ epsDen <;> simp [vHdr, hok, h1, h2, h3, h4, h5, h6]
            · simp [vHdr, hok, h1, h2, h3, h4, h5]
          · simp [vHdr, hok, h1, h2, h3, h4]
        · simp [vHdr, hok, h1, h2, h3]
      · simp [vHdr, hok, h1, h2]
    · simp [vHdr, hok, h1]
  -- Step 3: validate caps & pairs
  have hValidate : ∃ envD kD,
      Exec [] W (.ifThenElse (.var vValid) (.seq checkCapsStmt checkMultiPairsStmt) .skip)
        ⟨envV, hp3, [], []⟩ ⟨envD, hp3, [], []⟩ kD ∧
      kD ≤ 8 * eList.length + 10 * k + 15 ∧
      envD vValid = (if isValidMulti x then 1 else 0) ∧
      (isValidMulti x = true → envD vMval = multiMaxM cap) ∧
      (∀ z, z ≠ vMval → z ≠ vValid → z ≠ vIdx → z ≠ vPos → z ≠ vA → z ≠ vB → envD z = envP z) := by
    by_cases hH : hdrOk
    · obtain ⟨hV, hE, hk1, hePos, heLe⟩ := hH
      have hv1 : envV vValid = 1 := by simp [envV, vHdr, hdrOk, hV, hE, hk1, hePos, heLe]
      have heL : eList.length = m := hE_iff.mpr hE
      have heC : eCard = m := by dsimp only [eCard]; rw [← code_set_fin_eq_univ_iff]; exact hE
      have hcapLen' : capList.length = m := by omega
      obtain ⟨eC, kC, hCapEx, hkC, hvC01, hvCIff, hMvC, hpresC⟩ := checkCapsStmt_exec (W := W) (m := m) (caps := capList)
        (env0 := envV) (heap := hp3) h1W (by omega) hcapLen'
        (fun v hv => by have := hmem v (by simp [hv]); omega) (by simp [hp3])
        (by simp [envV, hM_P]) (by simp [envV, hCap_P]) hv1
      let pairPred : ℕ → Prop := fun j =>
        ∀ (hj : j < k), (pairs ⟨j, hj⟩).1 < n ∧ (pairs ⟨j, hj⟩).2 < n ∧ (pairs ⟨j, hj⟩).1 ≠ (pairs ⟨j, hj⟩).2
      have hPrLoop : ∀ (i : ℕ) (ev : Env),
          (hi : i ≤ k) → ev vN = n → ev vK = k → ev vComA = 2 → ev vIdx = i →
          (ev vValid = 0 ∨ ev vValid = 1) →
          (ev vValid = 1 ↔ (∀ e, 1 ≤ cap e) ∧ ∀ j (hj : j < i), pairPred j) →
          ∃ ev' steps,
            Exec [] W (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vK)))
              (.seq (.setVar vPos (.bin .add (.var vIdx) (.var vIdx)))
                (.seq (.load vA (.var vComA) (.var vPos))
                  (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                    (.seq (.load vB (.var vComA) (.var vPos))
                      (.seq (.ifThenElse
                          (.bin .and (.bin .less (.var vA) (.var vN))
                            (.bin .and (.bin .less (.var vB) (.var vN)) (.bin .ne (.var vA) (.var vB))))
                          .skip (.setVar vValid (.lit 0)))
                        (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))
              ⟨ev, hp3, [], []⟩ ⟨ev', hp3, [], []⟩ steps ∧
            steps ≤ 10 * (k - i) + 1 ∧
            (ev' vValid = 0 ∨ ev' vValid = 1) ∧
            (ev' vValid = 1 ↔ (∀ e, 1 ≤ cap e) ∧ ∀ j (hj : j < k), pairPred j) ∧
            (∀ z, z ≠ vValid → z ≠ vIdx → z ≠ vPos → z ≠ vA → z ≠ vB → ev' z = ev z) := by
        intro i
        induction hrem : k - i generalizing i with
        | zero =>
          intro ev hi _ hKe _ hie hv01 hvIff
          have hi' : i = k := by omega
          have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vK))) = some 0 := by
            rcases hv01 with h0 | h1
            · simp [evalExpr, evalBinOp, h0, hie, hKe, hi', show k < W by omega, show 0 < W by omega, h1W]
            · simp [evalExpr, evalBinOp, h1, hie, hKe, hi', show k < W by omega, h1W]
          refine ⟨ev, 1, .whileFalse hc, by omega, hv01, ?_, fun _ _ _ _ _ _ => rfl⟩
          subst hi'; exact hvIff
        | succ d ih =>
          intro ev hi hNe hKe hCoA hie hv01 hvIff
          have hi_lt : i < k := by omega
          rcases hv01 with hv0 | hv1
          · have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vK))) = some 0 := by
              simp [evalExpr, evalBinOp, hv0, hie, hKe, show i < W by omega, show k < W by omega, show 0 < W by omega, h1W, hi_lt]
            have hnot : ¬ ((∀ e, 1 ≤ cap e) ∧ ∀ j (hj : j < k), pairPred j) := by
              intro h; have := hvIff.mpr ⟨h.1, fun j hj => h.2 j (by omega)⟩; omega
            refine ⟨ev, 1, .whileFalse hc, by omega, Or.inl hv0,
              ⟨fun h => by omega, fun h => absurd h hnot⟩, fun _ _ _ _ _ _ => rfl⟩
          · have hc : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vK))) = some 1 := by
              simp [evalExpr, evalBinOp, hv1, hie, hKe, show i < W by omega, show k < W by omega, h1W, hi_lt]
            have hg := flat2_ofFn_getElem pairs i hi_lt
            let a := (pairs ⟨i, hi_lt⟩).1; let b := (pairs ⟨i, hi_lt⟩).2
            have haW : a < W := by
              have hm : a ∈ pairFlat := by dsimp only [a, pairFlat]; rw [← hg.2.1]; exact List.getElem_mem _
              have := hmem a (by simp [hm]); omega
            have hbW : b < W := by
              have hm : b ∈ pairFlat := by dsimp only [b, pairFlat]; rw [← hg.2.2]; exact List.getElem_mem _
              have := hmem b (by simp [hm]); omega
            let e1 := ev.set vPos (i + i); let e2 := e1.set vA a; let e3 := e2.set vPos (i + i + 1); let e4 := e3.set vB b
            have t1 : Exec [] W (.setVar vPos (.bin .add (.var vIdx) (.var vIdx))) ⟨ev, hp3, [], []⟩ ⟨e1, hp3, [], []⟩ 1 :=
              .setVar _ (by simp [evalExpr, evalBinOp, hie, show i < W by omega, show i + i < W by omega])
            have t2 : Exec [] W (.load vA (.var vComA) (.var vPos)) ⟨e1, hp3, [], []⟩ ⟨e2, hp3, [], []⟩ 1 := by
              have h := Exec.load (procs := []) (W := W) (dst := vA) (blkE := .var vComA) (idxE := .var vPos)
                (b := 2) (idx := 2 * i) (a := pairFlat.toArray) ⟨e1, hp3, [], []⟩
                (by simp [evalExpr, e1, hCoA, show 2 < W by omega])
                (by simp [evalExpr, e1, show i + i = 2 * i by omega, show 2 * i < W by omega])
                (by simp [hp3]) (by simpa [hpairLen] using show 2 * i < 2 * k by omega)
                (by simp only [List.getElem_toArray, pairFlat]; rw [hg.2.1]; exact haW)
              simpa [e2, pairFlat, hg.2.1] using h
            have t3 : Exec [] W (.setVar vPos (.bin .add (.var vPos) (.lit 1))) ⟨e2, hp3, [], []⟩ ⟨e3, hp3, [], []⟩ 1 :=
              .setVar _ (by simp [evalExpr, evalBinOp, e2, e1, show i + i < W by omega, h1W, show i + i + 1 < W by omega])
            have t4 : Exec [] W (.load vB (.var vComA) (.var vPos)) ⟨e3, hp3, [], []⟩ ⟨e4, hp3, [], []⟩ 1 := by
              have h := Exec.load (procs := []) (W := W) (dst := vB) (blkE := .var vComA) (idxE := .var vPos)
                (b := 2) (idx := 2 * i + 1) (a := pairFlat.toArray) ⟨e3, hp3, [], []⟩
                (by simp [evalExpr, e3, e2, e1, hCoA, show 2 < W by omega])
                (by simp [evalExpr, e3, show i + i + 1 = 2 * i + 1 by omega, show 2 * i + 1 < W by omega])
                (by simp [hp3]) (by simpa [hpairLen] using show 2 * i + 1 < 2 * k by omega)
                (by simp only [List.getElem_toArray, pairFlat]; rw [hg.2.2]; exact hbW)
              simpa [e4, pairFlat, hg.2.2] using h
            have hcondEv : evalExpr W e4 (.bin .and (.bin .less (.var vA) (.var vN))
                (.bin .and (.bin .less (.var vB) (.var vN)) (.bin .ne (.var vA) (.var vB)))) =
                some (if a < n ∧ b < n ∧ a ≠ b then 1 else 0) := by
              simp only [evalExpr, evalBinOp, e4, e3, e2, e1, hNe, h1W, show 0 < W by omega,
                haW, hbW, show n < W by omega, Env.set_self, Env.set_ne _ _ (by decide : vA ≠ vB),
                Env.set_ne _ _ (by decide : vA ≠ vPos), Env.set_ne _ _ (by decide : vN ≠ vB),
                Env.set_ne _ _ (by decide : vN ≠ vPos), Env.set_ne _ _ (by decide : vN ≠ vA), ↓reduceIte]
              by_cases h1 : a < n <;> by_cases h2 : b < n <;> by_cases h3 : a ≠ b <;> simp [h1, h2, h3]
            by_cases hok : a < n ∧ b < n ∧ a ≠ b
            · let e5 := e4.set vIdx (i + 1)
              have t5 : Exec [] W (.ifThenElse (.bin .and (.bin .less (.var vA) (.var vN))
                  (.bin .and (.bin .less (.var vB) (.var vN)) (.bin .ne (.var vA) (.var vB))))
                .skip (.setVar vValid (.lit 0))) ⟨e4, hp3, [], []⟩ ⟨e4, hp3, [], []⟩ 2 :=
                .ifTrue (v := 1) (by rw [hcondEv, if_pos hok]) (by decide) (.skip _)
              have t6 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))) ⟨e4, hp3, [], []⟩ ⟨e5, hp3, [], []⟩ 1 :=
                .setVar _ (by simp [evalExpr, evalBinOp, e4, e3, e2, e1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
              have hv5 : e5 vValid = 1 := by simp [e5, e4, e3, e2, e1, hv1]
              obtain ⟨ev', k', hrec, hk', hv01', hvIff', hpres'⟩ := ih (i + 1) (by omega) e5 (by omega)
                (by simp [e5, e4, e3, e2, e1, hNe]) (by simp [e5, e4, e3, e2, e1, hKe])
                (by simp [e5, e4, e3, e2, e1, hCoA]) (by simp [e5]) (Or.inr hv5) (by
                  rw [hv5]; simp only [true_iff]
                  refine ⟨(hvIff.mp hv1).1, fun j hj => ?_⟩
                  by_cases hlt : j < i
                  · exact (hvIff.mp hv1).2 j hlt
                  · have hjeq : j = i := by omega
                    subst hjeq; intro _; exact hok)
              refine ⟨ev', _, .whileTrue hc (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 t6))))) hrec,
                by omega, hv01', hvIff', fun z h1' h2' h3' h4' h5' => by
                  rw [hpres' z h1' h2' h3' h4' h5']; simp [e5, e4, e3, e2, e1, Env.set_ne _ _ h2',
                    Env.set_ne _ _ h3', Env.set_ne _ _ h4', Env.set_ne _ _ h5']⟩
            · let e5 := e4.set vValid 0; let e6 := e5.set vIdx (i + 1)
              have t5 : Exec [] W (.ifThenElse (.bin .and (.bin .less (.var vA) (.var vN))
                  (.bin .and (.bin .less (.var vB) (.var vN)) (.bin .ne (.var vA) (.var vB))))
                .skip (.setVar vValid (.lit 0))) ⟨e4, hp3, [], []⟩ ⟨e5, hp3, [], []⟩ 2 :=
                .ifFalse (by rw [hcondEv, if_neg hok]) (.setVar _ (by simp [evalExpr, show 0 < W by omega]))
              have t6 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))) ⟨e5, hp3, [], []⟩ ⟨e6, hp3, [], []⟩ 1 :=
                .setVar _ (by simp [evalExpr, evalBinOp, e5, e4, e3, e2, e1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
              have hv6 : e6 vValid = 0 := by simp [e6, e5]
              obtain ⟨ev', k', hrec, hk', hv01', hvIff', hpres'⟩ := ih (i + 1) (by omega) e6 (by omega)
                (by simp [e6, e5, e4, e3, e2, e1, hNe]) (by simp [e6, e5, e4, e3, e2, e1, hKe])
                (by simp [e6, e5, e4, e3, e2, e1, hCoA]) (by simp [e6]) (Or.inl hv6) (by
                  rw [hv6]; constructor
                  · intro h; omega
                  · intro hall; exact absurd (hall.2 i (Nat.lt_succ_self i) hi_lt) hok)
              refine ⟨ev', _, .whileTrue hc (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 t6))))) hrec,
                by omega, hv01', hvIff', fun z h1' h2' h3' h4' h5' => by
                  rw [hpres' z h1' h2' h3' h4' h5']; simp [e6, e5, e4, e3, e2, e1, Env.set_ne _ _ h1',
                    Env.set_ne _ _ h2', Env.set_ne _ _ h3', Env.set_ne _ _ h4', Env.set_ne _ _ h5']⟩
      have hcapAll : (∀ i (hi : i < m), 1 ≤ capList[i]'(by omega)) ↔ (∀ e, 1 ≤ cap e) := by
        constructor
        · intro hall e
          have hmemE : e ∈ (Set.finite_univ.toFinset : Finset G.edgeSet).sort := by simp
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmemE
          have hi' : i < m := by omega
          simpa [capList] using hall i hi'
        · intro hall i hi; simp [capList, hall]
      have s0 : Exec [] W (.setVar vIdx (.lit 0)) ⟨eC, hp3, [], []⟩ ⟨eC.set vIdx 0, hp3, [], []⟩ 1 :=
        .setVar _ (by simp [evalExpr, show 0 < W by omega])
      obtain ⟨eD, kPr, hPrEx, hkPr, hvD01, hvDIff, hpresPr⟩ := hPrLoop 0 (eC.set vIdx 0) (Nat.zero_le _)
        (by simp [hpresC vN (by decide) (by decide) (by decide) (by decide), envV, hN_P])
        (by simp [hpresC vK (by decide) (by decide) (by decide) (by decide), envV, hK_P])
        (by simp [hpresC vComA (by decide) (by decide) (by decide) (by decide), envV, hCom_P]) (by simp)
        (by simp [hvC01])
        (by simp only [Env.set_ne _ _ (by decide : vValid ≠ vIdx), hvCIff, hcapAll]; constructor
            · intro h; exact ⟨h, fun j hj => by omega⟩
            · intro h; exact h.1)
      have hIffVal : eD vValid = 1 ↔ isValidMulti x = true := by
        rw [hvDIff]; simp only [isValidMulti, x, decide_eq_true_eq]
        constructor
        · rintro ⟨hc, hpr⟩; exact ⟨hV, hE, hk1, hePos, heLe, hc, fun i => hpr i.val i.isLt i.isLt⟩
        · rintro ⟨_, _, _, _, _, hc, hst⟩; exact ⟨hc, fun j hj _ => hst ⟨j, hj⟩⟩
      have hval_eq : eD vValid = if isValidMulti x then 1 else 0 := by
        by_cases h : isValidMulti x = true
        · rw [if_pos h]; exact hIffVal.mpr h
        · rw [if_neg h]
          rcases hvD01 with h0 | h1
          · exact h0
          · exact absurd (hIffVal.mp h1) h
      have hMval_eq : isValidMulti x = true → eD vMval = multiMaxM cap := by
        intro hv
        rw [hpresPr vMval (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp only [Env.set_ne _ _ (by decide : vMval ≠ vIdx)]
        have hcap1 : ∀ e, 1 ≤ cap e := (hvDIff.mp (hIffVal.mpr hv)).1
        rw [hMvC (hvCIff.mpr (hcapAll.mpr hcap1))]
        have := foldl_max_eq_max_sSup cap capList 0 (fun w => by
          dsimp only [capList]; simp only [List.mem_map, Finset.mem_sort, Set.Finite.mem_toFinset,
            Set.mem_univ, true_and, Set.mem_range])
        simpa [multiMaxM] using this
      refine ⟨eD, _, .ifTrue (v := 1) (by simp [evalExpr, hv1, h1W]) (by decide) (.seq hCapEx (.seq s0 hPrEx)),
        by omega, hval_eq, hMval_eq, fun z h1' h2' h3' h4' h5' h6' => ?_⟩
      rw [hpresPr z h2' h3' h4' h5' h6']; simp only [Env.set_ne _ _ h3']
      rw [hpresC z h1' h2' h3' h5']; simp [envV, Env.set_ne _ _ h2']
    · have hv0 : envV vValid = 0 := by simp [envV, vHdr, hH]
      have hnot : isValidMulti x ≠ true := by
        intro h; apply hH; simp only [isValidMulti, x, decide_eq_true_eq] at h
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
      refine ⟨envV, 2, .ifFalse (by simp [evalExpr, hv0, show 0 < W by omega]) (.skip _),
        by omega, by rw [hv0, if_neg hnot], fun h => absurd h hnot,
        fun z _ h2' _ _ _ _ => by simp [envV, Env.set_ne _ _ h2']⟩
  obtain ⟨envD, kD, hValExec, hkD, hvD_eq, hMval_D, hpresD⟩ := hValidate
  -- Step 4: valid vs invalid branch
  by_cases hval : isValidMulti x = true
  · have hall := hval; simp only [isValidMulti, x, decide_eq_true_eq] at hall
    obtain ⟨hV, hE, hk1, hePos, heLe, hcaps, hst⟩ := hall
    obtain ⟨_, heN1, heNle⟩ := (rat_pos_le_one_iff eps).mp ⟨hePos, heLe⟩
    have hn1 : 1 ≤ n := by have := (hst ⟨0, by omega⟩).1; omega
    have hsortE := code_edgeSet_sort_full hE
    have heL : eList.length = m := hE_iff.mpr hE
    have heC : eCard = m := by dsimp only [eCard]; rw [← code_set_fin_eq_univ_iff]; exact hE
    have hd_eq : multiDataOf x = mkMultiData cap pairs eps hE (fun i => (hst i).1) (fun i => (hst i).2.1) := by
      unfold multiDataOf; dsimp only [x]; rw [dif_pos hval]
    set M := multiMaxM cap
    set Meff := max 1 M
    set U := Meff * epsDen
    set epsInt := epsNum * Meff
    set maxV := multiMaxVal x
    have hM_le : M ≤ inputMetric x :=
      sSup_range_le _ fun e => hmem _ (by simp only [List.mem_append, List.mem_cons]; left; left; right; right; exact List.mem_map_of_mem (by simp))
    have hMeff1 : 1 ≤ Meff := le_max_left 1 M
    have hMeff_le : Meff ≤ inputMetric x + 2 := by omega
    have hU_le : U ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hMeff_le (by omega)
    have hepsInt_le : epsInt ≤ U := by
      dsimp only [epsInt, U]
      calc epsNum * Meff ≤ epsDen * Meff := Nat.mul_le_mul_right Meff heNle
        _ = Meff * epsDen := Nat.mul_comm _ _
    have hepsInt1 : 1 ≤ epsInt := Nat.mul_pos heN1 hMeff1
    have hpow26 : (inputMetric x + 2) ^ 2 ≤ (inputMetric x + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hpow36 : (inputMetric x + 2) ^ 3 ≤ (inputMetric x + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hcond1 : evalExpr W envD (.var vValid) = some 1 := by simp [evalExpr, hvD_eq, hval, h1W]
    have hN_D : envD vN = n := by rw [hpresD vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hN_P]
    have hM_D : envD vM = m := by rw [hpresD vM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hM_P]
    have hK_D : envD vK = k := by rw [hpresD vK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hK_P]
    have hEp_D : envD vEpA = 0 := by rw [hpresD vEpA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hEp_P]
    have hCap_D : envD vCapA = 1 := by rw [hpresD vCapA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hCap_P]
    have hCom_D : envD vComA = 2 := by rw [hpresD vComA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hCom_P]
    have hEN_D : envD vEpsNum = epsNum := by rw [hpresD vEpsNum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hEN_P]
    have hED_D : envD vEpsDen = epsDen := by rw [hpresD vEpsDen (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hED_P]
    have hMv_D : envD vMval = M := hMval_D hval
    obtain ⟨eS, hScale, _, hU_S, hEps_S, hpresS⟩ := computeScaleStmt_exec (W := W) (M := M) (eN := epsNum) (eD := epsDen)
      (env := envD) (heap := hp3) h1W (by omega) (by omega) (by omega)
      (show max 1 M * epsDen < W by change U < W; omega)
      (show epsNum * max 1 M < W by change epsInt < W; omega) hMv_D hEN_D hED_D
    let eMV := eS.set vMaxV maxV
    have hMaxV_eq : n + 4 * m + 2 * k + 11 + (M + epsDen) = maxV := by dsimp only [maxV, multiMaxVal, M, epsDen, x]; omega
    have hSetMV : Exec [] W (.setVar vMaxV (.bin .add
        (.bin .add (.bin .add (.bin .add (.var vN) (.bin .mul (.lit 4) (.var vM)))
          (.bin .mul (.lit 2) (.var vK))) (.lit 11))
        (.bin .add (.var vMval) (.var vEpsDen)))) ⟨eS, hp3, [], []⟩ ⟨eMV, hp3, [], []⟩ 1 :=
      .setVar _ (by
        simp [evalExpr, evalBinOp, hpresS vN (by decide) (by decide) (by decide),
          hpresS vM (by decide) (by decide) (by decide), hpresS vK (by decide) (by decide) (by decide),
          hpresS vMval (by decide) (by decide) (by decide), hpresS vEpsDen (by decide) (by decide) (by decide),
          hN_D, hM_D, hK_D, hMv_D, hED_D, show n < W by omega, show m < W by omega, show k < W by omega,
          show 4 < W by omega, show 2 < W by omega, show 11 < W by omega, show M < W by omega,
          show epsDen < W by omega, show 4 * m < W by omega, show n + 4 * m < W by omega,
          show 2 * k < W by omega, show n + 4 * m + 2 * k < W by omega, show n + 4 * m + 2 * k + 11 < W by omega,
          show M + epsDen < W by omega, hMaxV_eq, show maxV < W by omega])
    set pExp := 8 * (U / epsInt + 1) * (Nat.clog 2 (m + 2) + 1)
    set Nv := 2 + k * n + k * m + U
    set Rv := 2 * max Nv pExp
    set clP := Nat.clog 2 pExp
    set sz := (k * n + 2 + (k * m + 2 * k) * (clP + 5) + m * (clP + 5) + 1) * pExp * 2
    set logS := Nat.clog 2 Rv + 1
    have hp_eq : (multiDataOf x).pExp = pExp := by rw [hd_eq]; rfl
    have hR_eq : PublicInput.R (multiInputOf x) = Rv := by change (multiDataOf x).R = Rv; rw [hd_eq]; rfl
    have hlog_eq : logScale (multiInputOf x) = logS := by unfold logScale; rw [hR_eq]
    have hsz_eq : PublicInput.size (multiInputOf x) = sz := by
      change (((multiDataOf x).k * (multiDataOf x).n + 2) +
        ((multiDataOf x).k * (multiDataOf x).m + 2 * (multiDataOf x).k) * 1 ^ 2 *
          (1 ^ 2 + (Nat.clog 2 (multiDataOf x).pExp + 4)) +
        (multiDataOf x).m * (1 + (Nat.clog 2 (multiDataOf x).pExp + 4)) + 1) * (multiDataOf x).pExp *
        (Nat.sqrt (1 / 1) + 1) = sz
      rw [hd_eq]; dsimp only [mkMultiData, KMultiflowData.pExp, sz, clP, pExp, U, epsInt, Meff, M, epsDen, epsNum]
      have hsq11 : Nat.sqrt (1 / 1) + 1 = 2 := by decide
      rw [hsq11]; ring
    have hr_eq : multiBitsOf bits x = bits.factor * sz * logS ^ bits.degree := by
      unfold multiBitsOf Budget.eval; rw [if_pos hval, hsz_eq, hlog_eq]
    have hq_le : U / epsInt ≤ inputMetric x + 2 := by
      dsimp only [U, epsInt]; rw [Nat.mul_comm epsNum, Nat.mul_div_mul_left _ _ (by omega : 0 < Meff)]
      exact (Nat.div_le_self _ _).trans (by omega)
    have hp_bound : pExp ≤ 32 * (inputMetric x + 2) ^ 2 := by
      have hcl : Nat.clog 2 (m + 2) ≤ m + 2 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
      calc 8 * (U / epsInt + 1) * (Nat.clog 2 (m + 2) + 1)
          ≤ 8 * (2 * (inputMetric x + 2)) * (2 * (inputMetric x + 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) (by omega)
        _ = 32 * (inputMetric x + 2) ^ 2 := by ring
    have hRv_bound : Rv ≤ 64 * (inputMetric x + 2) ^ 2 := by
      have hkn : k * n ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hkm : k * m ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hlin : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 2 := by
        have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 2 by decide)
        simpa only [pow_one] using this
      dsimp only [Rv, Nv]; omega
    have hsz_bound : sz ≤ 16000 * (inputMetric x + 2) ^ 6 := by
      have hclP : clP ≤ 32 * (inputMetric x + 2) ^ 2 :=
        ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le).trans hp_bound
      have h1p2 : 1 ≤ (inputMetric x + 2) ^ 2 := Nat.pow_pos (by omega)
      have hkn : k * n ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hkm : k * m ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hlin : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 2 := by
        have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 2 by decide)
        simpa only [pow_one] using this
      have hbr : k * n + 2 + (k * m + 2 * k) * (clP + 5) + m * (clP + 5) + 1 ≤ 240 * (inputMetric x + 2) ^ 4 := by
        have h1 : (k * m + 2 * k) * (clP + 5) ≤ (3 * (inputMetric x + 2) ^ 2) * (37 * (inputMetric x + 2) ^ 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : m * (clP + 5) ≤ (inputMetric x + 2) ^ 2 * (37 * (inputMetric x + 2) ^ 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h3 : (inputMetric x + 2) ^ 2 ≤ (inputMetric x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        have h4 : (3 * (inputMetric x + 2) ^ 2) * (37 * (inputMetric x + 2) ^ 2) = 111 * (inputMetric x + 2) ^ 4 := by ring
        have h5 : (inputMetric x + 2) ^ 2 * (37 * (inputMetric x + 2) ^ 2) = 37 * (inputMetric x + 2) ^ 4 := by ring
        omega
      calc sz ≤ (240 * (inputMetric x + 2) ^ 4) * (32 * (inputMetric x + 2) ^ 2) * 2 :=
            Nat.mul_le_mul_right 2 (Nat.mul_le_mul hbr hp_bound)
        _ = 15360 * (inputMetric x + 2) ^ 6 := by ring
        _ ≤ 16000 * (inputMetric x + 2) ^ 6 := by omega
    have hB_ok : 2 * Rv + 4 * sz + 4 * logS ^ bits.degree + 4 * bits.factor +
        bits.factor * sz * logS ^ bits.degree + 20 < W := by
      rw [hW_def, hlog_eq, hr_eq]; omega
    obtain ⟨eB, kB, hBExec, hkB, hBitsB, hpresB⟩ :=
      computeBitsStmt_exec (env := eMV) (heap := hp3) bits true
        (by simp [eMV, hpresS vN (by decide) (by decide) (by decide), hN_D])
        (by simp [eMV, hpresS vM (by decide) (by decide) (by decide), hM_D])
        (by simp [eMV, hpresS vK (by decide) (by decide) (by decide), hK_D])
        (by simp [eMV, hU_S, U, Meff]) (by simp [eMV, hEps_S, epsInt, Meff]) hn1 hepsInt1 hepsInt_le hk1 hB_ok
    have hB_N : eB vN = n := by rw [hpresB vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vN (by decide) (by decide) (by decide), hN_D]
    have hB_M : eB vM = m := by rw [hpresB vM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vM (by decide) (by decide) (by decide), hM_D]
    have hB_K : eB vK = k := by rw [hpresB vK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vK (by decide) (by decide) (by decide), hK_D]
    have hB_U : eB vU = U := by rw [hpresB vU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hU_S, U, Meff]
    have hB_Eps : eB vEps = epsInt := by rw [hpresB vEps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hEps_S, epsInt, Meff]
    have hB_MV : eB vMaxV = maxV := by rw [hpresB vMaxV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV]
    have hB_Ep : eB vEpA = 0 := by rw [hpresB vEpA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vEpA (by decide) (by decide) (by decide), hEp_D]
    have hB_Cap : eB vCapA = 1 := by rw [hpresB vCapA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vCapA (by decide) (by decide) (by decide), hCap_D]
    have hB_Com : eB vComA = 2 := by rw [hpresB vComA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [eMV, hpresS vComA (by decide) (by decide) (by decide), hCom_D]
    let rVal := multiBitsOf bits x
    have hrValW : rVal < W := by rw [hW_def]; omega
    have hBitsB' : eB vBits = rVal := by
      simp only [↓reduceIte] at hBitsB; rw [hBitsB]; exact hr_eq.symm
    let pref0 : List ℕ := [rVal, 4, 1, k, m, maxV, 10 + 4 * m + 3 * k, 3, 1, 5, n, m, k, U, epsInt]
    have w1 : Exec [] W (.writeOut (.var vBits)) ⟨eB, hp3, [], []⟩ ⟨eB, hp3, [], [rVal]⟩ 1 := .writeOut _ (by simp [evalExpr, hBitsB', hrValW])
    have w2 : Exec [] W (.writeOut (.lit 4)) ⟨eB, hp3, [], [rVal]⟩ ⟨eB, hp3, [], [rVal, 4]⟩ 1 := .writeOut _ (by simp [evalExpr, show 4 < W by omega])
    have w3 : Exec [] W (.writeOut (.lit 1)) ⟨eB, hp3, [], [rVal, 4]⟩ ⟨eB, hp3, [], [rVal, 4, 1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
    have w4 : Exec [] W (.writeOut (.var vK)) ⟨eB, hp3, [], [rVal, 4, 1]⟩ ⟨eB, hp3, [], [rVal, 4, 1, k]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_K, show k < W by omega])
    have w5 : Exec [] W (.writeOut (.var vM)) ⟨eB, hp3, [], [rVal, 4, 1, k]⟩ ⟨eB, hp3, [], [rVal, 4, 1, k, m]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_M, show m < W by omega])
    have w5' : Exec [] W (.writeOut (.var vMaxV)) ⟨eB, hp3, [], [rVal, 4, 1, k, m]⟩ ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hB_MV, show maxV < W by omega])
    have w6 : Exec [] W (.writeOut (.bin .add (.bin .add (.lit 10) (.bin .mul (.lit 4) (.var vM)))
        (.bin .mul (.lit 3) (.var vK))))
        ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV]⟩ ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 10 + 4 * m + 3 * k]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, evalBinOp, hB_M, hB_K, show 10 < W by omega, show 4 < W by omega,
        show 3 < W by omega, show m < W by omega, show k < W by omega, show 4 * m < W by omega,
        show 10 + 4 * m < W by omega, show 3 * k < W by omega, show 10 + 4 * m + 3 * k < W by omega])
    have w7 : Exec [] W (.writeOut (.lit 3)) ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 10 + 4 * m + 3 * k]⟩
        ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 10 + 4 * m + 3 * k, 3]⟩ 1 := .writeOut _ (by simp [evalExpr, show 3 < W by omega])
    have w8 : Exec [] W (.writeOut (.lit 1)) ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 10 + 4 * m + 3 * k, 3]⟩
        ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 10 + 4 * m + 3 * k, 3, 1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
    have w9 : Exec [] W (.writeOut (.lit 5)) ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 10 + 4 * m + 3 * k, 3, 1]⟩
        ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 10 + 4 * m + 3 * k, 3, 1, 5]⟩ 1 := .writeOut _ (by simp [evalExpr, show 5 < W by omega])
    have w10 : Exec [] W (.writeOut (.var vN)) ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 10 + 4 * m + 3 * k, 3, 1, 5]⟩
        ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 10 + 4 * m + 3 * k, 3, 1, 5, n]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_N, show n < W by omega])
    have w11 : Exec [] W (.writeOut (.var vM)) ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 10 + 4 * m + 3 * k, 3, 1, 5, n]⟩
        ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 10 + 4 * m + 3 * k, 3, 1, 5, n, m]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_M, show m < W by omega])
    have w12 : Exec [] W (.writeOut (.var vK)) ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 10 + 4 * m + 3 * k, 3, 1, 5, n, m]⟩
        ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 10 + 4 * m + 3 * k, 3, 1, 5, n, m, k]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_K, show k < W by omega])
    have w13 : Exec [] W (.writeOut (.var vU)) ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 10 + 4 * m + 3 * k, 3, 1, 5, n, m, k]⟩
        ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 10 + 4 * m + 3 * k, 3, 1, 5, n, m, k, U]⟩ 1 := .writeOut _ (by simp [evalExpr, hB_U, show U < W by omega])
    have w14 : Exec [] W (.writeOut (.var vEps)) ⟨eB, hp3, [], [rVal, 4, 1, k, m, maxV, 10 + 4 * m + 3 * k, 3, 1, 5, n, m, k, U]⟩
        ⟨eB, hp3, [], pref0⟩ 1 := .writeOut _ (by simp [evalExpr, hB_Eps, show epsInt < W by omega])
    let tailFn : Fin m → ℕ := fun e => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1.val
    let headFn : Fin m → ℕ := fun e => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2.val
    let capFn : Fin m → ℕ := fun e => cap ⟨e, hE ▸ Set.mem_univ e⟩
    have hep_eq : epFlat = (List.ofFn fun e : Fin m => [tailFn e, headFn e]).flatten := by
      dsimp only [epFlat]; rw [hsortE, List.map_map]; congr 1
      apply List.ext_getElem (by simp); intro i hi _; simp [tailFn, headFn]
    have hcap_eq : capList = List.ofFn capFn := by
      dsimp only [capList]; rw [hsortE, List.map_map]
      apply List.ext_getElem (by simp); intro i hi _; simp [capFn]
    have hcapU : ∀ v ∈ capList, v < W ∧ v * U < W := fun v hv => by
      have hvL := hmem v (by simp [hv])
      have hmul : v * U ≤ (inputMetric x + 2) ^ 3 := by
        calc v * U ≤ (inputMetric x + 2) * (inputMetric x + 2) ^ 2 := Nat.mul_le_mul (by omega) hU_le
          _ = (inputMetric x + 2) ^ 3 := by ring
      exact ⟨by omega, by omega⟩
    obtain ⟨eE, kE, hEdge, hkE, hpresE⟩ := emitEdgeSectionStmt_exec (W := W) (m := m) (U := U) (epF := epFlat)
      (capL := capList) (heap := hp3) (pref := pref0) (by omega) (by omega) hep_eq hcap_eq
      (fun v hv => by have := hmem v (by simp [hv]); omega) hcapU (by simp [hp3]) (by simp [hp3])
      hB_M hB_Ep hB_Cap hB_U
    have hE_K : eE vK = k := by rw [hpresE vK (by decide) (by decide) (by decide) (by decide) (by decide), hB_K]
    have hE_Com : eE vComA = 2 := by rw [hpresE vComA (by decide) (by decide) (by decide) (by decide) (by decide), hB_Com]
    let pref1 := pref0 ++ [m] ++ (List.ofFn fun e : Fin m => [3, tailFn e, headFn e, capFn e * U]).flatten
    let pairRows := List.ofFn fun i : Fin k => [2, (pairs i).1, (pairs i).2]
    have hPairLoop : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
        i ≤ k → ev vK = k → ev vComA = 2 → ev vIdx = i →
        ∃ ev' steps,
          Exec [] W (.whileLoop (.bin .less (.var vIdx) (.var vK))
            (.seq (.setVar vPos (.bin .add (.var vIdx) (.var vIdx)))
              (.seq (.load vA (.var vComA) (.var vPos))
                (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                  (.seq (.load vB (.var vComA) (.var vPos))
                    (.seq (.writeOut (.lit 2))
                      (.seq (.writeOut (.var vA))
                        (.seq (.writeOut (.var vB))
                          (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))))
            ⟨ev, hp3, [], out⟩ ⟨ev', hp3, [], out ++ (pairRows.drop i).flatten⟩ steps ∧
          steps = 9 * (k - i) + 1 := by
      intro i
      induction hrem : k - i generalizing i with
      | zero =>
        intro ev out hi hKe _ hie
        have hi' : i = k := by omega
        have hd : pairRows.drop i = [] := List.drop_eq_nil_iff.mpr (by simp [pairRows, hi'])
        rw [hd, List.flatten_nil, List.append_nil]
        exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hKe, hie, hi', show k < W by omega, h1W]), by simp⟩
      | succ d ih =>
        intro ev out hi hKe hCoA hie
        have hi_lt : i < k := by omega
        have hc : evalExpr W ev (.bin .less (.var vIdx) (.var vK)) = some 1 := by
          simp [evalExpr, evalBinOp, hKe, hie, show i < W by omega, show k < W by omega, h1W, hi_lt]
        have hg := flat2_ofFn_getElem pairs i hi_lt
        let a := (pairs ⟨i, hi_lt⟩).1; let b := (pairs ⟨i, hi_lt⟩).2
        have haW : a < W := by
          have hm : a ∈ pairFlat := by dsimp only [a, pairFlat]; rw [← hg.2.1]; exact List.getElem_mem _
          have := hmem a (by simp [hm]); omega
        have hbW : b < W := by
          have hm : b ∈ pairFlat := by dsimp only [b, pairFlat]; rw [← hg.2.2]; exact List.getElem_mem _
          have := hmem b (by simp [hm]); omega
        let e1 := ev.set vPos (i + i); let e2 := e1.set vA a; let e3 := e2.set vPos (i + i + 1)
        let e4 := e3.set vB b; let e5 := e4.set vIdx (i + 1)
        have t1 : Exec [] W (.setVar vPos (.bin .add (.var vIdx) (.var vIdx))) ⟨ev, hp3, [], out⟩ ⟨e1, hp3, [], out⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hie, show i < W by omega, show i + i < W by omega])
        have t2 : Exec [] W (.load vA (.var vComA) (.var vPos)) ⟨e1, hp3, [], out⟩ ⟨e2, hp3, [], out⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := vA) (blkE := .var vComA) (idxE := .var vPos)
            (b := 2) (idx := 2 * i) (a := pairFlat.toArray) ⟨e1, hp3, [], out⟩
            (by simp [evalExpr, e1, hCoA, show 2 < W by omega])
            (by simp [evalExpr, e1, show i + i = 2 * i by omega, show 2 * i < W by omega])
            (by simp [hp3]) (by simpa [hpairLen] using show 2 * i < 2 * k by omega)
            (by simp only [List.getElem_toArray, pairFlat]; rw [hg.2.1]; exact haW)
          simpa [e2, pairFlat, hg.2.1] using h
        have t3 : Exec [] W (.setVar vPos (.bin .add (.var vPos) (.lit 1))) ⟨e2, hp3, [], out⟩ ⟨e3, hp3, [], out⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, e2, e1, show i + i < W by omega, h1W, show i + i + 1 < W by omega])
        have t4 : Exec [] W (.load vB (.var vComA) (.var vPos)) ⟨e3, hp3, [], out⟩ ⟨e4, hp3, [], out⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := vB) (blkE := .var vComA) (idxE := .var vPos)
            (b := 2) (idx := 2 * i + 1) (a := pairFlat.toArray) ⟨e3, hp3, [], out⟩
            (by simp [evalExpr, e3, e2, e1, hCoA, show 2 < W by omega])
            (by simp [evalExpr, e3, show i + i + 1 = 2 * i + 1 by omega, show 2 * i + 1 < W by omega])
            (by simp [hp3]) (by simpa [hpairLen] using show 2 * i + 1 < 2 * k by omega)
            (by simp only [List.getElem_toArray, pairFlat]; rw [hg.2.2]; exact hbW)
          simpa [e4, pairFlat, hg.2.2] using h
        have t5 : Exec [] W (.writeOut (.lit 2)) ⟨e4, hp3, [], out⟩ ⟨e4, hp3, [], out ++ [2]⟩ 1 :=
          .writeOut _ (by simp [evalExpr, show 2 < W by omega])
        have t6 : Exec [] W (.writeOut (.var vA)) ⟨e4, hp3, [], out ++ [2]⟩ ⟨e4, hp3, [], out ++ [2, a]⟩ 1 := by
          have h := Exec.writeOut (procs := []) (W := W) (valE := .var vA) (v := a) ⟨e4, hp3, [], out ++ [2]⟩ (by simp [evalExpr, e4, e3, e2, haW])
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
        have t7 : Exec [] W (.writeOut (.var vB)) ⟨e4, hp3, [], out ++ [2, a]⟩ ⟨e4, hp3, [], out ++ [2, a, b]⟩ 1 := by
          have h := Exec.writeOut (procs := []) (W := W) (valE := .var vB) (v := b) ⟨e4, hp3, [], out ++ [2, a]⟩ (by simp [evalExpr, e4, hbW])
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
        have t8 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
            ⟨e4, hp3, [], out ++ [2, a, b]⟩ ⟨e5, hp3, [], out ++ [2, a, b]⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, e4, e3, e2, e1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
        obtain ⟨ev', k', hrec, hk'⟩ := ih (i + 1) (by omega) e5 (out ++ [2, a, b]) (by omega)
          (by simp [e5, e4, e3, e2, e1, hKe]) (by simp [e5, e4, e3, e2, e1, hCoA]) (by simp [e5])
        have hout : out ++ [2, a, b] ++ (pairRows.drop (i + 1)).flatten = out ++ (pairRows.drop i).flatten := by
          have hdr := List.drop_eq_getElem_cons (l := pairRows) (i := i) (by simp [pairRows]; omega)
          rw [hdr, List.flatten_cons]; simp [pairRows, a, b, List.append_assoc]
        rw [hout] at hrec
        exact ⟨ev', _, .whileTrue hc (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 (.seq t6 (.seq t7 t8))))))) hrec, by omega⟩
    have wK1 : Exec [] W (.writeOut (.var vK)) ⟨eE, hp3, [], pref1⟩ ⟨eE, hp3, [], pref1 ++ [k]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hE_K, show k < W by omega])
    have sIdx1 : Exec [] W (.setVar vIdx (.lit 0)) ⟨eE, hp3, [], pref1 ++ [k]⟩ ⟨eE.set vIdx 0, hp3, [], pref1 ++ [k]⟩ 1 :=
      .setVar _ (by simp [evalExpr, show 0 < W by omega])
    obtain ⟨eEnd, kP1, hPL, hkP1⟩ := hPairLoop 0 (eE.set vIdx 0) (pref1 ++ [k]) (Nat.zero_le _)
      (by simp [hE_K]) (by simp [hE_Com]) (by simp)
    simp only [List.drop_zero, Nat.sub_zero] at hPL hkP1
    have hEmit : Exec [] W (emitMultiValidStmt bits) ⟨envD, hp3, [], []⟩
        ⟨eEnd, hp3, [], pref1 ++ [k] ++ pairRows.flatten⟩
        (4 + (1 + (kB + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
          (kE + (1 + (1 + kP1))))))))))))))))))))) :=
      .seq hScale (.seq hSetMV (.seq hBExec (.seq w1 (.seq w2 (.seq w3 (.seq w4 (.seq w5 (.seq w5' (.seq w6
        (.seq w7 (.seq w8 (.seq w9 (.seq w10 (.seq w11 (.seq w12 (.seq w13 (.seq w14 (.seq hEdge
          (.seq wK1 (.seq sIdx1 hPL))))))))))))))))))))
    have hout : pref1 ++ [k] ++ pairRows.flatten =
        Code.encode (Value := ℕ) (multiBitsOf bits x, (multiMetaOf x, multiInnerInOf x)) := by
      change _ = [multiBitsOf bits x] ++ (Code.encode (Value := ℕ) (multiMetaOf x) ++ Code.encode (Value := ℕ) (multiInnerInOf x))
      have hm1 : multiMetaOf x = [1, k, m, maxV] := by unfold multiMetaOf; rw [if_pos hval]
      rw [hm1, code_list_nat, code_list_nat]
      unfold multiInnerInOf; rw [code_multiSections_length, code_multiSections, hd_eq]
      simp [pref1, pref0, pairRows, tailFn, headFn, capFn, mkMultiData, rVal,
        U, epsInt, Meff, M, epsDen, epsNum, List.append_assoc]
    rw [hout] at hEmit
    have hkB_b : kB ≤ 24 * (if multiBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 2 * bits.degree + 160 := by
      by_cases hbf : bits.factor = 0
      · rw [if_pos hbf] at hkB; omega
      · rw [if_neg hbf] at hkB
        have hsz_pos : 0 < sz := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _)
          (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _))) (by decide)
        have hlog_pos : 0 < logS ^ bits.degree := Nat.pow_pos (by dsimp only [logS]; omega)
        have hr_ne : multiBitsOf bits x ≠ 0 := by rw [hr_eq]; exact Nat.mul_ne_zero (Nat.mul_ne_zero hbf hsz_pos.ne') hlog_pos.ne'
        rw [if_neg hr_ne]
        simp only [↓reduceIte] at hkB
        have hc1 : Nat.clog 2 (m + 2) ≤ 2 * TDMachine.logInputSize x + 10 :=
          clog_le_logInput x (by
            have h1 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 2 := by
              have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 2 by decide)
              simpa only [pow_one] using this
            omega)
        have hc2 : Nat.clog 2 pExp ≤ 2 * TDMachine.logInputSize x + 10 := clog_le_logInput x (by omega)
        have hc3 : Nat.clog 2 Rv ≤ 2 * TDMachine.logInputSize x + 10 := clog_le_logInput x (by omega)
        dsimp only [pExp, Rv, Nv] at hc2 hc3
        omega
    refine ⟨_, _, .seq hParse (.seq hSetV (.seq hValExec (.ifTrue hcond1 (by decide) hEmit))), ?_, rfl, rfl⟩
    have hmul : (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if multiBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) ≥
        80 * ((Code.encode (Value := ℕ) x).length +
          (if multiBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) + 10 * bits.degree := by
      have h1 : 1 ≤ (Code.encode (Value := ℕ) x).length +
          (if multiBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1 := by omega
      have h2 := Nat.mul_le_mul_left (10 * bits.degree) h1
      have hdist : (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
          (if multiBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) =
          80 * ((Code.encode (Value := ℕ) x).length +
            (if multiBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) +
          10 * bits.degree * ((Code.encode (Value := ℕ) x).length +
            (if multiBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) := by ring
      omega
    clear * - hkP hkD hkB_b hkE hkP1 hlen_x hmul heL heC
    omega
  · have hcond0 : evalExpr W envD (.var vValid) = some 0 := by simp [evalExpr, hvD_eq, hval, show 0 < W by omega]
    have hinv : Exec [] W emitMultiInvalidStmt ⟨envD, hp3, [], []⟩
        ⟨envD, hp3, [], [0, 4, 0, 0, 0, 0, 13, 3, 1, 5, 2, 0, 1, 1, 1, 0, 1, 2, 0, 1]⟩ 20 :=
      emitMultiInvalidStmt_exec (by omega)
    have hout : [0, 4, 0, 0, 0, 0, 13, 3, 1, 5, 2, 0, 1, 1, 1, 0, 1, 2, 0, 1] =
        Code.encode (Value := ℕ) (multiBitsOf bits x, (multiMetaOf x, multiInnerInOf x)) := by
      change _ = [multiBitsOf bits x] ++ (Code.encode (Value := ℕ) (multiMetaOf x) ++ Code.encode (Value := ℕ) (multiInnerInOf x))
      have hb0 : multiBitsOf bits x = 0 := by unfold multiBitsOf; rw [if_neg hval]
      have hm0 : multiMetaOf x = [0, 0, 0, 0] := by unfold multiMetaOf; rw [if_neg hval]
      have hd0 : multiDataOf x = KMultiflowData.emptyData := by unfold multiDataOf; rw [dif_neg hval]
      rw [hb0, hm0, code_list_nat, code_list_nat]
      unfold multiInnerInOf; rw [hd0, code_multiSections_length, code_multiSections]
      simp [KMultiflowData.emptyData]
    rw [hout] at hinv
    refine ⟨_, _, .seq hParse (.seq hSetV (.seq hValExec (.ifFalse hcond0 hinv))), ?_, rfl, rfl⟩
    have hmul : (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if multiBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) ≥
        80 * ((Code.encode (Value := ℕ) x).length + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega

end Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PrePairMulti
