import Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PrePairMultiExec
import Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PreCommExec
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.WordApplications

set_option linter.all false

/-! # Unchecked proof bridge for multicommodity flow problems

LLM-generated; not checked by a human.

Connects `tKCommodityPair`, `tKCommodity`, and `tKMultiflow` (via `Certificate.wrapPadMeta`,
`Certificate.output_poly_bound`, and `MachineKit.ChannelWord.solvableZeroError_of_certificate`)
to `SolvableZeroError` theorems with native `ℤ`/`ℚ` inputs/outputs and no artificial `U` or `D`.
-/

set_option linter.style.longLine false
set_option synthInstance.maxSize 512

namespace Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity

open Formalgo Formalgo.Lib.IR Formalgo.Lib.IR.ChannelCompile
open MachineKit.Portable MachineKit.ChannelWord
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word.Applications.Multi
open Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.Codec
open Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PrePairMulti
open Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PreComm

/-! ## Shared mathematical bridges & helpers -/

private theorem cert_output_poly {In Out : Type} [Code In ℕ] [Code Out ℕ]
    {p : Prog} {f : In → Out} {B : In → ℕ}
    (c : Certificate p ⟨fun z y => y = f z⟩ B) :
    ∃ C d : ℕ, ∀ z : In, inputMetric (f z) ≤ C * (inputMetric z + 2) ^ d := by
  obtain ⟨W, T, _, _, ⟨C, d, hpoly⟩, hreal, _⟩ := c.proof
  refine ⟨C, d, fun z => ?_⟩
  obtain ⟨y, st, k, hex, hk, _, hout, rfl⟩ := hreal z
  have hlen : (Code.encode (Value := ℕ) (f z)).length ≤ T z := by
    have h1 := hex.outStream_le; rw [hout] at h1; simp only [List.length_nil, Nat.zero_add] at h1
    exact h1.trans hk
  have hvals : ∀ v ∈ Code.encode (Value := ℕ) (f z), v ≤ W z := fun v hv =>
    Nat.le_of_lt (hex.outputBound (by simp) v (hout ▸ hv))
  exact (inputMetric_le_of_bounds (f z) (by omega) (fun v hv => (hvals v hv).trans (by omega))).trans (hpoly z)

noncomputable def netIn' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (f : Fin m → ℝ)
    (v : Fin n) : ℝ :=
  open Classical in
  ∑ e : G.edgeSet, ((if (G.endpoints e).2 = v then f e.1 else 0) -
    (if (G.endpoints e).1 = v then f e.1 else 0))

noncomputable def congestion' {n m k : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cap : G.edgeSet → ℝ) (f : Fin k → Fin m → ℝ) : ℝ :=
  open Classical in
  if h : Nonempty G.edgeSet then
    Finset.univ.sup' ⟨h.some, Finset.mem_univ _⟩ fun e : G.edgeSet => (∑ i, f i e.1) / cap e
  else 0

def PairFeasible' {n m k : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (src sink : Fin k → Fin n) (dem : Fin k → ℝ) (f : Fin k → Fin m → ℝ) : Prop :=
  (∀ i e, 0 ≤ f i e) ∧
  ∀ i v, netIn' G (f i) v = if v = sink i then dem i else if v = src i then -dem i else 0

def CommFeasible' {n m k : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (dem : Fin k → Fin n → ℝ) (f : Fin k → Fin m → ℝ) : Prop :=
  (∀ i e, 0 ≤ f i e) ∧ ∀ i v, netIn' G (f i) v = dem i v

def MultiflowFeasible' {n m k : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cap : G.edgeSet → ℝ) (src sink : Fin k → Fin n) (f : Fin k → Fin m → ℝ) : Prop :=
  (∀ i e, 0 ≤ f i e) ∧
  (∀ e : G.edgeSet, (∑ i, f i e.1) ≤ cap e) ∧
  (∀ i v, v ≠ src i → v ≠ sink i → netIn' G (f i) v = 0) ∧
  (∀ i, netIn' G (f i) (src i) = -netIn' G (f i) (sink i))

noncomputable def totalValue' {n m k : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (sink : Fin k → Fin n) (f : Fin k → Fin m → ℝ) : ℝ :=
  ∑ i, netIn' G (f i) (sink i)

private theorem netIn'_eq_inflow {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (hE : G.edgeSet = Set.univ) (f : Fin m → ℝ) (v : Fin n) :
    netIn' G f v =
      (BlockFlow.Digraph.mk (fun e : Fin m => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1)
        (fun e : Fin m => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2)).inflow f v := by
  classical
  unfold netIn' BlockFlow.Digraph.inflow
  refine Fintype.sum_equiv (Equiv.ofBijective (fun e : G.edgeSet => e.1)
    ⟨fun a b h => Subtype.ext h, fun e => ⟨⟨e, hE ▸ Set.mem_univ e⟩, rfl⟩⟩) _ _ ?_
  intro e; rfl

private theorem scaled_nat_div_eq (a U : ℕ) (hU : 0 < U) :
    ((a * U : ℕ) : ℝ) / (U : ℝ) = (a : ℝ) := by
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ hUpos.ne']

private theorem scaled_int_div_eq (a : ℤ) (U : ℕ) (hU : 0 < U) :
    ((a * (U : ℤ) : ℤ) : ℝ) / (U : ℝ) = (a : ℝ) := by
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  push_cast
  exact mul_div_cancel_right₀ _ hUpos.ne'

private theorem rat_eps_scaled_eq (eps : ℚ) (hpos : 0 < eps) (Meff : ℕ) (hMeff : 1 ≤ Meff) :
    ((eps.num.natAbs * Meff : ℕ) : ℝ) / ((Meff * eps.den : ℕ) : ℝ) = (eps : ℝ) := by
  have hMpos : (0 : ℝ) < (Meff : ℝ) := by exact_mod_cast hMeff
  have h1 : ((eps.num.natAbs * Meff : ℕ) : ℝ) / ((Meff * eps.den : ℕ) : ℝ) =
      (eps.num.natAbs : ℝ) / (eps.den : ℝ) := by
    push_cast; rw [mul_comm (Meff : ℝ), mul_div_mul_right _ _ hMpos.ne']
  rw [h1]
  exact (rat_cast_eq_natAbs_div hpos).symm

private theorem div_eps_scaled_eq (eps : ℚ) (hpos : 0 < eps) (Meff : ℕ) (hMeff : 1 ≤ Meff) :
    (Meff * eps.den) / (eps.num.natAbs * Meff) = eps.den / eps.num.toNat := by
  rw [Nat.mul_comm eps.num.natAbs, Nat.mul_div_mul_left _ _ hMeff, rat_toNat_eq_natAbs hpos]

private theorem congestion'_eq_scaled {n m k : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (hE : G.edgeSet = Set.univ) (cap : G.edgeSet → ℕ) (U : ℕ) (hU : 0 < U)
    (f : Fin k → Fin m → ℝ) :
    congestion' G (fun e => (cap e : ℝ)) f =
      (if h : 0 < m then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun e : Fin m =>
          (∑ i, f i e) / (((cap ⟨e, hE ▸ Set.mem_univ e⟩ * U : ℕ) : ℝ) / U)
      else 0) := by
  classical
  unfold congestion'
  by_cases hm : 0 < m
  · have hne : Nonempty G.edgeSet := ⟨⟨⟨0, hm⟩, hE ▸ Set.mem_univ _⟩⟩
    rw [dif_pos hne, dif_pos hm]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun e _ => ?_
      have heq : (∑ i, f i e.1) / (cap e : ℝ) =
          (∑ i, f i e.1) / (((cap ⟨e.1, e.2⟩ * U : ℕ) : ℝ) / U) := by
        rw [scaled_nat_div_eq _ U hU]
      rw [heq]
      exact Finset.le_sup'
        (f := fun e' : Fin m => (∑ i, f i e') / (((cap ⟨e', hE.symm ▸ Set.mem_univ e'⟩ * U : ℕ) : ℝ) / U))
        (Finset.mem_univ e.1)
    · refine Finset.sup'_le _ _ fun e _ => ?_
      rw [scaled_nat_div_eq _ U hU]
      exact Finset.le_sup' (f := fun e' : G.edgeSet => (∑ i, f i e'.1) / (cap e' : ℝ))
        (Finset.mem_univ ⟨e, hE.symm ▸ Set.mem_univ e⟩)
  · have hne : ¬ Nonempty G.edgeSet := fun ⟨e⟩ => hm (Nat.pos_of_ne_zero (by have := e.1.isLt; omega))
    rw [dif_neg hne, dif_neg hm]

private theorem nonnegDiff_commFlow_eq {k m : ℕ} (y : InnerOut)
    (hD : 0 < y.2.1)
    (hnn : ∀ i : Fin k, ∀ e : Fin m, 0 ≤ Output.commFlow y (k := k) (m := m) i e) :
    ∀ i : Fin k, ∀ e : Fin m,
      ((((nonnegDiff (y.2.2.1.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (y.2.1 : ℚ) : ℚ) : ℝ) =
        Output.commFlow y (k := k) (m := m) i e := by
  intro i e
  have hDpos : (0 : ℝ) < (y.2.1 : ℝ) := by exact_mod_cast hD
  have hi := hnn i e
  unfold Output.commFlow readNumber at hi ⊢
  set p := y.2.2.1.getD (i.val * m + e.val) (0, 0)
  have hge : (p.2 : ℝ) ≤ (p.1 : ℝ) := by
    have h1 := (div_nonneg_iff.mp hi).resolve_right (fun h => by linarith)
    linarith
  have hle : p.2 ≤ p.1 := by exact_mod_cast hge
  unfold nonnegDiff
  push_cast
  rw [Nat.cast_sub hle]

private theorem log_poly_bound {a b : ℕ} (ha : a ≤ 64 * b ^ 2) (_ : 2 ≤ b) :
    Nat.clog 2 a + 1 ≤ 12 * (Nat.log 2 b + 1) := by
  have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
  have h2 : b ^ 2 ≤ (2 ^ (Nat.log 2 b + 1)) ^ 2 := Nat.pow_le_pow_left h1.le 2
  rw [← pow_mul] at h2
  have h3 : 64 * b ^ 2 ≤ 2 ^ (2 * (Nat.log 2 b + 1) + 6) := by
    rw [pow_add, show 2 ^ 6 = 64 by decide, Nat.mul_comm 2 (Nat.log 2 b + 1)]; omega
  have hcl : Nat.clog 2 a ≤ 2 * (Nat.log 2 b + 1) + 6 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (ha.trans h3)
  omega

private theorem logInput_bound {A : Type*} [Code A ℕ] (x : A) {b : ℕ}
    (hb : 2 ≤ b) (hmet : inputMetric x ≤ 64 * b ^ 2) :
    TDMachine.logInputSize x ≤ 12 * (Nat.log 2 b + 1) := by
  change Nat.log 2 (inputMetric x) + 1 ≤ 12 * (Nat.log 2 b + 1)
  have hle : Nat.log 2 (inputMetric x) ≤ Nat.clog 2 (inputMetric x) := Nat.log_le_clog 2 _
  exact (Nat.add_le_add_right hle 1).trans (log_poly_bound hmet hb)

private theorem log_post_le_Clog {zM xM mv Cw dw : ℕ}
    (hz : zM + 2 < Cw * (xM + 2) ^ dw) (hxm : xM ≤ mv) :
    Nat.log 2 (2 * zM + 2) + 2 ≤
      (Nat.log 2 (2 * Cw + 2) + 2 * dw + 4) * (Nat.log 2 mv + 1) := by
  have hlt_mv : mv < 2 ^ (Nat.log 2 mv + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) mv
  have h2_le : 2 ≤ 2 ^ (Nat.log 2 mv + 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ Nat.log 2 mv + 1 by omega)
    simpa using this
  have hmv2 : mv + 2 ≤ 2 ^ (2 * (Nat.log 2 mv + 1)) := by
    have h1 : mv + 2 ≤ 2 * 2 ^ (Nat.log 2 mv + 1) := by omega
    have h2 : 2 * 2 ^ (Nat.log 2 mv + 1) ≤ 2 ^ (Nat.log 2 mv + 1) * 2 ^ (Nat.log 2 mv + 1) :=
      Nat.mul_le_mul_right _ h2_le
    have h3 : 2 ^ (Nat.log 2 mv + 1) * 2 ^ (Nat.log 2 mv + 1) = 2 ^ (2 * (Nat.log 2 mv + 1)) := by
      rw [← pow_add, two_mul]
    omega
  have hpow_mv : (xM + 2) ^ dw ≤ 2 ^ (2 * dw * (Nat.log 2 mv + 1)) := by
    calc (xM + 2) ^ dw ≤ (mv + 2) ^ dw := Nat.pow_le_pow_left (by omega) dw
      _ ≤ (2 ^ (2 * (Nat.log 2 mv + 1))) ^ dw := Nat.pow_le_pow_left hmv2 dw
      _ = 2 ^ (2 * (Nat.log 2 mv + 1) * dw) := (pow_mul _ _ _).symm
      _ = 2 ^ (2 * dw * (Nat.log 2 mv + 1)) := by congr 1; ring
  have hCw : 2 * Cw < 2 ^ (Nat.log 2 (2 * Cw + 2) + 1) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * Cw + 2); omega
  have h2z : 2 * zM + 2 ≤ 2 ^ (Nat.log 2 (2 * Cw + 2) + 1 + 2 * dw * (Nat.log 2 mv + 1)) := by
    rw [pow_add]
    calc 2 * zM + 2 ≤ 2 * (zM + 2) := by omega
      _ ≤ 2 * (Cw * (xM + 2) ^ dw) := Nat.mul_le_mul_left 2 hz.le
      _ = (2 * Cw) * (xM + 2) ^ dw := by ring
      _ ≤ 2 ^ (Nat.log 2 (2 * Cw + 2) + 1) * 2 ^ (2 * dw * (Nat.log 2 mv + 1)) :=
          Nat.mul_le_mul hCw.le hpow_mv
  have hlog : Nat.log 2 (2 * zM + 2) ≤ Nat.log 2 (2 * Cw + 2) + 1 + 2 * dw * (Nat.log 2 mv + 1) := by
    have h1 := Nat.log_mono_right (b := 2) h2z
    rw [Nat.log_pow (by decide : 1 < 2)] at h1
    exact h1
  have h1le : 1 ≤ Nat.log 2 mv + 1 := by omega
  have hdist : (Nat.log 2 (2 * Cw + 2) + 2 * dw + 4) * (Nat.log 2 mv + 1) =
      (Nat.log 2 (2 * Cw + 2) + 4) * (Nat.log 2 mv + 1) + 2 * dw * (Nat.log 2 mv + 1) := by ring
  have hge : Nat.log 2 (2 * Cw + 2) + 4 ≤ (Nat.log 2 (2 * Cw + 2) + 4) * (Nat.log 2 mv + 1) :=
    Nat.le_mul_of_pos_right _ h1le
  omega

private theorem metric_bits_le_replicate {inL : List ℕ} {r : ℕ} (b : Fin r → Fin 2) :
    inputMetric (inL, List.ofFn fun i : Fin r => (b i).val) ≤
      inputMetric (inL, List.replicate r 1) := by
  let bitsL : List ℕ := List.ofFn fun i : Fin r => (b i).val
  refine inputMetric_le_of_bounds _ ?_ ?_
  · have hl1 : (Code.encode (Value := ℕ) (inL, bitsL)).length =
        (Code.encode (Value := ℕ) (inL, List.replicate r 1)).length := by
      change (Code.encode (Value := ℕ) inL ++ Code.encode (Value := ℕ) bitsL).length =
        (Code.encode (Value := ℕ) inL ++ Code.encode (Value := ℕ) (List.replicate r 1)).length
      simp [code_list_nat, bitsL]
    rw [hl1]; exact length_le_inputMetric _
  · intro v hv
    change v ∈ Code.encode (Value := ℕ) inL ++ Code.encode (Value := ℕ) bitsL at hv
    rw [List.mem_append] at hv
    rcases hv with hv1 | hv2
    · exact le_inputMetric _ (by change v ∈ Code.encode (Value := ℕ) inL ++ _; simp [hv1])
    · rw [code_list_nat, List.mem_cons] at hv2
      rcases hv2 with rfl | hv2
      · exact le_inputMetric _ (by
          change bitsL.length ∈ Code.encode (Value := ℕ) inL ++ Code.encode (Value := ℕ) (List.replicate r 1)
          simp [code_list_nat, bitsL])
      · simp only [bitsL, List.mem_ofFn] at hv2; obtain ⟨i, rfl⟩ := hv2
        have h1 : (b i).val ≤ 1 := by have := (b i).isLt; omega
        have hlen1 : 1 ≤ (Code.encode (Value := ℕ) (inL, List.replicate r 1)).length := by
          change 1 ≤ (Code.encode (Value := ℕ) inL ++ _).length; simp [code_list_nat]
        exact h1.trans (hlen1.trans (length_le_inputMetric _))

private theorem metric_pair_le_add {A B : Type*} [Code A ℕ] [Code B ℕ] (a : A) (b : B) :
    inputMetric (a, b) ≤ inputMetric a + inputMetric b := by
  refine inputMetric_le_of_bounds _ ?_ ?_
  · change (Code.encode (Value := ℕ) a ++ Code.encode (Value := ℕ) b).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add (length_le_inputMetric _) (length_le_inputMetric _)
  · intro v hv
    change v ∈ Code.encode (Value := ℕ) a ++ Code.encode (Value := ℕ) b at hv
    rw [List.mem_append] at hv
    rcases hv with h1 | h2
    · exact (le_inputMetric _ h1).trans (Nat.le_add_right _ _)
    · exact (le_inputMetric _ h2).trans (Nat.le_add_left _ _)

private theorem padMeta_metric_le {k m mv M : ℕ}
    (hk : k ≤ M) (hm : m ≤ M) (hmv : mv ≤ 10 * M + 20) :
    inputMetric (padMeta [1, k, m, mv]) ≤ 12 * (M + 2) ^ 3 + 30 := by
  have hlog : Nat.log 2 mv + 1 ≤ 11 * (M + 2) := by
    have := Nat.log_le_self 2 mv; omega
  have hpadL : padMetaLen [1, k, m, mv] ≤ 11 * (M + 2) ^ 3 := by
    dsimp only [padMetaLen]
    calc (k + 1) * (m + 1) * (Nat.log 2 mv + 1)
        ≤ (M + 2) * (M + 2) * (11 * (M + 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hlog
      _ = 11 * (M + 2) ^ 3 := by ring
  have hpow3 : M + 2 ≤ (M + 2) ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < M + 2 by omega) (show 1 ≤ 3 by decide)
    simpa only [pow_one] using this
  refine inputMetric_le_of_bounds _ ?_ ?_
  · rw [code_list_nat]; unfold padMeta; simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]
    omega
  · intro v hv; rw [code_list_nat] at hv; unfold padMeta at hv
    simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | (rfl | rfl | rfl | rfl) | ⟨_, rfl⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]; omega
    · omega
    · omega
    · omega
    · omega
    · omega

private theorem padMeta_zero_metric_le :
    inputMetric (padMeta [0, 0, 0, 0]) ≤ 10 := by
  refine inputMetric_le_of_bounds _ (by rw [code_list_nat]; simp [padMeta, padMetaLen]) ?_
  intro v hv; rw [code_list_nat] at hv; simp [padMeta, padMetaLen] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem WPost_poly_helper {X : Type*} [Code X ℕ]
    (WPre bitsOf : X → ℕ) (innerInOf : X → List ℕ) (COut dOut : ℕ)
    (hPre : ∃ C1 d1 : ℕ, ∀ x, WPre x + bitsOf x ≤ C1 * (inputMetric x + 2) ^ d1)
    (hIn : ∃ C2 d2 : ℕ, ∀ x, inputMetric (innerInOf x, List.replicate (bitsOf x) 1) ≤ C2 * (inputMetric x + 2) ^ d2) :
    let WPost : X → ℕ := fun x =>
      (COut * (inputMetric (innerInOf x, List.replicate (bitsOf x) 1) + 2) ^ dOut +
        12 * (inputMetric x + 2) ^ 3 + 40) ^ 2 + 10
    ∃ C d : ℕ, ∀ x, WPre x + WPost x + bitsOf x ≤ C * (inputMetric x + 2) ^ d := by
  dsimp only
  obtain ⟨C1, d1, h1⟩ := hPre
  obtain ⟨C2, d2, h2⟩ := hIn
  let dMid := max (dOut * d2) 3
  let D := max d1 (2 * dMid)
  let K := COut * (C2 + 2) ^ dOut + 52
  refine ⟨C1 + K ^ 2 + 20, D, fun x => ?_⟩
  have h1p : 1 ≤ (inputMetric x + 2) ^ D := Nat.pow_pos (by omega)
  have hpd1 : (inputMetric x + 2) ^ d1 ≤ (inputMetric x + 2) ^ D := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hpd2 : (inputMetric x + 2) ^ (2 * dMid) ≤ (inputMetric x + 2) ^ D := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h1m : 1 ≤ (inputMetric x + 2) ^ d2 := Nat.pow_pos (by omega)
  have hadd2 : inputMetric (innerInOf x, List.replicate (bitsOf x) 1) + 2 ≤ (C2 + 2) * (inputMetric x + 2) ^ d2 := by
    have := h2 x; have e1 : (C2 + 2) * (inputMetric x + 2) ^ d2 = C2 * (inputMetric x + 2) ^ d2 + 2 * (inputMetric x + 2) ^ d2 := by ring
    omega
  have hpowOut : (inputMetric (innerInOf x, List.replicate (bitsOf x) 1) + 2) ^ dOut ≤
      (C2 + 2) ^ dOut * (inputMetric x + 2) ^ (dOut * d2) := by
    calc _ ≤ ((C2 + 2) * (inputMetric x + 2) ^ d2) ^ dOut := Nat.pow_le_pow_left hadd2 _
      _ = (C2 + 2) ^ dOut * ((inputMetric x + 2) ^ d2) ^ dOut := mul_pow _ _ _
      _ = (C2 + 2) ^ dOut * (inputMetric x + 2) ^ (dOut * d2) := by rw [← pow_mul, Nat.mul_comm d2 dOut]
  have hpa : (inputMetric x + 2) ^ (dOut * d2) ≤ (inputMetric x + 2) ^ dMid := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hpb : (inputMetric x + 2) ^ 3 ≤ (inputMetric x + 2) ^ dMid :=
    Nat.pow_le_pow_right (by omega) (le_max_right (dOut * d2) 3)
  have hbase : COut * (inputMetric (innerInOf x, List.replicate (bitsOf x) 1) + 2) ^ dOut +
      12 * (inputMetric x + 2) ^ 3 + 40 ≤ K * (inputMetric x + 2) ^ dMid := by
    have h1' : 1 ≤ (inputMetric x + 2) ^ dMid := Nat.pow_pos (by omega)
    have hm1 : COut * (inputMetric (innerInOf x, List.replicate (bitsOf x) 1) + 2) ^ dOut ≤
        COut * (C2 + 2) ^ dOut * (inputMetric x + 2) ^ dMid := by
      calc _ ≤ COut * ((C2 + 2) ^ dOut * (inputMetric x + 2) ^ (dOut * d2)) := Nat.mul_le_mul_left COut hpowOut
        _ = COut * (C2 + 2) ^ dOut * (inputMetric x + 2) ^ (dOut * d2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hpa
    have hdist : K * (inputMetric x + 2) ^ dMid =
        COut * (C2 + 2) ^ dOut * (inputMetric x + 2) ^ dMid + 52 * (inputMetric x + 2) ^ dMid := by dsimp only [K]; ring
    omega
  have hsq : (COut * (inputMetric (innerInOf x, List.replicate (bitsOf x) 1) + 2) ^ dOut +
      12 * (inputMetric x + 2) ^ 3 + 40) ^ 2 ≤ K ^ 2 * (inputMetric x + 2) ^ (2 * dMid) := by
    calc _ ≤ (K * (inputMetric x + 2) ^ dMid) ^ 2 := Nat.pow_le_pow_left hbase 2
      _ = K ^ 2 * ((inputMetric x + 2) ^ dMid) ^ 2 := mul_pow _ _ _
      _ = K ^ 2 * (inputMetric x + 2) ^ (2 * dMid) := by rw [← pow_mul, Nat.mul_comm dMid 2]
  have hPre_x := (h1 x).trans (Nat.mul_le_mul_left C1 hpd1)
  have hSq_x := hsq.trans (Nat.mul_le_mul_left (K ^ 2) hpd2)
  have hdist : (C1 + K ^ 2 + 20) * (inputMetric x + 2) ^ D =
      C1 * (inputMetric x + 2) ^ D + K ^ 2 * (inputMetric x + 2) ^ D + 20 * (inputMetric x + 2) ^ D := by ring
  omega

private theorem inv_pow_mono_rat {a : ℕ} {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    (1 : ℚ) / (B : ℚ) ^ a ≤ 1 / (A : ℚ) ^ a := by
  have hAp : (0 : ℚ) < (A : ℚ) ^ a := pow_pos (by exact_mod_cast hA) a
  have hle : (A : ℚ) ^ a ≤ (B : ℚ) ^ a := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hAB) a
  exact one_div_le_one_div_of_le hAp hle

/-! ## 1. `kCommodityPairFlow` -/

def validPairSpec : PairInput → Option MultiFlowOutput → Prop := fun x output =>
  let ⟨n, m, k, G, cap, comm, eps⟩ := x
  G.vertexSet = Set.univ → G.edgeSet = Set.univ →
  1 ≤ k → 0 < eps → eps ≤ 1 →
  (∀ e, 1 ≤ cap e) →
  (∀ i, 1 ≤ (comm i).2.2) →
  ∀ (hsrc : ∀ i, (comm i).1 < n) (hsink : ∀ i, (comm i).2.1 < n),
  (∀ i, (comm i).1 ≠ (comm i).2.1) →
    let src : Fin k → Fin n := fun i => ⟨(comm i).1, hsrc i⟩
    let sink : Fin k → Fin n := fun i => ⟨(comm i).2.1, hsink i⟩
    let dem : Fin k → ℝ := fun i => ((comm i).2.2 : ℝ)
    let capR : G.edgeSet → ℝ := fun e => (cap e : ℝ)
    match output with
    | none => ¬ ∃ g, PairFeasible' G src sink dem g
    | some out =>
        ∃ f : Fin k → Fin m → ℚ, out = ⟨k, m, f⟩ ∧
          let fR : Fin k → Fin m → ℝ := fun i e => (f i e : ℝ)
          PairFeasible' G src sink dem fR ∧
          ∀ g, PairFeasible' G src sink dem g →
            congestion' G capR fR ≤ (1 + (eps : ℝ)) * congestion' G capR g

private theorem pairInnerInOf_mem_le (x : PairInput) {v : ℕ} (hv : v ∈ pairInnerInOf x) :
    v ≤ (inputMetric x + 2) ^ 3 + 10 := by
  unfold pairInnerInOf at hv
  have hpow13 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 3 by decide)
    simpa only [pow_one] using this
  have hpow23 : (inputMetric x + 2) ^ 2 ≤ (inputMetric x + 2) ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  by_cases hvalid : isValidPair x = true
  · rcases x with ⟨n, m, k, G, cap, comm, eps⟩
    have hall := hvalid; simp only [isValidPair, decide_eq_true_eq] at hall
    have hd : pairDataOf ⟨n, m, k, G, cap, comm, eps⟩ =
        mkPairData cap comm eps hall.2.1 (fun i => (hall.2.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2.2 i).2.1) := by
      unfold pairDataOf; rw [dif_pos hvalid]
    rw [hd, code_pairSections] at hv
    have hmem : ∀ w ∈ Code.encode (Value := ℕ) (⟨n, m, k, G, cap, comm, eps⟩ : PairInput), w ≤ inputMetric _ :=
      fun w hw => le_inputMetric _ hw
    have hn : n ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := hmem _ (by rw [code_pairInput]; simp)
    have hm : m ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := hmem _ (by rw [code_pairInput]; simp)
    have hk : k ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := hmem _ (by rw [code_pairInput]; simp)
    have hEN : eps.num.natAbs ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := hmem _ (by rw [code_pairInput]; simp)
    have hED : eps.den ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := hmem _ (by rw [code_pairInput]; simp)
    have hMle : pairMaxM cap comm ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := by
      unfold pairMaxM
      refine max_le (sSup_range_le _ fun e => hmem _ (by
        rw [code_pairInput]; simp only [List.mem_append, List.mem_cons]
        left; left; right; right; exact List.mem_map_of_mem (by simp)))
        (sSup_range_le _ fun i => hmem _ (by
          rw [code_pairInput]; simp only [List.mem_append, List.mem_cons]
          left; right; right; rw [List.mem_flatten]
          exact ⟨[(comm i).1, (comm i).2.1, (comm i).2.2], List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩))
    set Meff := max 1 (pairMaxM cap comm)
    set U := Meff * eps.den
    have hMeff_le : Meff ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2 := by dsimp only [Meff]; omega
    have hU_le2 : U ≤ (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) ^ 2 := by
      dsimp only [U]; rw [sq]; exact Nat.mul_le_mul hMeff_le (by omega)
    have hEps_le2 : eps.num.natAbs * Meff ≤ (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) hMeff_le
    simp only [mkPairData, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (((((h1 | h2) | h3) | h4) | h5) | h6)
    · dsimp only [U, Meff] at hU_le2 hEps_le2 ⊢
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rw [List.mem_flatten] at h2; obtain ⟨l, hl, hv'⟩ := h2
      rw [List.mem_ofFn] at hl; obtain ⟨e, rfl⟩ := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl | rfl | rfl
      · omega
      · have := (G.endpoints ⟨e, hall.2.1 ▸ Set.mem_univ e⟩).1.isLt; omega
      · have := (G.endpoints ⟨e, hall.2.1 ▸ Set.mem_univ e⟩).2.isLt; omega
      · have hc : cap ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) :=
          (le_sSup_range cap _).trans ((le_max_left _ _).trans hMle)
        have hmul : cap ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ * U ≤ (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) ^ 3 := by
          calc cap ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ * U
              ≤ (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) *
                (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) ^ 2 :=
                Nat.mul_le_mul (by omega) hU_le2
            _ = (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) ^ 3 := by ring
        dsimp only [U, Meff] at hmul ⊢; omega
    · subst h3; omega
    · rw [List.mem_flatten] at h4; obtain ⟨l, hl, hv'⟩ := h4
      rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl | rfl
      · omega
      · have := (hall.2.2.2.2.2.2.2 i).1; omega
      · have := (hall.2.2.2.2.2.2.2 i).2.1; omega
    · subst h5; omega
    · rw [List.mem_flatten] at h6; obtain ⟨l, hl, hv'⟩ := h6
      rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl
      · omega
      · have hd1 : (comm i).2.2 ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) :=
          (le_sSup_range (fun j => (comm j).2.2) i).trans ((le_max_right _ _).trans hMle)
        have hmul : (comm i).2.2 * U ≤ (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) ^ 3 := by
          calc (comm i).2.2 * U
              ≤ (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) *
                (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) ^ 2 :=
                Nat.mul_le_mul (by omega) hU_le2
            _ = (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) ^ 3 := by ring
        dsimp only [U, Meff] at hmul ⊢; omega
  · have hd : pairDataOf x = KCommodityPairData.emptyData := by unfold pairDataOf; rw [dif_neg hvalid]
    rw [hd, code_pairSections] at hv
    simp only [KCommodityPairData.emptyData, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatten, List.mem_ofFn] at hv
    rcases hv with (((((h1 | ⟨_, ⟨e, rfl⟩, _⟩) | rfl) | ⟨_, ⟨i, rfl⟩, hl⟩) | rfl) | ⟨_, ⟨i, rfl⟩, hl⟩)
    · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · exact Fin.elim0 e
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> omega

private theorem pairInput_metric_le_maxVal (x : PairInput) (hval : isValidPair x = true) :
    inputMetric x ≤ pairMaxVal x := by
  classical
  rcases x with ⟨n, m, k, G, cap, comm, eps⟩
  simp only [isValidPair, decide_eq_true_eq] at hval
  obtain ⟨hV, hE, hk1, hePos, heLe, _, _, hst⟩ := hval
  obtain ⟨hnn, _, heNle⟩ := (rat_pos_le_one_iff eps).mp ⟨hePos, heLe⟩
  have hvC : G.vertexSet.toFinite.toFinset.card = n := by rw [← code_set_fin_eq_univ_iff]; exact hV
  have heC : G.edgeSet.toFinite.toFinset.card = m := by rw [← code_set_fin_eq_univ_iff]; exact hE
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = m := by
    rw [Finset.length_sort]; have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
    rw [h1, Finset.card_univ]; have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
    have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
      apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp
    omega
  refine inputMetric_le_of_bounds _ ?_ ?_
  · rw [code_pairInput]
    have hepL : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
        let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * m := by
      rw [List.length_flatten, List.map_map]
      have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
          (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) = List.replicate m 2 := by
        apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hcardSub]); intro i _ _; simp
      rw [hc, List.sum_replicate, smul_eq_mul]; omega
    have hcomL : (List.ofFn fun i : Fin k => [(comm i).1, (comm i).2.1, (comm i).2.2]).flatten.length = 3 * k := by
      rw [List.length_flatten, List.map_ofFn]
      have hc : (List.length ∘ fun i : Fin k => [(comm i).1, (comm i).2.1, (comm i).2.2]) = fun _ => 3 := by funext _; rfl
      have hr : (List.ofFn fun _ : Fin k => 3) = List.replicate k 3 := by
        apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
      rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, Finset.length_sort,
      hvC, heC, hcardSub, hepL, hcomL, pairMaxVal]
    omega
  · intro v hv; rw [code_pairInput] at hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    dsimp only [pairMaxVal]
    rcases hv with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
    · rcases h1 with rfl | rfl | rfl <;> omega
    · rcases h2 with rfl | h2
      · simp only [List.length_map, Finset.length_sort, hvC]; omega
      · rw [List.mem_map] at h2; obtain ⟨u, _, rfl⟩ := h2; have := u.isLt; omega
    · rcases h3 with rfl | h3
      · simp only [List.length_map, Finset.length_sort, heC]; omega
      · rw [List.mem_map] at h3; obtain ⟨e, _, rfl⟩ := h3; have := e.isLt; omega
    · rcases h4 with rfl | h4
      · omega
      · rw [List.mem_flatten] at h4; obtain ⟨l, hl, hv'⟩ := h4
        rw [List.mem_map] at hl; obtain ⟨e, _, rfl⟩ := hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | rfl
        · have := (G.endpoints e).1.isLt; omega
        · have := (G.endpoints e).2.isLt; omega
    · rcases h5 with rfl | h5
      · omega
      · rw [List.mem_map] at h5; obtain ⟨e, _, rfl⟩ := h5
        have := (le_sSup_range cap e).trans (le_max_left _ (sSup (Set.range fun i => (comm i).2.2)))
        change cap e ≤ n + 4 * m + 3 * k + 11 + pairMaxM cap comm + eps.den
        unfold pairMaxM; omega
    · rcases h6 with rfl | h6
      · omega
      · rw [List.mem_flatten] at h6; obtain ⟨l, hl, hv'⟩ := h6
        rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | rfl | rfl
        · have := (hst i).1; omega
        · have := (hst i).2.1; omega
        · have := (le_sSup_range (fun j => (comm j).2.2) i).trans (le_max_right (sSup (Set.range cap)) _)
          change (comm i).2.2 ≤ n + 4 * m + 3 * k + 11 + pairMaxM cap comm + eps.den
          unfold pairMaxM; omega
    · rcases h7 with rfl | rfl | rfl
      · simp [hnn]
      · omega
      · omega

private theorem pair_m_pos_of_feasible {d : KCommodityPairData} {f : Fin d.k → Fin d.m → ℝ}
    (hk : 1 ≤ d.k) (hd : 1 ≤ d.demand ⟨0, hk⟩) (hU : 1 ≤ d.U) (hfeas : d.Feasible f) :
    0 < d.m := by
  by_contra hm0
  have hm : d.m = 0 := by omega
  have h0 := hfeas.2 ⟨0, hk⟩ (d.sink ⟨0, hk⟩)
  simp only [↓reduceIte] at h0
  have hz : d.graph.inflow (f ⟨0, hk⟩) (d.sink ⟨0, hk⟩) = 0 := by
    unfold BlockFlow.Digraph.inflow
    exact Finset.sum_eq_zero fun e _ => Fin.elim0 (hm ▸ e)
  rw [hz] at h0
  have hdpos : (0 : ℝ) < (d.demand ⟨0, hk⟩ : ℝ) / d.U :=
    div_pos (by exact_mod_cast hd) (by exact_mod_cast hU)
  exact hdpos.ne h0

set_option maxHeartbeats 1600000 in
-- Channel bridge combining pre-codec, metadata-padded solver certificate, and rational post-codec.
theorem kCommodityPairFlow (a : ℕ) (spec : IOSpec PairInput (Option MultiFlowOutput))
    (hspec : ∀ x y, validPairSpec x y → spec.valid x y) :
    ∃ c d, (tdWordRAM.withChannel [.less, .add, .sub, .mul, .div]).SolvableZeroError
      uniformWordStream spec
      (fun ⟨n, m, k, _, cap, comm, eps⟩ =>
        let M := max (sSup (Set.range cap)) (sSup (Set.range fun i => (comm i).2.2))
        c * ((k + 1) * (n + m + 1)) * (eps.den / eps.num.toNat + 1) *
          (Nat.log 2 ((k + 1) * (n + m + 1) + M + eps.den + 2) + 1) ^ d)
      (fun ⟨n, m, k, _, _, _, _⟩ => 1 - 1 / ((k * (n + m) + 2 : ℝ)) ^ a) := by
  classical
  obtain ⟨time, bits, B, run, pSol, solBudget, ⟨solCert⟩, hle, hfail, hcorr, hbud⟩ :=
    BlockFlow.Word.Applications.Multi.tKCommodityPair a
  let wrappedCert := Certificate.wrapPadMeta solCert
  obtain ⟨COut, dOut, hOutBound⟩ := cert_output_poly solCert
  let dTot := max time.degree bits.degree + 2
  let logU : PairInput → ℕ := fun ⟨n, m, k, _, cap, comm, eps⟩ =>
    Nat.log 2 ((k + 1) * (n + m + 1) + pairMaxM cap comm + eps.den + 2) + 1
  let budget : PairInput → ℕ := fun x =>
    let ⟨n, m, k, _, _, _, eps⟩ := x
    ((k + 1) * (n + m + 1)) * (eps.den / eps.num.toNat + 1) * (logU x) ^ dTot
  let WPost : PairInput → ℕ := fun x =>
    (COut * (inputMetric (pairInnerInOf x, List.replicate (pairBitsOf bits x) 1) + 2) ^ dOut +
      12 * (inputMetric x + 2) ^ 3 + 40) ^ 2 + 10
  have hWPost1 : ∀ x, 1 ≤ WPost x := fun _ => by dsimp only [WPost]; omega
  have hWPostBound : ∀ x (b : Fin (pairBitsOf bits x) → Fin 2),
      (inputMetric (padMeta (pairMetaOf x), run (pairInnerInOf x, List.ofFn fun i => (b i).val)) + 2) ^ 2 + 10 < WPost x := by
    intro x b
    let bitsL : List ℕ := List.ofFn fun i => (b i).val
    have hOut := (hOutBound (pairInnerInOf x, bitsL)).trans
      (Nat.mul_le_mul_left COut (Nat.pow_le_pow_left (Nat.add_le_add_right (metric_bits_le_replicate b) 2) dOut))
    have hMeta : inputMetric (padMeta (pairMetaOf x)) ≤ 12 * (inputMetric x + 2) ^ 3 + 30 := by
      unfold pairMetaOf; split_ifs with hv
      · rcases x with ⟨n, m, k, G, cap, comm, eps⟩
        have hm1 : k ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := le_inputMetric _ (by rw [code_pairInput]; simp)
        have hm2 : m ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := le_inputMetric _ (by rw [code_pairInput]; simp)
        have hm3 : pairMaxVal ⟨n, m, k, G, cap, comm, eps⟩ ≤ 10 * inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 20 := by
          have hn : n ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := le_inputMetric _ (by rw [code_pairInput]; simp)
          have hED : eps.den ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := le_inputMetric _ (by rw [code_pairInput]; simp)
          have hMle : pairMaxM cap comm ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := by
            unfold pairMaxM
            refine max_le (sSup_range_le _ fun e => le_inputMetric _ (by
              rw [code_pairInput]; simp only [List.mem_append, List.mem_cons]
              left; left; right; right; exact List.mem_map_of_mem (by simp)))
              (sSup_range_le _ fun i => le_inputMetric _ (by
                rw [code_pairInput]; simp only [List.mem_append, List.mem_cons]
                left; right; right; rw [List.mem_flatten]
                exact ⟨[(comm i).1, (comm i).2.1, (comm i).2.2], List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩))
          dsimp only [pairMaxVal]; omega
        exact padMeta_metric_le hm1 hm2 hm3
      · exact padMeta_zero_metric_le.trans (by omega)
    have hPair := metric_pair_le_add (padMeta (pairMetaOf x)) (run (pairInnerInOf x, bitsL))
    have hlt : inputMetric (padMeta (pairMetaOf x), run (pairInnerInOf x, bitsL)) + 2 <
        COut * (inputMetric (pairInnerInOf x, List.replicate (pairBitsOf bits x) 1) + 2) ^ dOut +
        12 * (inputMetric x + 2) ^ 3 + 40 := by omega
    have hsq := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    dsimp only [WPost, bitsL] at *; omega
  have hPrePostPoly : ∃ C d : ℕ, ∀ x : PairInput,
      WPrePair bits x + WPost x + pairBitsOf bits x ≤ C * (inputMetric x + 2) ^ d := by
    obtain ⟨C1, d1, h1⟩ := WPrePair_poly bits
    refine WPost_poly_helper (WPrePair bits) (pairBitsOf bits) pairInnerInOf COut dOut ⟨C1, d1, h1⟩
      ⟨25 + C1, max d1 3, fun x => ?_⟩
    have hb1 : pairBitsOf bits x ≤ C1 * (inputMetric x + 2) ^ d1 := (Nat.le_add_left _ _).trans (h1 x)
    have hdims : (pairDataOf x).m ≤ inputMetric x + 2 ∧ (pairDataOf x).k ≤ inputMetric x + 2 := by
      have hm : x.2.1 ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_⟩; rw [code_pairInput]; simp)
      have hk : x.2.2.1 ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_⟩; rw [code_pairInput]; simp)
      unfold pairDataOf; split_ifs
      · rcases x with ⟨_,_,_,_,_,_,_⟩; dsimp only [mkPairData] at *; omega
      · simp [KCommodityPairData.emptyData]
    have hsecL : (pairInnerInOf x).length = 11 + 4 * (pairDataOf x).m + 5 * (pairDataOf x).k :=
      code_pairSections_length (pairDataOf x)
    have hpow1 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ max d1 3 := by
      have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) ((show 1 ≤ 3 by decide).trans (le_max_right d1 3))
      simpa using this
    have hpow3 : (inputMetric x + 2) ^ 3 ≤ (inputMetric x + 2) ^ max d1 3 := Nat.pow_le_pow_right (by omega) (le_max_right d1 3)
    have hpowd1 : (inputMetric x + 2) ^ d1 ≤ (inputMetric x + 2) ^ max d1 3 := Nat.pow_le_pow_right (by omega) (le_max_left d1 3)
    have hC1 : C1 * (inputMetric x + 2) ^ d1 ≤ C1 * (inputMetric x + 2) ^ max d1 3 := Nat.mul_le_mul_left C1 hpowd1
    have hdist : (25 + C1) * (inputMetric x + 2) ^ max d1 3 =
        25 * (inputMetric x + 2) ^ max d1 3 + C1 * (inputMetric x + 2) ^ max d1 3 := by ring
    refine inputMetric_le_of_bounds _ ?_ ?_
    · change (Code.encode (Value := ℕ) (pairInnerInOf x) ++
        Code.encode (Value := ℕ) (List.replicate (pairBitsOf bits x) 1)).length ≤ _
      rw [List.length_append, code_list_nat, code_list_nat]; simp only [List.length_cons, List.length_replicate, hsecL]; omega
    · intro v hv
      change v ∈ Code.encode (Value := ℕ) (pairInnerInOf x) ++
        Code.encode (Value := ℕ) (List.replicate (pairBitsOf bits x) 1) at hv
      rw [List.mem_append, code_list_nat, code_list_nat] at hv
      simp only [List.mem_cons, List.mem_replicate] at hv
      rcases hv with (rfl | hv1) | (rfl | ⟨_, rfl⟩)
      · omega
      · have := pairInnerInOf_mem_le x hv1; omega
      · simp only [List.length_replicate]; omega
      · omega
  obtain ⟨Cw, dw, hCw⟩ := hPrePostPoly
  let Clog := Nat.log 2 (2 * Cw + 2) + 2 * dw + 4
  let Kinv := solBudget (Code.encode (Value := ℕ) KCommodityPairData.emptyData.sections, []) + 80
  have hBoundAll : ∃ M : ℕ, ∀ x : PairInput,
      (∀ b : Fin (pairBitsOf bits x) → Fin 2,
        solBudget (pairInnerInOf x, List.ofFn fun i => (b i).val) + padMetaBudget (pairMetaOf x) ≤ M * budget x) ∧
      (Code.encode (Value := ℕ) x).length + pairBitsOf bits x +
        (if pairBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ M * budget x := by
    refine ⟨12000 * time.factor * 12 ^ time.degree + Kinv + 200, fun x => ?_⟩
    rcases x with ⟨n, m, k, G, cap, comm, eps⟩
    set x : PairInput := ⟨n, m, k, G, cap, comm, eps⟩
    set q : ℕ := eps.den / eps.num.toNat
    have hlog1 : 1 ≤ logU x := by dsimp only [logU]; omega
    have hbud1 : 1 ≤ budget x := by
      dsimp only [budget]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.pow_pos hlog1)
    have hlen_x : (Code.encode (Value := ℕ) x).length ≤ 12 * ((k + 1) * (n + m + 1)) := by
      dsimp only [x]; rw [code_pairInput]
      have hvC : G.vertexSet.toFinite.toFinset.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ G.vertexSet.toFinite.toFinset
      have heC : G.edgeSet.toFinite.toFinset.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ G.edgeSet.toFinite.toFinset
      have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = G.edgeSet.toFinite.toFinset.card := by
        rw [Finset.length_sort]; have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
        rw [h1, Finset.card_univ]; have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
        have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
          apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp
        omega
      have hepL : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * G.edgeSet.toFinite.toFinset.card := by
        rw [List.length_flatten, List.map_map]
        have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
            (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) =
            List.replicate G.edgeSet.toFinite.toFinset.card 2 := by
          apply List.ext_getElem (by simp [hcardSub]); intro i _ _; simp
        rw [hc, List.sum_replicate, smul_eq_mul]; omega
      have hcomL : (List.ofFn fun i : Fin k => [(comm i).1, (comm i).2.1, (comm i).2.2]).flatten.length = 3 * k := by
        rw [List.length_flatten, List.map_ofFn]
        have hc : (List.length ∘ fun i : Fin k => [(comm i).1, (comm i).2.1, (comm i).2.2]) = fun _ => 3 := by funext _; rfl
        have hr : (List.ofFn fun _ : Fin k => 3) = List.replicate k 3 := by
          apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
        rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, Finset.length_sort,
        hcardSub, hepL, hcomL]
      have h1 : n + 4 * m + 3 * k + 11 ≤ 12 * ((k + 1) * (n + m + 1)) := by nlinarith
      omega
    have hlen_b : (Code.encode (Value := ℕ) x).length ≤ 12 * budget x := by
      have h1 : (k + 1) * (n + m + 1) ≤ budget x := by
        dsimp only [budget]
        exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hlog1))
      omega
    by_cases hval : isValidPair x = true
    · have hall := hval; simp only [isValidPair, x, decide_eq_true_eq] at hall
      obtain ⟨hV, hE, hk1, hePos, heLe, hcaps, hdem, hst⟩ := hall
      obtain ⟨_, heN1, heNle⟩ := (rat_pos_le_one_iff eps).mp ⟨hePos, heLe⟩
      set Mval := pairMaxM cap comm
      set Meff := max 1 Mval
      set U := Meff * eps.den
      set epsInt := eps.num.natAbs * Meff
      set B0 := (k + 1) * (n + m + 1) + Mval + eps.den + 2
      have hlogU_eq : logU x = Nat.log 2 B0 + 1 := rfl
      have hB0_2 : 2 ≤ B0 := Nat.le_add_left 2 _
      have hB0_knm : (k + 1) * (n + m + 1) ≤ B0 := by dsimp only [B0]; omega
      have hB0_M : Mval ≤ B0 := by dsimp only [B0]; omega
      have hB0_den : eps.den ≤ B0 := by dsimp only [B0]; omega
      have hMeff1 : 1 ≤ Meff := le_max_left 1 Mval
      have hMeff_B0 : Meff ≤ B0 := by dsimp only [Meff]; omega
      have hU_B0 : U ≤ B0 ^ 2 := by dsimp only [U]; rw [sq]; exact Nat.mul_le_mul hMeff_B0 hB0_den
      have hq_eq : U / epsInt = q := div_eps_scaled_eq eps hePos Meff hMeff1
      have hB0_q : q + 1 ≤ B0 := by
        have hqle : q ≤ eps.den := Nat.div_le_self _ _
        dsimp only [B0]; omega
      have hd_eq : pairDataOf x = mkPairData cap comm eps hE (fun i => (hst i).1) (fun i => (hst i).2.1) := by
        unfold pairDataOf; dsimp only [x]; rw [dif_pos hval]
      have hlinB0 : B0 ≤ B0 ^ 2 := by
        have := Nat.pow_le_pow_right (show 0 < B0 by omega) (show 1 ≤ 2 by decide); simpa using this
      have hclM : Nat.clog 2 (m + 2) + 1 ≤ 12 * logU x := by
        rw [hlogU_eq]
        exact log_poly_bound (by have hm : m + 2 ≤ (k + 1) * (n + m + 1) + 2 := by nlinarith
                                 clear * - hm hB0_knm hlinB0; omega) hB0_2
      have hpExp_le : (pairDataOf x).pExp ≤ 48 * (q + 1) * logU x := by
        rw [hd_eq]; dsimp only [KCommodityPairData.pExp, mkPairData]
        change 4 * (U / epsInt + 1) * (Nat.clog 2 (m + 2) + 1) ≤ _
        rw [hq_eq]
        calc 4 * (q + 1) * (Nat.clog 2 (m + 2) + 1)
            ≤ 4 * (q + 1) * (12 * logU x) := Nat.mul_le_mul_left _ hclM
          _ = 48 * (q + 1) * logU x := by ring
      have hpExp_B0 : (pairDataOf x).pExp ≤ 8 * B0 ^ 2 := by
        rw [hd_eq]; dsimp only [KCommodityPairData.pExp, mkPairData]
        change 4 * (U / epsInt + 1) * (Nat.clog 2 (m + 2) + 1) ≤ _
        rw [hq_eq]
        have hcl : Nat.clog 2 (m + 2) ≤ m + 2 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
        have hmB : m + 3 ≤ 2 * B0 := by
          have hm : m ≤ (k + 1) * (n + m + 1) := by nlinarith
          have hB0_3 : 3 ≤ B0 := by
            have : 1 ≤ (k + 1) * (n + m + 1) := by nlinarith
            dsimp only [B0]; omega
          omega
        calc 4 * (q + 1) * (Nat.clog 2 (m + 2) + 1)
            ≤ 4 * B0 * (2 * B0) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hB0_q) (by clear * - hcl hmB; omega)
          _ = 8 * B0 ^ 2 := by ring
      have hR_le : PublicInput.R (pairInputOf x) ≤ 16 * B0 ^ 2 := by
        change (pairDataOf x).R ≤ _; unfold KCommodityPairData.R
        have hN_le : (pairDataOf x).N ≤ 2 * B0 ^ 2 := by
          rw [hd_eq]; dsimp only [KCommodityPairData.N, mkPairData]
          change 2 + k * n + k * m + U ≤ 2 * B0 ^ 2
          have h1 : k * n + k * m ≤ (k + 1) * (n + m + 1) := by nlinarith
          clear * - hB0_knm hU_B0 h1 hlinB0; omega
        clear * - hN_le hpExp_B0; omega
      have hlog_le : logScale (pairInputOf x) ≤ 12 * logU x := by
        rw [hlogU_eq]; exact log_poly_bound (by omega) hB0_2
      have hclP : Nat.clog 2 (pairDataOf x).pExp + 1 ≤ 12 * logU x := by
        rw [hlogU_eq]; exact log_poly_bound (by omega) hB0_2
      have hsz_le : PublicInput.size (pairInputOf x) ≤ 12000 * ((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ 2 := by
        change ((pairDataOf x).k * (pairDataOf x).n +
          (pairDataOf x).k * (pairDataOf x).m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 (pairDataOf x).pExp + 4)) +
          (pairDataOf x).m * (1 + (Nat.clog 2 (pairDataOf x).pExp + 4)) + 1) * (pairDataOf x).pExp *
          (Nat.sqrt (1 / 1) + 1) ≤ _
        have hsq11 : Nat.sqrt (1 / 1) + 1 = 2 := by decide
        have hsq1 : (1 : ℕ) ^ 2 = 1 := rfl
        have hkn : (pairDataOf x).k * (pairDataOf x).n ≤ (k + 1) * (n + m + 1) := by rw [hd_eq]; dsimp only [mkPairData]; nlinarith
        have hkm : (pairDataOf x).k * (pairDataOf x).m ≤ (k + 1) * (n + m + 1) := by rw [hd_eq]; dsimp only [mkPairData]; nlinarith
        have hm1 : (pairDataOf x).m ≤ (k + 1) * (n + m + 1) := by rw [hd_eq]; dsimp only [mkPairData]; nlinarith
        have h1s : 1 ≤ (k + 1) * (n + m + 1) := by nlinarith
        have hbr : (pairDataOf x).k * (pairDataOf x).n +
            (pairDataOf x).k * (pairDataOf x).m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 (pairDataOf x).pExp + 4)) +
            (pairDataOf x).m * (1 + (Nat.clog 2 (pairDataOf x).pExp + 4)) + 1 ≤
            10 * ((k + 1) * (n + m + 1)) * (12 * logU x) := by
          rw [hsq1, mul_one]; nlinarith
        rw [hsq11]
        calc _ ≤ (10 * ((k + 1) * (n + m + 1)) * (12 * logU x)) * (48 * (q + 1) * logU x) * 2 :=
              Nat.mul_le_mul_right 2 (Nat.mul_le_mul hbr hpExp_le)
          _ = 11520 * ((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ 2 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      have htime_le : time.eval (pairInputOf x) ≤ 12000 * time.factor * 12 ^ time.degree * budget x := by
        unfold Budget.eval
        have hpow : (logScale (pairInputOf x)) ^ time.degree ≤ 12 ^ time.degree * (logU x) ^ time.degree := by
          calc _ ≤ (12 * logU x) ^ time.degree := Nat.pow_le_pow_left hlog_le _
            _ = _ := mul_pow _ _ _
        have hpow2 : (logU x) ^ 2 * (logU x) ^ time.degree ≤ (logU x) ^ dTot := by
          rw [← pow_add]; exact Nat.pow_le_pow_right hlog1 (by dsimp only [dTot]; omega)
        calc time.factor * PublicInput.size (pairInputOf x) * (logScale (pairInputOf x)) ^ time.degree
            ≤ time.factor * (12000 * ((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ 2) *
              (12 ^ time.degree * (logU x) ^ time.degree) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz_le) hpow
          _ = 12000 * time.factor * 12 ^ time.degree *
              (((k + 1) * (n + m + 1)) * (q + 1) * ((logU x) ^ 2 * (logU x) ^ time.degree)) := by ring
          _ ≤ 12000 * time.factor * 12 ^ time.degree * budget x :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow2)
      have hmaxV_B0 : pairMaxVal x ≤ 12 * B0 := by
        dsimp only [pairMaxVal, x]
        have h1 : n + 4 * m + 3 * k + 11 ≤ 11 * ((k + 1) * (n + m + 1)) := by nlinarith
        dsimp only [B0, Mval] at *; omega
      have hlogIn : TDMachine.logInputSize x ≤ 12 * logU x := by
        rw [hlogU_eq]
        exact logInput_bound x hB0_2 ((pairInput_metric_le_maxVal x hval).trans (by omega))
      have hlogMV : Nat.log 2 (pairMaxVal x) + 1 ≤ 12 * logU x := by
        rw [hlogU_eq]
        exact (Nat.add_le_add_right (Nat.log_le_clog 2 _) 1).trans (log_poly_bound (by omega) hB0_2)
      have hbl_eq : pairBitsOf bits x = bits.eval (pairInputOf x) := by unfold pairBitsOf; rw [if_pos hval]
      have hpadB : padMetaBudget (pairMetaOf x) ≤ 140 * budget x := by
        have hm1 : pairMetaOf x = [1, k, m, pairMaxVal x] := by unfold pairMetaOf; rw [if_pos hval]
        rw [hm1]; simp only [padMetaBudget, padMetaLen, padMetaLog, List.length_cons, List.length_nil]
        have hkm1 : (k + 1) * (m + 1) ≤ (k + 1) * (n + m + 1) := Nat.mul_le_mul_left _ (by omega)
        have hlogD : logU x ≤ (logU x) ^ dTot := by
          have := Nat.pow_le_pow_right hlog1 (show 1 ≤ dTot by dsimp only [dTot]; omega); simpa using this
        have hprod : (k + 1) * (m + 1) * (Nat.log 2 (pairMaxVal x) + 1) ≤ 12 * budget x := by
          calc (k + 1) * (m + 1) * (Nat.log 2 (pairMaxVal x) + 1)
              ≤ ((k + 1) * (n + m + 1)) * (12 * logU x) := Nat.mul_le_mul hkm1 hlogMV
            _ = 12 * (((k + 1) * (n + m + 1)) * logU x) := by ring
            _ ≤ 12 * (((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ dTot) := by
                refine Nat.mul_le_mul_left 12 ?_
                calc ((k + 1) * (n + m + 1)) * logU x
                    ≤ ((k + 1) * (n + m + 1) * (q + 1)) * logU x :=
                      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
                  _ ≤ _ := Nat.mul_le_mul_left _ hlogD
        have hlogB : Nat.log 2 (pairMaxVal x) ≤ 12 * budget x := by
          have h1 : (Nat.log 2 (pairMaxVal x) + 1) ≤ (k + 1) * (m + 1) * (Nat.log 2 (pairMaxVal x) + 1) :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
          omega
        omega
      have hlogU_b : logU x ≤ budget x := by
        dsimp only [budget]
        have h1 : 1 ≤ ((k + 1) * (n + m + 1)) * (q + 1) := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
        have h2 : logU x ≤ (logU x) ^ dTot := by
          have := Nat.pow_le_pow_right hlog1 (show 1 ≤ dTot by dsimp only [dTot]; omega); simpa using this
        exact h2.trans (Nat.le_mul_of_pos_left _ h1)
      have hM1 : (12000 * time.factor * 12 ^ time.degree + Kinv + 200) * budget x =
          12000 * time.factor * 12 ^ time.degree * budget x + Kinv * budget x + 200 * budget x := by ring
      constructor
      · intro b
        let t : Trial KCommodityPairInput bits.eval := ⟨pairInputOf x, fun i => b (i.cast hbl_eq.symm)⟩
        have hdata : (pairInnerInOf x, List.ofFn fun i => (b i).val) =
            (Code.encode (Value := ℕ) (PublicInput.encode t.input), (List.ofFn t.bits).map Fin.val) := by
          refine Prod.ext rfl ?_
          apply List.ext_getElem (by simp [hbl_eq, t]); intro i hi1 hi2; simp [t]
        rw [hdata]
        have hb1 := (hbud t).trans htime_le
        omega
      · have hbl_le : pairBitsOf bits x ≤ 12000 * time.factor * 12 ^ time.degree * budget x := by
          rw [hbl_eq]; exact (hle (pairInputOf x)).trans htime_le
        have hif : (if pairBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) ≤ 12 * budget x := by
          split_ifs <;> omega
        omega
    · have hb0 : pairBitsOf bits x = 0 := by unfold pairBitsOf; rw [if_neg hval]
      have hm0 : pairMetaOf x = [0, 0, 0, 0] := by unfold pairMetaOf; rw [if_neg hval]
      have hpad0 : padMetaBudget (pairMetaOf x) = 56 := by rw [hm0]; rfl
      have hin0 : pairInnerInOf x = Code.encode (Value := ℕ) KCommodityPairData.emptyData.sections := by
        unfold pairInnerInOf pairDataOf; rw [dif_neg hval]
      have hKinv_b : Kinv ≤ Kinv * budget x := Nat.le_mul_of_pos_right Kinv hbud1
      have hM1 : (12000 * time.factor * 12 ^ time.degree + Kinv + 200) * budget x =
          12000 * time.factor * 12 ^ time.degree * budget x + Kinv * budget x + 200 * budget x := by ring
      constructor
      · intro b
        have hbits0 : (List.ofFn fun i : Fin (pairBitsOf bits x) => (b i).val) = [] := by
          apply List.eq_nil_of_length_eq_zero; simp [hb0]
        rw [hin0, hbits0, hpad0]; dsimp only [Kinv] at hKinv_b hM1 ⊢; omega
      · rw [hb0, if_pos rfl]; omega
  obtain ⟨M, hM⟩ := hBoundAll
  let bad : ∀ x : PairInput, (Fin (pairBitsOf bits x) → Fin 2) → Prop := fun x b =>
    postPairOut (padMeta (pairMetaOf x), run (pairInnerInOf x, List.ofFn fun i => (b i).val)) = none
  obtain ⟨C, hZE⟩ := solvableZeroError_of_certificate
    (prePairProg bits) postPairProg (prePairProg_wf bits) postPairProg_wf
    (pairBitsOf bits) (fun x => (pairMetaOf x, pairInnerInOf x))
    (fun z => (padMeta z.1.1, run (z.1.2, z.2))) postPairOut
    (WPrePair bits)
    (fun x => (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
      (if pairBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1))
    (80 + 10 * bits.degree)
    (fun x => by unfold WPrePair; omega)
    (fun _ => le_rfl)
    (prePairProg_exec bits)
    wrappedCert
    WPost (30 + 30 * Clog) hWPost1
    (fun x b =>
      postPairProg_exec (padMeta (pairMetaOf x)) _ (Clog := Clog)
        (by
          by_cases hv : isValidPair x = true
          · refine ⟨1, x.2.2.1, x.2.1, pairMaxVal x,
              List.replicate (padMetaLen [1, x.2.2.1, x.2.1, pairMaxVal x]) 0,
              by unfold pairMetaOf; rw [if_pos hv]; rfl, Or.inr rfl, fun _ => ?_⟩
            rw [List.length_replicate]; dsimp only [padMetaLen]
            have hltW : inputMetric (padMeta (pairMetaOf x), run (pairInnerInOf x, List.ofFn fun i => (b i).val)) + 2 < WPost x := by
              have h1 := hWPostBound x b
              have h2 : inputMetric (padMeta (pairMetaOf x), run (pairInnerInOf x, List.ofFn fun i => (b i).val)) + 2 ≤
                  (inputMetric (padMeta (pairMetaOf x), run (pairInnerInOf x, List.ofFn fun i => (b i).val)) + 2) ^ 2 :=
                Nat.le_self_pow (by decide : 2 ≠ 0) _
              omega
            have hltC : inputMetric (padMeta (pairMetaOf x), run (pairInnerInOf x, List.ofFn fun i => (b i).val)) + 2 <
                Cw * (inputMetric x + 2) ^ dw := lt_of_lt_of_le hltW ((by omega : WPost x ≤ WPrePair bits x + WPost x + pairBitsOf bits x).trans (hCw x))
            have hlog := log_post_le_Clog hltC (pairInput_metric_le_maxVal x hv)
            calc (x.2.2.1 + 1) * (x.2.1 + 1) * (Nat.log 2 (2 * inputMetric _ + 2) + 2)
                ≤ (x.2.2.1 + 1) * (x.2.1 + 1) * (Clog * (Nat.log 2 (pairMaxVal x) + 1)) :=
                  Nat.mul_le_mul_left _ hlog
              _ = Clog * ((x.2.2.1 + 1) * (x.2.1 + 1) * (Nat.log 2 (pairMaxVal x) + 1)) := by ring
          · exact ⟨0, 0, 0, 0, [], by unfold pairMetaOf; rw [if_neg hv]; simp [padMeta, padMetaLen], Or.inl rfl, fun h => by omega⟩)
        (hWPostBound x b))
    ⟨Cw, dw, hCw⟩
    (fun x => M * budget x)
    (fun x b => (hM x).1 b)
    (fun x => (2 * M) * budget x)
    (fun x => by have h2 := (hM x).2; have hd : (2 * M) * budget x = M * budget x + M * budget x := (by ring); omega)
    spec
    (fun ⟨n, m, k, _, _, _, _⟩ => 1 / ((k * (n + m) + 2 : ℚ)) ^ a)
    bad
    (fun _ _ h => h)
    (fun x b y hy => by
      apply hspec
      rcases x with ⟨n, m, k, G, cap, comm, eps⟩
      intro hV hE hk1 hePos heLe hcaps hdem hsrc hsink hne
      have hval : isValidPair ⟨n, m, k, G, cap, comm, eps⟩ = true := by
        simp only [isValidPair, decide_eq_true_eq]
        exact ⟨hV, hE, hk1, hePos, heLe, hcaps, hdem, fun i => ⟨hsrc i, hsink i, hne i⟩⟩
      have hbl_eq : pairBitsOf bits ⟨n, m, k, G, cap, comm, eps⟩ =
          bits.eval (pairInputOf ⟨n, m, k, G, cap, comm, eps⟩) := by unfold pairBitsOf; rw [if_pos hval]
      let t : Trial KCommodityPairInput bits.eval :=
        ⟨pairInputOf ⟨n, m, k, G, cap, comm, eps⟩, fun i => b (i.cast hbl_eq.symm)⟩
      have hdata : (pairInnerInOf ⟨n, m, k, G, cap, comm, eps⟩, List.ofFn fun i => (b i).val) =
          (Code.encode (Value := ℕ) (PublicInput.encode t.input), (List.ofFn t.bits).map Fin.val) := by
        refine Prod.ext rfl ?_
        apply List.ext_getElem (by simp [hbl_eq, t]); intro i hi1 hi2; simp [t]
      set out := run (pairInnerInOf ⟨n, m, k, G, cap, comm, eps⟩, List.ofFn fun i => (b i).val)
      have hmeta : padMeta (pairMetaOf ⟨n, m, k, G, cap, comm, eps⟩) =
          [1, k, m, pairMaxVal ⟨n, m, k, G, cap, comm, eps⟩] ++
          List.replicate (padMetaLen [1, k, m, pairMaxVal ⟨n, m, k, G, cap, comm, eps⟩]) 0 := by
        unfold pairMetaOf; rw [if_pos hval]; rfl
      rw [hmeta] at hy
      have hfl1 : out.1 = 1 := by
        rcases out with ⟨fl, D, fs, ps⟩
        unfold postPairOut at hy; simp only [List.cons_append] at hy
        split_ifs at hy with h1 h2
        · exact h1.1
        · exact h2.1
      have hacc0 : KCommodityPairInput.accepts (pairInputOf ⟨n, m, k, G, cap, comm, eps⟩) out := by
        have hc := hcorr t; rw [← hdata] at hc
        rcases hc with ⟨_, ha⟩ | ⟨h0, _⟩
        · exact ha
        · dsimp only [out] at hfl1; omega
      have hd_eq : pairDataOf ⟨n, m, k, G, cap, comm, eps⟩ = mkPairData cap comm eps hE hsrc hsink := by
        unfold pairDataOf; rw [dif_pos hval]
      have hin_eq : pairInputOf ⟨n, m, k, G, cap, comm, eps⟩ =
          ⟨mkPairData cap comm eps hE hsrc hsink, hd_eq ▸ (pairInputOf ⟨n, m, k, G, cap, comm, eps⟩).2⟩ :=
        Subtype.ext hd_eq
      have hacc : KCommodityPairInput.accepts ⟨mkPairData cap comm eps hE hsrc hsink,
          hd_eq ▸ (pairInputOf ⟨n, m, k, G, cap, comm, eps⟩).2⟩ out :=
        hin_eq ▸ hacc0
      set Meff := max 1 (pairMaxM cap comm)
      set U := Meff * eps.den
      have hMeff1 : 1 ≤ Meff := le_max_left 1 _
      have hUpos : 0 < U := Nat.mul_pos hMeff1 eps.den_pos
      have hfeasEquiv : ∀ g, PairFeasible' G (fun i => ⟨(comm i).1, hsrc i⟩) (fun i => ⟨(comm i).2.1, hsink i⟩)
          (fun i => ((comm i).2.2 : ℝ)) g ↔ (mkPairData cap comm eps hE hsrc hsink).Feasible g := by
        intro g; unfold PairFeasible' KCommodityPairData.Feasible mkPairData KCommodityPairData.graph
        simp only [netIn'_eq_inflow hE]
        dsimp only [U, Meff] at hUpos
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨h1, fun i v => ?_⟩; rw [scaled_nat_div_eq _ _ hUpos]; exact h2 i v
        · rintro ⟨h1, h2⟩; refine ⟨h1, fun i v => ?_⟩; have hv := h2 i v; rw [scaled_nat_div_eq _ _ hUpos] at hv; exact hv
      have hcongEquiv : ∀ g, congestion' G (fun e => (cap e : ℝ)) g =
          (mkPairData cap comm eps hE hsrc hsink).congestion g := by
        intro g; unfold KCommodityPairData.congestion mkPairData
        exact congestion'_eq_scaled hE cap U hUpos g
      have hepsEq : ((mkPairData cap comm eps hE hsrc hsink).eps : ℝ) /
          ((mkPairData cap comm eps hE hsrc hsink).U : ℝ) = (eps : ℝ) :=
        rat_eps_scaled_eq eps hePos Meff hMeff1
      rcases out with ⟨fl, D, fs, ps⟩
      unfold postPairOut at hy; simp only [List.cons_append] at hy
      split_ifs at hy with h1 h2
      · injection hy with hy'; subst hy'
        rcases hacc with ⟨hD, hflen, hfeas, hopt⟩ | ⟨_, hfs0, _⟩
        · refine ⟨fun i e => ((nonnegDiff (fs.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ), rfl, ?_⟩
          have hfEq : (fun i e => ((((nonnegDiff (fs.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ) : ℚ) : ℝ)) =
              Output.commFlow (fl, D, fs, ps) (k := k) (m := m) := by
            funext i e; exact nonnegDiff_commFlow_eq (fl, D, fs, ps) hD hfeas.1 i e
          dsimp only; rw [hfEq]
          refine ⟨(hfeasEquiv _).mpr hfeas, fun g hg => ?_⟩
          have ho := hopt g ((hfeasEquiv g).mp hg)
          dsimp only [KCommodityPairData.ε] at ho
          rw [← hcongEquiv, ← hcongEquiv, hepsEq] at ho
          exact ho
        · dsimp only at hfs0; exfalso; have : 0 < k * m := Nat.mul_pos hk1 h1.2.1; rw [hfs0] at h1; simp at h1; omega
      · injection hy with hy'; subst hy'
        rcases hacc with ⟨hD, hflen, hfeas, _⟩ | ⟨_, _, hno⟩
        · exfalso
          have hmpos : 0 < m := pair_m_pos_of_feasible
            (d := mkPairData cap comm eps hE hsrc hsink) hk1 (Nat.mul_pos (hdem ⟨0, hk1⟩) hUpos) hUpos hfeas
          exact h1 ⟨h2.1, hmpos, hD, hflen⟩
        · dsimp only; rintro ⟨g, hg⟩; exact hno ⟨g, (hfeasEquiv g).mp hg⟩)
    (fun x => by
      rcases x with ⟨n, m, k, G, cap, comm, eps⟩
      set x : PairInput := ⟨n, m, k, G, cap, comm, eps⟩
      by_cases hval : isValidPair x = true
      · have hbl_eq : pairBitsOf bits x = bits.eval (pairInputOf x) := by unfold pairBitsOf; rw [if_pos hval]
        have hmeta : padMeta (pairMetaOf x) = [1, k, m, pairMaxVal x] ++
            List.replicate (padMetaLen [1, k, m, pairMaxVal x]) 0 := by unfold pairMetaOf; rw [if_pos hval]; rfl
        have hsub : ∀ b : Fin (pairBitsOf bits x) → Fin 2, bad x b →
            B ⟨pairInputOf x, fun i => b (i.cast hbl_eq.symm)⟩ := by
          intro b hbad
          let t : Trial KCommodityPairInput bits.eval := ⟨pairInputOf x, fun i => b (i.cast hbl_eq.symm)⟩
          have hdata : (pairInnerInOf x, List.ofFn fun i => (b i).val) =
              (Code.encode (Value := ℕ) (PublicInput.encode t.input), (List.ofFn t.bits).map Fin.val) := by
            refine Prod.ext rfl ?_; apply List.ext_getElem (by simp [hbl_eq, t]); intro i _ _; simp [t]
          have hc := hcorr t
          rcases hc with ⟨hfl1, hacc⟩ | ⟨_, hB⟩
          · exfalso
            dsimp only [bad] at hbad; rw [hmeta, hdata] at hbad
            rcases h : run (Code.encode (Value := ℕ) (PublicInput.encode t.input), (List.ofFn t.bits).map Fin.val) with ⟨fl, D, fs, ps⟩
            rw [h] at hfl1 hacc hbad
            have hall := hval; simp only [isValidPair, x, decide_eq_true_eq] at hall
            have hd_eq : pairDataOf x =
                mkPairData cap comm eps hall.2.1 (fun i => (hall.2.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2.2 i).2.1) := by
              unfold pairDataOf; dsimp only [x]; rw [dif_pos hval]
            have hin_eq : pairInputOf x =
                ⟨mkPairData cap comm eps hall.2.1
                  (fun i => (hall.2.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2.2 i).2.1),
                 hd_eq ▸ (pairInputOf x).2⟩ := Subtype.ext hd_eq
            have hacc' : KCommodityPairInput.accepts ⟨mkPairData cap comm eps hall.2.1
                (fun i => (hall.2.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2.2 i).2.1),
                hd_eq ▸ (pairInputOf x).2⟩ (fl, D, fs, ps) :=
              hin_eq ▸ hacc
            dsimp only at hfl1
            have hUpos : 0 < max 1 (pairMaxM cap comm) * eps.den := Nat.mul_pos (le_max_left 1 _) eps.den_pos
            rcases hacc' with ⟨hD, hflen, hfeas, _⟩ | ⟨hD1, hfs0, _⟩
            · dsimp only at hD
              have hm_pos : 0 < m := pair_m_pos_of_feasible
                (d := mkPairData cap comm eps hall.2.1 (fun i => (hall.2.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2.2 i).2.1))
                hall.2.2.1 (Nat.mul_pos (hall.2.2.2.2.2.2.1 ⟨0, hall.2.2.1⟩) hUpos) hUpos hfeas
              have hkm_eq : fs.length = k * m := hflen
              unfold postPairOut at hbad; simp [hfl1, hm_pos, hD, hkm_eq] at hbad
            · dsimp only at hD1 hfs0
              unfold postPairOut at hbad; simp only [List.cons_append, hfl1, hD1, hfs0, List.length_nil] at hbad
              split_ifs at hbad <;> simp at *
          · exact hB
        let e : (Fin (pairBitsOf bits x) → Fin 2) ≃ (Fin (bits.eval (pairInputOf x)) → Fin 2) :=
          Equiv.arrowCongr (finCongr hbl_eq) (Equiv.refl _)
        have hcard : (Finset.univ.filter fun b => bad x b).card ≤
            (Finset.univ.filter fun b : Fin (bits.eval (pairInputOf x)) → Fin 2 => B ⟨pairInputOf x, b⟩).card := by
          have hinj : ((Finset.univ.filter fun b => bad x b).image e).card =
              (Finset.univ.filter fun b => bad x b).card := Finset.card_image_of_injective _ e.injective
          rw [← hinj]
          refine Finset.card_le_card fun b' hb' => ?_
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
          obtain ⟨b, hbad, rfl⟩ := hb'
          exact hsub b hbad
        have hRge : k * (n + m) + 2 ≤ PublicInput.R (pairInputOf x) := by
          have hall := hval; simp only [isValidPair, x, decide_eq_true_eq] at hall
          have hd_eq : pairDataOf x =
              mkPairData cap comm eps hall.2.1 (fun i => (hall.2.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2.2 i).2.1) := by
            unfold pairDataOf; dsimp only [x]; rw [dif_pos hval]
          change k * (n + m) + 2 ≤ (pairDataOf x).R
          rw [hd_eq]; unfold KCommodityPairData.R KCommodityPairData.N; dsimp only [mkPairData]
          have : k * (n + m) = k * n + k * m := by ring
          omega
        have hf1 : ((Finset.univ.filter fun b => bad x b).card : ℚ) / 2 ^ pairBitsOf bits x ≤
            1 / (PublicInput.R (pairInputOf x) : ℚ) ^ a := by
          rw [show (2 : ℚ) ^ pairBitsOf bits x = (2 : ℚ) ^ bits.eval (pairInputOf x) by rw [hbl_eq]]
          have hcardQ : ((Finset.univ.filter fun b => bad x b).card : ℚ) ≤
              ((Finset.univ.filter fun b : Fin (bits.eval (pairInputOf x)) → Fin 2 => B ⟨pairInputOf x, b⟩).card : ℚ) := by
            exact_mod_cast hcard
          exact (div_le_div_of_nonneg_right hcardQ (by positivity)).trans (hfail (pairInputOf x))
        have hmono := inv_pow_mono_rat (a := a) (show 1 ≤ k * (n + m) + 2 by omega) hRge
        have hcast : ((k * (n + m) + 2 : ℕ) : ℚ) = (k * (n + m) + 2 : ℚ) := by push_cast; ring
        rw [hcast] at hmono
        exact hf1.trans hmono
      · have hzero : Finset.univ.filter (fun b => bad x b) = ∅ := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          dsimp only [bad]; unfold pairMetaOf; rw [if_neg hval]; simp [padMeta, padMetaLen, postPairOut]
        rw [hzero, Finset.card_empty, Nat.cast_zero, zero_div]
        exact div_nonneg zero_le_one (pow_nonneg (by norm_cast; omega) a))
  refine ⟨C * (2 * M), dTot, ?_⟩
  have hrew : (fun x : PairInput => C * (2 * M * budget x)) =
      (fun ⟨n, m, k, _, cap, comm, eps⟩ =>
        let M_ := max (sSup (Set.range cap)) (sSup (Set.range fun i => (comm i).2.2))
        C * (2 * M) * ((k + 1) * (n + m + 1)) * (eps.den / eps.num.toNat + 1) *
          (Nat.log 2 ((k + 1) * (n + m + 1) + M_ + eps.den + 2) + 1) ^ dTot) := by
    funext ⟨n, m, k, G, cap, comm, eps⟩; dsimp only [budget, logU, pairMaxM]; ring
  rw [hrew] at hZE
  simpa using hZE

/-! ## 2. `kCommodityFlow` -/

def validCommSpec : CommInput → MultiFlowOutput → Prop := fun x output =>
  let ⟨n, m, k, G, cap, dem, start, eps⟩ := x
  G.vertexSet = Set.univ → G.edgeSet = Set.univ →
  1 ≤ k → 0 < eps → eps ≤ 1 →
  (∀ e, 1 ≤ cap e) →
  (∀ i e, 1 ≤ start i e) →
  let demR : Fin k → Fin n → ℝ := fun i v => (dem i v : ℝ)
  let capR : G.edgeSet → ℝ := fun e => (cap e : ℝ)
  let startR : Fin k → Fin m → ℝ := fun i e => open Classical in
    if h : e ∈ G.edgeSet then (start i ⟨e, h⟩ : ℝ) else 0
  CommFeasible' G demR startR →
    ∃ f : Fin k → Fin m → ℚ, output = ⟨k, m, f⟩ ∧
      let fR : Fin k → Fin m → ℝ := fun i e => (f i e : ℝ)
      CommFeasible' G demR fR ∧
      ∀ g, CommFeasible' G demR g →
        congestion' G capR fR ≤ (1 + (eps : ℝ)) * congestion' G capR g

private theorem commInnerInOf_mem_le (x : CommInput) {v : ℕ} (hv : v ∈ commInnerInOf x) :
    v ≤ (inputMetric x + 2) ^ 3 + 10 := by
  unfold commInnerInOf at hv
  have hpow13 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 3 by decide)
    simpa only [pow_one] using this
  have hpow23 : (inputMetric x + 2) ^ 2 ≤ (inputMetric x + 2) ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  by_cases hvalid : isValidComm x = true
  · rcases x with ⟨n, m, k, G, cap, dem, start, eps⟩
    have hall := hvalid; simp only [isValidComm, decide_eq_true_eq] at hall
    have hd : commDataOf ⟨n, m, k, G, cap, dem, start, eps⟩ = mkCommData cap dem start eps hall.2.1 := by
      unfold commDataOf; rw [dif_pos hvalid]
    rw [hd, code_commSections] at hv
    have hmem : ∀ w ∈ Code.encode (Value := ℕ) (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput), w ≤ inputMetric _ :=
      fun w hw => le_inputMetric _ hw
    have hn : n ≤ inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) := hmem _ (by rw [code_commInput]; simp)
    have hm : m ≤ inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) := hmem _ (by rw [code_commInput]; simp)
    have hk : k ≤ inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) := hmem _ (by rw [code_commInput]; simp)
    have hEN : eps.num.natAbs ≤ inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) := hmem _ (by rw [code_commInput]; simp)
    have hED : eps.den ≤ inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) := hmem _ (by rw [code_commInput]; simp)
    have hMle : commMaxM cap dem start ≤ inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) := by
      unfold commMaxM
      refine max_le (sSup_range_le _ fun e => hmem _ (by
        rw [code_commInput]; simp only [List.mem_append, List.mem_cons]
        left; left; left; right; right; exact List.mem_map_of_mem (by simp))) (max_le
        (sSup_range_le _ fun p => hmem _ (by
          rw [code_commInput]; simp only [List.mem_append, List.mem_cons]
          left; left; right; right; rw [List.mem_flatten]
          exact ⟨_, List.mem_ofFn.mpr ⟨p.1, rfl⟩, List.mem_cons_of_mem _ (List.mem_flatten.mpr
            ⟨_, List.mem_ofFn.mpr ⟨p.2, rfl⟩, by simp⟩)⟩))
        (sSup_range_le _ fun p => hmem _ (by
          rw [code_commInput]; simp only [List.mem_append, List.mem_cons]
          left; right; right; rw [List.mem_flatten]
          exact ⟨_, List.mem_ofFn.mpr ⟨p.1, rfl⟩, List.mem_cons_of_mem _ (List.mem_map_of_mem (by simp))⟩)))
    set Meff := max 1 (commMaxM cap dem start)
    set U := Meff * eps.den
    have hMeff1 : 1 ≤ Meff := le_max_left 1 _
    have hUpos : 0 < U := Nat.mul_pos hMeff1 eps.den_pos
    have hMeff_le : Meff ≤ inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2 := by dsimp only [Meff]; omega
    have hU_le2 : U ≤ (inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2) ^ 2 := by
      dsimp only [U]; rw [sq]; exact Nat.mul_le_mul hMeff_le (by omega)
    have hEps_le2 : eps.num.natAbs * Meff ≤ (inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) hMeff_le
    simp only [mkCommData, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (((h1 | h2) | h3) | h4)
    · have h2k : 2 * k ≤ (inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2) ^ 2 := by nlinarith
      dsimp only [U, Meff] at hU_le2 hEps_le2 ⊢
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rw [List.mem_flatten] at h2; obtain ⟨l, hl, hv'⟩ := h2
      rw [List.mem_ofFn] at hl; obtain ⟨e, rfl⟩ := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl | rfl | rfl
      · omega
      · have := (G.endpoints ⟨e, hall.2.1 ▸ Set.mem_univ e⟩).1.isLt; omega
      · have := (G.endpoints ⟨e, hall.2.1 ▸ Set.mem_univ e⟩).2.isLt; omega
      · have hc : cap ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ ≤ inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) :=
          (le_sSup_range cap _).trans ((le_max_left _ _).trans hMle)
        have hmul : cap ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ * U ≤ (inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2) ^ 3 := by
          calc cap ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ * U
              ≤ (inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2) *
                (inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2) ^ 2 :=
                Nat.mul_le_mul (by omega) hU_le2
            _ = (inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2) ^ 3 := by ring
        dsimp only [U, Meff] at hmul ⊢; omega
    · rw [List.mem_flatten] at h3; obtain ⟨l, hl, hv'⟩ := h3
      rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl
      simp only [List.mem_cons, List.mem_flatten, List.mem_ofFn] at hv'
      rcases hv' with rfl | ⟨_, ⟨u, rfl⟩, hu⟩
      · omega
      · rw [signed_of_int_mul _ _ hUpos] at hu
        have hd1 : (dem i u).natAbs ≤ inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) :=
          (le_sSup_range (fun p : Fin k × Fin n => (dem p.1 p.2).natAbs) (i, u)).trans
            ((le_max_left _ _).trans ((le_max_right _ _).trans hMle))
        have hmul : (dem i u).natAbs * U ≤ (inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2) ^ 3 := by
          calc (dem i u).natAbs * U
              ≤ (inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2) *
                (inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2) ^ 2 :=
                Nat.mul_le_mul (by omega) hU_le2
            _ = (inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2) ^ 3 := by ring
        dsimp only [U, Meff] at hmul hu ⊢
        split_ifs at hu <;> simp at hu <;> rcases hu with rfl | rfl | rfl <;> omega
    · rw [List.mem_flatten] at h4; obtain ⟨l, hl, hv'⟩ := h4
      rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl
      simp only [List.mem_cons, List.mem_flatten, List.mem_ofFn] at hv'
      rcases hv' with rfl | ⟨_, ⟨e, rfl⟩, he⟩
      · omega
      · have hsig : NetData.signed ((start i ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ * U : ℕ) : ℤ) =
            [start i ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ * U, 0] := by
          unfold NetData.signed
          simp only [Int.toNat_natCast, Int.neg_nonpos_iff, Int.natCast_nonneg, Int.toNat_of_nonpos]
        rw [hsig] at he; simp at he
        have hs1 : start i ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ ≤
            inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) :=
          (le_sSup_range (fun p : Fin k × G.edgeSet => start p.1 p.2) (i, ⟨e, hall.2.1 ▸ Set.mem_univ e⟩)).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans hMle))
        have hmul : start i ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ * U ≤
            (inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2) ^ 3 := by
          calc start i ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ * U
              ≤ (inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2) *
                (inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2) ^ 2 :=
                Nat.mul_le_mul (by omega) hU_le2
            _ = (inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2) ^ 3 := by ring
        dsimp only [U, Meff] at hmul he ⊢
        rcases he with rfl | rfl | rfl <;> omega
  · have hd : commDataOf x = KCommodityData.emptyData := by unfold commDataOf; rw [dif_neg hvalid]
    rw [hd, code_commSections] at hv
    simp only [KCommodityData.emptyData, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatten, List.mem_ofFn] at hv
    rcases hv with (((h1 | ⟨_, ⟨e, rfl⟩, _⟩) | ⟨_, ⟨i, rfl⟩, hl⟩) | ⟨_, ⟨i, rfl⟩, hl⟩)
    · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · exact Fin.elim0 e
    · simp only [List.mem_cons, List.mem_flatten, List.mem_ofFn] at hl
      rcases hl with rfl | ⟨_, ⟨u, rfl⟩, _⟩
      · omega
      · exact Fin.elim0 u
    · simp only [List.mem_cons, List.mem_flatten, List.mem_ofFn] at hl
      rcases hl with rfl | ⟨_, ⟨e, rfl⟩, _⟩
      · omega
      · exact Fin.elim0 e

private theorem commInput_metric_le_maxVal (x : CommInput) (hval : isValidComm x = true) :
    inputMetric x ≤ commMaxVal x := by
  classical
  rcases x with ⟨n, m, k, G, cap, dem, start, eps⟩
  simp only [isValidComm, decide_eq_true_eq] at hval
  obtain ⟨hV, hE, hk1, hePos, heLe, _, _, _⟩ := hval
  obtain ⟨hnn, _, heNle⟩ := (rat_pos_le_one_iff eps).mp ⟨hePos, heLe⟩
  have hvC : G.vertexSet.toFinite.toFinset.card = n := by rw [← code_set_fin_eq_univ_iff]; exact hV
  have heC : G.edgeSet.toFinite.toFinset.card = m := by rw [← code_set_fin_eq_univ_iff]; exact hE
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = m := by
    rw [Finset.length_sort]; have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
    rw [h1, Finset.card_univ]; have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
    have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
      apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp
    omega
  refine inputMetric_le_of_bounds _ ?_ ?_
  · rw [code_commInput]
    have hepL : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
        let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * m := by
      rw [List.length_flatten, List.map_map]
      have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
          (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) = List.replicate m 2 := by
        apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hcardSub]); intro i _ _; simp
      rw [hc, List.sum_replicate, smul_eq_mul]; omega
    have hdemL : (List.ofFn fun i : Fin k => n :: (List.ofFn fun v : Fin n => [if dem i v < 0 then 1 else 0, (dem i v).natAbs]).flatten).flatten.length =
        k * (1 + 2 * n) := by
      rw [List.length_flatten, List.map_ofFn]
      have hm : (List.ofFn (List.length ∘ fun i : Fin k =>
          n :: (List.ofFn fun v : Fin n => [if dem i v < 0 then 1 else 0, (dem i v).natAbs]).flatten)) =
          List.replicate k (1 + 2 * n) := by
        apply List.ext_getElem (by simp)
        intro i hi _; simp only [List.getElem_ofFn, Function.comp_def, List.length_cons, List.getElem_replicate]
        rw [List.length_flatten, List.map_ofFn]
        have hc : (List.length ∘ fun v : Fin n => [if dem ⟨i, by simpa using hi⟩ v < 0 then 1 else 0, (dem ⟨i, by simpa using hi⟩ v).natAbs]) = fun _ => 2 := by funext _; rfl
        have hr : (List.ofFn fun _ : Fin n => 2) = List.replicate n 2 := by
          apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
        rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
      rw [hm, List.sum_replicate, smul_eq_mul]
    have hstL : ∀ c : ℕ, (List.ofFn fun i : Fin k => c ::
        (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map (start i)).flatten.length =
        k * (1 + m) := by
      intro c
      rw [List.length_flatten, List.map_ofFn]
      have hm : (List.ofFn (List.length ∘ fun i : Fin k => c ::
          (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map (start i))) =
          List.replicate k (1 + m) := by
        apply List.ext_getElem (by simp)
        intro i _ _; simp only [List.getElem_ofFn, Function.comp_def, List.length_cons,
          List.length_map, hcardSub, List.getElem_replicate]; omega
      rw [hm, List.sum_replicate, smul_eq_mul]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, Finset.length_sort,
      hepL, hdemL, hstL, hvC, heC, hcardSub, commMaxVal]
    have e1 : k * (1 + 2 * n) = k + 2 * k * n := by ring
    have e2 : k * (1 + m) = k + k * m := by ring
    omega
  · intro v hv; rw [code_commInput] at hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    dsimp only [commMaxVal]
    rcases hv with (((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8)
    · rcases h1 with rfl | rfl | rfl <;> omega
    · rcases h2 with rfl | h2
      · simp only [List.length_map, Finset.length_sort, hvC]; omega
      · rw [List.mem_map] at h2; obtain ⟨u, _, rfl⟩ := h2; have := u.isLt; omega
    · rcases h3 with rfl | h3
      · simp only [List.length_map, Finset.length_sort, heC]; omega
      · rw [List.mem_map] at h3; obtain ⟨e, _, rfl⟩ := h3; have := e.isLt; omega
    · rcases h4 with rfl | h4
      · omega
      · rw [List.mem_flatten] at h4; obtain ⟨l, hl, hv'⟩ := h4
        rw [List.mem_map] at hl; obtain ⟨e, _, rfl⟩ := hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | rfl
        · have := (G.endpoints e).1.isLt; omega
        · have := (G.endpoints e).2.isLt; omega
    · rcases h5 with rfl | h5
      · omega
      · rw [List.mem_map] at h5; obtain ⟨e, _, rfl⟩ := h5
        have hle := (le_sSup_range cap e).trans (le_max_left _
          (max (sSup (Set.range fun p : Fin k × Fin n => (dem p.1 p.2).natAbs))
               (sSup (Set.range fun p : Fin k × G.edgeSet => start p.1 p.2))))
        change cap e ≤ n + 4 * m + 2 * k + 2 * k * n + k * m + 12 + commMaxM cap dem start + eps.den
        unfold commMaxM; omega
    · rcases h6 with rfl | h6
      · omega
      · rw [List.mem_flatten] at h6; obtain ⟨l, hl, hv'⟩ := h6
        rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl
        simp only [List.mem_cons, List.mem_flatten, List.mem_ofFn] at hv'
        rcases hv' with rfl | ⟨_, ⟨u, rfl⟩, hu⟩
        · omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · split_ifs <;> omega
          · have hle : (dem i u).natAbs ≤ commMaxM cap dem start :=
              (le_sSup_range (fun p : Fin k × Fin n => (dem p.1 p.2).natAbs) (i, u)).trans
                ((le_max_left _ _).trans (le_max_right _ _))
            omega
    · rcases h7 with rfl | h7
      · omega
      · rw [List.mem_flatten] at h7; obtain ⟨l, hl, hv'⟩ := h7
        rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl
        simp only [List.mem_cons, List.mem_map] at hv'
        rcases hv' with rfl | ⟨e, _, rfl⟩
        · omega
        · have hle : start i e ≤ commMaxM cap dem start :=
            (le_sSup_range (fun p : Fin k × G.edgeSet => start p.1 p.2) (i, e)).trans
              ((le_max_right _ _).trans (le_max_right _ _))
          omega
    · rcases h8 with rfl | rfl | rfl
      · simp [hnn]
      · omega
      · omega

set_option maxHeartbeats 1600000 in
-- Channel bridge combining pre-codec, metadata-padded solver certificate, and rational post-codec.
theorem kCommodityFlow (a : ℕ) (spec : IOSpec CommInput MultiFlowOutput)
    (hspec : ∀ x y, validCommSpec x y → spec.valid x y) :
    ∃ c d, (tdWordRAM.withChannel [.less, .add, .sub, .mul, .div]).SolvableZeroError
      uniformWordStream spec
      (fun ⟨n, m, k, G, cap, dem, start, eps⟩ =>
        let M := max (sSup (Set.range cap))
          (max (sSup (Set.range fun p : Fin k × Fin n => (dem p.1 p.2).natAbs))
               (sSup (Set.range fun p : Fin k × G.edgeSet => start p.1 p.2)))
        c * ((k + 1) * (n + m + 1)) * (eps.den / eps.num.toNat + 1) *
          (Nat.log 2 ((k + 1) * (n + m + 1) + M + eps.den + 2) + 1) ^ d)
      (fun ⟨n, m, k, _, _, _, _, _⟩ => 1 - 1 / ((k * (n + m) + 2 : ℝ)) ^ a) := by
  classical
  obtain ⟨time, bits, B, run, pSol, solBudget, ⟨solCert⟩, hle, hfail, hcorr, hbud⟩ :=
    BlockFlow.Word.Applications.Multi.tKCommodity a
  let wrappedCert := Certificate.wrapPadMeta solCert
  obtain ⟨COut, dOut, hOutBound⟩ := cert_output_poly solCert
  let dTot := max time.degree bits.degree + 2
  let logU : CommInput → ℕ := fun ⟨n, m, k, _, cap, dem, start, eps⟩ =>
    Nat.log 2 ((k + 1) * (n + m + 1) + commMaxM cap dem start + eps.den + 2) + 1
  let budget : CommInput → ℕ := fun x =>
    let ⟨n, m, k, _, _, _, _, eps⟩ := x
    ((k + 1) * (n + m + 1)) * (eps.den / eps.num.toNat + 1) * (logU x) ^ dTot
  let WPost : CommInput → ℕ := fun x =>
    (COut * (inputMetric (commInnerInOf x, List.replicate (commBitsOf bits x) 1) + 2) ^ dOut +
      12 * (inputMetric x + 2) ^ 3 + 40) ^ 2 + 10
  have hWPost1 : ∀ x, 1 ≤ WPost x := fun _ => by dsimp only [WPost]; omega
  have hWPostBound : ∀ x (b : Fin (commBitsOf bits x) → Fin 2),
      (inputMetric (padMeta (commMetaOf x), run (commInnerInOf x, List.ofFn fun i => (b i).val)) + 2) ^ 2 + 10 < WPost x := by
    intro x b
    let bitsL : List ℕ := List.ofFn fun i => (b i).val
    have hOut := (hOutBound (commInnerInOf x, bitsL)).trans
      (Nat.mul_le_mul_left COut (Nat.pow_le_pow_left (Nat.add_le_add_right (metric_bits_le_replicate b) 2) dOut))
    have hMeta : inputMetric (padMeta (commMetaOf x)) ≤ 12 * (inputMetric x + 2) ^ 3 + 30 := by
      unfold commMetaOf; split_ifs with hv
      · rcases x with ⟨n, m, k, G, cap, dem, start, eps⟩
        set x : CommInput := ⟨n, m, k, G, cap, dem, start, eps⟩
        have hall := hv; simp only [isValidComm, x, decide_eq_true_eq] at hall
        have hm1 : k ≤ inputMetric x := le_inputMetric x (by dsimp only [x]; rw [code_commInput]; simp)
        have hm2 : m ≤ inputMetric x := le_inputMetric x (by dsimp only [x]; rw [code_commInput]; simp)
        have hm3 : commMaxVal x ≤ 10 * inputMetric x + 20 := by
          have hn : n ≤ inputMetric x := le_inputMetric x (by dsimp only [x]; rw [code_commInput]; simp)
          have hED : eps.den ≤ inputMetric x := le_inputMetric x (by dsimp only [x]; rw [code_commInput]; simp)
          have hMle : commMaxM cap dem start ≤ inputMetric x := by
            unfold commMaxM
            refine max_le (sSup_range_le _ fun e => le_inputMetric x (by
              dsimp only [x]; rw [code_commInput]; simp only [List.mem_append, List.mem_cons]
              left; left; left; right; right; exact List.mem_map_of_mem (by simp))) (max_le
              (sSup_range_le _ fun p => le_inputMetric x (by
                dsimp only [x]; rw [code_commInput]; simp only [List.mem_append, List.mem_cons]
                left; left; right; right; rw [List.mem_flatten]
                exact ⟨_, List.mem_ofFn.mpr ⟨p.1, rfl⟩, List.mem_cons_of_mem _ (List.mem_flatten.mpr
                  ⟨_, List.mem_ofFn.mpr ⟨p.2, rfl⟩, by simp⟩)⟩))
              (sSup_range_le _ fun p => le_inputMetric x (by
                dsimp only [x]; rw [code_commInput]; simp only [List.mem_append, List.mem_cons]
                left; right; right; rw [List.mem_flatten]
                exact ⟨_, List.mem_ofFn.mpr ⟨p.1, rfl⟩, List.mem_cons_of_mem _ (List.mem_map_of_mem (by simp))⟩)))
          have hlen := length_le_inputMetric x
          have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = m := by
            rw [Finset.length_sort]; have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
            rw [h1, Finset.card_univ]; have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
            have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
              apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp
            have heC : G.edgeSet.toFinite.toFinset.card = m := by rw [← code_set_fin_eq_univ_iff]; exact hall.2.1
            omega
          have hknm : 2 * k * n + k * m ≤ inputMetric x := by
            have hlenC := code_commInput x
            have hdemL : (List.ofFn fun i : Fin k => n :: (List.ofFn fun v : Fin n => [if dem i v < 0 then 1 else 0, (dem i v).natAbs]).flatten).flatten.length =
                k * (1 + 2 * n) := by
              rw [List.length_flatten, List.map_ofFn]
              have hm' : (List.ofFn (List.length ∘ fun i : Fin k =>
                  n :: (List.ofFn fun v : Fin n => [if dem i v < 0 then 1 else 0, (dem i v).natAbs]).flatten)) =
                  List.replicate k (1 + 2 * n) := by
                apply List.ext_getElem (by simp)
                intro i hi _; simp only [List.getElem_ofFn, Function.comp_def, List.length_cons, List.getElem_replicate]
                rw [List.length_flatten, List.map_ofFn]
                have hc : (List.length ∘ fun v : Fin n => [if dem ⟨i, by simpa using hi⟩ v < 0 then 1 else 0, (dem ⟨i, by simpa using hi⟩ v).natAbs]) = fun _ => 2 := by funext _; rfl
                have hr : (List.ofFn fun _ : Fin n => 2) = List.replicate n 2 := by
                  apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
                rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
              rw [hm', List.sum_replicate, smul_eq_mul]
            have hstL : (List.ofFn fun i : Fin k => G.edgeSet.toFinite.toFinset.card ::
                (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map (start i)).flatten.length =
                k * (1 + m) := by
              rw [List.length_flatten, List.map_ofFn]
              have hm' : (List.ofFn (List.length ∘ fun i : Fin k => G.edgeSet.toFinite.toFinset.card ::
                  (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map (start i))) =
                  List.replicate k (1 + m) := by
                apply List.ext_getElem (by simp)
                intro i _ _; simp only [List.getElem_ofFn, Function.comp_def, List.length_cons,
                  List.length_map, hcardSub, List.getElem_replicate]; omega
              rw [hm', List.sum_replicate, smul_eq_mul]
            rw [hlenC] at hlen
            simp only [List.length_append, List.length_cons, List.length_nil, hdemL, hstL] at hlen
            have e1 : k * (1 + 2 * n) = k + 2 * k * n := by ring
            have e2 : k * (1 + m) = k + k * m := by ring
            omega
          change n + 4 * m + 2 * k + 2 * k * n + k * m + 12 + commMaxM cap dem start + eps.den ≤ 10 * inputMetric x + 20
          omega
        exact padMeta_metric_le hm1 hm2 hm3
      · exact padMeta_zero_metric_le.trans (by omega)
    have hPair := metric_pair_le_add (padMeta (commMetaOf x)) (run (commInnerInOf x, bitsL))
    have hlt : inputMetric (padMeta (commMetaOf x), run (commInnerInOf x, bitsL)) + 2 <
        COut * (inputMetric (commInnerInOf x, List.replicate (commBitsOf bits x) 1) + 2) ^ dOut +
        12 * (inputMetric x + 2) ^ 3 + 40 := by omega
    have hsq := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    dsimp only [WPost, bitsL] at *; omega
  have hPrePostPoly : ∃ C d : ℕ, ∀ x : CommInput,
      WPreComm bits x + WPost x + commBitsOf bits x ≤ C * (inputMetric x + 2) ^ d := by
    obtain ⟨C1, d1, h1⟩ := WPreComm_poly bits
    refine WPost_poly_helper (WPreComm bits) (commBitsOf bits) commInnerInOf COut dOut ⟨C1, d1, h1⟩
      ⟨25 + C1, max d1 3, fun x => ?_⟩
    have hb1 : commBitsOf bits x ≤ C1 * (inputMetric x + 2) ^ d1 := (Nat.le_add_left _ _).trans (h1 x)
    have hdims : (commDataOf x).n ≤ inputMetric x + 2 ∧ (commDataOf x).m ≤ inputMetric x + 2 ∧
        (commDataOf x).k ≤ inputMetric x + 2 := by
      have hn : x.1 ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_,_⟩; rw [code_commInput]; simp)
      have hm : x.2.1 ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_,_⟩; rw [code_commInput]; simp)
      have hk : x.2.2.1 ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_,_⟩; rw [code_commInput]; simp)
      unfold commDataOf; split_ifs
      · rcases x with ⟨_,_,_,_,_,_,_,_⟩; dsimp only [mkCommData] at *; omega
      · simp [KCommodityData.emptyData]
    have hsecL : (commInnerInOf x).length = 9 + 4 * (commDataOf x).m + 2 * (commDataOf x).k +
        3 * (commDataOf x).k * (commDataOf x).n + 3 * (commDataOf x).k * (commDataOf x).m :=
      code_commSections_length (commDataOf x)
    have hpow2 : (inputMetric x + 2) ^ 2 ≤ (inputMetric x + 2) ^ max d1 3 :=
      Nat.pow_le_pow_right (by omega) ((by decide : 2 ≤ 3).trans (le_max_right d1 3))
    have hpow3 : (inputMetric x + 2) ^ 3 ≤ (inputMetric x + 2) ^ max d1 3 := Nat.pow_le_pow_right (by omega) (le_max_right d1 3)
    have hpow1 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 2 := by
      have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 2 by decide); simpa using this
    have hpowd1 : (inputMetric x + 2) ^ d1 ≤ (inputMetric x + 2) ^ max d1 3 := Nat.pow_le_pow_right (by omega) (le_max_left d1 3)
    have hC1 : C1 * (inputMetric x + 2) ^ d1 ≤ C1 * (inputMetric x + 2) ^ max d1 3 := Nat.mul_le_mul_left C1 hpowd1
    have hkn : (commDataOf x).k * (commDataOf x).n ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hdims.2.2 hdims.1
    have hkm : (commDataOf x).k * (commDataOf x).m ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hdims.2.2 hdims.2.1
    have h3kn : 3 * (commDataOf x).k * (commDataOf x).n = 3 * ((commDataOf x).k * (commDataOf x).n) := by ring
    have h3km : 3 * (commDataOf x).k * (commDataOf x).m = 3 * ((commDataOf x).k * (commDataOf x).m) := by ring
    have hdist : (25 + C1) * (inputMetric x + 2) ^ max d1 3 =
        25 * (inputMetric x + 2) ^ max d1 3 + C1 * (inputMetric x + 2) ^ max d1 3 := by ring
    refine inputMetric_le_of_bounds _ ?_ ?_
    · change (Code.encode (Value := ℕ) (commInnerInOf x) ++
        Code.encode (Value := ℕ) (List.replicate (commBitsOf bits x) 1)).length ≤ _
      rw [List.length_append, code_list_nat, code_list_nat]; simp only [List.length_cons, List.length_replicate, hsecL]; omega
    · intro v hv
      change v ∈ Code.encode (Value := ℕ) (commInnerInOf x) ++
        Code.encode (Value := ℕ) (List.replicate (commBitsOf bits x) 1) at hv
      rw [List.mem_append, code_list_nat, code_list_nat] at hv
      simp only [List.mem_cons, List.mem_replicate] at hv
      rcases hv with (rfl | hv1) | (rfl | ⟨_, rfl⟩)
      · omega
      · have := commInnerInOf_mem_le x hv1; omega
      · simp only [List.length_replicate]; omega
      · omega
  obtain ⟨Cw, dw, hCw⟩ := hPrePostPoly
  let Clog := Nat.log 2 (2 * Cw + 2) + 2 * dw + 4
  let Kinv := solBudget (Code.encode (Value := ℕ) KCommodityData.emptyData.sections, []) + 80
  have hBoundAll : ∃ M : ℕ, ∀ x : CommInput,
      (∀ b : Fin (commBitsOf bits x) → Fin 2,
        solBudget (commInnerInOf x, List.ofFn fun i => (b i).val) + padMetaBudget (commMetaOf x) ≤ M * budget x) ∧
      (Code.encode (Value := ℕ) x).length + commBitsOf bits x +
        (if commBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ M * budget x := by
    refine ⟨12000 * time.factor * 12 ^ time.degree + Kinv + 200, fun x => ?_⟩
    rcases x with ⟨n, m, k, G, cap, dem, start, eps⟩
    set x : CommInput := ⟨n, m, k, G, cap, dem, start, eps⟩
    set q : ℕ := eps.den / eps.num.toNat
    have hlog1 : 1 ≤ logU x := by dsimp only [logU]; omega
    have hbud1 : 1 ≤ budget x := by
      dsimp only [budget]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.pow_pos hlog1)
    have hknm_b : (k + 1) * (n + m + 1) ≤ budget x := by
      dsimp only [budget]
      exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hlog1))
    have hlen_x : (Code.encode (Value := ℕ) x).length ≤ 12 * ((k + 1) * (n + m + 1)) := by
      dsimp only [x]; rw [code_commInput]
      have hvC : G.vertexSet.toFinite.toFinset.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ G.vertexSet.toFinite.toFinset
      have heC : G.edgeSet.toFinite.toFinset.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ G.edgeSet.toFinite.toFinset
      have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = G.edgeSet.toFinite.toFinset.card := by
        rw [Finset.length_sort]; have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
        rw [h1, Finset.card_univ]; have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
        have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
          apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp
        omega
      have hepL : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * G.edgeSet.toFinite.toFinset.card := by
        rw [List.length_flatten, List.map_map]
        have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
            (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) =
            List.replicate G.edgeSet.toFinite.toFinset.card 2 := by
          apply List.ext_getElem (by simp [hcardSub]); intro i _ _; simp
        rw [hc, List.sum_replicate, smul_eq_mul]; omega
      have hdemL : (List.ofFn fun i : Fin k => n :: (List.ofFn fun v : Fin n => [if dem i v < 0 then 1 else 0, (dem i v).natAbs]).flatten).flatten.length =
          k * (1 + 2 * n) := by
        rw [List.length_flatten, List.map_ofFn]
        have hm : (List.ofFn (List.length ∘ fun i : Fin k => n :: (List.ofFn fun v : Fin n => [if dem i v < 0 then 1 else 0, (dem i v).natAbs]).flatten)) =
            List.replicate k (1 + 2 * n) := by
          apply List.ext_getElem (by simp)
          intro i hi _; simp only [List.getElem_ofFn, Function.comp_def, List.length_cons, List.getElem_replicate]
          rw [List.length_flatten, List.map_ofFn]
          have hc : (List.length ∘ fun v : Fin n => [if dem ⟨i, by simpa using hi⟩ v < 0 then 1 else 0, (dem ⟨i, by simpa using hi⟩ v).natAbs]) = fun _ => 2 := by funext _; rfl
          have hr : (List.ofFn fun _ : Fin n => 2) = List.replicate n 2 := by
            apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
          rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
        rw [hm, List.sum_replicate, smul_eq_mul]
      have hstL : (List.ofFn fun i : Fin k => G.edgeSet.toFinite.toFinset.card ::
          (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map (start i)).flatten.length =
          k * (1 + G.edgeSet.toFinite.toFinset.card) := by
        rw [List.length_flatten, List.map_ofFn]
        have hm : (List.ofFn (List.length ∘ fun i : Fin k => G.edgeSet.toFinite.toFinset.card ::
            (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map (start i))) =
            List.replicate k (1 + G.edgeSet.toFinite.toFinset.card) := by
          apply List.ext_getElem (by simp); intro i _ _; simp [hcardSub]; omega
        rw [hm, List.sum_replicate, smul_eq_mul]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, Finset.length_sort,
        hcardSub, hepL, hdemL, hstL]
      have h1 : k * (1 + G.edgeSet.toFinite.toFinset.card) ≤ k * (1 + m) := Nat.mul_le_mul_left k (by omega)
      have h2 : n + 4 * m + k * (1 + 2 * n) + k * (1 + m) + 12 ≤ 12 * ((k + 1) * (n + m + 1)) := by nlinarith
      omega
    have hlen_b : (Code.encode (Value := ℕ) x).length ≤ 12 * budget x := by omega
    by_cases hval : isValidComm x = true
    · have hall := hval; simp only [isValidComm, x, decide_eq_true_eq] at hall
      obtain ⟨hV, hE, hk1, hePos, heLe, hcaps, hst, hbal⟩ := hall
      obtain ⟨_, heN1, heNle⟩ := (rat_pos_le_one_iff eps).mp ⟨hePos, heLe⟩
      set Mval := commMaxM cap dem start
      set Meff := max 1 Mval
      set U := Meff * eps.den
      set epsInt := eps.num.natAbs * Meff
      set B0 := (k + 1) * (n + m + 1) + Mval + eps.den + 2
      have hlogU_eq : logU x = Nat.log 2 B0 + 1 := rfl
      have hB0_2 : 2 ≤ B0 := Nat.le_add_left 2 _
      have hB0_knm : (k + 1) * (n + m + 1) ≤ B0 := by dsimp only [B0]; omega
      have hB0_M : Mval ≤ B0 := by dsimp only [B0]; omega
      have hB0_den : eps.den ≤ B0 := by dsimp only [B0]; omega
      have hMeff1 : 1 ≤ Meff := le_max_left 1 Mval
      have hMeff_B0 : Meff ≤ B0 := by dsimp only [Meff]; omega
      have hU_B0 : U ≤ B0 ^ 2 := by dsimp only [U]; rw [sq]; exact Nat.mul_le_mul hMeff_B0 hB0_den
      have hq_eq : U / epsInt = q := div_eps_scaled_eq eps hePos Meff hMeff1
      have hB0_q : q + 1 ≤ B0 := by have hqle : q ≤ eps.den := Nat.div_le_self _ _; dsimp only [B0]; omega
      have hd_eq : commDataOf x = mkCommData cap dem start eps hE := by
        unfold commDataOf; dsimp only [x]; rw [dif_pos hval]
      have hlinB0 : B0 ≤ B0 ^ 2 := by
        have := Nat.pow_le_pow_right (show 0 < B0 by omega) (show 1 ≤ 2 by decide); simpa using this
      have hclM : Nat.clog 2 (m + 2) + 1 ≤ 12 * logU x := by
        rw [hlogU_eq]
        exact log_poly_bound (by have hm : m + 2 ≤ (k + 1) * (n + m + 1) + 2 := by nlinarith
                                 clear * - hm hB0_knm hlinB0; omega) hB0_2
      have hpExp_le : (commDataOf x).pExp ≤ 48 * (q + 1) * logU x := by
        rw [hd_eq]; dsimp only [KCommodityData.pExp, mkCommData]
        change 4 * (U / epsInt + 1) * (Nat.clog 2 (m + 2) + 1) ≤ _
        rw [hq_eq]
        calc 4 * (q + 1) * (Nat.clog 2 (m + 2) + 1)
            ≤ 4 * (q + 1) * (12 * logU x) := Nat.mul_le_mul_left _ hclM
          _ = 48 * (q + 1) * logU x := by ring
      have hpExp_B0 : (commDataOf x).pExp ≤ 8 * B0 ^ 2 := by
        rw [hd_eq]; dsimp only [KCommodityData.pExp, mkCommData]
        change 4 * (U / epsInt + 1) * (Nat.clog 2 (m + 2) + 1) ≤ _
        rw [hq_eq]
        have hcl : Nat.clog 2 (m + 2) ≤ m + 2 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
        have hmB : m + 3 ≤ 2 * B0 := by
          have hm : m ≤ (k + 1) * (n + m + 1) := by nlinarith
          have hB0_3 : 3 ≤ B0 := by
            have : 1 ≤ (k + 1) * (n + m + 1) := by nlinarith
            dsimp only [B0]; omega
          omega
        calc 4 * (q + 1) * (Nat.clog 2 (m + 2) + 1)
            ≤ 4 * B0 * (2 * B0) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hB0_q) (by clear * - hcl hmB; omega)
          _ = 8 * B0 ^ 2 := by ring
      have hR_le : PublicInput.R (commInputOf x) ≤ 16 * B0 ^ 2 := by
        change (commDataOf x).R ≤ _; unfold KCommodityData.R
        have hN_le : (commDataOf x).N ≤ 2 * B0 ^ 2 := by
          rw [hd_eq]; dsimp only [KCommodityData.N, mkCommData]
          change 2 + k + k * n + k * m + U ≤ 2 * B0 ^ 2
          have h1 : k + k * n + k * m ≤ (k + 1) * (n + m + 1) := by nlinarith
          clear * - hB0_knm hU_B0 h1 hlinB0; omega
        clear * - hN_le hpExp_B0; omega
      have hlog_le : logScale (commInputOf x) ≤ 12 * logU x := by
        rw [hlogU_eq]; exact log_poly_bound (by omega) hB0_2
      have hclP : Nat.clog 2 (commDataOf x).pExp + 1 ≤ 12 * logU x := by
        rw [hlogU_eq]; exact log_poly_bound (by omega) hB0_2
      have hsz_le : PublicInput.size (commInputOf x) ≤ 12000 * ((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ 2 := by
        change (((commDataOf x).k + (commDataOf x).k * (commDataOf x).n) +
          (commDataOf x).k * (commDataOf x).m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 (commDataOf x).pExp + 4)) +
          (commDataOf x).m * (1 + (Nat.clog 2 (commDataOf x).pExp + 4)) + 1) * (commDataOf x).pExp *
          (Nat.sqrt (1 / 1) + 1) ≤ _
        have hsq11 : Nat.sqrt (1 / 1) + 1 = 2 := by decide
        have hsq1 : (1 : ℕ) ^ 2 = 1 := rfl
        have hkn : (commDataOf x).k + (commDataOf x).k * (commDataOf x).n ≤ (k + 1) * (n + m + 1) := by
          rw [hd_eq]; dsimp only [mkCommData]; nlinarith
        have hkm : (commDataOf x).k * (commDataOf x).m ≤ (k + 1) * (n + m + 1) := by rw [hd_eq]; dsimp only [mkCommData]; nlinarith
        have hm1 : (commDataOf x).m ≤ (k + 1) * (n + m + 1) := by rw [hd_eq]; dsimp only [mkCommData]; nlinarith
        have h1s : 1 ≤ (k + 1) * (n + m + 1) := by nlinarith
        have hbr : ((commDataOf x).k + (commDataOf x).k * (commDataOf x).n) +
            (commDataOf x).k * (commDataOf x).m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 (commDataOf x).pExp + 4)) +
            (commDataOf x).m * (1 + (Nat.clog 2 (commDataOf x).pExp + 4)) + 1 ≤
            10 * ((k + 1) * (n + m + 1)) * (12 * logU x) := by
          rw [hsq1, mul_one]; clear * - hkn hkm hm1 h1s hclP hlog1; nlinarith
        rw [hsq11]
        calc _ ≤ (10 * ((k + 1) * (n + m + 1)) * (12 * logU x)) * (48 * (q + 1) * logU x) * 2 :=
              Nat.mul_le_mul_right 2 (Nat.mul_le_mul hbr hpExp_le)
          _ = 11520 * ((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ 2 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      have htime_le : time.eval (commInputOf x) ≤ 12000 * time.factor * 12 ^ time.degree * budget x := by
        unfold Budget.eval
        have hpow : (logScale (commInputOf x)) ^ time.degree ≤ 12 ^ time.degree * (logU x) ^ time.degree := by
          calc _ ≤ (12 * logU x) ^ time.degree := Nat.pow_le_pow_left hlog_le _
            _ = _ := mul_pow _ _ _
        have hpow2 : (logU x) ^ 2 * (logU x) ^ time.degree ≤ (logU x) ^ dTot := by
          rw [← pow_add]; exact Nat.pow_le_pow_right hlog1 (by dsimp only [dTot]; omega)
        calc time.factor * PublicInput.size (commInputOf x) * (logScale (commInputOf x)) ^ time.degree
            ≤ time.factor * (12000 * ((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ 2) *
              (12 ^ time.degree * (logU x) ^ time.degree) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz_le) hpow
          _ = 12000 * time.factor * 12 ^ time.degree *
              (((k + 1) * (n + m + 1)) * (q + 1) * ((logU x) ^ 2 * (logU x) ^ time.degree)) := by ring
          _ ≤ 12000 * time.factor * 12 ^ time.degree * budget x :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow2)
      have hmaxV_B0 : commMaxVal x ≤ 12 * B0 := by
        dsimp only [commMaxVal, x]
        have h1 : n + 4 * m + 2 * k + 2 * k * n + k * m + 12 ≤ 12 * ((k + 1) * (n + m + 1)) := by nlinarith
        dsimp only [B0, Mval] at *; omega
      have hlogIn : TDMachine.logInputSize x ≤ 12 * logU x := by
        rw [hlogU_eq]
        exact logInput_bound x hB0_2 ((commInput_metric_le_maxVal x hval).trans (by omega))
      have hlogMV : Nat.log 2 (commMaxVal x) + 1 ≤ 12 * logU x := by
        rw [hlogU_eq]
        exact (Nat.add_le_add_right (Nat.log_le_clog 2 _) 1).trans (log_poly_bound (by omega) hB0_2)
      have hbl_eq : commBitsOf bits x = bits.eval (commInputOf x) := by unfold commBitsOf; rw [if_pos hval]
      have hpadB : padMetaBudget (commMetaOf x) ≤ 140 * budget x := by
        have hm1 : commMetaOf x = [1, k, m, commMaxVal x] := by unfold commMetaOf; rw [if_pos hval]
        rw [hm1]; simp only [padMetaBudget, padMetaLen, padMetaLog, List.length_cons, List.length_nil]
        have hkm1 : (k + 1) * (m + 1) ≤ (k + 1) * (n + m + 1) := Nat.mul_le_mul_left _ (by omega)
        have hlogD : logU x ≤ (logU x) ^ dTot := by
          have := Nat.pow_le_pow_right hlog1 (show 1 ≤ dTot by dsimp only [dTot]; omega); simpa using this
        have hprod : (k + 1) * (m + 1) * (Nat.log 2 (commMaxVal x) + 1) ≤ 12 * budget x := by
          calc (k + 1) * (m + 1) * (Nat.log 2 (commMaxVal x) + 1)
              ≤ ((k + 1) * (n + m + 1)) * (12 * logU x) := Nat.mul_le_mul hkm1 hlogMV
            _ = 12 * (((k + 1) * (n + m + 1)) * logU x) := by ring
            _ ≤ 12 * (((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ dTot) := by
                refine Nat.mul_le_mul_left 12 ?_
                calc ((k + 1) * (n + m + 1)) * logU x
                    ≤ ((k + 1) * (n + m + 1) * (q + 1)) * logU x :=
                      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
                  _ ≤ _ := Nat.mul_le_mul_left _ hlogD
        have hlogB : Nat.log 2 (commMaxVal x) ≤ 12 * budget x := by
          have h1 : (Nat.log 2 (commMaxVal x) + 1) ≤ (k + 1) * (m + 1) * (Nat.log 2 (commMaxVal x) + 1) :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
          omega
        omega
      have hlogU_b : logU x ≤ budget x := by
        dsimp only [budget]
        have h1 : 1 ≤ ((k + 1) * (n + m + 1)) * (q + 1) := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
        have h2 : logU x ≤ (logU x) ^ dTot := by
          have := Nat.pow_le_pow_right hlog1 (show 1 ≤ dTot by dsimp only [dTot]; omega); simpa using this
        exact h2.trans (Nat.le_mul_of_pos_left _ h1)
      have hM1 : (12000 * time.factor * 12 ^ time.degree + Kinv + 200) * budget x =
          12000 * time.factor * 12 ^ time.degree * budget x + Kinv * budget x + 200 * budget x := by ring
      constructor
      · intro b
        let t : Trial KCommodityInput bits.eval := ⟨commInputOf x, fun i => b (i.cast hbl_eq.symm)⟩
        have hdata : (commInnerInOf x, List.ofFn fun i => (b i).val) =
            (Code.encode (Value := ℕ) (PublicInput.encode t.input), (List.ofFn t.bits).map Fin.val) := by
          refine Prod.ext rfl ?_; apply List.ext_getElem (by simp [hbl_eq, t]); intro i _ _; simp [t]
        rw [hdata]
        have hb1 := (hbud t).trans htime_le
        omega
      · have hbl_le : commBitsOf bits x ≤ 12000 * time.factor * 12 ^ time.degree * budget x := by
          rw [hbl_eq]; exact (hle (commInputOf x)).trans htime_le
        have hif : (if commBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) ≤ 12 * budget x := by
          split_ifs <;> omega
        omega
    · have hb0 : commBitsOf bits x = 0 := by unfold commBitsOf; rw [if_neg hval]
      have hm0 : commMetaOf x = [0, 0, 0, 0] := by unfold commMetaOf; rw [if_neg hval]
      have hpad0 : padMetaBudget (commMetaOf x) = 56 := by rw [hm0]; rfl
      have hin0 : commInnerInOf x = Code.encode (Value := ℕ) KCommodityData.emptyData.sections := by
        unfold commInnerInOf commDataOf; rw [dif_neg hval]
      have hKinv_b : Kinv ≤ Kinv * budget x := Nat.le_mul_of_pos_right Kinv hbud1
      have hM1 : (12000 * time.factor * 12 ^ time.degree + Kinv + 200) * budget x =
          12000 * time.factor * 12 ^ time.degree * budget x + Kinv * budget x + 200 * budget x := by ring
      constructor
      · intro b
        have hbits0 : (List.ofFn fun i : Fin (commBitsOf bits x) => (b i).val) = [] := by
          apply List.eq_nil_of_length_eq_zero; simp [hb0]
        rw [hin0, hbits0, hpad0]; dsimp only [Kinv] at hKinv_b hM1 ⊢; omega
      · rw [hb0, if_pos rfl]; omega
  obtain ⟨M, hM⟩ := hBoundAll
  let bad : ∀ x : CommInput, (Fin (commBitsOf bits x) → Fin 2) → Prop := fun x b =>
    postFlowOut (padMeta (commMetaOf x), run (commInnerInOf x, List.ofFn fun i => (b i).val)) = none
  obtain ⟨C, hZE⟩ := solvableZeroError_of_certificate
    (preCommProg bits) postFlowProg (preCommProg_wf bits) postFlowProg_wf
    (commBitsOf bits) (fun x => (commMetaOf x, commInnerInOf x))
    (fun z => (padMeta z.1.1, run (z.1.2, z.2))) postFlowOut
    (WPreComm bits)
    (fun x => (120 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
      (if commBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1))
    (120 + 10 * bits.degree)
    (fun x => by unfold WPreComm; omega)
    (fun _ => le_rfl)
    (preCommProg_exec bits)
    wrappedCert
    WPost (30 + 30 * Clog) hWPost1
    (fun x b =>
      postFlowProg_exec (padMeta (commMetaOf x)) _ (Clog := Clog)
        (by
          by_cases hv : isValidComm x = true
          · refine ⟨1, x.2.2.1, x.2.1, commMaxVal x,
              List.replicate (padMetaLen [1, x.2.2.1, x.2.1, commMaxVal x]) 0,
              by unfold commMetaOf; rw [if_pos hv]; rfl, Or.inr rfl, fun _ => ?_⟩
            rw [List.length_replicate]; dsimp only [padMetaLen]
            have hltW : inputMetric (padMeta (commMetaOf x), run (commInnerInOf x, List.ofFn fun i => (b i).val)) + 2 < WPost x := by
              have h1 := hWPostBound x b
              have h2 : inputMetric (padMeta (commMetaOf x), run (commInnerInOf x, List.ofFn fun i => (b i).val)) + 2 ≤
                  (inputMetric (padMeta (commMetaOf x), run (commInnerInOf x, List.ofFn fun i => (b i).val)) + 2) ^ 2 :=
                Nat.le_self_pow (by decide : 2 ≠ 0) _
              omega
            have hltC : inputMetric (padMeta (commMetaOf x), run (commInnerInOf x, List.ofFn fun i => (b i).val)) + 2 <
                Cw * (inputMetric x + 2) ^ dw := lt_of_lt_of_le hltW ((by omega : WPost x ≤ WPreComm bits x + WPost x + commBitsOf bits x).trans (hCw x))
            have hlog := log_post_le_Clog hltC (commInput_metric_le_maxVal x hv)
            calc (x.2.2.1 + 1) * (x.2.1 + 1) * (Nat.log 2 (2 * inputMetric _ + 2) + 2)
                ≤ (x.2.2.1 + 1) * (x.2.1 + 1) * (Clog * (Nat.log 2 (commMaxVal x) + 1)) :=
                  Nat.mul_le_mul_left _ hlog
              _ = Clog * ((x.2.2.1 + 1) * (x.2.1 + 1) * (Nat.log 2 (commMaxVal x) + 1)) := by ring
          · exact ⟨0, 0, 0, 0, [], by unfold commMetaOf; rw [if_neg hv]; simp [padMeta, padMetaLen], Or.inl rfl, fun h => by omega⟩)
        (hWPostBound x b))
    ⟨Cw, dw, hCw⟩
    (fun x => M * budget x)
    (fun x b => (hM x).1 b)
    (fun x => (2 * M) * budget x)
    (fun x => by have h2 := (hM x).2; have hd : (2 * M) * budget x = M * budget x + M * budget x := (by ring); omega)
    spec
    (fun ⟨n, m, k, _, _, _, _, _⟩ => 1 / ((k * (n + m) + 2 : ℚ)) ^ a)
    bad
    (fun _ _ h => h)
    (fun x b y hy => by
      apply hspec
      rcases x with ⟨n, m, k, G, cap, dem, start, eps⟩
      intro hV hE hk1 hePos heLe hcaps hst
      dsimp only
      intro hfeasSt
      have hbal : ∀ (i : Fin k) (v : Fin n),
          ((∑ e : G.edgeSet, if (G.endpoints e).2 = v then start i e else 0 : ℕ) : ℤ) -
          ((∑ e : G.edgeSet, if (G.endpoints e).1 = v then start i e else 0 : ℕ) : ℤ) = dem i v := by
        intro i v
        have hbv := hfeasSt.2 i v
        unfold netIn' at hbv
        have hrew : (∑ e : G.edgeSet, ((if (G.endpoints e).2 = v then
            if h : e.1 ∈ G.edgeSet then (start i ⟨e.1, h⟩ : ℝ) else 0 else 0) -
            (if (G.endpoints e).1 = v then
            if h : e.1 ∈ G.edgeSet then (start i ⟨e.1, h⟩ : ℝ) else 0 else 0))) =
            ((((∑ e : G.edgeSet, if (G.endpoints e).2 = v then start i e else 0 : ℕ) : ℤ) -
              ((∑ e : G.edgeSet, if (G.endpoints e).1 = v then start i e else 0 : ℕ) : ℤ) : ℤ) : ℝ) := by
          rw [Finset.sum_sub_distrib]; push_cast
          congr 1 <;> (refine Finset.sum_congr rfl fun e _ => ?_; simp only [dif_pos e.2, Subtype.eta])
        rw [hrew] at hbv
        exact Int.cast_injective (α := ℝ) hbv
      have hval : isValidComm ⟨n, m, k, G, cap, dem, start, eps⟩ = true := by
        simp only [isValidComm, decide_eq_true_eq]
        exact ⟨hV, hE, hk1, hePos, heLe, hcaps, hst, hbal⟩
      have hbl_eq : commBitsOf bits ⟨n, m, k, G, cap, dem, start, eps⟩ =
          bits.eval (commInputOf ⟨n, m, k, G, cap, dem, start, eps⟩) := by unfold commBitsOf; rw [if_pos hval]
      let t : Trial KCommodityInput bits.eval :=
        ⟨commInputOf ⟨n, m, k, G, cap, dem, start, eps⟩, fun i => b (i.cast hbl_eq.symm)⟩
      have hdata : (commInnerInOf ⟨n, m, k, G, cap, dem, start, eps⟩, List.ofFn fun i => (b i).val) =
          (Code.encode (Value := ℕ) (PublicInput.encode t.input), (List.ofFn t.bits).map Fin.val) := by
        refine Prod.ext rfl ?_; apply List.ext_getElem (by simp [hbl_eq, t]); intro i _ _; simp [t]
      set out := run (commInnerInOf ⟨n, m, k, G, cap, dem, start, eps⟩, List.ofFn fun i => (b i).val)
      have hmeta : padMeta (commMetaOf ⟨n, m, k, G, cap, dem, start, eps⟩) =
          [1, k, m, commMaxVal ⟨n, m, k, G, cap, dem, start, eps⟩] ++
          List.replicate (padMetaLen [1, k, m, commMaxVal ⟨n, m, k, G, cap, dem, start, eps⟩]) 0 := by
        unfold commMetaOf; rw [if_pos hval]; rfl
      rw [hmeta] at hy
      have hfl1 : out.1 = 1 := by
        rcases out with ⟨fl, D, fs, ps⟩
        unfold postFlowOut at hy; simp only [List.cons_append] at hy
        split_ifs at hy with h1; exact h1.1
      have hacc0 : KCommodityInput.accepts (commInputOf ⟨n, m, k, G, cap, dem, start, eps⟩) out := by
        have hc := hcorr t; rw [← hdata] at hc
        rcases hc with ⟨_, ha⟩ | ⟨h0, _⟩
        · exact ha
        · dsimp only [out] at hfl1; omega
      have hd_eq : commDataOf ⟨n, m, k, G, cap, dem, start, eps⟩ = mkCommData cap dem start eps hE := by
        unfold commDataOf; rw [dif_pos hval]
      have hin_eq : commInputOf ⟨n, m, k, G, cap, dem, start, eps⟩ =
          ⟨mkCommData cap dem start eps hE, hd_eq ▸ (commInputOf ⟨n, m, k, G, cap, dem, start, eps⟩).2⟩ :=
        Subtype.ext hd_eq
      have hacc : KCommodityInput.accepts ⟨mkCommData cap dem start eps hE,
          hd_eq ▸ (commInputOf ⟨n, m, k, G, cap, dem, start, eps⟩).2⟩ out :=
        hin_eq ▸ hacc0
      set Meff := max 1 (commMaxM cap dem start)
      set U := Meff * eps.den
      have hMeff1 : 1 ≤ Meff := le_max_left 1 _
      have hUpos : 0 < U := Nat.mul_pos hMeff1 eps.den_pos
      have hfeasEquiv : ∀ g, CommFeasible' G (fun i v => (dem i v : ℝ)) g ↔
          (mkCommData cap dem start eps hE).Feasible g := by
        intro g; unfold CommFeasible' KCommodityData.Feasible mkCommData KCommodityData.graph KCommodityData.val
        simp only [netIn'_eq_inflow hE]
        dsimp only [U, Meff] at hUpos
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨h1, fun i v => ?_⟩; rw [scaled_int_div_eq _ _ hUpos]; exact h2 i v
        · rintro ⟨h1, h2⟩; refine ⟨h1, fun i v => ?_⟩; have hv := h2 i v; rw [scaled_int_div_eq _ _ hUpos] at hv; exact hv
      have hcongEquiv : ∀ g, congestion' G (fun e => (cap e : ℝ)) g =
          (mkCommData cap dem start eps hE).congestion g := by
        intro g; unfold KCommodityData.congestion mkCommData
        exact congestion'_eq_scaled hE cap U hUpos g
      have hepsEq : ((mkCommData cap dem start eps hE).eps : ℝ) /
          ((mkCommData cap dem start eps hE).U : ℝ) = (eps : ℝ) :=
        rat_eps_scaled_eq eps hePos Meff hMeff1
      rcases out with ⟨fl, D, fs, ps⟩
      unfold postFlowOut at hy; simp only [List.cons_append] at hy
      split_ifs at hy with h1
      injection hy with hy'; subst hy'
      obtain ⟨hD, hflen, hfeas, hopt⟩ := hacc
      refine ⟨fun i e => ((nonnegDiff (fs.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ), rfl, ?_⟩
      have hfEq : (fun i e => ((((nonnegDiff (fs.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ) : ℚ) : ℝ)) =
          Output.commFlow (fl, D, fs, ps) (k := k) (m := m) := by
        funext i e; exact nonnegDiff_commFlow_eq (fl, D, fs, ps) hD hfeas.1 i e
      dsimp only; rw [hfEq]
      refine ⟨(hfeasEquiv _).mpr hfeas, fun g hg => ?_⟩
      have ho := hopt g ((hfeasEquiv g).mp hg)
      dsimp only [KCommodityData.ε] at ho
      rw [← hcongEquiv, ← hcongEquiv, hepsEq] at ho
      exact ho)
    (fun x => by
      rcases x with ⟨n, m, k, G, cap, dem, start, eps⟩
      set x : CommInput := ⟨n, m, k, G, cap, dem, start, eps⟩
      by_cases hval : isValidComm x = true
      · have hbl_eq : commBitsOf bits x = bits.eval (commInputOf x) := by unfold commBitsOf; rw [if_pos hval]
        have hmeta : padMeta (commMetaOf x) = [1, k, m, commMaxVal x] ++
            List.replicate (padMetaLen [1, k, m, commMaxVal x]) 0 := by unfold commMetaOf; rw [if_pos hval]; rfl
        have hsub : ∀ b : Fin (commBitsOf bits x) → Fin 2, bad x b →
            B ⟨commInputOf x, fun i => b (i.cast hbl_eq.symm)⟩ := by
          intro b hbad
          let t : Trial KCommodityInput bits.eval := ⟨commInputOf x, fun i => b (i.cast hbl_eq.symm)⟩
          have hdata : (commInnerInOf x, List.ofFn fun i => (b i).val) =
              (Code.encode (Value := ℕ) (PublicInput.encode t.input), (List.ofFn t.bits).map Fin.val) := by
            refine Prod.ext rfl ?_; apply List.ext_getElem (by simp [hbl_eq, t]); intro i _ _; simp [t]
          have hc := hcorr t
          rcases hc with ⟨hfl1, hacc⟩ | ⟨_, hB⟩
          · exfalso
            dsimp only [bad] at hbad; rw [hmeta, hdata] at hbad
            rcases h : run (Code.encode (Value := ℕ) (PublicInput.encode t.input), (List.ofFn t.bits).map Fin.val) with ⟨fl, D, fs, ps⟩
            rw [h] at hfl1 hacc hbad
            have hall := hval; simp only [isValidComm, x, decide_eq_true_eq] at hall
            have hd_eq : commDataOf x = mkCommData cap dem start eps hall.2.1 := by
              unfold commDataOf; dsimp only [x]; rw [dif_pos hval]
            have hin_eq : commInputOf x =
                ⟨mkCommData cap dem start eps hall.2.1, hd_eq ▸ (commInputOf x).2⟩ :=
              Subtype.ext hd_eq
            have hacc' : KCommodityInput.accepts ⟨mkCommData cap dem start eps hall.2.1,
                hd_eq ▸ (commInputOf x).2⟩ (fl, D, fs, ps) :=
              hin_eq ▸ hacc
            obtain ⟨hD, hflen, _, _⟩ := hacc'
            dsimp only at hfl1 hD
            have hkm_eq : fs.length = k * m := hflen
            unfold postFlowOut at hbad; simp [hfl1, hD, hkm_eq] at hbad
          · exact hB
        let e : (Fin (commBitsOf bits x) → Fin 2) ≃ (Fin (bits.eval (commInputOf x)) → Fin 2) :=
          Equiv.arrowCongr (finCongr hbl_eq) (Equiv.refl _)
        have hcard : (Finset.univ.filter fun b => bad x b).card ≤
            (Finset.univ.filter fun b : Fin (bits.eval (commInputOf x)) → Fin 2 => B ⟨commInputOf x, b⟩).card := by
          have hinj : ((Finset.univ.filter fun b => bad x b).image e).card =
              (Finset.univ.filter fun b => bad x b).card := Finset.card_image_of_injective _ e.injective
          rw [← hinj]
          refine Finset.card_le_card fun b' hb' => ?_
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
          obtain ⟨b, hbad, rfl⟩ := hb'
          exact hsub b hbad
        have hRge : k * (n + m) + 2 ≤ PublicInput.R (commInputOf x) := by
          have hall := hval; simp only [isValidComm, x, decide_eq_true_eq] at hall
          have hd_eq : commDataOf x = mkCommData cap dem start eps hall.2.1 := by
            unfold commDataOf; dsimp only [x]; rw [dif_pos hval]
          change k * (n + m) + 2 ≤ (commDataOf x).R
          rw [hd_eq]; unfold KCommodityData.R KCommodityData.N; dsimp only [mkCommData]
          have : k * (n + m) = k * n + k * m := by ring
          omega
        have hf1 : ((Finset.univ.filter fun b => bad x b).card : ℚ) / 2 ^ commBitsOf bits x ≤
            1 / (PublicInput.R (commInputOf x) : ℚ) ^ a := by
          rw [show (2 : ℚ) ^ commBitsOf bits x = (2 : ℚ) ^ bits.eval (commInputOf x) by rw [hbl_eq]]
          have hcardQ : ((Finset.univ.filter fun b => bad x b).card : ℚ) ≤
              ((Finset.univ.filter fun b : Fin (bits.eval (commInputOf x)) → Fin 2 => B ⟨commInputOf x, b⟩).card : ℚ) := by
            exact_mod_cast hcard
          exact (div_le_div_of_nonneg_right hcardQ (by positivity)).trans (hfail (commInputOf x))
        have hmono := inv_pow_mono_rat (a := a) (show 1 ≤ k * (n + m) + 2 by omega) hRge
        have hcast : ((k * (n + m) + 2 : ℕ) : ℚ) = (k * (n + m) + 2 : ℚ) := by push_cast; ring
        rw [hcast] at hmono
        exact hf1.trans hmono
      · have hzero : Finset.univ.filter (fun b => bad x b) = ∅ := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          dsimp only [bad]; unfold commMetaOf; rw [if_neg hval]; simp [padMeta, padMetaLen, postFlowOut]
        rw [hzero, Finset.card_empty, Nat.cast_zero, zero_div]
        exact div_nonneg zero_le_one (pow_nonneg (by norm_cast; omega) a))
  refine ⟨C * (2 * M), dTot, ?_⟩
  have hrew : (fun x : CommInput => C * (2 * M * budget x)) =
      (fun ⟨n, m, k, G, cap, dem, start, eps⟩ =>
        let M_ := max (sSup (Set.range cap))
          (max (sSup (Set.range fun p : Fin k × Fin n => (dem p.1 p.2).natAbs))
               (sSup (Set.range fun p : Fin k × G.edgeSet => start p.1 p.2)))
        C * (2 * M) * ((k + 1) * (n + m + 1)) * (eps.den / eps.num.toNat + 1) *
          (Nat.log 2 ((k + 1) * (n + m + 1) + M_ + eps.den + 2) + 1) ^ dTot) := by
    funext ⟨n, m, k, G, cap, dem, start, eps⟩; dsimp only [budget, logU, commMaxM]; ring
  rw [hrew] at hZE
  simpa using hZE

/-! ## 3. `kMultiflow` -/

def validMultiSpec : MultiflowInput → MultiFlowOutput → Prop := fun x output =>
  let ⟨n, m, k, G, cap, pairs, eps⟩ := x
  G.vertexSet = Set.univ → G.edgeSet = Set.univ →
  1 ≤ k → 0 < eps → eps ≤ 1 →
  (∀ e, 1 ≤ cap e) →
  ∀ (hsrc : ∀ i, (pairs i).1 < n) (hsink : ∀ i, (pairs i).2 < n),
  (∀ i, (pairs i).1 ≠ (pairs i).2) →
    let src : Fin k → Fin n := fun i => ⟨(pairs i).1, hsrc i⟩
    let sink : Fin k → Fin n := fun i => ⟨(pairs i).2, hsink i⟩
    let capR : G.edgeSet → ℝ := fun e => (cap e : ℝ)
    ∃ f : Fin k → Fin m → ℚ, output = ⟨k, m, f⟩ ∧
      let fR : Fin k → Fin m → ℝ := fun i e => (f i e : ℝ)
      MultiflowFeasible' G capR src sink fR ∧
      ∀ g, MultiflowFeasible' G capR src sink g →
        (1 - (eps : ℝ)) * totalValue' G sink g ≤ totalValue' G sink fR

private theorem multiInnerInOf_mem_le (x : MultiflowInput) {v : ℕ} (hv : v ∈ multiInnerInOf x) :
    v ≤ (inputMetric x + 2) ^ 3 + 10 := by
  unfold multiInnerInOf at hv
  have hpow13 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 3 by decide)
    simpa only [pow_one] using this
  have hpow23 : (inputMetric x + 2) ^ 2 ≤ (inputMetric x + 2) ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  by_cases hvalid : isValidMulti x = true
  · rcases x with ⟨n, m, k, G, cap, pairs, eps⟩
    have hall := hvalid; simp only [isValidMulti, decide_eq_true_eq] at hall
    have hd : multiDataOf ⟨n, m, k, G, cap, pairs, eps⟩ =
        mkMultiData cap pairs eps hall.2.1 (fun i => (hall.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2 i).2.1) := by
      unfold multiDataOf; rw [dif_pos hvalid]
    rw [hd, code_multiSections] at hv
    have hmem : ∀ w ∈ Code.encode (Value := ℕ) (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput), w ≤ inputMetric _ :=
      fun w hw => le_inputMetric _ hw
    have hn : n ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := hmem _ (by rw [code_multiInput]; simp)
    have hm : m ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := hmem _ (by rw [code_multiInput]; simp)
    have hk : k ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := hmem _ (by rw [code_multiInput]; simp)
    have hEN : eps.num.natAbs ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := hmem _ (by rw [code_multiInput]; simp)
    have hED : eps.den ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := hmem _ (by rw [code_multiInput]; simp)
    have hMle : multiMaxM cap ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := by
      unfold multiMaxM
      exact sSup_range_le _ fun e => hmem _ (by
        rw [code_multiInput]; simp only [List.mem_append, List.mem_cons]
        left; left; right; right; exact List.mem_map_of_mem (by simp))
    set Meff := max 1 (multiMaxM cap)
    set U := Meff * eps.den
    have hMeff_le : Meff ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 2 := by dsimp only [Meff]; omega
    have hU_le2 : U ≤ (inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 2) ^ 2 := by
      dsimp only [U]; rw [sq]; exact Nat.mul_le_mul hMeff_le (by omega)
    have hEps_le2 : eps.num.natAbs * Meff ≤ (inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 2) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) hMeff_le
    simp only [mkMultiData, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (((h1 | h2) | h3) | h4)
    · dsimp only [U, Meff] at hU_le2 hEps_le2 ⊢
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rw [List.mem_flatten] at h2; obtain ⟨l, hl, hv'⟩ := h2
      rw [List.mem_ofFn] at hl; obtain ⟨e, rfl⟩ := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl | rfl | rfl
      · omega
      · have := (G.endpoints ⟨e, hall.2.1 ▸ Set.mem_univ e⟩).1.isLt; omega
      · have := (G.endpoints ⟨e, hall.2.1 ▸ Set.mem_univ e⟩).2.isLt; omega
      · have hc : cap ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) :=
          (le_sSup_range cap _).trans hMle
        have hmul : cap ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ * U ≤ (inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 2) ^ 3 := by
          calc cap ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ * U
              ≤ (inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 2) *
                (inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 2) ^ 2 :=
                Nat.mul_le_mul (by omega) hU_le2
            _ = (inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 2) ^ 3 := by ring
        dsimp only [U, Meff] at hmul ⊢; omega
    · subst h3; omega
    · rw [List.mem_flatten] at h4; obtain ⟨l, hl, hv'⟩ := h4
      rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl | rfl
      · omega
      · have := (hall.2.2.2.2.2.2 i).1; omega
      · have := (hall.2.2.2.2.2.2 i).2.1; omega
  · have hd : multiDataOf x = KMultiflowData.emptyData := by unfold multiDataOf; rw [dif_neg hvalid]
    rw [hd, code_multiSections] at hv
    simp only [KMultiflowData.emptyData, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatten, List.mem_ofFn] at hv
    rcases hv with (((h1 | ⟨_, ⟨e, rfl⟩, _⟩) | rfl) | ⟨_, ⟨i, rfl⟩, hl⟩)
    · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · exact Fin.elim0 e
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> omega

private theorem multiInput_metric_le_maxVal (x : MultiflowInput) (hval : isValidMulti x = true) :
    inputMetric x ≤ multiMaxVal x := by
  classical
  rcases x with ⟨n, m, k, G, cap, pairs, eps⟩
  simp only [isValidMulti, decide_eq_true_eq] at hval
  obtain ⟨hV, hE, hk1, hePos, heLe, _, hst⟩ := hval
  obtain ⟨hnn, _, heNle⟩ := (rat_pos_le_one_iff eps).mp ⟨hePos, heLe⟩
  have hvC : G.vertexSet.toFinite.toFinset.card = n := by rw [← code_set_fin_eq_univ_iff]; exact hV
  have heC : G.edgeSet.toFinite.toFinset.card = m := by rw [← code_set_fin_eq_univ_iff]; exact hE
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = m := by
    rw [Finset.length_sort]; have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
    rw [h1, Finset.card_univ]; have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
    have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
      apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp
    omega
  refine inputMetric_le_of_bounds _ ?_ ?_
  · rw [code_multiInput]
    have hepL : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
        let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * m := by
      rw [List.length_flatten, List.map_map]
      have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
          (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) = List.replicate m 2 := by
        apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hcardSub]); intro i _ _; simp
      rw [hc, List.sum_replicate, smul_eq_mul]; omega
    have hprL : (List.ofFn fun i : Fin k => [(pairs i).1, (pairs i).2]).flatten.length = 2 * k := by
      rw [List.length_flatten, List.map_ofFn]
      have hc : (List.length ∘ fun i : Fin k => [(pairs i).1, (pairs i).2]) = fun _ => 2 := by funext _; rfl
      have hr : (List.ofFn fun _ : Fin k => 2) = List.replicate k 2 := by
        apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
      rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, Finset.length_sort,
      hvC, heC, hcardSub, hepL, hprL, multiMaxVal]
    omega
  · intro v hv; rw [code_multiInput] at hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    dsimp only [multiMaxVal]
    rcases hv with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
    · rcases h1 with rfl | rfl | rfl <;> omega
    · rcases h2 with rfl | h2
      · simp only [List.length_map, Finset.length_sort, hvC]; omega
      · rw [List.mem_map] at h2; obtain ⟨u, _, rfl⟩ := h2; have := u.isLt; omega
    · rcases h3 with rfl | h3
      · simp only [List.length_map, Finset.length_sort, heC]; omega
      · rw [List.mem_map] at h3; obtain ⟨e, _, rfl⟩ := h3; have := e.isLt; omega
    · rcases h4 with rfl | h4
      · omega
      · rw [List.mem_flatten] at h4; obtain ⟨l, hl, hv'⟩ := h4
        rw [List.mem_map] at hl; obtain ⟨e, _, rfl⟩ := hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | rfl
        · have := (G.endpoints e).1.isLt; omega
        · have := (G.endpoints e).2.isLt; omega
    · rcases h5 with rfl | h5
      · omega
      · rw [List.mem_map] at h5; obtain ⟨e, _, rfl⟩ := h5
        have hle := le_sSup_range cap e
        change cap e ≤ n + 4 * m + 2 * k + 11 + multiMaxM cap + eps.den
        unfold multiMaxM; omega
    · rcases h6 with rfl | h6
      · omega
      · rw [List.mem_flatten] at h6; obtain ⟨l, hl, hv'⟩ := h6
        rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | rfl
        · have := (hst i).1; omega
        · have := (hst i).2.1; omega
    · rcases h7 with rfl | rfl | rfl
      · simp [hnn]
      · omega
      · omega

set_option maxHeartbeats 1600000 in
-- Channel bridge combining pre-codec, metadata-padded solver certificate, and rational post-codec.
theorem kMultiflow (a : ℕ) (spec : IOSpec MultiflowInput MultiFlowOutput)
    (hspec : ∀ x y, validMultiSpec x y → spec.valid x y) :
    ∃ c d, (tdWordRAM.withChannel [.less, .add, .sub, .mul, .div]).SolvableZeroError
      uniformWordStream spec
      (fun ⟨n, m, k, _, cap, _, eps⟩ =>
        let M := sSup (Set.range cap)
        c * ((k + 1) * (n + m + 1)) * (eps.den / eps.num.toNat + 1) *
          (Nat.log 2 ((k + 1) * (n + m + 1) + M + eps.den + 2) + 1) ^ d)
      (fun ⟨n, m, k, _, _, _, _⟩ => 1 - 1 / ((k * (n + m) + 2 : ℝ)) ^ a) := by
  classical
  obtain ⟨time, bits, B, run, pSol, solBudget, ⟨solCert⟩, hle, hfail, hcorr, hbud⟩ :=
    BlockFlow.Word.Applications.Multi.tKMultiflow a
  let wrappedCert := Certificate.wrapPadMeta solCert
  obtain ⟨COut, dOut, hOutBound⟩ := cert_output_poly solCert
  let dTot := max time.degree bits.degree + 2
  let logU : MultiflowInput → ℕ := fun ⟨n, m, k, _, cap, _, eps⟩ =>
    Nat.log 2 ((k + 1) * (n + m + 1) + multiMaxM cap + eps.den + 2) + 1
  let budget : MultiflowInput → ℕ := fun x =>
    let ⟨n, m, k, _, _, _, eps⟩ := x
    ((k + 1) * (n + m + 1)) * (eps.den / eps.num.toNat + 1) * (logU x) ^ dTot
  let WPost : MultiflowInput → ℕ := fun x =>
    (COut * (inputMetric (multiInnerInOf x, List.replicate (multiBitsOf bits x) 1) + 2) ^ dOut +
      12 * (inputMetric x + 2) ^ 3 + 40) ^ 2 + 10
  have hWPost1 : ∀ x, 1 ≤ WPost x := fun _ => by dsimp only [WPost]; omega
  have hWPostBound : ∀ x (b : Fin (multiBitsOf bits x) → Fin 2),
      (inputMetric (padMeta (multiMetaOf x), run (multiInnerInOf x, List.ofFn fun i => (b i).val)) + 2) ^ 2 + 10 < WPost x := by
    intro x b
    let bitsL : List ℕ := List.ofFn fun i => (b i).val
    have hOut := (hOutBound (multiInnerInOf x, bitsL)).trans
      (Nat.mul_le_mul_left COut (Nat.pow_le_pow_left (Nat.add_le_add_right (metric_bits_le_replicate b) 2) dOut))
    have hMeta : inputMetric (padMeta (multiMetaOf x)) ≤ 12 * (inputMetric x + 2) ^ 3 + 30 := by
      unfold multiMetaOf; split_ifs with hv
      · rcases x with ⟨n, m, k, G, cap, pairs, eps⟩
        have hm1 : k ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := le_inputMetric _ (by rw [code_multiInput]; simp)
        have hm2 : m ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := le_inputMetric _ (by rw [code_multiInput]; simp)
        have hm3 : multiMaxVal ⟨n, m, k, G, cap, pairs, eps⟩ ≤ 10 * inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 20 := by
          have hn : n ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := le_inputMetric _ (by rw [code_multiInput]; simp)
          have hED : eps.den ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := le_inputMetric _ (by rw [code_multiInput]; simp)
          have hMle : multiMaxM cap ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := by
            unfold multiMaxM
            exact sSup_range_le _ fun e => le_inputMetric _ (by
              rw [code_multiInput]; simp only [List.mem_append, List.mem_cons]
              left; left; right; right; exact List.mem_map_of_mem (by simp))
          dsimp only [multiMaxVal]; omega
        exact padMeta_metric_le hm1 hm2 hm3
      · exact padMeta_zero_metric_le.trans (by omega)
    have hPair := metric_pair_le_add (padMeta (multiMetaOf x)) (run (multiInnerInOf x, bitsL))
    have hlt : inputMetric (padMeta (multiMetaOf x), run (multiInnerInOf x, bitsL)) + 2 <
        COut * (inputMetric (multiInnerInOf x, List.replicate (multiBitsOf bits x) 1) + 2) ^ dOut +
        12 * (inputMetric x + 2) ^ 3 + 40 := by omega
    have hsq := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    dsimp only [WPost, bitsL] at *; omega
  have hPrePostPoly : ∃ C d : ℕ, ∀ x : MultiflowInput,
      WPreMulti bits x + WPost x + multiBitsOf bits x ≤ C * (inputMetric x + 2) ^ d := by
    obtain ⟨C1, d1, h1⟩ := WPreMulti_poly bits
    refine WPost_poly_helper (WPreMulti bits) (multiBitsOf bits) multiInnerInOf COut dOut ⟨C1, d1, h1⟩
      ⟨25 + C1, max d1 3, fun x => ?_⟩
    have hb1 : multiBitsOf bits x ≤ C1 * (inputMetric x + 2) ^ d1 := (Nat.le_add_left _ _).trans (h1 x)
    have hdims : (multiDataOf x).m ≤ inputMetric x + 2 ∧ (multiDataOf x).k ≤ inputMetric x + 2 := by
      have hm : x.2.1 ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_⟩; rw [code_multiInput]; simp)
      have hk : x.2.2.1 ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_⟩; rw [code_multiInput]; simp)
      unfold multiDataOf; split_ifs
      · rcases x with ⟨_,_,_,_,_,_,_⟩; dsimp only [mkMultiData] at *; omega
      · simp [KMultiflowData.emptyData]
    have hsecL : (multiInnerInOf x).length = 10 + 4 * (multiDataOf x).m + 3 * (multiDataOf x).k :=
      code_multiSections_length (multiDataOf x)
    have hpow1 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ max d1 3 := by
      have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) ((show 1 ≤ 3 by decide).trans (le_max_right d1 3))
      simpa using this
    have hpow3 : (inputMetric x + 2) ^ 3 ≤ (inputMetric x + 2) ^ max d1 3 := Nat.pow_le_pow_right (by omega) (le_max_right d1 3)
    have hpowd1 : (inputMetric x + 2) ^ d1 ≤ (inputMetric x + 2) ^ max d1 3 := Nat.pow_le_pow_right (by omega) (le_max_left d1 3)
    have hC1 : C1 * (inputMetric x + 2) ^ d1 ≤ C1 * (inputMetric x + 2) ^ max d1 3 := Nat.mul_le_mul_left C1 hpowd1
    have hdist : (25 + C1) * (inputMetric x + 2) ^ max d1 3 =
        25 * (inputMetric x + 2) ^ max d1 3 + C1 * (inputMetric x + 2) ^ max d1 3 := by ring
    refine inputMetric_le_of_bounds _ ?_ ?_
    · change (Code.encode (Value := ℕ) (multiInnerInOf x) ++
        Code.encode (Value := ℕ) (List.replicate (multiBitsOf bits x) 1)).length ≤ _
      rw [List.length_append, code_list_nat, code_list_nat]; simp only [List.length_cons, List.length_replicate, hsecL]; omega
    · intro v hv
      change v ∈ Code.encode (Value := ℕ) (multiInnerInOf x) ++
        Code.encode (Value := ℕ) (List.replicate (multiBitsOf bits x) 1) at hv
      rw [List.mem_append, code_list_nat, code_list_nat] at hv
      simp only [List.mem_cons, List.mem_replicate] at hv
      rcases hv with (rfl | hv1) | (rfl | ⟨_, rfl⟩)
      · omega
      · have := multiInnerInOf_mem_le x hv1; omega
      · simp only [List.length_replicate]; omega
      · omega
  obtain ⟨Cw, dw, hCw⟩ := hPrePostPoly
  let Clog := Nat.log 2 (2 * Cw + 2) + 2 * dw + 4
  let Kinv := solBudget (Code.encode (Value := ℕ) KMultiflowData.emptyData.sections, []) + 80
  have hBoundAll : ∃ M : ℕ, ∀ x : MultiflowInput,
      (∀ b : Fin (multiBitsOf bits x) → Fin 2,
        solBudget (multiInnerInOf x, List.ofFn fun i => (b i).val) + padMetaBudget (multiMetaOf x) ≤ M * budget x) ∧
      (Code.encode (Value := ℕ) x).length + multiBitsOf bits x +
        (if multiBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ M * budget x := by
    refine ⟨50000 * time.factor * 12 ^ time.degree + Kinv + 200, fun x => ?_⟩
    rcases x with ⟨n, m, k, G, cap, pairs, eps⟩
    set x : MultiflowInput := ⟨n, m, k, G, cap, pairs, eps⟩
    set q : ℕ := eps.den / eps.num.toNat
    have hlog1 : 1 ≤ logU x := by dsimp only [logU]; omega
    have hbud1 : 1 ≤ budget x := by
      dsimp only [budget]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.pow_pos hlog1)
    have hknm_b : (k + 1) * (n + m + 1) ≤ budget x := by
      dsimp only [budget]
      exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hlog1))
    have hlen_x : (Code.encode (Value := ℕ) x).length ≤ 12 * ((k + 1) * (n + m + 1)) := by
      dsimp only [x]; rw [code_multiInput]
      have hvC : G.vertexSet.toFinite.toFinset.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ G.vertexSet.toFinite.toFinset
      have heC : G.edgeSet.toFinite.toFinset.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ G.edgeSet.toFinite.toFinset
      have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = G.edgeSet.toFinite.toFinset.card := by
        rw [Finset.length_sort]; have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
        rw [h1, Finset.card_univ]; have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
        have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
          apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp
        omega
      have hepL : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * G.edgeSet.toFinite.toFinset.card := by
        rw [List.length_flatten, List.map_map]
        have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
            (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) =
            List.replicate G.edgeSet.toFinite.toFinset.card 2 := by
          apply List.ext_getElem (by simp [hcardSub]); intro i _ _; simp
        rw [hc, List.sum_replicate, smul_eq_mul]; omega
      have hprL : (List.ofFn fun i : Fin k => [(pairs i).1, (pairs i).2]).flatten.length = 2 * k := by
        rw [List.length_flatten, List.map_ofFn]
        have hc : (List.length ∘ fun i : Fin k => [(pairs i).1, (pairs i).2]) = fun _ => 2 := by funext _; rfl
        have hr : (List.ofFn fun _ : Fin k => 2) = List.replicate k 2 := by
          apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
        rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, Finset.length_sort,
        hcardSub, hepL, hprL]
      have h1 : n + 4 * m + 2 * k + 11 ≤ 12 * ((k + 1) * (n + m + 1)) := by nlinarith
      omega
    have hlen_b : (Code.encode (Value := ℕ) x).length ≤ 12 * budget x := by omega
    by_cases hval : isValidMulti x = true
    · have hall := hval; simp only [isValidMulti, x, decide_eq_true_eq] at hall
      obtain ⟨hV, hE, hk1, hePos, heLe, hcaps, hst⟩ := hall
      obtain ⟨_, heN1, heNle⟩ := (rat_pos_le_one_iff eps).mp ⟨hePos, heLe⟩
      set Mval := multiMaxM cap
      set Meff := max 1 Mval
      set U := Meff * eps.den
      set epsInt := eps.num.natAbs * Meff
      set B0 := (k + 1) * (n + m + 1) + Mval + eps.den + 2
      have hlogU_eq : logU x = Nat.log 2 B0 + 1 := rfl
      have hB0_2 : 2 ≤ B0 := Nat.le_add_left 2 _
      have hB0_knm : (k + 1) * (n + m + 1) ≤ B0 := by dsimp only [B0]; omega
      have hB0_M : Mval ≤ B0 := by dsimp only [B0]; omega
      have hB0_den : eps.den ≤ B0 := by dsimp only [B0]; omega
      have hMeff1 : 1 ≤ Meff := le_max_left 1 Mval
      have hMeff_B0 : Meff ≤ B0 := by dsimp only [Meff]; omega
      have hU_B0 : U ≤ B0 ^ 2 := by dsimp only [U]; rw [sq]; exact Nat.mul_le_mul hMeff_B0 hB0_den
      have hq_eq : U / epsInt = q := div_eps_scaled_eq eps hePos Meff hMeff1
      have hB0_q : q + 1 ≤ B0 := by have hqle : q ≤ eps.den := Nat.div_le_self _ _; dsimp only [B0]; omega
      have hd_eq : multiDataOf x = mkMultiData cap pairs eps hE (fun i => (hst i).1) (fun i => (hst i).2.1) := by
        unfold multiDataOf; dsimp only [x]; rw [dif_pos hval]
      have hlinB0 : B0 ≤ B0 ^ 2 := by
        have := Nat.pow_le_pow_right (show 0 < B0 by omega) (show 1 ≤ 2 by decide); simpa using this
      have hclM : Nat.clog 2 (m + 2) + 1 ≤ 12 * logU x := by
        rw [hlogU_eq]
        exact log_poly_bound (by have hm : m + 2 ≤ (k + 1) * (n + m + 1) + 2 := by nlinarith
                                 clear * - hm hB0_knm hlinB0; omega) hB0_2
      have hpExp_le : (multiDataOf x).pExp ≤ 96 * (q + 1) * logU x := by
        rw [hd_eq]; dsimp only [KMultiflowData.pExp, mkMultiData]
        change 8 * (U / epsInt + 1) * (Nat.clog 2 (m + 2) + 1) ≤ _
        rw [hq_eq]
        calc 8 * (q + 1) * (Nat.clog 2 (m + 2) + 1)
            ≤ 8 * (q + 1) * (12 * logU x) := Nat.mul_le_mul_left _ hclM
          _ = 96 * (q + 1) * logU x := by ring
      have hpExp_B0 : (multiDataOf x).pExp ≤ 16 * B0 ^ 2 := by
        rw [hd_eq]; dsimp only [KMultiflowData.pExp, mkMultiData]
        change 8 * (U / epsInt + 1) * (Nat.clog 2 (m + 2) + 1) ≤ _
        rw [hq_eq]
        have hcl : Nat.clog 2 (m + 2) ≤ m + 2 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
        have hmB : m + 3 ≤ 2 * B0 := by
          have hm : m ≤ (k + 1) * (n + m + 1) := by nlinarith
          have hB0_3 : 3 ≤ B0 := by
            have : 1 ≤ (k + 1) * (n + m + 1) := by nlinarith
            dsimp only [B0]; omega
          omega
        calc 8 * (q + 1) * (Nat.clog 2 (m + 2) + 1)
            ≤ 8 * B0 * (2 * B0) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hB0_q) (by clear * - hcl hmB; omega)
          _ = 16 * B0 ^ 2 := by ring
      have hR_le : PublicInput.R (multiInputOf x) ≤ 32 * B0 ^ 2 := by
        change (multiDataOf x).R ≤ _; unfold KMultiflowData.R
        have hN_le : (multiDataOf x).N ≤ 2 * B0 ^ 2 := by
          rw [hd_eq]; dsimp only [KMultiflowData.N, mkMultiData]
          change 2 + k * n + k * m + U ≤ 2 * B0 ^ 2
          have h1 : k * n + k * m ≤ (k + 1) * (n + m + 1) := by nlinarith
          clear * - hB0_knm hU_B0 h1 hlinB0; omega
        clear * - hN_le hpExp_B0; omega
      have hlog_le : logScale (multiInputOf x) ≤ 12 * logU x := by
        rw [hlogU_eq]; exact log_poly_bound (by omega) hB0_2
      have hclP : Nat.clog 2 (multiDataOf x).pExp + 1 ≤ 12 * logU x := by
        rw [hlogU_eq]; exact log_poly_bound (by omega) hB0_2
      have hsz_le : PublicInput.size (multiInputOf x) ≤ 50000 * ((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ 2 := by
        change (((multiDataOf x).k * (multiDataOf x).n + 2) +
          ((multiDataOf x).k * (multiDataOf x).m + 2 * (multiDataOf x).k) * 1 ^ 2 *
            (1 ^ 2 + (Nat.clog 2 (multiDataOf x).pExp + 4)) +
          (multiDataOf x).m * (1 + (Nat.clog 2 (multiDataOf x).pExp + 4)) + 1) * (multiDataOf x).pExp *
          (Nat.sqrt (1 / 1) + 1) ≤ _
        have hsq11 : Nat.sqrt (1 / 1) + 1 = 2 := by decide
        have hsq1 : (1 : ℕ) ^ 2 = 1 := rfl
        have hkn : (multiDataOf x).k * (multiDataOf x).n ≤ (k + 1) * (n + m + 1) := by rw [hd_eq]; dsimp only [mkMultiData]; nlinarith
        have hkm : (multiDataOf x).k * (multiDataOf x).m + 2 * (multiDataOf x).k ≤ 3 * ((k + 1) * (n + m + 1)) := by
          rw [hd_eq]; dsimp only [mkMultiData]; nlinarith
        have hm1 : (multiDataOf x).m ≤ (k + 1) * (n + m + 1) := by rw [hd_eq]; dsimp only [mkMultiData]; nlinarith
        have h1s : 1 ≤ (k + 1) * (n + m + 1) := by nlinarith
        have hbr : ((multiDataOf x).k * (multiDataOf x).n + 2) +
            ((multiDataOf x).k * (multiDataOf x).m + 2 * (multiDataOf x).k) * 1 ^ 2 *
              (1 ^ 2 + (Nat.clog 2 (multiDataOf x).pExp + 4)) +
            (multiDataOf x).m * (1 + (Nat.clog 2 (multiDataOf x).pExp + 4)) + 1 ≤
            20 * ((k + 1) * (n + m + 1)) * (12 * logU x) := by
          rw [hsq1, mul_one]; clear * - hkn hkm hm1 h1s hclP hlog1; nlinarith
        rw [hsq11]
        calc _ ≤ (20 * ((k + 1) * (n + m + 1)) * (12 * logU x)) * (96 * (q + 1) * logU x) * 2 :=
              Nat.mul_le_mul_right 2 (Nat.mul_le_mul hbr hpExp_le)
          _ = 46080 * ((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ 2 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      have htime_le : time.eval (multiInputOf x) ≤ 50000 * time.factor * 12 ^ time.degree * budget x := by
        unfold Budget.eval
        have hpow : (logScale (multiInputOf x)) ^ time.degree ≤ 12 ^ time.degree * (logU x) ^ time.degree := by
          calc _ ≤ (12 * logU x) ^ time.degree := Nat.pow_le_pow_left hlog_le _
            _ = _ := mul_pow _ _ _
        have hpow2 : (logU x) ^ 2 * (logU x) ^ time.degree ≤ (logU x) ^ dTot := by
          rw [← pow_add]; exact Nat.pow_le_pow_right hlog1 (by dsimp only [dTot]; omega)
        calc time.factor * PublicInput.size (multiInputOf x) * (logScale (multiInputOf x)) ^ time.degree
            ≤ time.factor * (50000 * ((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ 2) *
              (12 ^ time.degree * (logU x) ^ time.degree) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz_le) hpow
          _ = 50000 * time.factor * 12 ^ time.degree *
              (((k + 1) * (n + m + 1)) * (q + 1) * ((logU x) ^ 2 * (logU x) ^ time.degree)) := by ring
          _ ≤ 50000 * time.factor * 12 ^ time.degree * budget x :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow2)
      have hmaxV_B0 : multiMaxVal x ≤ 12 * B0 := by
        dsimp only [multiMaxVal, x]
        have h1 : n + 4 * m + 2 * k + 11 ≤ 11 * ((k + 1) * (n + m + 1)) := by nlinarith
        dsimp only [B0, Mval] at *; omega
      have hlogIn : TDMachine.logInputSize x ≤ 12 * logU x := by
        rw [hlogU_eq]
        exact logInput_bound x hB0_2 ((multiInput_metric_le_maxVal x hval).trans (by omega))
      have hlogMV : Nat.log 2 (multiMaxVal x) + 1 ≤ 12 * logU x := by
        rw [hlogU_eq]
        exact (Nat.add_le_add_right (Nat.log_le_clog 2 _) 1).trans (log_poly_bound (by omega) hB0_2)
      have hbl_eq : multiBitsOf bits x = bits.eval (multiInputOf x) := by unfold multiBitsOf; rw [if_pos hval]
      have hpadB : padMetaBudget (multiMetaOf x) ≤ 140 * budget x := by
        have hm1 : multiMetaOf x = [1, k, m, multiMaxVal x] := by unfold multiMetaOf; rw [if_pos hval]
        rw [hm1]; simp only [padMetaBudget, padMetaLen, padMetaLog, List.length_cons, List.length_nil]
        have hkm1 : (k + 1) * (m + 1) ≤ (k + 1) * (n + m + 1) := Nat.mul_le_mul_left _ (by omega)
        have hlogD : logU x ≤ (logU x) ^ dTot := by
          have := Nat.pow_le_pow_right hlog1 (show 1 ≤ dTot by dsimp only [dTot]; omega); simpa using this
        have hprod : (k + 1) * (m + 1) * (Nat.log 2 (multiMaxVal x) + 1) ≤ 12 * budget x := by
          calc (k + 1) * (m + 1) * (Nat.log 2 (multiMaxVal x) + 1)
              ≤ ((k + 1) * (n + m + 1)) * (12 * logU x) := Nat.mul_le_mul hkm1 hlogMV
            _ = 12 * (((k + 1) * (n + m + 1)) * logU x) := by ring
            _ ≤ 12 * (((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ dTot) := by
                refine Nat.mul_le_mul_left 12 ?_
                calc ((k + 1) * (n + m + 1)) * logU x
                    ≤ ((k + 1) * (n + m + 1) * (q + 1)) * logU x :=
                      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
                  _ ≤ _ := Nat.mul_le_mul_left _ hlogD
        have hlogB : Nat.log 2 (multiMaxVal x) ≤ 12 * budget x := by
          have h1 : (Nat.log 2 (multiMaxVal x) + 1) ≤ (k + 1) * (m + 1) * (Nat.log 2 (multiMaxVal x) + 1) :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
          omega
        omega
      have hlogU_b : logU x ≤ budget x := by
        dsimp only [budget]
        have h1 : 1 ≤ ((k + 1) * (n + m + 1)) * (q + 1) := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
        have h2 : logU x ≤ (logU x) ^ dTot := by
          have := Nat.pow_le_pow_right hlog1 (show 1 ≤ dTot by dsimp only [dTot]; omega); simpa using this
        exact h2.trans (Nat.le_mul_of_pos_left _ h1)
      have hM1 : (50000 * time.factor * 12 ^ time.degree + Kinv + 200) * budget x =
          50000 * time.factor * 12 ^ time.degree * budget x + Kinv * budget x + 200 * budget x := by ring
      constructor
      · intro b
        let t : Trial KMultiflowInput bits.eval := ⟨multiInputOf x, fun i => b (i.cast hbl_eq.symm)⟩
        have hdata : (multiInnerInOf x, List.ofFn fun i => (b i).val) =
            (Code.encode (Value := ℕ) (PublicInput.encode t.input), (List.ofFn t.bits).map Fin.val) := by
          refine Prod.ext rfl ?_; apply List.ext_getElem (by simp [hbl_eq, t]); intro i _ _; simp [t]
        rw [hdata]
        have hb1 := (hbud t).trans htime_le
        omega
      · have hbl_le : multiBitsOf bits x ≤ 50000 * time.factor * 12 ^ time.degree * budget x := by
          rw [hbl_eq]; exact (hle (multiInputOf x)).trans htime_le
        have hif : (if multiBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) ≤ 12 * budget x := by
          split_ifs <;> omega
        omega
    · have hb0 : multiBitsOf bits x = 0 := by unfold multiBitsOf; rw [if_neg hval]
      have hm0 : multiMetaOf x = [0, 0, 0, 0] := by unfold multiMetaOf; rw [if_neg hval]
      have hpad0 : padMetaBudget (multiMetaOf x) = 56 := by rw [hm0]; rfl
      have hin0 : multiInnerInOf x = Code.encode (Value := ℕ) KMultiflowData.emptyData.sections := by
        unfold multiInnerInOf multiDataOf; rw [dif_neg hval]
      have hKinv_b : Kinv ≤ Kinv * budget x := Nat.le_mul_of_pos_right Kinv hbud1
      have hM1 : (50000 * time.factor * 12 ^ time.degree + Kinv + 200) * budget x =
          50000 * time.factor * 12 ^ time.degree * budget x + Kinv * budget x + 200 * budget x := by ring
      constructor
      · intro b
        have hbits0 : (List.ofFn fun i : Fin (multiBitsOf bits x) => (b i).val) = [] := by
          apply List.eq_nil_of_length_eq_zero; simp [hb0]
        rw [hin0, hbits0, hpad0]; dsimp only [Kinv] at hKinv_b hM1 ⊢; omega
      · rw [hb0, if_pos rfl]; omega
  obtain ⟨M, hM⟩ := hBoundAll
  let bad : ∀ x : MultiflowInput, (Fin (multiBitsOf bits x) → Fin 2) → Prop := fun x b =>
    postFlowOut (padMeta (multiMetaOf x), run (multiInnerInOf x, List.ofFn fun i => (b i).val)) = none
  obtain ⟨C, hZE⟩ := solvableZeroError_of_certificate
    (preMultiProg bits) postFlowProg (preMultiProg_wf bits) postFlowProg_wf
    (multiBitsOf bits) (fun x => (multiMetaOf x, multiInnerInOf x))
    (fun z => (padMeta z.1.1, run (z.1.2, z.2))) postFlowOut
    (WPreMulti bits)
    (fun x => (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
      (if multiBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1))
    (80 + 10 * bits.degree)
    (fun x => by unfold WPreMulti; omega)
    (fun _ => le_rfl)
    (preMultiProg_exec bits)
    wrappedCert
    WPost (30 + 30 * Clog) hWPost1
    (fun x b =>
      postFlowProg_exec (padMeta (multiMetaOf x)) _ (Clog := Clog)
        (by
          by_cases hv : isValidMulti x = true
          · refine ⟨1, x.2.2.1, x.2.1, multiMaxVal x,
              List.replicate (padMetaLen [1, x.2.2.1, x.2.1, multiMaxVal x]) 0,
              by unfold multiMetaOf; rw [if_pos hv]; rfl, Or.inr rfl, fun _ => ?_⟩
            rw [List.length_replicate]; dsimp only [padMetaLen]
            have hltW : inputMetric (padMeta (multiMetaOf x), run (multiInnerInOf x, List.ofFn fun i => (b i).val)) + 2 < WPost x := by
              have h1 := hWPostBound x b
              have h2 : inputMetric (padMeta (multiMetaOf x), run (multiInnerInOf x, List.ofFn fun i => (b i).val)) + 2 ≤
                  (inputMetric (padMeta (multiMetaOf x), run (multiInnerInOf x, List.ofFn fun i => (b i).val)) + 2) ^ 2 :=
                Nat.le_self_pow (by decide : 2 ≠ 0) _
              omega
            have hltC : inputMetric (padMeta (multiMetaOf x), run (multiInnerInOf x, List.ofFn fun i => (b i).val)) + 2 <
                Cw * (inputMetric x + 2) ^ dw := lt_of_lt_of_le hltW ((by omega : WPost x ≤ WPreMulti bits x + WPost x + multiBitsOf bits x).trans (hCw x))
            have hlog := log_post_le_Clog hltC (multiInput_metric_le_maxVal x hv)
            calc (x.2.2.1 + 1) * (x.2.1 + 1) * (Nat.log 2 (2 * inputMetric _ + 2) + 2)
                ≤ (x.2.2.1 + 1) * (x.2.1 + 1) * (Clog * (Nat.log 2 (multiMaxVal x) + 1)) :=
                  Nat.mul_le_mul_left _ hlog
              _ = Clog * ((x.2.2.1 + 1) * (x.2.1 + 1) * (Nat.log 2 (multiMaxVal x) + 1)) := by ring
          · exact ⟨0, 0, 0, 0, [], by unfold multiMetaOf; rw [if_neg hv]; simp [padMeta, padMetaLen], Or.inl rfl, fun h => by omega⟩)
        (hWPostBound x b))
    ⟨Cw, dw, hCw⟩
    (fun x => M * budget x)
    (fun x b => (hM x).1 b)
    (fun x => (2 * M) * budget x)
    (fun x => by have h2 := (hM x).2; have hd : (2 * M) * budget x = M * budget x + M * budget x := (by ring); omega)
    spec
    (fun ⟨n, m, k, _, _, _, _⟩ => 1 / ((k * (n + m) + 2 : ℚ)) ^ a)
    bad
    (fun _ _ h => h)
    (fun x b y hy => by
      apply hspec
      rcases x with ⟨n, m, k, G, cap, pairs, eps⟩
      intro hV hE hk1 hePos heLe hcaps hsrc hsink hne
      have hval : isValidMulti ⟨n, m, k, G, cap, pairs, eps⟩ = true := by
        simp only [isValidMulti, decide_eq_true_eq]
        exact ⟨hV, hE, hk1, hePos, heLe, hcaps, fun i => ⟨hsrc i, hsink i, hne i⟩⟩
      have hbl_eq : multiBitsOf bits ⟨n, m, k, G, cap, pairs, eps⟩ =
          bits.eval (multiInputOf ⟨n, m, k, G, cap, pairs, eps⟩) := by unfold multiBitsOf; rw [if_pos hval]
      let t : Trial KMultiflowInput bits.eval :=
        ⟨multiInputOf ⟨n, m, k, G, cap, pairs, eps⟩, fun i => b (i.cast hbl_eq.symm)⟩
      have hdata : (multiInnerInOf ⟨n, m, k, G, cap, pairs, eps⟩, List.ofFn fun i => (b i).val) =
          (Code.encode (Value := ℕ) (PublicInput.encode t.input), (List.ofFn t.bits).map Fin.val) := by
        refine Prod.ext rfl ?_; apply List.ext_getElem (by simp [hbl_eq, t]); intro i _ _; simp [t]
      set out := run (multiInnerInOf ⟨n, m, k, G, cap, pairs, eps⟩, List.ofFn fun i => (b i).val)
      have hmeta : padMeta (multiMetaOf ⟨n, m, k, G, cap, pairs, eps⟩) =
          [1, k, m, multiMaxVal ⟨n, m, k, G, cap, pairs, eps⟩] ++
          List.replicate (padMetaLen [1, k, m, multiMaxVal ⟨n, m, k, G, cap, pairs, eps⟩]) 0 := by
        unfold multiMetaOf; rw [if_pos hval]; rfl
      rw [hmeta] at hy
      have hfl1 : out.1 = 1 := by
        rcases out with ⟨fl, D, fs, ps⟩
        unfold postFlowOut at hy; simp only [List.cons_append] at hy
        split_ifs at hy with h1; exact h1.1
      have hacc0 : KMultiflowInput.accepts (multiInputOf ⟨n, m, k, G, cap, pairs, eps⟩) out := by
        have hc := hcorr t; rw [← hdata] at hc
        rcases hc with ⟨_, ha⟩ | ⟨h0, _⟩
        · exact ha
        · dsimp only [out] at hfl1; omega
      have hd_eq : multiDataOf ⟨n, m, k, G, cap, pairs, eps⟩ = mkMultiData cap pairs eps hE hsrc hsink := by
        unfold multiDataOf; rw [dif_pos hval]
      have hin_eq : multiInputOf ⟨n, m, k, G, cap, pairs, eps⟩ =
          ⟨mkMultiData cap pairs eps hE hsrc hsink, hd_eq ▸ (multiInputOf ⟨n, m, k, G, cap, pairs, eps⟩).2⟩ :=
        Subtype.ext hd_eq
      have hacc : KMultiflowInput.accepts ⟨mkMultiData cap pairs eps hE hsrc hsink,
          hd_eq ▸ (multiInputOf ⟨n, m, k, G, cap, pairs, eps⟩).2⟩ out :=
        hin_eq ▸ hacc0
      set Meff := max 1 (multiMaxM cap)
      set U := Meff * eps.den
      have hMeff1 : 1 ≤ Meff := le_max_left 1 _
      have hUpos : 0 < U := Nat.mul_pos hMeff1 eps.den_pos
      have hfeasEquiv : ∀ g, MultiflowFeasible' G (fun e => (cap e : ℝ))
          (fun i => ⟨(pairs i).1, hsrc i⟩) (fun i => ⟨(pairs i).2, hsink i⟩) g ↔
          (mkMultiData cap pairs eps hE hsrc hsink).Feasible g := by
        intro g; unfold MultiflowFeasible' KMultiflowData.Feasible mkMultiData KMultiflowData.graph
        simp only [netIn'_eq_inflow hE]
        dsimp only [U, Meff] at hUpos
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨h1, fun e => by rw [scaled_nat_div_eq _ _ hUpos]; exact h2 ⟨e, hE ▸ Set.mem_univ e⟩, h3, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨h1, fun e => by have := h2 e.1; rw [scaled_nat_div_eq _ _ hUpos] at this; exact this, h3, h4⟩
      have hvalEquiv : ∀ g, totalValue' G (fun i => ⟨(pairs i).2, hsink i⟩) g =
          (mkMultiData cap pairs eps hE hsrc hsink).totalValue g := by
        intro g; unfold totalValue' KMultiflowData.totalValue mkMultiData KMultiflowData.graph
        simp only [netIn'_eq_inflow hE]
      have hepsEq : ((mkMultiData cap pairs eps hE hsrc hsink).eps : ℝ) /
          ((mkMultiData cap pairs eps hE hsrc hsink).U : ℝ) = (eps : ℝ) :=
        rat_eps_scaled_eq eps hePos Meff hMeff1
      rcases out with ⟨fl, D, fs, ps⟩
      unfold postFlowOut at hy; simp only [List.cons_append] at hy
      split_ifs at hy with h1
      injection hy with hy'; subst hy'
      obtain ⟨hD, hflen, hfeas, hopt⟩ := hacc
      refine ⟨fun i e => ((nonnegDiff (fs.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ), rfl, ?_⟩
      have hfEq : (fun i e => ((((nonnegDiff (fs.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ) : ℚ) : ℝ)) =
          Output.commFlow (fl, D, fs, ps) (k := k) (m := m) := by
        funext i e; exact nonnegDiff_commFlow_eq (fl, D, fs, ps) hD hfeas.1 i e
      dsimp only; rw [hfEq]
      refine ⟨(hfeasEquiv _).mpr hfeas, fun g hg => ?_⟩
      have ho := hopt g ((hfeasEquiv g).mp hg)
      dsimp only [KMultiflowData.ε] at ho
      rw [← hvalEquiv, ← hvalEquiv, hepsEq] at ho
      exact ho)
    (fun x => by
      rcases x with ⟨n, m, k, G, cap, pairs, eps⟩
      set x : MultiflowInput := ⟨n, m, k, G, cap, pairs, eps⟩
      by_cases hval : isValidMulti x = true
      · have hbl_eq : multiBitsOf bits x = bits.eval (multiInputOf x) := by unfold multiBitsOf; rw [if_pos hval]
        have hmeta : padMeta (multiMetaOf x) = [1, k, m, multiMaxVal x] ++
            List.replicate (padMetaLen [1, k, m, multiMaxVal x]) 0 := by unfold multiMetaOf; rw [if_pos hval]; rfl
        have hsub : ∀ b : Fin (multiBitsOf bits x) → Fin 2, bad x b →
            B ⟨multiInputOf x, fun i => b (i.cast hbl_eq.symm)⟩ := by
          intro b hbad
          let t : Trial KMultiflowInput bits.eval := ⟨multiInputOf x, fun i => b (i.cast hbl_eq.symm)⟩
          have hdata : (multiInnerInOf x, List.ofFn fun i => (b i).val) =
              (Code.encode (Value := ℕ) (PublicInput.encode t.input), (List.ofFn t.bits).map Fin.val) := by
            refine Prod.ext rfl ?_; apply List.ext_getElem (by simp [hbl_eq, t]); intro i _ _; simp [t]
          have hc := hcorr t
          rcases hc with ⟨hfl1, hacc⟩ | ⟨_, hB⟩
          · exfalso
            dsimp only [bad] at hbad; rw [hmeta, hdata] at hbad
            rcases h : run (Code.encode (Value := ℕ) (PublicInput.encode t.input), (List.ofFn t.bits).map Fin.val) with ⟨fl, D, fs, ps⟩
            rw [h] at hfl1 hacc hbad
            have hall := hval; simp only [isValidMulti, x, decide_eq_true_eq] at hall
            have hd_eq : multiDataOf x =
                mkMultiData cap pairs eps hall.2.1 (fun i => (hall.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2 i).2.1) := by
              unfold multiDataOf; dsimp only [x]; rw [dif_pos hval]
            have hin_eq : multiInputOf x =
                ⟨mkMultiData cap pairs eps hall.2.1
                  (fun i => (hall.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2 i).2.1),
                 hd_eq ▸ (multiInputOf x).2⟩ := Subtype.ext hd_eq
            have hacc' : KMultiflowInput.accepts ⟨mkMultiData cap pairs eps hall.2.1
                (fun i => (hall.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2 i).2.1),
                hd_eq ▸ (multiInputOf x).2⟩ (fl, D, fs, ps) :=
              hin_eq ▸ hacc
            obtain ⟨hD, hflen, _, _⟩ := hacc'
            dsimp only at hfl1 hD
            have hkm_eq : fs.length = k * m := hflen
            unfold postFlowOut at hbad; simp [hfl1, hD, hkm_eq] at hbad
          · exact hB
        let e : (Fin (multiBitsOf bits x) → Fin 2) ≃ (Fin (bits.eval (multiInputOf x)) → Fin 2) :=
          Equiv.arrowCongr (finCongr hbl_eq) (Equiv.refl _)
        have hcard : (Finset.univ.filter fun b => bad x b).card ≤
            (Finset.univ.filter fun b : Fin (bits.eval (multiInputOf x)) → Fin 2 => B ⟨multiInputOf x, b⟩).card := by
          have hinj : ((Finset.univ.filter fun b => bad x b).image e).card =
              (Finset.univ.filter fun b => bad x b).card := Finset.card_image_of_injective _ e.injective
          rw [← hinj]
          refine Finset.card_le_card fun b' hb' => ?_
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
          obtain ⟨b, hbad, rfl⟩ := hb'
          exact hsub b hbad
        have hRge : k * (n + m) + 2 ≤ PublicInput.R (multiInputOf x) := by
          have hall := hval; simp only [isValidMulti, x, decide_eq_true_eq] at hall
          have hd_eq : multiDataOf x =
              mkMultiData cap pairs eps hall.2.1 (fun i => (hall.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2 i).2.1) := by
            unfold multiDataOf; dsimp only [x]; rw [dif_pos hval]
          change k * (n + m) + 2 ≤ (multiDataOf x).R
          rw [hd_eq]; unfold KMultiflowData.R KMultiflowData.N; dsimp only [mkMultiData]
          have : k * (n + m) = k * n + k * m := by ring
          omega
        have hf1 : ((Finset.univ.filter fun b => bad x b).card : ℚ) / 2 ^ multiBitsOf bits x ≤
            1 / (PublicInput.R (multiInputOf x) : ℚ) ^ a := by
          rw [show (2 : ℚ) ^ multiBitsOf bits x = (2 : ℚ) ^ bits.eval (multiInputOf x) by rw [hbl_eq]]
          have hcardQ : ((Finset.univ.filter fun b => bad x b).card : ℚ) ≤
              ((Finset.univ.filter fun b : Fin (bits.eval (multiInputOf x)) → Fin 2 => B ⟨multiInputOf x, b⟩).card : ℚ) := by
            exact_mod_cast hcard
          exact (div_le_div_of_nonneg_right hcardQ (by positivity)).trans (hfail (multiInputOf x))
        have hmono := inv_pow_mono_rat (a := a) (show 1 ≤ k * (n + m) + 2 by omega) hRge
        have hcast : ((k * (n + m) + 2 : ℕ) : ℚ) = (k * (n + m) + 2 : ℚ) := by push_cast; ring
        rw [hcast] at hmono
        exact hf1.trans hmono
      · have hzero : Finset.univ.filter (fun b => bad x b) = ∅ := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          dsimp only [bad]; unfold multiMetaOf; rw [if_neg hval]; simp [padMeta, padMetaLen, postFlowOut]
        rw [hzero, Finset.card_empty, Nat.cast_zero, zero_div]
        exact div_nonneg zero_le_one (pow_nonneg (by norm_cast; omega) a))
  refine ⟨C * (2 * M), dTot, ?_⟩
  have hrew : (fun x : MultiflowInput => C * (2 * M * budget x)) =
      (fun ⟨n, m, k, _, cap, _, eps⟩ =>
        let M_ := sSup (Set.range cap)
        C * (2 * M) * ((k + 1) * (n + m + 1)) * (eps.den / eps.num.toNat + 1) *
          (Nat.log 2 ((k + 1) * (n + m + 1) + M_ + eps.den + 2) + 1) ^ dTot) := by
    funext ⟨n, m, k, G, cap, pairs, eps⟩; dsimp only [budget, logU, multiMaxM]; ring
  rw [hrew] at hZE
  simpa using hZE

end Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity
