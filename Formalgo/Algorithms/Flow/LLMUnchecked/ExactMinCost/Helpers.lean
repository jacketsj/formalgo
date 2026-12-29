import Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost.Math
import BlockFlow.Word.Applications.Direct.StreamCodec
import BlockFlow.Word.Applications.Multi.KMultiBFSBase
import BlockFlow.Word.Exit.Passes
import BlockFlow.MaxFlow.GridWords.IntegralCorrect
import BlockFlow.MaxFlow.Public.Width
import MachineKit.MovingRegion

set_option linter.all false

/-! # Compiled linear-time helper regions for Exact Integral Minimum-Cost Flow

LLM-generated; not checked by a human.

Provides the small-word compiled `VerifiedRegion` building blocks composed in `Region.lean`:
1. `bucketSumKeepRegion`: `O(n + m)` scatter-accumulation into `n` buckets (retaining `vals`).
2. `buildFeasGraphRegion`: `O(n + m)` builder for `Check.Graph` of `d.feasNetwork`.
3. `buildStaticStarRegion`: `O(n + m)` builder for `(arcGraph, costStarParts)` of `G*`.
4. `buildSubRawRegion`: `O(n + m)` emitter for `Code.encode (d.boostMinCostData f P).sections`.
5. `dyadicSnapRegion`: `O(n + m)` dyadic snapper matching `d.dyadicSnap`.
6. `updateBoostRegion`: `O(n + m)` monotone primal update + clamped/rounded dual potential update.
7. `verifyExactRegion`: `O(n + m)` exact integer feasibility + duality-gap (`< 1`) verifier.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option linter.style.longLine false

namespace Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost

open Engine Engine.Coordinates Engine.Library Engine.FixedGrid
open MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word.Applications.Direct
open BlockFlow.Word.Applications.Multi
open BlockFlow.Word.Exit.Pass

/-! ## 1. Flat Data Types & Branch-Free Signed Pair Arithmetic -/

/-- `((n, m), (U, roundBits, pow2B), (boostT, mfTapeLen, subTapeLen))`. -/
abbrev ExactParams := (ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

/-- `((tail, head), (cap, costPos, costNeg))`. -/
abbrev ExactEdge := (ℕ × ℕ) × (ℕ × ℕ × ℕ)

/-- Full flat input to the exact min-cost flow region. -/
abbrev ExactData := ExactParams × (List ExactEdge × List (ℕ × ℕ))

/-- Output of the exact min-cost flow region: `(flag, feasFlag, flows)`. -/
abbrev ExactOut := ℕ × ℕ × List ℕ

def edN (x : ExactData) : ℕ := x.1.1.1
def edM (x : ExactData) : ℕ := x.1.1.2
def edU (x : ExactData) : ℕ := x.1.2.1.1
def edRoundBits (x : ExactData) : ℕ := x.1.2.1.2.1
def edPow2B (x : ExactData) : ℕ := x.1.2.1.2.2
def edBoostT (x : ExactData) : ℕ := x.1.2.2.1
def edMfTapeLen (x : ExactData) : ℕ := x.1.2.2.2.1
def edSubTapeLen (x : ExactData) : ℕ := x.1.2.2.2.2
def edEdges (x : ExactData) : List ExactEdge := x.2.1
def edDems (x : ExactData) : List (ℕ × ℕ) := x.2.2

def edNStar (x : ExactData) : ℕ := edN x + 1
def edMStar (x : ExactData) : ℕ := edM x + 2 * edN x
def edMbig (x : ExactData) : ℕ := 2 * edM x * edU x * edU x + 2
def edCstar (x : ExactData) : ℕ := (2 * edM x + edN x + 2) * edU x + 2
def edQp (x : ExactData) : ℕ := 64 * (edN x * edU x + 2 * edMStar x * edCstar x + 1)
def edQf (x : ExactData) : ℕ := 4 * (edM x + 2) * (edMStar x + 1)
def edUsub (x : ExactData) : ℕ := edQp x * edQf x * (3 * edMStar x * edMbig x * edCstar x + 16)
def edEpsSub (x : ExactData) : ℕ := edUsub x / 4

/-- Signed integer represented as `(pos, neg)` with value `pos - neg`. -/
def sVal (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - (p.2 : ℤ)

/-- Normalize a signed pair so at least one component is `0`. -/
def sNorm (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 ≤ p.1 then (p.1 - p.2, 0) else (0, p.2 - p.1)

/-- Branch-free signed pair operations (zero `if/else` branching for fast `VerifiedRegion` lowering). -/
def sAdd (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 + b.1, a.2 + b.2)
def sSub (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 + b.2, a.2 + b.1)
def sMulNat (c : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := (c * a.1, c * a.2)
def sMul (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Truncating integer division of signed `a` by positive `D : ℕ`. -/
def sDivPos (a : ℕ × ℕ) (D : ℕ) : ℕ × ℕ :=
  if a.2 ≤ a.1 then ((a.1 - a.2) / D, 0) else (0, (a.2 - a.1) / D)

/-- Clamp signed `a` to `[-B, B]` (takes a normalized pair or normalizes in 1 step). -/
def sClamp (B : ℕ) (a : ℕ × ℕ) : ℕ × ℕ :=
  (min B a.1, min B a.2)

/-- `min(0, a)` as a signed pair. -/
def sMinZero (a : ℕ × ℕ) : ℕ × ℕ :=
  if a.1 ≤ a.2 then (0, a.2 - a.1) else (0, 0)

theorem sVal_sNorm (p : ℕ × ℕ) : sVal (sNorm p) = sVal p := by
  unfold sVal sNorm; split_ifs <;> omega

theorem sNorm_sNorm (p : ℕ × ℕ) : sNorm (sNorm p) = sNorm p := by
  unfold sNorm; split_ifs <;> simp only [Nat.sub_zero, Nat.zero_le, Prod.mk.injEq] <;> omega

theorem sNorm_eq_integerParts (z : ℤ) (p : ℕ × ℕ) (hp : sVal p = z) :
    sNorm p = integerParts z := by
  subst hp; rcases p with ⟨a, b⟩
  unfold sVal sNorm integerParts
  dsimp only
  by_cases h : b ≤ a
  · have hz : (0 : ℤ) ≤ (a : ℤ) - (b : ℤ) := by omega
    rw [if_pos h, if_pos hz]
    refine Prod.ext ?_ rfl
    have : (((a : ℤ) - (b : ℤ)).toNat : ℤ) = (a : ℤ) - (b : ℤ) := Int.toNat_of_nonneg hz
    omega
  · have hz : ¬ ((0 : ℤ) ≤ (a : ℤ) - (b : ℤ)) := by omega
    have hneg : (0 : ℤ) ≤ -((a : ℤ) - (b : ℤ)) := by omega
    rw [if_neg h, if_neg hz]
    refine Prod.ext rfl ?_
    have : ((-((a : ℤ) - (b : ℤ))).toNat : ℤ) = -((a : ℤ) - (b : ℤ)) := Int.toNat_of_nonneg hneg
    omega

theorem sNorm_toList_eq_signed (z : ℤ) (p : ℕ × ℕ) (hp : sVal p = z) :
    [(sNorm p).1, (sNorm p).2] = NetData.signed z := by
  subst hp; rcases p with ⟨a, b⟩
  unfold sVal sNorm NetData.signed
  split_ifs <;> simp only [List.cons.injEq, and_true] <;> constructor <;> omega

theorem sVal_sAdd (a b : ℕ × ℕ) : sVal (sAdd a b) = sVal a + sVal b := by
  unfold sAdd sVal; omega

theorem sVal_sSub (a b : ℕ × ℕ) : sVal (sSub a b) = sVal a - sVal b := by
  unfold sSub sVal; omega

theorem sVal_sMulNat (c : ℕ) (a : ℕ × ℕ) : sVal (sMulNat c a) = (c : ℤ) * sVal a := by
  unfold sMulNat sVal; push_cast; ring

theorem sVal_sMul (a b : ℕ × ℕ) : sVal (sMul a b) = sVal a * sVal b := by
  unfold sMul sVal; push_cast; ring

theorem sVal_sMinZero (a : ℕ × ℕ) : sVal (sMinZero a) = min 0 (sVal a) := by
  unfold sMinZero sVal; split_ifs <;> omega

theorem sDivPos_norm (a : ℕ × ℕ) (D : ℕ) :
    (sDivPos a D).1 = 0 ∨ (sDivPos a D).2 = 0 := by
  unfold sDivPos; split_ifs <;> simp

theorem sVal_sDivPos_err {a : ℕ × ℕ} {D : ℕ} (hD : 0 < D) :
    |(sVal a : ℝ) / D - (sVal (sDivPos a D) : ℝ)| ≤ 1 := by
  have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  unfold sDivPos sVal
  by_cases hle : a.2 ≤ a.1
  · rw [if_pos hle]
    dsimp only
    set k := a.1 - a.2
    have hdiff : ((a.1 : ℝ) - (a.2 : ℝ)) = (k : ℝ) := by
      have : (a.1 : ℤ) - (a.2 : ℤ) = (k : ℤ) := by omega
      have h1 : (((a.1 : ℤ) - (a.2 : ℤ) : ℤ) : ℝ) = ((k : ℤ) : ℝ) := congrArg Int.cast this
      simpa only [Int.cast_sub, Int.cast_natCast] using h1
    have hmod := Nat.div_add_mod k D
    have hlt := Nat.mod_lt k hD
    have hR : (k : ℝ) = (D : ℝ) * ((k / D : ℕ) : ℝ) + ((k % D : ℕ) : ℝ) := by exact_mod_cast hmod.symm
    have hltR : ((k % D : ℕ) : ℝ) < D := Nat.cast_lt.mpr hlt
    have hgeR : (0 : ℝ) ≤ ((k % D : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, Nat.cast_zero, sub_zero, hdiff]
    have heq : (k : ℝ) / D - ((k / D : ℕ) : ℝ) = ((k % D : ℕ) : ℝ) / D := by
      field_simp [hDR.ne']; linarith
    rw [heq, abs_of_nonneg (div_nonneg hgeR hDR.le), div_le_one hDR]
    exact hltR.le
  · rw [if_neg hle]
    dsimp only
    set k := a.2 - a.1
    have hdiff : ((a.1 : ℝ) - (a.2 : ℝ)) = -(k : ℝ) := by
      have : (a.1 : ℤ) - (a.2 : ℤ) = -(k : ℤ) := by omega
      have h1 : (((a.1 : ℤ) - (a.2 : ℤ) : ℤ) : ℝ) = ((-(k : ℤ) : ℤ) : ℝ) := congrArg Int.cast this
      simpa only [Int.cast_sub, Int.cast_neg, Int.cast_natCast] using h1
    have hmod := Nat.div_add_mod k D
    have hlt := Nat.mod_lt k hD
    have hR : (k : ℝ) = (D : ℝ) * ((k / D : ℕ) : ℝ) + ((k % D : ℕ) : ℝ) := by exact_mod_cast hmod.symm
    have hltR : ((k % D : ℕ) : ℝ) < D := Nat.cast_lt.mpr hlt
    have hgeR : (0 : ℝ) ≤ ((k % D : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, Nat.cast_zero, zero_sub, hdiff]
    have heq : -(k : ℝ) / D - -((k / D : ℕ) : ℝ) = -(((k % D : ℕ) : ℝ) / D) := by
      field_simp [hDR.ne']; linarith
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg hgeR hDR.le), div_le_one hDR]
    exact hltR.le

theorem sVal_sClamp_of_norm (B : ℕ) {a : ℕ × ℕ} (hnorm : a.1 = 0 ∨ a.2 = 0) :
    (sVal (sClamp B a) : ℝ) = max (-(B : ℝ)) (min (B : ℝ) (sVal a : ℝ)) := by
  unfold sClamp sVal
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  rcases hnorm with h1 | h2
  · rw [h1, Nat.min_zero, Nat.cast_zero, zero_sub, zero_sub]
    rcases le_total B a.2 with hle | hle
    · rw [Nat.min_eq_left hle]
      have hR : (B : ℝ) ≤ (a.2 : ℝ) := Nat.cast_le.mpr hle
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · rw [Nat.min_eq_right hle]
      have hR : (a.2 : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hle
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [h2, Nat.min_zero, Nat.cast_zero, sub_zero, sub_zero]
    rcases le_total B a.1 with hle | hle
    · rw [Nat.min_eq_left hle]
      have hR : (B : ℝ) ≤ (a.1 : ℝ) := Nat.cast_le.mpr hle
      rw [min_eq_left hR, max_eq_right (by linarith)]
    · rw [Nat.min_eq_right hle]
      have hR : (a.1 : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hle
      rw [min_eq_right hR, max_eq_right (by linarith)]

/-- Canonical `ExactData` corresponding to an `ExactMCData`. -/
def exactDataOf (d : ExactMCData) (mfTapeLen subTapeLen : ℕ) : ExactData :=
  (((d.n, d.m), (d.U, d.roundBits, 2 ^ d.roundBits), (d.boostRounds, mfTapeLen, subTapeLen)),
   (List.ofFn fun e : Fin d.m =>
      let cp := integerParts (d.cost e)
      (((d.tail e).val, (d.head e).val), (d.cap e, cp.1, cp.2)),
    List.ofFn fun v : Fin d.n => integerParts (d.dem v)))

theorem exactDataOf_params (d : ExactMCData) (mfT subT : ℕ) :
    let x := exactDataOf d mfT subT
    edN x = d.n ∧ edM x = d.m ∧ edU x = d.U ∧ edRoundBits x = d.roundBits ∧
    edPow2B x = 2 ^ d.roundBits ∧ edBoostT x = d.boostRounds ∧
    edMfTapeLen x = mfT ∧ edSubTapeLen x = subT ∧
    edNStar x = d.nStar ∧ edMStar x = d.mStar ∧ edMbig x = d.Mbig ∧
    edCstar x = d.Cstar ∧ edQp x = d.Qp ∧ edQf x = d.Qf ∧
    edUsub x = d.Usub ∧ edEpsSub x = d.Usub / 4 := by
  have hM : edMbig (exactDataOf d mfT subT) = d.Mbig := by
    unfold edMbig ExactMCData.Mbig edM edU exactDataOf; dsimp only; ring
  have hUsub : edUsub (exactDataOf d mfT subT) = d.Usub := by
    unfold edUsub ExactMCData.Usub; rw [hM]; rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM, rfl, rfl, rfl, hUsub, ?_⟩
  unfold edEpsSub; rw [hUsub]

theorem exactDataOf_edge (d : ExactMCData) (mfT subT : ℕ) (e : Fin d.m) :
    let er := (edEdges (exactDataOf d mfT subT)).getD e.val ((0, 0), (0, 0, 0))
    er.1.1 = (d.tail e).val ∧ er.1.2 = (d.head e).val ∧
    er.2.1 = d.cap e ∧ sVal (er.2.2.1, er.2.2.2) = d.cost e := by
  dsimp only [edEdges, exactDataOf]
  rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn]
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact integer_integerParts (d.cost e)

theorem exactDataOf_dem (d : ExactMCData) (mfT subT : ℕ) (v : Fin d.n) :
    sVal ((edDems (exactDataOf d mfT subT)).getD v.val (0, 0)) = d.dem v := by
  dsimp only [edDems, exactDataOf]
  rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]
  exact integer_integerParts (d.dem v)

/-! ## 2. `bucketSumKeepRegion`: `O(n + m)` Scatter-Sum into `n` Buckets -/

/-- Pure bucket sum: `out[v] = ∑_{i < m, keys[i] = v} vals[i]`. -/
def bucketSumList (n m : ℕ) (keys vals : List ℕ) : List ℕ :=
  (List.range n).map fun v =>
    (List.range m).foldl (fun acc i => if keys.getD i 0 = v then acc + vals.getD i 0 else acc) 0

theorem bucketSumList_length (n m : ℕ) (keys vals : List ℕ) :
    (bucketSumList n m keys vals).length = n := by
  simp [bucketSumList]

theorem bucketSumList_getD {n m : ℕ} (keys vals : List ℕ) {v : ℕ} (hv : v < n) :
    (bucketSumList n m keys vals).getD v 0 =
      ∑ i : Fin m, if keys.getD i.val 0 = v then vals.getD i.val 0 else 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [bucketSumList, hv])]
  simp only [bucketSumList, List.getElem_map, List.getElem_range]
  have hfold : ∀ k : ℕ,
      (List.range k).foldl (fun acc i => if keys.getD i 0 = v then acc + vals.getD i 0 else acc) 0 =
      ∑ i : Fin k, if keys.getD i.val 0 = v then vals.getD i.val 0 else 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Fin.sum_univ_castSucc]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      split_ifs <;> rfl
  exact hfold m

private theorem sizeOK_getD_lt {m : ℕ} {l : List ℕ} (hl : SizeOK m l) (hm : 0 < m) (i : ℕ) :
    l.getD i 0 < m := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact (SizeOK.list_iff.mp hl).2 _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; exact hm

private theorem bs_le_mk1 (m k : ℕ) : m ≤ m * (k + 1) + m := Nat.le_add_left m (m * (k + 1))
private theorem bs_step_eq (m k : ℕ) : m * (k + 1) + m + m = m * (k + 1 + 1) + m := by ring
private theorem bs_le_step (m k : ℕ) : m * (k + 1) + m ≤ m * (k + 1 + 1) + m := by
  rw [← bs_step_eq]; exact Nat.le_add_right _ _
private theorem bs_mk_le_fit (m k : ℕ) : m + k ≤ m * (k + 1) + m + k := by
  have := bs_le_mk1 m k; omega
private theorem bs_m_le_fit (m k : ℕ) : m ≤ m * (k + 1) + m + k := by
  have := bs_le_mk1 m k; omega

private abbrev BSumIn := (ℕ × ℕ) × (List ℕ × List ℕ)
private abbrev BSumSt := (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
private def bSumRem (s : BSumSt) : ℕ := s.1.1
private def bSumFlag (_s : BSumSt) : ℕ := 0

private def bSumStep (s : BSumSt) : BSumSt :=
  let rem := s.1.1; let e := s.1.2
  let keys := s.2.1; let vals := s.2.2.1; let out := s.2.2.2
  let v := keys.getD e 0
  ((rem - 1, e + 1), (keys, vals, out.set v (out.getD v 0 + vals.getD e 0)))

private noncomputable def bSumStepReg : VerifiedRegion bSumStep := verified_action(bSumStep)
private noncomputable def bSumProbe : CheckedProbe (Countdown.more bSumRem bSumFlag) :=
  compile_checked_probe(Countdown.more bSumRem bSumFlag)

private def bSumBound :
    IterationBound (Kernel.call bSumStep bSumStepReg.plan.cost) where
  cap := bilinearEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK (m * (k + 1) + m) s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h12.widen (by omega), h21, h221,
      h222.widen (bs_le_mk1 m 0)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, he, hk, hv, hout⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hev := SizeOK.nat_iff.mp he
    have hpos : 0 < m * (k + 1) + m := Nat.lt_of_lt_of_le hm (bs_le_mk1 m k)
    have h1 : s.2.2.2.getD (s.2.1.getD s.1.2 0) 0 + s.2.2.1.getD s.1.2 0 <
        m * (k + 1 + 1) + m := by
      rw [← bs_step_eq]
      exact Nat.add_lt_add (sizeOK_getD_lt hout hpos _) (sizeOK_getD_lt hv hm _)
    unfold bSumStep; dsimp only
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hk, hv,
      SizeOK.rowSet (hout.widen (bs_le_step m k)) (SizeOK.nat_iff.mpr h1)⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hr, he, hk, hv, hout⟩ := hst
    change SizeOK (m * (k + 1) + m + k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (bs_mk_le_fit m k), he.widen (bs_mk_le_fit m k)⟩,
       SizeOK.pair_iff.mpr ⟨hk.widen (bs_m_le_fit m k),
        SizeOK.pair_iff.mpr ⟨hv.widen (bs_m_le_fit m k), hout.widen (by omega)⟩⟩⟩

private instance : Growth bSumRem := by unfold bSumRem; infer_instance

private noncomputable def bSumLoopReg :
    VerifiedRegion (Countdown.output bSumRem bSumFlag bSumStep) :=
  VerifiedRegion.countdown bSumRem bSumFlag bSumStep bSumStepReg bSumProbe
    (fun s _ => by unfold bSumRem bSumStep; rfl) bSumBound

private theorem bSumLoop_eq (n m : ℕ) (keys vals : List ℕ) :
    let fin := Countdown.output bSumRem bSumFlag bSumStep ((m, 0), (keys, vals, List.replicate n 0))
    fin.2.1 = keys ∧ fin.2.2.1 = vals ∧ fin.2.2.2 = bucketSumList n m keys vals := by
  have hinv : ∀ (rem e : ℕ) (out : List ℕ),
      e + rem = m → out.length = n →
      (∀ v < n, out.getD v 0 =
        (List.range e).foldl (fun acc i => if keys.getD i 0 = v then acc + vals.getD i 0 else acc) 0) →
      let res := Countdown.run bSumFlag bSumStep rem ((rem, e), (keys, vals, out))
      res.2.1 = keys ∧ res.2.2.1 = vals ∧ res.2.2.2 = bucketSumList n m keys vals := by
    intro rem; induction rem with
    | zero =>
      intro e out hsum hlen hout
      dsimp only [Countdown.run]
      have he : e = m := by omega
      subst e
      refine ⟨rfl, rfl, ?_⟩
      apply List.ext_getElem (by simp [bucketSumList, hlen])
      intro v hv1 hv2
      have hv : v < n := by omega
      have h1 := hout v hv
      rw [List.getD_eq_getElem _ _ hv1] at h1
      simpa [bucketSumList] using h1
    | succ rem ih =>
      intro e out hsum hlen hout
      simp only [Countdown.run, bSumFlag, ↓reduceIte, bSumStep, Nat.add_sub_cancel]
      apply ih (e + 1) _ (by omega) (by simp [hlen])
      intro v hv
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set k0 := keys.getD e 0
      by_cases hkv : k0 = v
      · rw [if_pos hkv, hkv]
        have hlen' : v < (out.set v (out.getD v 0 + vals.getD e 0)).length := by simp [hlen, hv]
        rw [List.getD_eq_getElem _ _ hlen', List.getElem_set_self (by omega), hout v hv]
      · rw [if_neg hkv]
        have hlen' : v < (out.set k0 (out.getD k0 0 + vals.getD e 0)).length := by simp [hlen, hv]
        rw [List.getD_eq_getElem _ _ hlen', List.getElem_set_ne hkv (by omega),
          ← List.getD_eq_getElem _ 0 (by omega), hout v hv]
  exact hinv m 0 (List.replicate n 0) (by omega) (by simp) fun v hv => by
    rw [List.getD_eq_getElem _ _ (by simp [hv])]; simp

/-- Compiled `O(n + m)` region computing `(vals, bucketSumList n m keys vals)` (retaining `vals`). -/
noncomputable def bucketSumKeepRegion :
    VerifiedRegion (fun x : BSumIn => (x.2.2, bucketSumList x.1.1 x.1.2 x.2.1 x.2.2)) :=
  ((verified_moving_action (fun x : BSumIn => (x.1.1, x)))
    |>.thenDo (zerosRegion.first BSumIn)
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × BSumIn => (((z.2.1.2, 0), (z.2.2.1, z.2.2.2, z.1)) : BSumSt)))
    |>.thenDo bSumLoopReg
    |>.thenDo (verified_moving_action (fun s : BSumSt => (s.2.2.1, s.2.2.2)))).congr (fun x => by
      have h := bSumLoop_eq x.1.1 x.1.2 x.2.1 x.2.2
      exact Prod.ext h.2.1 h.2.2)

theorem bucketSumKeepRegion_cost (x : BSumIn) :
    bucketSumKeepRegion.plan.cost x ≤ 6 * x.1.1 + 3 * x.1.2 + 10 := by
  dsimp only [bucketSumKeepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  have hloop : bSumLoopReg.plan.cost ((x.1.2, 0), (x.2.1, x.2.2, List.replicate x.1.1 0)) ≤
      3 * x.1.2 + 1 :=
    countdown_charge_le_const_one bSumFlag bSumStep x.1.2 _
  change (((1 + (6 * x.1.1 + 5)) + 1) + bSumLoopReg.plan.cost _) + 1 ≤ _
  omega

/-! ## 3. `buildFeasGraphRegion`: `O(n + m)` Feasibility `Check.Graph` Builder -/

def feasEdgeEntry (x : ExactData) (i : ℕ) : ℕ × ℕ × ℕ :=
  let n := edN x; let m := edM x
  if i < m then
    let e := (edEdges x).getD i ((0, 0), (0, 0, 0))
    (e.1.1, e.1.2, e.2.1)
  else if i < m + n then
    let v := i - m
    let dp := sNorm ((edDems x).getD v (0, 0))
    (n, v, dp.2)
  else
    let v := i - (m + n)
    let dp := sNorm ((edDems x).getD v (0, 0))
    (v, n + 1, dp.1)

def buildFeasGraph (x : ExactData) : BlockFlow.MaxFlow.Check.Graph :=
  (edN x + 2, edN x, edN x + 1, (List.range (edMStar x)).map (feasEdgeEntry x))

private def feasEdgeWork (x : ExactData) : ℕ := 3 * edMStar x + 4
private instance : Growth feasEdgeWork := by
  unfold feasEdgeWork edMStar edM edN; infer_instance

noncomputable def buildFeasGraphRegion : VerifiedRegion buildFeasGraph :=
  ((verified_bounded(Algorithm.fillRows edMStar feasEdgeEntry,
      feasEdgeWork, fill_cost edMStar feasEdgeEntry))
    |>.thenDo (verified_moving_action
      (fun z : ExactData × List (ℕ × ℕ × ℕ) => (edN z.1 + 2, edN z.1, edN z.1 + 1, z.2)))).congr
    (fun _ => rfl)

theorem buildFeasGraphRegion_cost (x : ExactData) :
    buildFeasGraphRegion.plan.cost x ≤ 3 * edMStar x + 5 := by
  dsimp only [buildFeasGraphRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  change (3 * edMStar x + 4) + 1 ≤ _; omega

theorem buildFeasGraph_eq (d : ExactMCData) (mfT subT : ℕ) :
    buildFeasGraph (exactDataOf d mfT subT) =
      BlockFlow.MaxFlow.Check.graph (BlockFlow.MaxFlow.Public.instanceOf d.feasNetwork) := by
  unfold buildFeasGraph BlockFlow.MaxFlow.Check.graph BlockFlow.MaxFlow.Public.instanceOf
    ExactMCData.feasNetwork
  dsimp only [edN, edMStar, edM, exactDataOf]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  have hi_lt : i < d.m + 2 * d.n := by simpa using hi1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, feasEdgeEntry]
  dsimp only [edN, edM]
  by_cases h1 : i < d.m
  · rw [if_pos h1, dif_pos h1, dif_pos h1, dif_pos h1]
    have he := exactDataOf_edge d mfT subT ⟨i, h1⟩
    dsimp only [edEdges, exactDataOf] at he ⊢
    rw [he.1, he.2.1, he.2.2.1]
  · rw [if_neg h1, dif_neg h1, dif_neg h1, dif_neg h1]
    by_cases h2 : i < d.m + d.n
    · rw [if_pos h2, dif_pos h2, dif_pos h2, dif_pos h2]
      have hd := exactDataOf_dem d mfT subT ⟨i - d.m, by omega⟩
      have hnorm := sNorm_eq_integerParts (d.dem ⟨i - d.m, by omega⟩) _ hd
      dsimp only [edDems, exactDataOf] at hnorm ⊢
      rw [hnorm]; unfold integerParts; split_ifs <;> simp <;> omega
    · rw [if_neg h2, dif_neg h2, dif_neg h2, dif_neg h2]
      have hd := exactDataOf_dem d mfT subT ⟨i - (d.m + d.n), by omega⟩
      have hnorm := sNorm_eq_integerParts (d.dem ⟨i - (d.m + d.n), by omega⟩) _ hd
      dsimp only [edDems, exactDataOf] at hnorm ⊢
      rw [hnorm]; unfold integerParts; split_ifs <;> simp <;> omega

/-! ## 4. `buildStaticStarRegion`: `O(n + m)` Builder for `G*` Arcs & Costs -/

def starEdgeEntry (x : ExactData) (i : ℕ) : ℕ × ℕ :=
  let n := edN x; let m := edM x
  if i < m then
    let e := (edEdges x).getD i ((0, 0), (0, 0, 0))
    if 0 < e.2.1 then (e.1.1, e.1.2) else (n, n)
  else if i < m + n then (n, i - m)
  else (i - (m + n), n)

def starCostEntry (x : ExactData) (i : ℕ) : ℕ × ℕ :=
  let m := edM x; let M := edMbig x
  if i < m then
    let e := (edEdges x).getD i ((0, 0), (0, 0, 0))
    if 0 < e.2.1 then (e.2.2.1, e.2.2.2) else (M, 0)
  else (M, 0)

def buildStaticStar (x : ExactData) : ArcRowsWords.Input × List (ℕ × ℕ) :=
  ((edNStar x, edMStar x, (List.range (edMStar x)).map (starEdgeEntry x)),
   (List.range (edMStar x)).map (starCostEntry x))

noncomputable def buildStaticStarRegion : VerifiedRegion buildStaticStar :=
  ((verified_bounded(Algorithm.fillRows edMStar starEdgeEntry,
      feasEdgeWork, fill_cost edMStar starEdgeEntry))
    |>.thenDo ((verified_bounded(Algorithm.fillRows edMStar starCostEntry,
      feasEdgeWork, fill_cost edMStar starCostEntry)).first (List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (ExactData × List (ℕ × ℕ)) × List (ℕ × ℕ) =>
        ((edNStar z.1.1, edMStar z.1.1, z.2), z.1.2)))).congr (fun _ => rfl)

theorem buildStaticStarRegion_cost (x : ExactData) :
    buildStaticStarRegion.plan.cost x ≤ 6 * edMStar x + 9 := by
  dsimp only [buildStaticStarRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((3 * edMStar x + 4) + (3 * edMStar x + 4)) + 1 ≤ _; omega

/-- `Euler.Input` for the augmented graph `G*` (all edges enabled). -/
def eulerInputStar (d : ExactMCData) : Euler.Input d.nStar d.mStar where
  source := Vector.ofFn d.tailStar
  target := Vector.ofFn d.headStar
  enabled := Vector.replicate d.mStar true

theorem eulerInputStar_storedGraph (d : ExactMCData) :
    BlockFlow.Gen.BinaryRounding.storedGraph (eulerInputStar d) = d.graphStar := by
  unfold BlockFlow.Gen.BinaryRounding.storedGraph eulerInputStar ExactMCData.graphStar
    Euler.Input.graph
  congr 1 <;> funext e <;> simp

theorem starEdgeEntry_eq (d : ExactMCData) (mfT subT : ℕ) (e : Fin d.mStar) :
    starEdgeEntry (exactDataOf d mfT subT) e.val = ((d.tailStar e).val, (d.headStar e).val) := by
  have hp := exactDataOf_params d mfT subT
  unfold starEdgeEntry ExactMCData.tailStar ExactMCData.headStar ExactMCData.vStar ExactMCData.vOrig
  dsimp only
  rw [hp.1, hp.2.1]
  by_cases h1 : e.val < d.m
  · rw [if_pos h1, dif_pos h1, dif_pos h1]
    have he := exactDataOf_edge d mfT subT ⟨e.val, h1⟩
    rw [he.2.2.1]
    by_cases hc : 0 < d.cap ⟨e.val, h1⟩
    · rw [if_pos hc, if_pos hc, if_pos hc]; exact Prod.ext he.1 he.2.1
    · rw [if_neg hc, if_neg hc, if_neg hc]
  · rw [if_neg h1, dif_neg h1, dif_neg h1]
    by_cases h2 : e.val < d.m + d.n
    · rw [if_pos h2, dif_pos h2, dif_pos h2]
    · rw [if_neg h2, dif_neg h2, dif_neg h2]

theorem starCostEntry_val (d : ExactMCData) (mfT subT : ℕ) (e : Fin d.mStar) :
    sVal (starCostEntry (exactDataOf d mfT subT) e.val) = d.costStar e := by
  have hp := exactDataOf_params d mfT subT
  unfold starCostEntry ExactMCData.costStar
  dsimp only
  rw [hp.2.1, hp.2.2.2.2.2.2.2.2.2.2.1]
  by_cases h1 : e.val < d.m
  · rw [if_pos h1, dif_pos h1]
    have he := exactDataOf_edge d mfT subT ⟨e.val, h1⟩
    rw [he.2.2.1]; split_ifs
    · exact he.2.2.2
    · unfold sVal; simp
  · rw [if_neg h1, dif_neg h1]; unfold sVal; simp

theorem buildStaticStar_rep (d : ExactMCData) (mfT subT : ℕ) :
    let x := exactDataOf d mfT subT
    (buildStaticStar x).1 = ArcRowsWords.sourceInput (eulerInputStar d) ∧
    IntVectorRep (buildStaticStar x).2 (Vector.ofFn d.costStar) := by
  intro x
  have hp := exactDataOf_params d mfT subT
  have hmS : edMStar x = d.mStar := hp.2.2.2.2.2.2.2.2.2.1
  have hnS : edNStar x = d.nStar := hp.2.2.2.2.2.2.2.2.1
  constructor
  · unfold buildStaticStar ArcRowsWords.sourceInput NaturalIncidence.Endpoint.finiteInput
      eulerInputStar Euler.Input.graph
    dsimp only
    rw [hnS, hmS]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    have hi : i < d.mStar := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Vector.getElem_ofFn]
    exact starEdgeEntry_eq d mfT subT ⟨i, hi⟩
  · refine ⟨by simp [buildStaticStar, hmS], fun e => ?_⟩
    unfold buildStaticStar Coordinates.read
    dsimp only
    have hlt : e.val < ((List.range (edMStar x)).map (starCostEntry x)).length := by simp [hmS, e.isLt]
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map, List.getElem_range,
      Vector.getElem_ofFn]
    exact starCostEntry_val d mfT subT e

/-! ## 5. `buildSubRawRegion`: `O(n + m)` Emitter for `boostMinCostData` Raw Stream -/

abbrev SubRawIn := ExactData × List ℕ × List (ℕ × ℕ)

def subRawLen (z : SubRawIn) : ℕ := 11 + 12 * edMStar z.1 + 3 * edNStar z.1

private def starCapAt (x : ExactData) (i : ℕ) : ℕ :=
  if i < edM x then
    let c := ((edEdges x).getD i ((0, 0), (0, 0, 0))).2.1
    if 0 < c then c else 1
  else edCstar x

def origStartNumEntry (z : ExactData × List ℕ) (e : ℕ) : ℕ :=
  let c := ((edEdges z.1).getD e ((0, 0), (0, 0, 0))).2.1
  if 0 < c then
    let fe := z.2.getD e 0
    if fe = 0 then 1
    else if fe = c then edQf z.1 * c - 1
    else edQf z.1 * fe
  else 1

def shiftPosEntry (z : ExactData × List ℕ) (e : ℕ) : ℕ :=
  let c := ((edEdges z.1).getD e ((0, 0), (0, 0, 0))).2.1
  if 0 < c ∧ z.2.getD e 0 = 0 then 1 else 0

def shiftNegEntry (z : ExactData × List ℕ) (e : ℕ) : ℕ :=
  let c := ((edEdges z.1).getD e ((0, 0), (0, 0, 0))).2.1
  if 0 < c ∧ z.2.getD e 0 ≠ 0 ∧ z.2.getD e 0 = c then 1 else 0

def edgeHeadKey (x : ExactData) (e : ℕ) : ℕ := ((edEdges x).getD e ((0, 0), (0, 0, 0))).1.2
def edgeTailKey (x : ExactData) (e : ℕ) : ℕ := ((edEdges x).getD e ((0, 0), (0, 0, 0))).1.1

abbrev DeltaSums := List ℕ × List ℕ × List ℕ × List ℕ

def interiorStartAt (x : ExactData) (fCur : List ℕ) (ds : DeltaSums) (e : ℕ) : ℕ :=
  let n := edN x; let m := edM x
  if e < m then origStartNumEntry (x, fCur) e
  else if e < m + n then
    let v := e - m
    let pos := ds.1.getD v 0 + ds.2.2.2.getD v 0
    let neg := ds.2.1.getD v 0 + ds.2.2.1.getD v 0
    (m + 1) + (neg - pos)
  else
    let v := e - (m + n)
    let pos := ds.1.getD v 0 + ds.2.2.2.getD v 0
    let neg := ds.2.1.getD v 0 + ds.2.2.1.getD v 0
    (m + 1) + (pos - neg)

def subStartEntry (z : ExactData × List ℕ × DeltaSums) (e : ℕ) : ℕ :=
  (edUsub z.1 / edQf z.1) * interiorStartAt z.1 z.2.1 z.2.2 e

def subCostEntry (z : ExactData × List (ℕ × ℕ)) (e : ℕ) : ℕ × ℕ :=
  let x := z.1; let PCur := z.2
  let ep := starEdgeEntry x e
  let cS := starCostEntry x e
  let pt := PCur.getD ep.1 (0, 0)
  let ph := PCur.getD ep.2 (0, 0)
  let red := sSub (sAdd (sMulNat (edQp x) cS) pt) ph
  sNorm (sMulNat (edUsub x / edQp x) red)

abbrev SubEmitIn := ExactData × List ℕ × List (ℕ × ℕ)

def subRawEmitEntry (w : SubEmitIn) (idx : ℕ) : ℕ :=
  let x := w.1; let stL := w.2.1; let costL := w.2.2
  let nS := edNStar x; let mS := edMStar x
  let Usub := edUsub x
  let s1 := 8
  let s2 := s1 + 1 + 9 * mS
  let s3 := s2 + 1 + 3 * nS
  if idx < s1 then
    if idx = 0 then 4
    else if idx = 1 then 1
    else if idx = 2 then 5
    else if idx = 3 then nS
    else if idx = 4 then mS
    else if idx = 5 then Usub
    else if idx = 6 then edEpsSub x
    else 1
  else if idx < s2 then
    let k := idx - s1
    if k = 0 then mS
    else
      let e := (k - 1) / 9; let r := (k - 1) % 9
      if r = 0 then 8
      else if r = 1 then (starEdgeEntry x e).1
      else if r = 2 then (starEdgeEntry x e).2
      else if r = 3 then 0
      else if r = 4 then 0
      else if r = 5 then Usub * starCapAt x e
      else if r = 6 then 0
      else if r = 7 then stL.getD e 0
      else 0
  else if idx < s3 then
    let k := idx - s2
    if k = 0 then nS
    else
      let v := (k - 1) / 3; let r := (k - 1) % 3
      if r = 0 then 2
      else
        let dm := if v < edN x then sNorm (sMulNat Usub ((edDems x).getD v (0, 0))) else (0, 0)
        if r = 1 then dm.1 else dm.2
  else
    let k := idx - s3
    if k = 0 then mS
    else
      let e := (k - 1) / 3; let r := (k - 1) % 3
      if r = 0 then 2
      else
        let cp := costL.getD e (0, 0)
        if r = 1 then cp.1 else cp.2

def buildSubRaw (z : SubRawIn) : List ℕ :=
  let x := z.1; let fCur := z.2.1; let PCur := z.2.2
  let n := edN x; let m := edM x
  let hKeys := (List.range m).map (edgeHeadKey x)
  let tKeys := (List.range m).map (edgeTailKey x)
  let sPos := (List.range m).map (shiftPosEntry (x, fCur))
  let sNeg := (List.range m).map (shiftNegEntry (x, fCur))
  let inPos := bucketSumList n m hKeys sPos
  let inNeg := bucketSumList n m hKeys sNeg
  let outPos := bucketSumList n m tKeys sPos
  let outNeg := bucketSumList n m tKeys sNeg
  let stL := (List.range (edMStar x)).map (subStartEntry (x, fCur, (inPos, inNeg, outPos, outNeg)))
  let costL := (List.range (edMStar x)).map (subCostEntry (x, PCur))
  (List.range (subRawLen z)).map (subRawEmitEntry (x, stL, costL))

private def edMWork (x : ExactData) : ℕ := 3 * edM x + 4
private def edMWork2 (w : ExactData × List ℕ) : ℕ := 3 * edM w.1 + 4
private def subStartWork (w : ExactData × List ℕ × DeltaSums) : ℕ := 3 * edMStar w.1 + 4
private def subCostWork (w : ExactData × List (ℕ × ℕ)) : ℕ := 3 * edMStar w.1 + 4
private def subEmitLen (w : SubEmitIn) : ℕ := 11 + 12 * edMStar w.1 + 3 * edNStar w.1
private def subEmitWork (w : SubEmitIn) : ℕ := 3 * subEmitLen w + 4

private instance : Growth edMWork := by unfold edMWork edM; infer_instance
private instance : Growth edMWork2 := by unfold edMWork2 edM; infer_instance
private instance : Growth subStartWork := by unfold subStartWork edMStar edM edN; infer_instance
private instance : Growth subCostWork := by unfold subCostWork edMStar edM edN; infer_instance
private instance : Growth subEmitWork := by unfold subEmitWork subEmitLen edMStar edNStar edM edN; infer_instance

private noncomputable def shiftPosReg :
    VerifiedRegion (fun w : ExactData × List ℕ => (w, (List.range (edM w.1)).map (shiftPosEntry w))) :=
  verified_bounded(Algorithm.fillRows (fun w : ExactData × List ℕ => edM w.1) shiftPosEntry,
    edMWork2, fill_cost (fun w : ExactData × List ℕ => edM w.1) shiftPosEntry)

private noncomputable def shiftNegReg :
    VerifiedRegion (fun w : ExactData × List ℕ => (w, (List.range (edM w.1)).map (shiftNegEntry w))) :=
  verified_bounded(Algorithm.fillRows (fun w : ExactData × List ℕ => edM w.1) shiftNegEntry,
    edMWork2, fill_cost (fun w : ExactData × List ℕ => edM w.1) shiftNegEntry)

private noncomputable def subStartReg :
    VerifiedRegion (fun w : ExactData × List ℕ × DeltaSums =>
      (w, (List.range (edMStar w.1)).map (subStartEntry w))) :=
  verified_bounded(Algorithm.fillRows (fun w : ExactData × List ℕ × DeltaSums => edMStar w.1) subStartEntry,
    subStartWork, fill_cost (fun w : ExactData × List ℕ × DeltaSums => edMStar w.1) subStartEntry)

private noncomputable def subCostReg :
    VerifiedRegion (fun w : ExactData × List (ℕ × ℕ) =>
      (w, (List.range (edMStar w.1)).map (subCostEntry w))) :=
  verified_bounded(Algorithm.fillRows (fun w : ExactData × List (ℕ × ℕ) => edMStar w.1) subCostEntry,
    subCostWork, fill_cost (fun w : ExactData × List (ℕ × ℕ) => edMStar w.1) subCostEntry)

set_option maxHeartbeats 1200000 in
-- Flat 4-section stream emitter compilation via `Algorithm.fillRows`.
private noncomputable def subEmitReg :
    VerifiedRegion (fun w : SubEmitIn => (List.range (subEmitLen w)).map (subRawEmitEntry w)) :=
  ((verified_bounded(Algorithm.fillRows subEmitLen subRawEmitEntry,
      subEmitWork, fill_cost subEmitLen subRawEmitEntry))
    |>.thenDo (verified_moving_action (fun z : SubEmitIn × List ℕ => z.2))).congr (fun _ => rfl)

private noncomputable def buildDeltaSumsReg :
    VerifiedRegion (fun z : SubRawIn =>
      let x := z.1; let fCur := z.2.1; let PCur := z.2.2
      let n := edN x; let m := edM x
      let hKeys := (List.range m).map (edgeHeadKey x)
      let tKeys := (List.range m).map (edgeTailKey x)
      let sPos := (List.range m).map (shiftPosEntry (x, fCur))
      let sNeg := (List.range m).map (shiftNegEntry (x, fCur))
      ((x, fCur, (bucketSumList n m hKeys sPos, bucketSumList n m hKeys sNeg,
                  bucketSumList n m tKeys sPos, bucketSumList n m tKeys sNeg)), PCur)) :=
  ((verified_moving_action (fun z : SubRawIn => ((z.1, z.2.1), z.2.2)))
    |>.thenDo (shiftPosReg.first (List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : ((ExactData × List ℕ) × List ℕ) × List (ℕ × ℕ) => (w.1.1, (w.1.2, w.2))))
    |>.thenDo (shiftNegReg.first (List ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : ((ExactData × List ℕ) × List ℕ) × (List ℕ × List (ℕ × ℕ)) =>
        (w.1.1.1, (w.1.1.2, w.2.1, w.1.2, w.2.2))))
    |>.thenDo ((verified_bounded(Algorithm.fillRows edM edgeHeadKey,
        edMWork, fill_cost edM edgeHeadKey)).first (List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : (ExactData × List ℕ) × (List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) =>
        ((((edN w.1.1, edM w.1.1), (w.1.2, w.2.2.1)) : BSumIn), (w.1.1, w.2.1, w.2.2.2.1, w.2.2.2.2))))
    |>.thenDo (bucketSumKeepRegion.first (ExactData × List ℕ × List ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : (List ℕ × List ℕ) × (ExactData × List ℕ × List ℕ × List (ℕ × ℕ)) =>
        (w.2.1, (w.2.2.1, w.1.1, w.2.2.2.1, w.1.2, w.2.2.2.2))))
    |>.thenDo ((verified_bounded(Algorithm.fillRows edM edgeHeadKey,
        edMWork, fill_cost edM edgeHeadKey)).first (List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : (ExactData × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) =>
        ((((edN w.1.1, edM w.1.1), (w.1.2, w.2.2.2.1)) : BSumIn), (w.1.1, w.2.1, w.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2))))
    |>.thenDo (bucketSumKeepRegion.first (ExactData × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : (List ℕ × List ℕ) × (ExactData × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) =>
        (w.2.1, (w.2.2.1, w.2.2.2.1, w.1.1, w.2.2.2.2.1, w.1.2, w.2.2.2.2.2))))
    |>.thenDo ((verified_bounded(Algorithm.fillRows edM edgeTailKey,
        edMWork, fill_cost edM edgeTailKey)).first (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : (ExactData × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) =>
        ((((edN w.1.1, edM w.1.1), (w.1.2, w.2.2.1)) : BSumIn),
         (w.1.1, w.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2))))
    |>.thenDo (bucketSumKeepRegion.first (ExactData × List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : (List ℕ × List ℕ) × (ExactData × List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) =>
        (w.2.1, (w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.1.2, w.2.2.2.2.2.2))))
    |>.thenDo ((verified_bounded(Algorithm.fillRows edM edgeTailKey,
        edMWork, fill_cost edM edgeTailKey)).first (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : (ExactData × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) =>
        ((((edN w.1.1, edM w.1.1), (w.1.2, w.2.2.1)) : BSumIn),
         (w.1.1, w.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2))))
    |>.thenDo (bucketSumKeepRegion.first (ExactData × List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : (List ℕ × List ℕ) × (ExactData × List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) =>
        ((w.2.1, w.2.2.1, (w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.1.2)), w.2.2.2.2.2.2)))).congr
    (fun _ => rfl)

noncomputable def buildSubRawRegion : VerifiedRegion buildSubRaw :=
  (buildDeltaSumsReg
    |>.thenDo (subStartReg.first (List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : ((ExactData × List ℕ × DeltaSums) × List ℕ) × List (ℕ × ℕ) =>
        ((w.1.1.1, w.2), w.1.2)))
    |>.thenDo (subCostReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun w : ((ExactData × List (ℕ × ℕ)) × List (ℕ × ℕ)) × List ℕ =>
        ((w.1.1.1, w.2, w.1.2) : SubEmitIn)))
    |>.thenDo subEmitReg).congr (fun _ => rfl)

theorem buildSubRawRegion_cost (z : SubRawIn) :
    buildSubRawRegion.plan.cost z ≤ 120 * edN z.1 + 90 * edM z.1 + 140 := by
  dsimp only [buildSubRawRegion, buildDeltaSumsReg, shiftPosReg, shiftNegReg, subStartReg, subCostReg, subEmitReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hb := fun a b => bucketSumKeepRegion_cost ((edN z.1, edM z.1), (a, b))
  have hb1 := hb ((List.range (edM z.1)).map (edgeHeadKey z.1)) ((List.range (edM z.1)).map (shiftPosEntry (z.1, z.2.1)))
  have hb2 := hb ((List.range (edM z.1)).map (edgeHeadKey z.1)) ((List.range (edM z.1)).map (shiftNegEntry (z.1, z.2.1)))
  have hb3 := hb ((List.range (edM z.1)).map (edgeTailKey z.1)) ((List.range (edM z.1)).map (shiftPosEntry (z.1, z.2.1)))
  have hb4 := hb ((List.range (edM z.1)).map (edgeTailKey z.1)) ((List.range (edM z.1)).map (shiftNegEntry (z.1, z.2.1)))
  dsimp only at hb1 hb2 hb3 hb4
  change (((((((((((((((((((((1 + (3 * edM z.1 + 4)) + 1) + (3 * edM z.1 + 4)) + 1) +
      (3 * edM z.1 + 4)) + 1) + bucketSumKeepRegion.plan.cost _) + 1) +
      (3 * edM z.1 + 4)) + 1) + bucketSumKeepRegion.plan.cost _) + 1) +
      (3 * edM z.1 + 4)) + 1) + bucketSumKeepRegion.plan.cost _) + 1) +
      (3 * edM z.1 + 4)) + 1) + bucketSumKeepRegion.plan.cost _) + 1) +
      (3 * edMStar z.1 + 4)) + 1 + (3 * edMStar z.1 + 4) + 1 +
      ((3 * (11 + 12 * edMStar z.1 + 3 * edNStar z.1) + 4) + 1) ≤ _
  unfold edMStar edNStar; omega

private theorem encodeSec_ofFn_uniform_getElem {k w : ℕ} (hw1 : 1 ≤ w) (g : Fin k → List ℕ)
    (hg : ∀ i, (g i).length = w) (j : ℕ) (hj : j < 1 + (w + 1) * k) :
    (encodeSec (List.ofFn g))[j]'(by
      unfold encodeSec; simp only [List.length_cons, List.length_ofFn]
      rw [flatMap_ofFn_uniform_length g hg]; nlinarith) =
      if hj0 : j = 0 then k
      else
        let idx := (j - 1) / (w + 1); let r := (j - 1) % (w + 1)
        if hr : r = 0 then w
        else (g ⟨idx, by
          have h1 : j - 1 < (w + 1) * k := by omega
          exact Nat.div_lt_of_lt_mul h1⟩)[r - 1]'(by
            rw [hg]; have := Nat.mod_lt (j - 1) (by omega : 0 < w + 1); omega) := by
  unfold encodeSec
  cases j with
  | zero => simp
  | succ j' =>
    simp only [List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    have hfl : ∀ (t : ℕ) (ht : t ≤ k) (j0 : ℕ) (hj0 : j0 < (w + 1) * t),
        ((List.ofFn fun i : Fin t => g ⟨i.val, by omega⟩).flatMap fun r => r.length :: r)[j0]'(by
          rw [flatMap_ofFn_uniform_length _ (fun i => hg ⟨i.val, by omega⟩)]; nlinarith) =
        if hr : j0 % (w + 1) = 0 then w
        else (g ⟨j0 / (w + 1), by
          have h1 : j0 < (w + 1) * k := lt_of_lt_of_le hj0 (Nat.mul_le_mul_left _ ht)
          exact Nat.div_lt_of_lt_mul h1⟩)[j0 % (w + 1) - 1]'(by
            rw [hg]; have := Nat.mod_lt j0 (by omega : 0 < w + 1); omega) := by
      intro t; induction t with
      | zero => intro _ j0 hj0; simp at hj0
      | succ t ih =>
        intro ht j0 hj0
        have heq_list : ((List.ofFn fun i : Fin (t + 1) => g ⟨i.val, by omega⟩).flatMap fun r => r.length :: r) =
            ((List.ofFn fun i : Fin t => g ⟨i.val, by omega⟩).flatMap fun r => r.length :: r) ++
            ((g ⟨t, by omega⟩).length :: g ⟨t, by omega⟩) := by
          rw [List.ofFn_succ', List.concat_eq_append, List.flatMap_append, List.flatMap_singleton]; rfl
        have hplen : ((List.ofFn fun i : Fin t => g ⟨i.val, by omega⟩).flatMap fun r => r.length :: r).length = (w + 1) * t := by
          rw [flatMap_ofFn_uniform_length _ (fun i => hg ⟨i.val, by omega⟩)]; ring
        simp only [heq_list]
        by_cases hlt : j0 < (w + 1) * t
        · rw [List.getElem_append_left (by omega)]
          exact ih (by omega) j0 hlt
        · rw [List.getElem_append_right (by omega)]
          have hrem : j0 - (w + 1) * t = j0 % (w + 1) := by
            have h1 : j0 = (w + 1) * t + (j0 - (w + 1) * t) := by omega
            have h2 : j0 - (w + 1) * t < w + 1 := by rw [Nat.mul_succ] at hj0; omega
            conv_rhs => rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
          have hq : j0 / (w + 1) = t := by
            have h1 : j0 = (w + 1) * t + (j0 - (w + 1) * t) := by omega
            have h2 : j0 - (w + 1) * t < w + 1 := by rw [Nat.mul_succ] at hj0; omega
            rw [h1, Nat.mul_add_div (by omega : 0 < w + 1), Nat.div_eq_of_lt h2, Nat.add_zero]
          have hsub : j0 - ((List.ofFn fun i : Fin t => g ⟨i.val, by omega⟩).flatMap fun r => r.length :: r).length =
              j0 % (w + 1) := by rw [hplen, hrem]
          simp only [hsub]
          by_cases hr : j0 % (w + 1) = 0
          · simp [hr, hg]
          · rw [dif_neg hr]
            obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr
            simp only [hr', List.getElem_cons_succ]
            have hfin : (⟨t, by omega⟩ : Fin k) = ⟨j0 / (w + 1), by
                have h1 : j0 < (w + 1) * k := lt_of_lt_of_le hj0 (Nat.mul_le_mul_left _ ht)
                exact Nat.div_lt_of_lt_mul h1⟩ := Fin.ext hq.symm
            have hge : g ⟨t, by omega⟩ = g ⟨j0 / (w + 1), by
                have h1 : j0 < (w + 1) * k := lt_of_lt_of_le hj0 (Nat.mul_le_mul_left _ ht)
                exact Nat.div_lt_of_lt_mul h1⟩ := congrArg g hfin
            simp only [hge]; rfl
    exact hfl k le_rfl j' (by omega)

/-- Exact equality between `buildSubRaw` and `Code.encode (Value := ℕ) (d.boostMinCostData f P).sections`. -/
theorem buildSubRaw_eq (d : ExactMCData) (mfT subT : ℕ)
    (fCur : List ℕ) (PCur : List (ℕ × ℕ))
    (f : Fin d.mStar → ℤ) (P : Fin d.nStar → ℤ)
    (hf : ∀ e : Fin d.mStar, (fCur.getD e.val 0 : ℤ) = f e)
    (hf_bnd : ∀ e : Fin d.m, 0 ≤ f (d.eOrig e) ∧ f (d.eOrig e) ≤ d.cap e)
    (hP : ∀ v : Fin d.nStar, sVal (PCur.getD v.val (0, 0)) = P v) :
    buildSubRaw (exactDataOf d mfT subT, fCur, PCur) =
      Formalgo.Code.encode (Value := ℕ) (d.boostMinCostData f P).sections := by
  set x := exactDataOf d mfT subT
  set B := d.boostMinCostData f P
  have hp := exactDataOf_params d mfT subT
  have hnS : edNStar x = d.nStar := hp.2.2.2.2.2.2.2.2.1
  have hmS : edMStar x = d.mStar := hp.2.2.2.2.2.2.2.2.2.1
  have hQp : edQp x = d.Qp := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQf : edQf x = d.Qf := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hUsub : edUsub x = d.Usub := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEps : edEpsSub x = d.Usub / 4 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hBm : B.m = d.mStar := rfl
  have hBn : B.n = d.nStar := rfl
  have hsec_eq : Formalgo.Code.encode (Value := ℕ) B.sections =
      [4, 1, 5, d.nStar, d.mStar, d.Usub, d.Usub / 4, 1] ++
      encodeSec (List.ofFn fun e : Fin d.mStar => B.edgeRow e) ++
      encodeSec (List.ofFn fun v : Fin d.nStar => NetData.signed (B.demand v)) ++
      encodeSec (List.ofFn fun e : Fin d.mStar => NetData.signed (B.cost e)) := by
    rw [code_encode_sections]
    unfold MinCostData.sections NetData.sections
    simp only [List.length_append, List.length_cons, List.length_nil, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeSec, List.cons_append,
      List.append_assoc, List.nil_append, Fin.cast_refl, B, ExactMCData.boostMinCostData]
    rfl
  rw [hsec_eq]
  have hER_len : ∀ e : Fin d.mStar, (B.edgeRow e).length = 8 := fun _ => rfl
  have hSg_len : ∀ z : ℤ, (NetData.signed z).length = 2 := fun _ => rfl
  have hL1 : (encodeSec (List.ofFn fun e : Fin d.mStar => B.edgeRow e)).length = 1 + 9 * d.mStar := by
    have hfl := flatMap_ofFn_uniform_length (fun e : Fin d.mStar => B.edgeRow e) hER_len
    simp only [encodeSec, List.length_cons, hfl]; ring
  have hL2 : (encodeSec (List.ofFn fun v : Fin d.nStar => NetData.signed (B.demand v))).length = 1 + 3 * d.nStar := by
    have hfl := flatMap_ofFn_uniform_length (w := 2) (fun v : Fin d.nStar => NetData.signed (B.demand v)) (fun _ => hSg_len _)
    simp only [encodeSec, List.length_cons, hfl]; ring
  have hL3 : (encodeSec (List.ofFn fun e : Fin d.mStar => NetData.signed (B.cost e))).length = 1 + 3 * d.mStar := by
    have hfl := flatMap_ofFn_uniform_length (w := 2) (fun e : Fin d.mStar => NetData.signed (B.cost e)) (fun _ => hSg_len _)
    simp only [encodeSec, List.length_cons, hfl]; ring
  have h_origStart : ∀ e : Fin d.m, (origStartNumEntry (x, fCur) e.val : ℤ) = d.origStartVal f e := by
    intro e
    have he := exactDataOf_edge d mfT subT e
    have hfe : (fCur.getD e.val 0 : ℤ) = f (d.eOrig e) := hf (d.eOrig e)
    have ⟨hlo, hhi⟩ := hf_bnd e
    have hQf2 := d.Qf_ge_two
    unfold origStartNumEntry ExactMCData.origStartVal
    dsimp only; rw [he.2.2.1, hQf]
    by_cases hc : 0 < d.cap e
    · rw [if_pos hc, if_pos hc]
      by_cases h0 : fCur.getD e.val 0 = 0
      · have h0Z : f (d.eOrig e) = 0 := by omega
        rw [if_pos h0, if_pos h0Z]; rfl
      · have h0Z : f (d.eOrig e) ≠ 0 := by omega
        rw [if_neg h0, if_neg h0Z]
        by_cases hcap : fCur.getD e.val 0 = d.cap e
        · have hcapZ : f (d.eOrig e) = (d.cap e : ℤ) := by omega
          rw [if_pos hcap, if_pos hcapZ]
          have h1 : 1 ≤ d.Qf * d.cap e := by nlinarith
          omega
        · have hcapZ : f (d.eOrig e) ≠ (d.cap e : ℤ) := by omega
          rw [if_neg hcap, if_neg hcapZ]
          push_cast; rw [hfe]
    · rw [if_neg hc, if_neg hc]; rfl
  have h_shift : ∀ e : Fin d.m,
      (shiftPosEntry (x, fCur) e.val : ℤ) - (shiftNegEntry (x, fCur) e.val : ℤ) = d.origShiftVal f e := by
    intro e
    have he := exactDataOf_edge d mfT subT e
    have hfe : (fCur.getD e.val 0 : ℤ) = f (d.eOrig e) := hf (d.eOrig e)
    have ⟨hlo, hhi⟩ := hf_bnd e
    have hQf2 := d.Qf_ge_two
    unfold shiftPosEntry shiftNegEntry ExactMCData.origShiftVal ExactMCData.origStartVal
    dsimp only; rw [he.2.2.1]
    by_cases hc : 0 < d.cap e
    · rw [if_pos hc, if_pos hc]
      by_cases h0 : fCur.getD e.val 0 = 0
      · have h0Z : f (d.eOrig e) = 0 := by omega
        have hneg0 : ¬(0 < d.cap e ∧ fCur.getD e.val 0 ≠ 0 ∧ fCur.getD e.val 0 = d.cap e) := by omega
        rw [if_pos ⟨hc, h0⟩, if_neg hneg0, if_pos h0Z, h0Z]; simp
      · have h0Z : f (d.eOrig e) ≠ 0 := by omega
        have hpos0 : ¬(0 < d.cap e ∧ fCur.getD e.val 0 = 0) := by omega
        rw [if_neg hpos0, if_neg h0Z]
        by_cases hcap : fCur.getD e.val 0 = d.cap e
        · have hcapZ : f (d.eOrig e) = (d.cap e : ℤ) := by omega
          rw [if_pos ⟨hc, h0, hcap⟩, if_pos hcapZ, hcapZ]; ring
        · have hcapZ : f (d.eOrig e) ≠ (d.cap e : ℤ) := by omega
          have hneg0 : ¬(0 < d.cap e ∧ fCur.getD e.val 0 ≠ 0 ∧ fCur.getD e.val 0 = d.cap e) := by omega
          rw [if_neg hneg0, if_neg hcapZ]; norm_num
    · rw [if_neg hc]
      have hpos0 : ¬(0 < d.cap e ∧ fCur.getD e.val 0 = 0) := by omega
      have hneg0 : ¬(0 < d.cap e ∧ fCur.getD e.val 0 ≠ 0 ∧ fCur.getD e.val 0 = d.cap e) := by omega
      rw [if_neg hpos0, if_neg hneg0]; simp
  set hKeys := (List.range d.m).map (edgeHeadKey x)
  set tKeys := (List.range d.m).map (edgeTailKey x)
  set sPos := (List.range d.m).map (shiftPosEntry (x, fCur))
  set sNeg := (List.range d.m).map (shiftNegEntry (x, fCur))
  set inPos := bucketSumList d.n d.m hKeys sPos
  set inNeg := bucketSumList d.n d.m hKeys sNeg
  set outPos := bucketSumList d.n d.m tKeys sPos
  set outNeg := bucketSumList d.n d.m tKeys sNeg
  have h_delta : ∀ v : Fin d.n,
      ((inPos.getD v.val 0 + outNeg.getD v.val 0 : ℕ) : ℤ) -
      ((inNeg.getD v.val 0 + outPos.getD v.val 0 : ℕ) : ℤ) = d.startDelta f v := by
    intro v
    have hb_in : ∀ (L : List ℕ) (fn : Fin d.m → ℕ) (hL : ∀ e : Fin d.m, L.getD e.val 0 = fn e),
        ((bucketSumList d.n d.m hKeys L).getD v.val 0 : ℤ) =
          ∑ e : Fin d.m, if d.head e = v then (fn e : ℤ) else 0 := by
      intro L fn hL
      rw [bucketSumList_getD _ _ v.isLt, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have he := exactDataOf_edge d mfT subT e
      have hk : hKeys.getD e.val 0 = (d.head e).val := by
        dsimp only [hKeys]; rw [List.getD_eq_getElem _ _ (by simp [e.isLt])]
        simp only [List.getElem_map, List.getElem_range, edgeHeadKey]; exact he.2.1
      rw [hk, hL e]
      by_cases hhv : d.head e = v
      · rw [if_pos (congrArg Fin.val hhv), if_pos hhv]
      · rw [if_neg (fun h => hhv (Fin.ext h)), if_neg hhv]; simp
    have hb_out : ∀ (L : List ℕ) (fn : Fin d.m → ℕ) (hL : ∀ e : Fin d.m, L.getD e.val 0 = fn e),
        ((bucketSumList d.n d.m tKeys L).getD v.val 0 : ℤ) =
          ∑ e : Fin d.m, if d.tail e = v then (fn e : ℤ) else 0 := by
      intro L fn hL
      rw [bucketSumList_getD _ _ v.isLt, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have he := exactDataOf_edge d mfT subT e
      have hk : tKeys.getD e.val 0 = (d.tail e).val := by
        dsimp only [tKeys]; rw [List.getD_eq_getElem _ _ (by simp [e.isLt])]
        simp only [List.getElem_map, List.getElem_range, edgeTailKey]; exact he.1
      rw [hk, hL e]
      by_cases htv : d.tail e = v
      · rw [if_pos (congrArg Fin.val htv), if_pos htv]
      · rw [if_neg (fun h => htv (Fin.ext h)), if_neg htv]; simp
    have hsP : ∀ e : Fin d.m, sPos.getD e.val 0 = shiftPosEntry (x, fCur) e.val := fun e => by
      dsimp only [sPos]; rw [List.getD_eq_getElem _ _ (by simp [e.isLt])]; simp
    have hsN : ∀ e : Fin d.m, sNeg.getD e.val 0 = shiftNegEntry (x, fCur) e.val := fun e => by
      dsimp only [sNeg]; rw [List.getD_eq_getElem _ _ (by simp [e.isLt])]; simp
    push_cast
    rw [hb_in sPos _ hsP, hb_in sNeg _ hsN, hb_out sPos _ hsP, hb_out sNeg _ hsN]
    unfold ExactMCData.startDelta
    have h1 : ∀ P : Prop, [Decidable P] → ∀ a b : ℤ, (if P then a - b else 0) = (if P then a else 0) - (if P then b else 0) := by
      intro P _ a b; split_ifs <;> ring
    have hsum_eq : ∑ e : Fin d.m, ((if d.head e = v then d.origShiftVal f e else 0) -
        (if d.tail e = v then d.origShiftVal f e else 0)) =
        ∑ e : Fin d.m, (((if d.head e = v then (shiftPosEntry (x, fCur) e.val : ℤ) else 0) -
          (if d.head e = v then (shiftNegEntry (x, fCur) e.val : ℤ) else 0)) -
          ((if d.tail e = v then (shiftPosEntry (x, fCur) e.val : ℤ) else 0) -
          (if d.tail e = v then (shiftNegEntry (x, fCur) e.val : ℤ) else 0))) := by
      refine Finset.sum_congr rfl fun e _ => by rw [← h_shift e, h1, h1]
    rw [hsum_eq]
    simp only [Finset.sum_sub_distrib]
    ring
  have h_start : ∀ e : Fin d.mStar,
      (subStartEntry (x, fCur, (inPos, inNeg, outPos, outNeg)) e.val : ℤ) = B.start e := by
    intro e
    unfold subStartEntry interiorStartAt B ExactMCData.boostMinCostData ExactMCData.interiorStartNum
    dsimp only; rw [hp.1, hp.2.1, hUsub, hQf]; push_cast; congr 1
    by_cases h1 : e.val < d.m
    · rw [if_pos h1, dif_pos h1]; exact h_origStart ⟨e.val, h1⟩
    · rw [if_neg h1, dif_neg h1]
      by_cases h2 : e.val < d.m + d.n
      · rw [if_pos h2, dif_pos h2]
        have hd := h_delta ⟨e.val - d.m, by omega⟩
        dsimp only at hd; omega
      · rw [if_neg h2, dif_neg h2]
        have hd := h_delta ⟨e.val - (d.m + d.n), by have := e.isLt; simp [ExactMCData.mStar] at *; omega⟩
        dsimp only at hd; omega
  have h_cost : ∀ e : Fin d.mStar,
      sVal (subCostEntry (x, PCur) e.val) = B.cost e ∧
      subCostEntry (x, PCur) e.val = sNorm (subCostEntry (x, PCur) e.val) := by
    intro e
    constructor
    · unfold subCostEntry B ExactMCData.boostMinCostData ExactMCData.reducedCostNum
      dsimp only
      rw [sVal_sNorm, hQp, hUsub, starEdgeEntry_eq d mfT subT e, sVal_sMulNat, sVal_sSub, sVal_sAdd,
        sVal_sMulNat, starCostEntry_val d mfT subT e, hP (d.tailStar e), hP (d.headStar e)]
    · unfold subCostEntry; exact (sNorm_sNorm _).symm
  have hstar_cap : ∀ e : Fin d.mStar, starCapAt x e.val = d.capStar e := by
    intro e; unfold starCapAt ExactMCData.capStar
    rw [hp.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1]
    by_cases h1 : e.val < d.m
    · rw [if_pos h1, dif_pos h1]
      have he := exactDataOf_edge d mfT subT ⟨e.val, h1⟩
      dsimp only [x] at he ⊢; rw [he.2.2.1]
    · rw [if_neg h1, dif_neg h1]
  have htot : (buildSubRaw (x, fCur, PCur)).length =
      ([4, 1, 5, d.nStar, d.mStar, d.Usub, d.Usub / 4, 1] ++
        encodeSec (List.ofFn fun e : Fin d.mStar => B.edgeRow e) ++
        encodeSec (List.ofFn fun v : Fin d.nStar => NetData.signed (B.demand v)) ++
        encodeSec (List.ofFn fun e : Fin d.mStar => NetData.signed (B.cost e))).length := by
    simp only [buildSubRaw, subRawLen, List.length_map, List.length_range, List.length_append,
      List.length_cons, List.length_nil, hL1, hL2, hL3, hnS, hmS]
    omega
  apply List.ext_getElem htot
  intro idx hi1 hi2
  unfold buildSubRaw
  rw [List.getElem_map, List.getElem_range]
  dsimp only [hp.1, hp.2.1]
  unfold subRawEmitEntry
  dsimp only
  rw [hnS, hmS, hUsub, hEps]
  set s1 := 8
  set s2 := s1 + 1 + 9 * d.mStar
  set s3 := s2 + 1 + 3 * d.nStar
  by_cases h1 : idx < s1
  · rw [if_pos h1]
    iterate 3 rw [List.getElem_append_left (by simp [hL1, hL2, hL3, s1] at *; omega)]
    have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [if_neg h1]
    by_cases h2 : idx < s2
    · rw [if_pos h2]
      iterate 2 rw [List.getElem_append_left (by simp [hL1, hL2, hL3, s1, s2] at *; omega)]
      rw [List.getElem_append_right (by simp [s1]; omega)]
      have hidx : idx - [4, 1, 5, d.nStar, d.mStar, d.Usub, d.Usub / 4, 1].length = idx - s1 := rfl
      simp only [hidx]
      rw [encodeSec_ofFn_uniform_getElem (by decide : 1 ≤ 8) (fun e : Fin d.mStar => B.edgeRow e) hER_len (idx - s1) (by omega)]
      by_cases hk0 : idx - s1 = 0
      · rw [if_pos hk0, dif_pos hk0]
      · rw [if_neg hk0, dif_neg hk0]
        set eIdx := (idx - s1 - 1) / 9
        set r := (idx - s1 - 1) % 9
        have he_lt : eIdx < d.mStar := by omega
        let e : Fin d.mStar := ⟨eIdx, he_lt⟩
        have hep := starEdgeEntry_eq d mfT subT e
        have hcap := hstar_cap e
        have hst := h_start e
        have hst_get : ((List.range d.mStar).map (subStartEntry (x, fCur, (inPos, inNeg, outPos, outNeg)))).getD eIdx 0 =
            subStartEntry (x, fCur, (inPos, inNeg, outPos, outNeg)) eIdx := by
          rw [List.getD_eq_getElem _ _ (by simp [he_lt])]; simp
        have hrow : B.edgeRow e = [(d.tailStar e).val, (d.headStar e).val, 0, 0,
            d.Usub * d.capStar e, 0, subStartEntry (x, fCur, (inPos, inNeg, outPos, outNeg)) eIdx, 0] := by
          unfold NetData.edgeRow NetData.signed
          rw [← hst]
          change [(d.tailStar e).val, (d.headStar e).val] ++ [(0 : ℤ).toNat, (-(0 : ℤ)).toNat] ++
            [((d.Usub : ℤ) * (d.capStar e : ℤ)).toNat, (-((d.Usub : ℤ) * (d.capStar e : ℤ))).toNat] ++
            [((subStartEntry (x, fCur, (inPos, inNeg, outPos, outNeg)) eIdx : ℕ) : ℤ).toNat,
             (-((subStartEntry (x, fCur, (inPos, inNeg, outPos, outNeg)) eIdx : ℕ) : ℤ)).toNat] = _
          simp only [Int.toNat_zero, neg_zero, Int.toNat_natCast, List.cons_append, List.nil_append]
          refine congrArg (fun a => (d.tailStar e).val :: (d.headStar e).val :: 0 :: 0 :: a) ?_
          have h1 : ((d.Usub : ℤ) * (d.capStar e : ℤ)).toNat = d.Usub * d.capStar e := by omega
          have h2 : (-((d.Usub : ℤ) * (d.capStar e : ℤ))).toNat = 0 := by omega
          have h3 : (-((subStartEntry (x, fCur, (inPos, inNeg, outPos, outNeg)) eIdx : ℕ) : ℤ)).toNat = 0 := by omega
          rw [h1, h2, h3]
        dsimp only [e] at hep hcap
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
        change (if r = 0 then 8
          else if r = 1 then (starEdgeEntry x eIdx).1
          else if r = 2 then (starEdgeEntry x eIdx).2
          else if r = 3 then 0
          else if r = 4 then 0
          else if r = 5 then d.Usub * starCapAt x eIdx
          else if r = 6 then 0
          else if r = 7 then ((List.range d.mStar).map (subStartEntry (x, fCur, (inPos, inNeg, outPos, outNeg)))).getD eIdx 0
          else 0) =
          if hr : r = 0 then 8 else (B.edgeRow e)[r - 1]'(by rw [hER_len]; omega)
        rw [hst_get, hcap, hep]
        rcases hr_cases with hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
          simp [hr, hrow, e]
    · rw [if_neg h2]
      by_cases h3 : idx < s3
      · rw [if_pos h3]
        rw [List.getElem_append_left (by simp [hL1, hL2, hL3, s1, s2, s3] at *; omega)]
        rw [List.getElem_append_right (by simp [hL1, s1, s2]; omega)]
        have hidx : idx - ([4, 1, 5, d.nStar, d.mStar, d.Usub, d.Usub / 4, 1] ++
            encodeSec (List.ofFn fun e : Fin d.mStar => B.edgeRow e)).length = idx - s2 := by simp [hL1, s1, s2]; omega
        simp only [hidx]
        rw [encodeSec_ofFn_uniform_getElem (by decide : 1 ≤ 2) _ (fun _ => hSg_len _) (idx - s2) (by omega)]
        by_cases hk0 : idx - s2 = 0
        · rw [if_pos hk0, dif_pos hk0]
        · rw [if_neg hk0, dif_neg hk0]
          set vIdx := (idx - s2 - 1) / 3
          set r := (idx - s2 - 1) % 3
          have hv_lt : vIdx < d.nStar := by omega
          set dm := if vIdx < edN x then sNorm (sMulNat d.Usub ((edDems x).getD vIdx (0, 0))) else (0, 0)
          have hdm_val : sVal dm = B.demand ⟨vIdx, hv_lt⟩ := by
            dsimp only [dm]; rw [hp.1]; unfold B ExactMCData.boostMinCostData ExactMCData.demStar; dsimp only
            by_cases hv : vIdx < d.n
            · rw [if_pos hv, dif_pos hv, sVal_sNorm, sVal_sMulNat, exactDataOf_dem d mfT subT ⟨vIdx, hv⟩]
            · rw [if_neg hv, dif_neg hv]; unfold sVal; simp
          have hdm_norm : dm = sNorm dm := by
            dsimp only [dm]; split_ifs
            · exact (sNorm_sNorm _).symm
            · rfl
          have hsg := sNorm_toList_eq_signed (B.demand ⟨vIdx, hv_lt⟩) dm hdm_val
          rw [← hdm_norm] at hsg
          change (if r = 0 then 2 else if r = 1 then dm.1 else dm.2) =
            if hr : r = 0 then 2 else (NetData.signed (B.demand ⟨vIdx, hv_lt⟩))[r - 1]'(by rw [hSg_len]; omega)
          have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
          rcases hr_cases with hr | hr | hr
          · rw [if_pos hr, dif_pos hr]
          · simp only [hr, OfNat.one_ne_ofNat, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel]
            simp only [← hsg]; rfl
          · simp only [hr, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, ↓reduceDIte]
            simp only [← hsg]; rfl
      · rw [if_neg h3]
        rw [List.getElem_append_right (by simp [hL1, hL2, s1, s2, s3]; omega)]
        have hidx : idx - ([4, 1, 5, d.nStar, d.mStar, d.Usub, d.Usub / 4, 1] ++
            encodeSec (List.ofFn fun e : Fin d.mStar => B.edgeRow e) ++
            encodeSec (List.ofFn fun v : Fin d.nStar => NetData.signed (B.demand v))).length = idx - s3 := by
          simp [hL1, hL2, s1, s2, s3]; omega
        simp only [hidx]
        have hklt : idx - s3 < 1 + 3 * d.mStar := by
          simp only [buildSubRaw, subRawLen, List.length_map, List.length_range, hnS, hmS] at hi1; omega
        rw [encodeSec_ofFn_uniform_getElem (by decide : 1 ≤ 2) _ (fun _ => hSg_len _) (idx - s3) hklt]
        by_cases hk0 : idx - s3 = 0
        · rw [if_pos hk0, dif_pos hk0]
        · rw [if_neg hk0, dif_neg hk0]
          set eIdx := (idx - s3 - 1) / 3
          set r := (idx - s3 - 1) % 3
          have he_lt : eIdx < d.mStar := by omega
          have hcg : ((List.range d.mStar).map (subCostEntry (x, PCur))).getD eIdx (0, 0) =
              subCostEntry (x, PCur) eIdx := by
            rw [List.getD_eq_getElem _ _ (by simp [he_lt])]; simp
          have ⟨hcval, hsn⟩ := h_cost ⟨eIdx, he_lt⟩
          have hsg := sNorm_toList_eq_signed (B.cost ⟨eIdx, he_lt⟩) _ hcval
          rw [← hsn] at hsg
          change (if r = 0 then 2 else
              if r = 1 then (((List.range d.mStar).map (subCostEntry (x, PCur))).getD eIdx (0, 0)).1
              else (((List.range d.mStar).map (subCostEntry (x, PCur))).getD eIdx (0, 0)).2) =
            if hr : r = 0 then 2 else (NetData.signed (B.cost ⟨eIdx, he_lt⟩))[r - 1]'(by rw [hSg_len]; omega)
          have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
          rcases hr_cases with hr | hr | hr
          · rw [if_pos hr, dif_pos hr]
          · simp only [hr, OfNat.one_ne_ofNat, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, hcg]
            simp only [← hsg]; rfl
          · simp only [hr, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, ↓reduceDIte, hcg]
            simp only [← hsg]; rfl

/-! ## 6. `dyadicSnapRegion`: `O(n + m)` Dyadic Snapper Matching `d.dyadicSnap` -/

abbrev SnapIn := ExactData × ℕ × List (ℕ × ℕ)

def snapOrigEntry (z : SnapIn) (e : ℕ) : ℕ :=
  let x := z.1; let yD := z.2.1; let yFlow := z.2.2
  let cap := ((edEdges x).getD e ((0, 0), (0, 0, 0))).2.1
  if 0 < cap then
    let p := yFlow.getD e (0, 0)
    let fl := if p.2 ≤ p.1 then (edPow2B x * (p.1 - p.2)) / yD else 0
    min (edPow2B x * cap) fl
  else 0

def snapFullEntry (z : ExactData × List ℕ × List ℕ × List ℕ) (e : ℕ) : ℕ × ℕ :=
  let x := z.1; let snap0 := z.2.1; let inSum := z.2.2.1; let outSum := z.2.2.2
  let n := edN x; let m := edM x
  if e < m then (snap0.getD e 0, 0)
  else if e < m + n then
    let v := e - m
    let r := sNorm (sSub (sAdd (sMulNat (edPow2B x) ((edDems x).getD v (0, 0))) (outSum.getD v 0, 0))
      (inSum.getD v 0, 0))
    (r.1, 0)
  else
    let v := e - (m + n)
    let r := sNorm (sSub (sAdd (sMulNat (edPow2B x) ((edDems x).getD v (0, 0))) (outSum.getD v 0, 0))
      (inSum.getD v 0, 0))
    (r.2, 0)

def dyadicSnapOut (z : SnapIn) : List (ℕ × ℕ) :=
  let x := z.1; let n := edN x; let m := edM x
  let snap0 := (List.range m).map (snapOrigEntry z)
  let hKeys := (List.range m).map (edgeHeadKey x)
  let tKeys := (List.range m).map (edgeTailKey x)
  let inSum := bucketSumList n m hKeys snap0
  let outSum := bucketSumList n m tKeys snap0
  (List.range (edMStar x)).map (snapFullEntry (x, snap0, inSum, outSum))

private def snapOrigWork (z : SnapIn) : ℕ := 3 * edM z.1 + 4
private def snapFullWork (z : ExactData × List ℕ × List ℕ × List ℕ) : ℕ := 3 * edMStar z.1 + 4

private instance : Growth snapOrigWork := by unfold snapOrigWork edM; infer_instance
private instance : Growth snapFullWork := by unfold snapFullWork edMStar edM edN; infer_instance

noncomputable def dyadicSnapRegion : VerifiedRegion dyadicSnapOut :=
  ((verified_bounded(Algorithm.fillRows (fun z : SnapIn => edM z.1) snapOrigEntry,
      snapOrigWork, fill_cost (fun z : SnapIn => edM z.1) snapOrigEntry))
    |>.thenDo (verified_moving_action (fun w : SnapIn × List ℕ => (w.1.1, w.2)))
    |>.thenDo ((verified_bounded(Algorithm.fillRows edM edgeHeadKey,
        edMWork, fill_cost edM edgeHeadKey)).first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun w : (ExactData × List ℕ) × List ℕ =>
        ((((edN w.1.1, edM w.1.1), (w.1.2, w.2)) : BSumIn), w.1.1)))
    |>.thenDo (bucketSumKeepRegion.first ExactData)
    |>.thenDo (verified_moving_action
      (fun w : (List ℕ × List ℕ) × ExactData => (w.2, (w.1.1, w.1.2))))
    |>.thenDo ((verified_bounded(Algorithm.fillRows edM edgeTailKey,
        edMWork, fill_cost edM edgeTailKey)).first (List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun w : (ExactData × List ℕ) × (List ℕ × List ℕ) =>
        ((((edN w.1.1, edM w.1.1), (w.1.2, w.2.1)) : BSumIn), (w.1.1, w.2.2))))
    |>.thenDo (bucketSumKeepRegion.first (ExactData × List ℕ))
    |>.thenDo (verified_moving_action
      (fun w : (List ℕ × List ℕ) × (ExactData × List ℕ) => (w.2.1, w.1.1, w.2.2, w.1.2)))
    |>.thenDo (verified_bounded(Algorithm.fillRows (fun w : ExactData × List ℕ × List ℕ × List ℕ => edMStar w.1)
        snapFullEntry, snapFullWork, fill_cost (fun w : ExactData × List ℕ × List ℕ × List ℕ => edMStar w.1) snapFullEntry))
    |>.thenDo (verified_moving_action
      (fun w : (ExactData × List ℕ × List ℕ × List ℕ) × List (ℕ × ℕ) => w.2))).congr
    (fun _ => rfl)

theorem dyadicSnapRegion_cost (z : SnapIn) :
    dyadicSnapRegion.plan.cost z ≤ 24 * edN z.1 + 21 * edM z.1 + 45 := by
  dsimp only [dyadicSnapRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hb1 := bucketSumKeepRegion_cost
    ((edN z.1, edM z.1), ((List.range (edM z.1)).map (edgeHeadKey z.1), (List.range (edM z.1)).map (snapOrigEntry z)))
  have hb2 := bucketSumKeepRegion_cost
    ((edN z.1, edM z.1), ((List.range (edM z.1)).map (edgeTailKey z.1), (List.range (edM z.1)).map (snapOrigEntry z)))
  dsimp only at hb1 hb2
  change (((((((((((3 * edM z.1 + 4) + 1) + (3 * edM z.1 + 4)) + 1) +
    bucketSumKeepRegion.plan.cost _) + 1) + (3 * edM z.1 + 4)) + 1) +
    bucketSumKeepRegion.plan.cost _) + 1) + (3 * edMStar z.1 + 4)) + 1 ≤ _
  unfold edMStar; omega

/-- Exact agreement between `dyadicSnapOut` and `d.dyadicSnap D num` (when `num` is feasible on `[0, D * cap]`). -/
theorem dyadicSnapOut_rep (d : ExactMCData) (mfT subT : ℕ)
    {D : ℕ} (_hD : 0 < D) (yFlow : List (ℕ × ℕ)) (num : Fin d.mStar → ℤ)
    (hnum : ∀ e : Fin d.mStar, sVal (yFlow.getD e.val (0, 0)) = num e)
    (hnum_bnd : ∀ e : Fin d.m, 0 < d.cap e →
      0 ≤ num (d.eOrig e) ∧ num (d.eOrig e) ≤ (D : ℤ) * (d.cap e : ℤ)) :
    IntVectorRep (dyadicSnapOut (exactDataOf d mfT subT, D, yFlow))
      (Vector.ofFn (d.dyadicSnap D num)) := by
  set x := exactDataOf d mfT subT
  have hp := exactDataOf_params d mfT subT
  have hmS : edMStar x = d.mStar := hp.2.2.2.2.2.2.2.2.2.1
  have hB : edPow2B x = 2 ^ d.roundBits := hp.2.2.2.2.1
  have hsnap0 : ∀ e : Fin d.m, (snapOrigEntry (x, D, yFlow) e.val : ℤ) = d.snapOrig D num e := by
    intro e
    have he := exactDataOf_edge d mfT subT e
    have hne : sVal (yFlow.getD e.val (0, 0)) = num (d.eOrig e) := hnum (d.eOrig e)
    unfold snapOrigEntry ExactMCData.snapOrig
    dsimp only; rw [hB, he.2.2.1]
    by_cases hc : 0 < d.cap e
    · have ⟨hnn, hhi_num⟩ := hnum_bnd e hc
      rw [if_pos hc, if_pos hc]
      set p := yFlow.getD e.val (0, 0)
      have hp_le : p.2 ≤ p.1 := by unfold sVal at hne; omega
      rw [if_pos hp_le]
      have hnum_eq : num (d.eOrig e) = ((p.1 - p.2 : ℕ) : ℤ) := by unfold sVal at hne; omega
      rw [hnum_eq, ← Nat.cast_mul, ← Int.natCast_ediv]
      have hle_nat : 2 ^ d.roundBits * (p.1 - p.2) / D ≤ 2 ^ d.roundBits * d.cap e := by
        have h1 : p.1 - p.2 ≤ D * d.cap e := by
          rw [hnum_eq, ← Nat.cast_mul] at hhi_num
          exact Int.ofNat_le.mp hhi_num
        have h2 : 2 ^ d.roundBits * (p.1 - p.2) ≤ D * (2 ^ d.roundBits * d.cap e) := by
          calc 2 ^ d.roundBits * (p.1 - p.2) ≤ 2 ^ d.roundBits * (D * d.cap e) :=
                Nat.mul_le_mul_left _ h1
            _ = D * (2 ^ d.roundBits * d.cap e) := by ring
        exact Nat.div_le_of_le_mul h2
      rw [Nat.min_eq_right hle_nat]
    · rw [if_neg hc, if_neg hc]; rfl
  have hres : ∀ v : Fin d.n,
      let snap0 := (List.range d.m).map (snapOrigEntry (x, D, yFlow))
      let inSum := bucketSumList d.n d.m ((List.range d.m).map (edgeHeadKey x)) snap0
      let outSum := bucketSumList d.n d.m ((List.range d.m).map (edgeTailKey x)) snap0
      sVal (sNorm (sSub (sAdd (sMulNat (2 ^ d.roundBits) ((edDems x).getD v.val (0, 0)))
        (outSum.getD v.val 0, 0)) (inSum.getD v.val 0, 0))) = d.snapResDem D num v := by
    intro v snap0 inSum outSum
    rw [sVal_sNorm, sVal_sSub, sVal_sAdd, sVal_sMulNat, exactDataOf_dem d mfT subT v]
    have hin : (inSum.getD v.val 0 : ℤ) = ∑ e : Fin d.m, if d.head e = v then d.snapOrig D num e else 0 := by
      dsimp only [inSum]
      rw [bucketSumList_getD _ _ v.isLt, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have he := exactDataOf_edge d mfT subT e
      have hk : ((List.range d.m).map (edgeHeadKey x)).getD e.val 0 = (d.head e).val := by
        rw [List.getD_eq_getElem _ _ (by simp [e.isLt])]
        simp only [List.getElem_map, List.getElem_range, edgeHeadKey]; exact he.2.1
      have hv0 : snap0.getD e.val 0 = snapOrigEntry (x, D, yFlow) e.val := by
        rw [List.getD_eq_getElem _ _ (by simp [snap0, e.isLt])]; simp [snap0]
      rw [hk, hv0, ← hsnap0 e]
      by_cases hhv : d.head e = v
      · rw [if_pos (congrArg Fin.val hhv), if_pos hhv]
      · rw [if_neg (fun h => hhv (Fin.ext h)), if_neg hhv]; simp
    have hout : (outSum.getD v.val 0 : ℤ) = ∑ e : Fin d.m, if d.tail e = v then d.snapOrig D num e else 0 := by
      dsimp only [outSum]
      rw [bucketSumList_getD _ _ v.isLt, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have he := exactDataOf_edge d mfT subT e
      have hk : ((List.range d.m).map (edgeTailKey x)).getD e.val 0 = (d.tail e).val := by
        rw [List.getD_eq_getElem _ _ (by simp [e.isLt])]
        simp only [List.getElem_map, List.getElem_range, edgeTailKey]; exact he.1
      have hv0 : snap0.getD e.val 0 = snapOrigEntry (x, D, yFlow) e.val := by
        rw [List.getD_eq_getElem _ _ (by simp [snap0, e.isLt])]; simp [snap0]
      rw [hk, hv0, ← hsnap0 e]
      by_cases htv : d.tail e = v
      · rw [if_pos (congrArg Fin.val htv), if_pos htv]
      · rw [if_neg (fun h => htv (Fin.ext h)), if_neg htv]; simp
    unfold ExactMCData.snapResDem sVal
    simp only [Nat.cast_zero, sub_zero, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_sub_distrib, ← hin, ← hout]; ring
  refine ⟨by simp [dyadicSnapOut, hmS], fun e => ?_⟩
  unfold dyadicSnapOut Coordinates.read
  dsimp only
  have hlt : e.val < (dyadicSnapOut (x, D, yFlow)).length := by simp [dyadicSnapOut, hmS, e.isLt]
  unfold dyadicSnapOut at hlt; dsimp only at hlt
  rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map, List.getElem_range,
    Vector.getElem_ofFn]
  unfold snapFullEntry ExactMCData.dyadicSnap
  dsimp only
  rw [hp.1, hp.2.1, hB]
  by_cases h1 : e.val < d.m
  · rw [if_pos h1, dif_pos h1, List.getD_eq_getElem _ _ (by simp [h1]), List.getElem_map, List.getElem_range]
    unfold integer; rw [Nat.cast_zero, sub_zero]
    exact hsnap0 ⟨e.val, h1⟩
  · rw [if_neg h1, dif_neg h1]
    by_cases h2 : e.val < d.m + d.n
    · rw [if_pos h2, dif_pos h2]
      have hr := hres ⟨e.val - d.m, by omega⟩
      set p := sNorm (sSub (sAdd (sMulNat (2 ^ d.roundBits) ((edDems x).getD (e.val - d.m) (0, 0)))
        ((bucketSumList d.n d.m ((List.range d.m).map (edgeTailKey x))
          ((List.range d.m).map (snapOrigEntry (x, D, yFlow)))).getD (e.val - d.m) 0, 0))
        ((bucketSumList d.n d.m ((List.range d.m).map (edgeHeadKey x))
          ((List.range d.m).map (snapOrigEntry (x, D, yFlow)))).getD (e.val - d.m) 0, 0))
      have hnorm : p.1 = 0 ∨ p.2 = 0 := by dsimp only [p, sNorm]; split_ifs <;> simp
      change sVal p = _ at hr
      unfold sVal at hr; unfold integer; omega
    · rw [if_neg h2, dif_neg h2]
      have he_lt : e.val < d.m + 2 * d.n := e.isLt
      have hr := hres ⟨e.val - (d.m + d.n), by omega⟩
      set p := sNorm (sSub (sAdd (sMulNat (2 ^ d.roundBits) ((edDems x).getD (e.val - (d.m + d.n)) (0, 0)))
        ((bucketSumList d.n d.m ((List.range d.m).map (edgeTailKey x))
          ((List.range d.m).map (snapOrigEntry (x, D, yFlow)))).getD (e.val - (d.m + d.n)) 0, 0))
        ((bucketSumList d.n d.m ((List.range d.m).map (edgeHeadKey x))
          ((List.range d.m).map (snapOrigEntry (x, D, yFlow)))).getD (e.val - (d.m + d.n)) 0, 0))
      have hnorm : p.1 = 0 ∨ p.2 = 0 := by dsimp only [p, sNorm]; split_ifs <;> simp
      change sVal p = _ at hr
      unfold sVal at hr; unfold integer; omega

/-! ## 7. `updateBoostRegion`: `O(n + m)` Monotone Primal & Clamped/Rounded Dual Update -/

abbrev UpdateIn := ExactData × (List ℕ × List (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ) × List ℕ)

private def costAccStep (z : ExactData × List ℕ) (acc : ℕ × ℕ) (e : ℕ) : ℕ × ℕ :=
  sAdd acc (sMulNat (z.2.getD e 0) (starCostEntry z.1 e))

def costStarPair (x : ExactData) (f : List ℕ) : ℕ × ℕ :=
  (List.range (edMStar x)).foldl (costAccStep (x, f)) (0, 0)

theorem costStarPair_val (d : ExactMCData) (mfT subT : ℕ) (f : List ℕ) :
    sVal (costStarPair (exactDataOf d mfT subT) f) =
      d.costStarInt (fun e => (f.getD e.val 0 : ℤ)) := by
  set x := exactDataOf d mfT subT
  have hp := exactDataOf_params d mfT subT
  have hstar_cost := starCostEntry_val d mfT subT
  unfold costStarPair ExactMCData.costStarInt
  rw [hp.2.2.2.2.2.2.2.2.2.1]
  have hfold : ∀ k (hk : k ≤ d.mStar),
      sVal ((List.range k).foldl (costAccStep (x, f)) (0, 0)) =
        ∑ i : Fin k, d.costStar ⟨i.val, by omega⟩ * (f.getD i.val 0 : ℤ) := by
    intro k; induction k with
    | zero => intro _; simp [sVal]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Fin.sum_univ_castSucc]
      dsimp only [costAccStep]
      rw [sVal_sAdd, sVal_sMulNat, ih (by omega), hstar_cost ⟨k, by omega⟩]
      simp only [Fin.val_castSucc, Fin.val_last]; ring
  exact hfold d.mStar le_rfl

def pNextEntry (z : ExactData × List (ℕ × ℕ) × ℕ × List (ℕ × ℕ)) (v : ℕ) : ℕ × ℕ :=
  let x := z.1; let PCur := z.2.1; let yD := z.2.2.1; let yPrice := z.2.2.2
  let Qp := edQp x; let vS := edN x
  let pv := sAdd (sMulNat yD (PCur.getD v (0, 0))) (sMulNat Qp (yPrice.getD v (0, 0)))
  let ps := sAdd (sMulNat yD (PCur.getD vS (0, 0))) (sMulNat Qp (yPrice.getD vS (0, 0)))
  let q := sDivPos (sSub pv ps) yD
  sClamp (Qp * edMbig x) q

def selectFlowEntry (z : (ℕ × ℕ) × (ℕ × ℕ) × List ℕ × List ℕ) (i : ℕ) : ℕ :=
  let cCand := z.1; let cCur := z.2.1; let fCand := z.2.2.1; let fCur := z.2.2.2
  if cCand.1 + cCur.2 ≤ cCur.1 + cCand.2 then fCand.getD i 0 else fCur.getD i 0

def updateBoostOut (z : UpdateIn) : List ℕ × List (ℕ × ℕ) :=
  let x := z.1; let fCur := z.2.1.1; let PCur := z.2.1.2
  let yD := z.2.2.1; let yPrice := z.2.2.2.1; let fCand := z.2.2.2.2
  let cCur := costStarPair x fCur
  let cCand := costStarPair x fCand
  let fNext := (List.range (edMStar x)).map (selectFlowEntry (cCand, cCur, fCand, fCur))
  let PNext := (List.range (edNStar x)).map (pNextEntry (x, PCur, yD, yPrice))
  (fNext, PNext)

private def costFoldWork (w : (ExactData × List ℕ) × (ℕ × ℕ)) : ℕ := 4 * edMStar w.1.1 + 3
private def pNextWork (w : ExactData × List (ℕ × ℕ) × ℕ × List (ℕ × ℕ)) : ℕ := 3 * edNStar w.1 + 4
private abbrev SelIn := ExactData × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ × List ℕ
private def selWork (w : SelIn) : ℕ := 3 * edMStar w.1 + 4
private instance : Growth costFoldWork := by unfold costFoldWork edMStar edM edN; infer_instance
private instance : Growth pNextWork := by unfold pNextWork edNStar edN; infer_instance
private instance : Growth selWork := by unfold selWork edMStar edM edN; infer_instance

private noncomputable def costFoldReg :
    VerifiedRegion (fun w : (ExactData × List ℕ) × (ℕ × ℕ) =>
      (w.1, (List.range (edMStar w.1.1)).foldl (costAccStep w.1) w.2)) :=
  verified_bounded(foldPlan (fun w : ExactData × List ℕ => edMStar w.1) costAccStep,
    costFoldWork, foldPlan_cost (fun w : ExactData × List ℕ => edMStar w.1) costAccStep)

private noncomputable def selectFlowReg :
    VerifiedRegion (fun w : SelIn => (w, (List.range (edMStar w.1)).map (fun i => selectFlowEntry w.2 i))) :=
  verified_bounded(Algorithm.fillRows (fun w : SelIn => edMStar w.1)
    (fun w i => selectFlowEntry w.2 i), selWork,
    fill_cost (fun w : SelIn => edMStar w.1) (fun w i => selectFlowEntry w.2 i))

private noncomputable def pNextReg :
    VerifiedRegion (fun w : ExactData × List (ℕ × ℕ) × ℕ × List (ℕ × ℕ) =>
      (w, (List.range (edNStar w.1)).map (pNextEntry w))) :=
  verified_bounded(Algorithm.fillRows (fun w : ExactData × List (ℕ × ℕ) × ℕ × List (ℕ × ℕ) => edNStar w.1)
    pNextEntry, pNextWork, fill_cost (fun w : ExactData × List (ℕ × ℕ) × ℕ × List (ℕ × ℕ) => edNStar w.1) pNextEntry)

noncomputable def updateBoostRegion : VerifiedRegion updateBoostOut :=
  ((verified_moving_action
      (fun z : UpdateIn => (((z.1, z.2.1.1), (0, 0)), (z.2.1.2, z.2.2.1, z.2.2.2.1, z.2.2.2.2))))
    |>.thenDo (costFoldReg.first (List (ℕ × ℕ) × ℕ × List (ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun w : ((ExactData × List ℕ) × (ℕ × ℕ)) × (List (ℕ × ℕ) × ℕ × List (ℕ × ℕ) × List ℕ) =>
        (((w.1.1.1, w.2.2.2.2), (0, 0)), (w.1.2, w.1.1.2, w.2.1, w.2.2.1, w.2.2.2.1))))
    |>.thenDo (costFoldReg.first ((ℕ × ℕ) × List ℕ × List (ℕ × ℕ) × ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : ((ExactData × List ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × List ℕ × List (ℕ × ℕ) × ℕ × List (ℕ × ℕ)) =>
        (((w.1.1.1, w.1.2, w.2.1, w.1.1.2, w.2.2.1) : SelIn), (w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2))))
    |>.thenDo (selectFlowReg.first (List (ℕ × ℕ) × ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : (SelIn × List ℕ) × (List (ℕ × ℕ) × ℕ × List (ℕ × ℕ)) =>
        ((w.1.1.1, w.2.1, w.2.2.1, w.2.2.2), w.1.2)))
    |>.thenDo (pNextReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun w : ((ExactData × List (ℕ × ℕ) × ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ)) × List ℕ =>
        (w.2, w.1.2)))).congr (fun _ => rfl)

theorem updateBoostRegion_cost (z : UpdateIn) :
    updateBoostRegion.plan.cost z ≤ 11 * edMStar z.1 + 3 * edNStar z.1 + 20 := by
  dsimp only [updateBoostRegion, costFoldReg, selectFlowReg, pNextReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((((((1 + (4 * edMStar z.1 + 3)) + 1) + (4 * edMStar z.1 + 3)) + 1) +
    (3 * edMStar z.1 + 4)) + 1) + (3 * edNStar z.1 + 4)) + 1) ≤ _; omega

/-- Rounding error bound for `pNextEntry` matching `boost_step_gap_contract`. -/
theorem pNextEntry_approx (d : ExactMCData) (mfT subT : ℕ)
    (PCur : List (ℕ × ℕ)) (P : Fin d.nStar → ℤ)
    (hP : ∀ v : Fin d.nStar, sVal (PCur.getD v.val (0, 0)) = P v)
    {yD : ℕ} (hyD : 0 < yD) (yPrice : List (ℕ × ℕ)) (price : Fin d.nStar → ℝ)
    (hpr : ∀ v : Fin d.nStar, (sVal (yPrice.getD v.val (0, 0)) : ℝ) / yD = price v)
    (v : Fin d.nStar) :
    let x := exactDataOf d mfT subT
    |d.clampPot (fun u => ((P u : ℝ) / d.Qp + price u) -
        ((P d.vStar : ℝ) / d.Qp + price d.vStar)) v -
      (sVal (pNextEntry (x, PCur, yD, yPrice) v.val) : ℝ) / d.Qp| ≤ 1 / (d.Qp : ℝ) := by
  intro x
  have hp := exactDataOf_params d mfT subT
  have hQpPos : (0 : ℝ) < d.Qp := Nat.cast_pos.mpr d.Qp_pos
  have hyDR : (0 : ℝ) < yD := Nat.cast_pos.mpr hyD
  unfold pNextEntry ExactMCData.clampPot; dsimp only
  rw [hp.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
    sVal_sClamp_of_norm _ (sDivPos_norm _ _)]
  set raw := sSub (sAdd (sMulNat yD (PCur.getD v.val (0, 0))) (sMulNat d.Qp (yPrice.getD v.val (0, 0))))
    (sAdd (sMulNat yD (PCur.getD d.n (0, 0))) (sMulNat d.Qp (yPrice.getD d.n (0, 0))))
  have hraw : (sVal raw : ℝ) / yD =
      (d.Qp : ℝ) * (((P v : ℝ) / d.Qp + price v) - ((P d.vStar : ℝ) / d.Qp + price d.vStar)) := by
    dsimp only [raw]
    rw [sVal_sSub, sVal_sAdd, sVal_sAdd, sVal_sMulNat, sVal_sMulNat, sVal_sMulNat, sVal_sMulNat,
      hP v, show d.n = d.vStar.val from rfl, hP d.vStar]
    push_cast
    rw [← hpr v, ← hpr d.vStar]
    field_simp [hyDR.ne', hQpPos.ne']
  have herr := sVal_sDivPos_err (a := raw) hyD
  rw [hraw] at herr
  set A : ℝ := ((P v : ℝ) / d.Qp + price v) - ((P d.vStar : ℝ) / d.Qp + price d.vStar)
  set q : ℝ := (sVal (sDivPos raw yD) : ℝ)
  have hclamp_div : max (-((d.Qp * d.Mbig : ℕ) : ℝ)) (min ((d.Qp * d.Mbig : ℕ) : ℝ) q) / (d.Qp : ℝ) =
      max (-(d.Mbig : ℝ)) (min (d.Mbig : ℝ) (q / d.Qp)) := by
    have hdiv_max : ∀ a b : ℝ, max a b / (d.Qp : ℝ) = max (a / d.Qp) (b / d.Qp) := fun a b => by
      rcases le_total a b with h | h
      · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hQpPos.le)]
      · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hQpPos.le)]
    have hdiv_min : ∀ a b : ℝ, min a b / (d.Qp : ℝ) = min (a / d.Qp) (b / d.Qp) := fun a b => by
      rcases le_total a b with h | h
      · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hQpPos.le)]
      · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hQpPos.le)]
    rw [Nat.cast_mul, hdiv_max, hdiv_min]
    have h1 : -((d.Qp : ℝ) * (d.Mbig : ℝ)) / (d.Qp : ℝ) = -(d.Mbig : ℝ) := by field_simp [hQpPos.ne']
    have h2 : (d.Qp : ℝ) * (d.Mbig : ℝ) / (d.Qp : ℝ) = (d.Mbig : ℝ) := by field_simp [hQpPos.ne']
    rw [h1, h2]
  rw [hclamp_div]
  have h1lip : ∀ (M a b : ℝ), |max (-M) (min M a) - max (-M) (min M b)| ≤ |a - b| := by
    intro M a b
    have h1 : ∀ u w : ℝ, |min M u - min M w| ≤ |u - w| := fun u w => by
      rcases le_total M u with hu | hu <;> rcases le_total M w with hw | hw
      · simp [min_eq_left hu, min_eq_left hw]
      · rw [min_eq_left hu, min_eq_right hw, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right hu, min_eq_left hw, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right hu, min_eq_right hw]
    have h2 : ∀ u w : ℝ, |max (-M) u - max (-M) w| ≤ |u - w| := fun u w => by
      rcases le_total (-M) u with hu | hu <;> rcases le_total (-M) w with hw | hw
      · rw [max_eq_right hu, max_eq_right hw]
      · rw [max_eq_right hu, max_eq_left hw, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left hu, max_eq_right hw, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · simp [max_eq_left hu, max_eq_left hw]
    exact (h2 _ _).trans (h1 a b)
  by_cases hv : v = d.vStar
  · subst hv
    rw [if_pos rfl]
    have hA0 : A = 0 := by dsimp only [A]; ring
    have hraw0 : sVal raw = 0 := by
      have : (sVal raw : ℝ) / yD = 0 := by rw [hraw, hA0, mul_zero]
      have : (sVal raw : ℝ) = 0 := (div_eq_zero_iff.mp this).resolve_right hyDR.ne'
      exact_mod_cast this
    have hq0 : q = 0 := by
      dsimp only [q, sDivPos]
      have hraw_eq : raw.1 = raw.2 := by unfold sVal at hraw0; omega
      rw [if_pos hraw_eq.ge, hraw_eq, Nat.sub_self, Nat.zero_div]; simp [sVal]
    rw [hq0, zero_div, min_eq_right (Nat.cast_nonneg _), max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) d.Mbig])]
    simp only [sub_self, abs_zero]; positivity
  · rw [if_neg hv]
    calc |max (-(d.Mbig : ℝ)) (min (d.Mbig : ℝ) A) -
          max (-(d.Mbig : ℝ)) (min (d.Mbig : ℝ) (q / d.Qp))|
        ≤ |A - q / d.Qp| := h1lip d.Mbig A (q / d.Qp)
      _ = |((d.Qp : ℝ) * A - q) / (d.Qp : ℝ)| := by congr 1; field_simp [hQpPos.ne']
      _ = |(d.Qp : ℝ) * A - q| / (d.Qp : ℝ) := by rw [abs_div, abs_of_pos hQpPos]
      _ ≤ 1 / (d.Qp : ℝ) := div_le_div_of_nonneg_right herr hQpPos.le

/-! ## 8. `verifyExactRegion`: `O(n + m)` Unconditional Exact Optimality Verifier -/

abbrev VerifyIn := ExactData × List ℕ × List (ℕ × ℕ)

private def prefixEntry (f : List ℕ) (i : ℕ) : ℕ := f.getD i 0
private def prefixWork (z : ExactData × List ℕ) : ℕ := 3 * edM z.1 + 4
private instance : Growth prefixWork := by unfold prefixWork edM; infer_instance

private def capOkStep (z : ExactData × List ℕ) (acc : ℕ) (e : ℕ) : ℕ :=
  if acc = 1 then
    if z.2.getD e 0 ≤ ((edEdges z.1).getD e ((0, 0), (0, 0, 0))).2.1 then 1 else 0
  else 0

private def balOkStep (z : ExactData × List ℕ × List ℕ) (acc : ℕ) (v : ℕ) : ℕ :=
  if acc = 1 then
    let dm := (edDems z.1).getD v (0, 0)
    if z.2.1.getD v 0 + dm.2 = z.2.2.getD v 0 + dm.1 then 1 else 0
  else 0

private def primalCostStep (z : ExactData × List ℕ) (acc : ℕ × ℕ) (e : ℕ) : ℕ × ℕ :=
  let er := (edEdges z.1).getD e ((0, 0), (0, 0, 0))
  sAdd acc (sMulNat (z.2.getD e 0) (er.2.2.1, er.2.2.2))

private def dualVertStep (z : ExactData × List (ℕ × ℕ)) (acc : ℕ × ℕ) (v : ℕ) : ℕ × ℕ :=
  sAdd acc (sMul (z.2.getD v (0, 0)) ((edDems z.1).getD v (0, 0)))

private def dualEdgeStep (z : ExactData × List (ℕ × ℕ)) (acc : ℕ × ℕ) (e : ℕ) : ℕ × ℕ :=
  let er := (edEdges z.1).getD e ((0, 0), (0, 0, 0))
  let Qp := edQp z.1
  let red := sSub (sAdd (sMulNat Qp (er.2.2.1, er.2.2.2)) (z.2.getD er.1.1 (0, 0)))
    (z.2.getD er.1.2 (0, 0))
  sAdd acc (sMulNat er.2.1 (sMinZero red))

def verifyExactOut (z : VerifyIn) : ExactOut :=
  let x := z.1; let fStar := z.2.1; let PStar := z.2.2
  let n := edN x; let m := edM x; let Qp := edQp x
  let fG := (List.range m).map (prefixEntry fStar)
  let hKeys := (List.range m).map (edgeHeadKey x)
  let tKeys := (List.range m).map (edgeTailKey x)
  let inSum := bucketSumList n m hKeys fG
  let outSum := bucketSumList n m tKeys fG
  let capOk := (List.range m).foldl (capOkStep (x, fG)) 1
  let balOk := (List.range n).foldl (balOkStep (x, inSum, outSum)) 1
  let pCost := (List.range m).foldl (primalCostStep (x, fG)) (0, 0)
  let dVert := (List.range n).foldl (dualVertStep (x, PStar)) (0, 0)
  let dEdge := (List.range m).foldl (dualEdgeStep (x, PStar)) (0, 0)
  let lhs := sMulNat Qp pCost
  let rhs := sAdd (sAdd dVert dEdge) (Qp, 0)
  let ok := if capOk = 1 ∧ balOk = 1 ∧ lhs.1 + rhs.2 < rhs.1 + lhs.2 then 1 else 0
  (ok, ok, fG)

private def capOkWork (w : (ExactData × List ℕ) × ℕ) : ℕ := 4 * edM w.1.1 + 3
private def balOkWork (w : (ExactData × List ℕ × List ℕ) × ℕ) : ℕ := 4 * edN w.1.1 + 3
private def pCostWork (w : (ExactData × List ℕ) × (ℕ × ℕ)) : ℕ := 4 * edM w.1.1 + 3
private def dVertWork (w : (ExactData × List (ℕ × ℕ)) × (ℕ × ℕ)) : ℕ := 4 * edN w.1.1 + 3
private def dEdgeWork (w : (ExactData × List (ℕ × ℕ)) × (ℕ × ℕ)) : ℕ := 4 * edM w.1.1 + 3

private instance : Growth capOkWork := by unfold capOkWork edM; infer_instance
private instance : Growth balOkWork := by unfold balOkWork edN; infer_instance
private instance : Growth pCostWork := by unfold pCostWork edM; infer_instance
private instance : Growth dVertWork := by unfold dVertWork edN; infer_instance
private instance : Growth dEdgeWork := by unfold dEdgeWork edM; infer_instance

private abbrev VerA := ExactData × List ℕ × List (ℕ × ℕ) × List ℕ × List ℕ

private noncomputable def verifyStageAReg :
    VerifiedRegion (fun z : VerifyIn =>
      let x := z.1; let fG := (List.range (edM x)).map (prefixEntry z.2.1)
      let inSum := bucketSumList (edN x) (edM x) ((List.range (edM x)).map (edgeHeadKey x)) fG
      let outSum := bucketSumList (edN x) (edM x) ((List.range (edM x)).map (edgeTailKey x)) fG
      ((x, fG, z.2.2, inSum, outSum) : VerA)) :=
  ((verified_moving_action (fun z : VerifyIn => ((z.1, z.2.1), z.2.2)))
    |>.thenDo ((verified_bounded(Algorithm.fillRows (fun w : ExactData × List ℕ => edM w.1)
        (fun w i => prefixEntry w.2 i), prefixWork,
        fill_cost (fun w : ExactData × List ℕ => edM w.1) (fun w i => prefixEntry w.2 i))).first (List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : ((ExactData × List ℕ) × List ℕ) × List (ℕ × ℕ) => (w.1.1.1, (w.1.2, w.2))))
    |>.thenDo ((verified_bounded(Algorithm.fillRows edM edgeHeadKey,
        edMWork, fill_cost edM edgeHeadKey)).first (List ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : (ExactData × List ℕ) × (List ℕ × List (ℕ × ℕ)) =>
        ((((edN w.1.1, edM w.1.1), (w.1.2, w.2.1)) : BSumIn), (w.1.1, w.2.2))))
    |>.thenDo (bucketSumKeepRegion.first (ExactData × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : (List ℕ × List ℕ) × (ExactData × List (ℕ × ℕ)) => (w.2.1, (w.1.1, w.2.2, w.1.2))))
    |>.thenDo ((verified_bounded(Algorithm.fillRows edM edgeTailKey,
        edMWork, fill_cost edM edgeTailKey)).first (List ℕ × List (ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun w : (ExactData × List ℕ) × (List ℕ × List (ℕ × ℕ) × List ℕ) =>
        ((((edN w.1.1, edM w.1.1), (w.1.2, w.2.1)) : BSumIn), (w.1.1, w.2.2.1, w.2.2.2))))
    |>.thenDo (bucketSumKeepRegion.first (ExactData × List (ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun w : (List ℕ × List ℕ) × (ExactData × List (ℕ × ℕ) × List ℕ) =>
        ((w.2.1, w.1.1, w.2.2.1, w.2.2.2, w.1.2) : VerA)))).congr (fun _ => rfl)

private noncomputable def capOkFoldReg :
    VerifiedRegion (fun w : (ExactData × List ℕ) × ℕ => (w.1, (List.range (edM w.1.1)).foldl (capOkStep w.1) w.2)) :=
  verified_bounded(foldPlan (fun w : ExactData × List ℕ => edM w.1) capOkStep,
    capOkWork, foldPlan_cost (fun w : ExactData × List ℕ => edM w.1) capOkStep)

private noncomputable def balOkFoldReg :
    VerifiedRegion (fun w : (ExactData × List ℕ × List ℕ) × ℕ =>
      (w.1, (List.range (edN w.1.1)).foldl (balOkStep w.1) w.2)) :=
  verified_bounded(foldPlan (fun w : ExactData × List ℕ × List ℕ => edN w.1) balOkStep,
    balOkWork, foldPlan_cost (fun w : ExactData × List ℕ × List ℕ => edN w.1) balOkStep)

private noncomputable def pCostFoldReg :
    VerifiedRegion (fun w : (ExactData × List ℕ) × (ℕ × ℕ) =>
      (w.1, (List.range (edM w.1.1)).foldl (primalCostStep w.1) w.2)) :=
  verified_bounded(foldPlan (fun w : ExactData × List ℕ => edM w.1) primalCostStep,
    pCostWork, foldPlan_cost (fun w : ExactData × List ℕ => edM w.1) primalCostStep)

private noncomputable def dVertFoldReg :
    VerifiedRegion (fun w : (ExactData × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      (w.1, (List.range (edN w.1.1)).foldl (dualVertStep w.1) w.2)) :=
  verified_bounded(foldPlan (fun w : ExactData × List (ℕ × ℕ) => edN w.1) dualVertStep,
    dVertWork, foldPlan_cost (fun w : ExactData × List (ℕ × ℕ) => edN w.1) dualVertStep)

private noncomputable def dEdgeFoldReg :
    VerifiedRegion (fun w : (ExactData × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      (w.1, (List.range (edM w.1.1)).foldl (dualEdgeStep w.1) w.2)) :=
  verified_bounded(foldPlan (fun w : ExactData × List (ℕ × ℕ) => edM w.1) dualEdgeStep,
    dEdgeWork, foldPlan_cost (fun w : ExactData × List (ℕ × ℕ) => edM w.1) dualEdgeStep)

private noncomputable def verifyStageBReg :
    VerifiedRegion (fun a : VerA =>
      let x := a.1; let fG := a.2.1; let PStar := a.2.2.1; let inSum := a.2.2.2.1; let outSum := a.2.2.2.2
      let Qp := edQp x
      let capOk := (List.range (edM x)).foldl (capOkStep (x, fG)) 1
      let balOk := (List.range (edN x)).foldl (balOkStep (x, inSum, outSum)) 1
      let pCost := (List.range (edM x)).foldl (primalCostStep (x, fG)) (0, 0)
      let dVert := (List.range (edN x)).foldl (dualVertStep (x, PStar)) (0, 0)
      let dEdge := (List.range (edM x)).foldl (dualEdgeStep (x, PStar)) (0, 0)
      let lhs := sMulNat Qp pCost
      let rhs := sAdd (sAdd dVert dEdge) (Qp, 0)
      let ok := if capOk = 1 ∧ balOk = 1 ∧ lhs.1 + rhs.2 < rhs.1 + lhs.2 then 1 else 0
      ((ok, ok, fG) : ExactOut)) :=
  ((verified_moving_action
      (fun a : VerA => (((a.1, a.2.1), 1), (a.2.2.1, a.2.2.2.1, a.2.2.2.2))))
    |>.thenDo (capOkFoldReg.first (List (ℕ × ℕ) × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun w : ((ExactData × List ℕ) × ℕ) × (List (ℕ × ℕ) × List ℕ × List ℕ) =>
        (((w.1.1.1, w.2.2.1, w.2.2.2), 1), (w.1.1.2, w.2.1, w.1.2))))
    |>.thenDo (balOkFoldReg.first (List ℕ × List (ℕ × ℕ) × ℕ))
    |>.thenDo (verified_moving_action
      (fun w : ((ExactData × List ℕ × List ℕ) × ℕ) × (List ℕ × List (ℕ × ℕ) × ℕ) =>
        (((w.1.1.1, w.2.1), (0, 0)), (w.2.2.1, w.2.2.2, w.1.2))))
    |>.thenDo (pCostFoldReg.first (List (ℕ × ℕ) × ℕ × ℕ))
    |>.thenDo (verified_moving_action
      (fun w : ((ExactData × List ℕ) × (ℕ × ℕ)) × (List (ℕ × ℕ) × ℕ × ℕ) =>
        (((w.1.1.1, w.2.1), (0, 0)), (w.1.1.2, w.1.2, w.2.2.1, w.2.2.2))))
    |>.thenDo (dVertFoldReg.first (List ℕ × (ℕ × ℕ) × ℕ × ℕ))
    |>.thenDo (verified_moving_action
      (fun w : ((ExactData × List (ℕ × ℕ)) × (ℕ × ℕ)) × (List ℕ × (ℕ × ℕ) × ℕ × ℕ) =>
        (((w.1.1.1, w.1.1.2), (0, 0)), (w.2.1, w.2.2.1, w.1.2, w.2.2.2.1, w.2.2.2.2))))
    |>.thenDo (dEdgeFoldReg.first (List ℕ × (ℕ × ℕ) × (ℕ × ℕ) × ℕ × ℕ))
    |>.thenDo (verified_moving_action
      (fun w : ((ExactData × List (ℕ × ℕ)) × (ℕ × ℕ)) × (List ℕ × (ℕ × ℕ) × (ℕ × ℕ) × ℕ × ℕ) =>
        let Qp := edQp w.1.1.1; let fG := w.2.1; let pCost := w.2.2.1
        let dVert := w.2.2.2.1; let dEdge := w.1.2
        let capOk := w.2.2.2.2.1; let balOk := w.2.2.2.2.2
        let lhs := sMulNat Qp pCost
        let rhs := sAdd (sAdd dVert dEdge) (Qp, 0)
        let ok := if capOk = 1 ∧ balOk = 1 ∧ lhs.1 + rhs.2 < rhs.1 + lhs.2 then 1 else 0
        ((ok, ok, fG) : ExactOut)))).congr (fun _ => rfl)

noncomputable def verifyExactRegion : VerifiedRegion verifyExactOut :=
  (verifyStageAReg.thenDo verifyStageBReg).congr (fun _ => rfl)

theorem verifyExactRegion_cost (z : VerifyIn) :
    verifyExactRegion.plan.cost z ≤ 20 * edN z.1 + 27 * edM z.1 + 65 := by
  dsimp only [verifyExactRegion, verifyStageAReg, verifyStageBReg,
    capOkFoldReg, balOkFoldReg, pCostFoldReg, dVertFoldReg, dEdgeFoldReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hb1 := bucketSumKeepRegion_cost
    ((edN z.1, edM z.1), ((List.range (edM z.1)).map (edgeHeadKey z.1),
      (List.range (edM z.1)).map (fun i => prefixEntry z.2.1 i)))
  have hb2 := bucketSumKeepRegion_cost
    ((edN z.1, edM z.1), ((List.range (edM z.1)).map (edgeTailKey z.1),
      (List.range (edM z.1)).map (fun i => prefixEntry z.2.1 i)))
  dsimp only at hb1 hb2
  change ((((((((((1 + (3 * edM z.1 + 4)) + 1) + (3 * edM z.1 + 4)) + 1) +
      bucketSumKeepRegion.plan.cost _) + 1) + (3 * edM z.1 + 4)) + 1) +
      bucketSumKeepRegion.plan.cost _) + 1) +
    ((((((((((1 + (4 * edM z.1 + 3)) + 1) + (4 * edN z.1 + 3)) + 1) +
      (4 * edM z.1 + 3)) + 1) + (4 * edN z.1 + 3)) + 1) + (4 * edM z.1 + 3)) + 1) ≤ _
  omega

/-- Unconditional exact soundness AND completeness of `verifyExactOut`. -/
theorem verifyExactOut_iff (d : ExactMCData) (mfT subT : ℕ)
    (fStar : List ℕ) (PStar : List (ℕ × ℕ)) :
    let x := exactDataOf d mfT subT
    let fG : Fin d.m → ℕ := fun e => fStar.getD e.val 0
    let pG : Fin d.n → ℝ := fun v => (sVal (PStar.getD v.val (0, 0)) : ℝ) / d.Qp
    let out := verifyExactOut (x, fStar, PStar)
    ((out.1 = 1 ↔ d.Feasible fG ∧ (d.flowCost (fun e => (fG e : ℤ)) : ℝ) < d.dualObj pG + 1) ∧
     (out.1 = 1 → out = (1, 1, List.ofFn fG) ∧ d.Feasible fG ∧
       ∀ g : Fin d.m → ℕ, d.Feasible g →
         d.flowCost (fun e => (fG e : ℤ)) ≤ d.flowCost (fun e => (g e : ℤ)))) := by
  intro x fG pG out
  have hp := exactDataOf_params d mfT subT
  have hQpPos : (0 : ℝ) < d.Qp := Nat.cast_pos.mpr d.Qp_pos
  set fList := (List.range d.m).map (prefixEntry fStar)
  have hfList_eq : fList = List.ofFn fG := by
    apply List.ext_getElem (by simp [fList])
    intro i hi1 hi2; simp [fList, prefixEntry, fG]
  have hfList_getD : ∀ e : Fin d.m, fList.getD e.val 0 = fG e := fun e => by
    rw [List.getD_eq_getElem _ _ (by simp [fList, e.isLt])]; simp [fList, prefixEntry, fG]
  have hcap : (List.range d.m).foldl (capOkStep (x, fList)) 1 = 1 ↔ ∀ e : Fin d.m, fG e ≤ d.cap e := by
    have haux : ∀ k (hk : k ≤ d.m),
        (List.range k).foldl (capOkStep (x, fList)) 1 = 1 ↔
          ∀ i : Fin k, fG ⟨i.val, by omega⟩ ≤ d.cap ⟨i.val, by omega⟩ := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [capOkStep]
        have he := exactDataOf_edge d mfT subT ⟨k, by omega⟩
        rw [hfList_getD ⟨k, by omega⟩, he.2.2.1]
        constructor
        · intro h1 i
          split_ifs at h1 with ha hb
          · by_cases hik : i.val < k
            · exact (ih (by omega)).mp ha ⟨i.val, hik⟩
            · have : i.val = k := by omega
              simpa [this] using hb
        · intro hall
          rw [if_pos ((ih (by omega)).mpr fun i => hall ⟨i.val, by omega⟩),
              if_pos (hall ⟨k, by omega⟩)]
    exact haux d.m le_rfl
  set inSum := bucketSumList d.n d.m ((List.range d.m).map (edgeHeadKey x)) fList
  set outSum := bucketSumList d.n d.m ((List.range d.m).map (edgeTailKey x)) fList
  have hnet : ∀ v : Fin d.n, (inSum.getD v.val 0 : ℤ) - (outSum.getD v.val 0 : ℤ) =
      d.netIn (fun e => (fG e : ℤ)) v := by
    intro v
    have hin : (inSum.getD v.val 0 : ℤ) = ∑ e : Fin d.m, if d.head e = v then (fG e : ℤ) else 0 := by
      dsimp only [inSum]
      rw [bucketSumList_getD _ _ v.isLt, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have he := exactDataOf_edge d mfT subT e
      have hk : ((List.range d.m).map (edgeHeadKey x)).getD e.val 0 = (d.head e).val := by
        rw [List.getD_eq_getElem _ _ (by simp [e.isLt])]
        simp only [List.getElem_map, List.getElem_range, edgeHeadKey]; exact he.2.1
      rw [hk, hfList_getD e]
      by_cases hhv : d.head e = v
      · rw [if_pos (congrArg Fin.val hhv), if_pos hhv]
      · rw [if_neg (fun h => hhv (Fin.ext h)), if_neg hhv]; simp
    have hout : (outSum.getD v.val 0 : ℤ) = ∑ e : Fin d.m, if d.tail e = v then (fG e : ℤ) else 0 := by
      dsimp only [outSum]
      rw [bucketSumList_getD _ _ v.isLt, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have he := exactDataOf_edge d mfT subT e
      have hk : ((List.range d.m).map (edgeTailKey x)).getD e.val 0 = (d.tail e).val := by
        rw [List.getD_eq_getElem _ _ (by simp [e.isLt])]
        simp only [List.getElem_map, List.getElem_range, edgeTailKey]; exact he.1
      rw [hk, hfList_getD e]
      by_cases htv : d.tail e = v
      · rw [if_pos (congrArg Fin.val htv), if_pos htv]
      · rw [if_neg (fun h => htv (Fin.ext h)), if_neg htv]; simp
    rw [hin, hout, ← Finset.sum_sub_distrib]; rfl
  have hbal : (List.range d.n).foldl (balOkStep (x, inSum, outSum)) 1 = 1 ↔
      ∀ v : Fin d.n, d.netIn (fun e => (fG e : ℤ)) v = d.dem v := by
    have haux : ∀ k (hk : k ≤ d.n),
        (List.range k).foldl (balOkStep (x, inSum, outSum)) 1 = 1 ↔
          ∀ v : Fin k, d.netIn (fun e => (fG e : ℤ)) ⟨v.val, by omega⟩ = d.dem ⟨v.val, by omega⟩ := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [balOkStep]
        have hdm := exactDataOf_dem d mfT subT ⟨k, by omega⟩
        have hnv := hnet ⟨k, by omega⟩
        have heq_iff : inSum.getD k 0 + ((edDems x).getD k (0, 0)).2 =
            outSum.getD k 0 + ((edDems x).getD k (0, 0)).1 ↔
            d.netIn (fun e => (fG e : ℤ)) ⟨k, by omega⟩ = d.dem ⟨k, by omega⟩ := by
          unfold sVal at hdm; dsimp only [x] at hdm hnv ⊢; omega
        constructor
        · intro h1 v
          split_ifs at h1 with ha hb
          · by_cases hvk : v.val < k
            · exact (ih (by omega)).mp ha ⟨v.val, hvk⟩
            · have : v.val = k := by omega
              simpa [this] using heq_iff.mp hb
        · intro hall
          rw [if_pos ((ih (by omega)).mpr fun v => hall ⟨v.val, by omega⟩),
              if_pos (heq_iff.mpr (hall ⟨k, by omega⟩))]
    exact haux d.n le_rfl
  have hpCost : sVal ((List.range d.m).foldl (primalCostStep (x, fList)) (0, 0)) =
      d.flowCost (fun e => (fG e : ℤ)) := by
    have haux : ∀ k (hk : k ≤ d.m),
        sVal ((List.range k).foldl (primalCostStep (x, fList)) (0, 0)) =
          ∑ e : Fin k, d.cost ⟨e.val, by omega⟩ * (fG ⟨e.val, by omega⟩ : ℤ) := by
      intro k; induction k with
      | zero => intro _; simp [sVal]
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Fin.sum_univ_castSucc]
        dsimp only [primalCostStep]
        have he := exactDataOf_edge d mfT subT ⟨k, by omega⟩
        rw [sVal_sAdd, sVal_sMulNat, ih (by omega), hfList_getD ⟨k, by omega⟩, he.2.2.2]
        simp only [Fin.val_castSucc, Fin.val_last]; ring
    exact haux d.m le_rfl
  have hdVert : sVal ((List.range d.n).foldl (dualVertStep (x, PStar)) (0, 0)) =
      ∑ v : Fin d.n, sVal (PStar.getD v.val (0, 0)) * d.dem v := by
    have haux : ∀ k (hk : k ≤ d.n),
        sVal ((List.range k).foldl (dualVertStep (x, PStar)) (0, 0)) =
          ∑ v : Fin k, sVal (PStar.getD v.val (0, 0)) * d.dem ⟨v.val, by omega⟩ := by
      intro k; induction k with
      | zero => intro _; simp [sVal]
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Fin.sum_univ_castSucc]
        dsimp only [dualVertStep]
        rw [sVal_sAdd, sVal_sMul, ih (by omega), exactDataOf_dem d mfT subT ⟨k, by omega⟩]
        rfl
    exact haux d.n le_rfl
  have hdEdge : sVal ((List.range d.m).foldl (dualEdgeStep (x, PStar)) (0, 0)) =
      ∑ e : Fin d.m, (d.cap e : ℤ) *
        min 0 ((d.Qp : ℤ) * d.cost e + sVal (PStar.getD (d.tail e).val (0, 0)) -
          sVal (PStar.getD (d.head e).val (0, 0))) := by
    have haux : ∀ k (hk : k ≤ d.m),
        sVal ((List.range k).foldl (dualEdgeStep (x, PStar)) (0, 0)) =
          ∑ e : Fin k, (d.cap ⟨e.val, by omega⟩ : ℤ) *
            min 0 ((d.Qp : ℤ) * d.cost ⟨e.val, by omega⟩ +
              sVal (PStar.getD (d.tail ⟨e.val, by omega⟩).val (0, 0)) -
              sVal (PStar.getD (d.head ⟨e.val, by omega⟩).val (0, 0))) := by
      intro k; induction k with
      | zero => intro _; simp [sVal]
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Fin.sum_univ_castSucc]
        dsimp only [dualEdgeStep]
        have he := exactDataOf_edge d mfT subT ⟨k, by omega⟩
        rw [sVal_sAdd, sVal_sMulNat, sVal_sMinZero, sVal_sSub, sVal_sAdd, sVal_sMulNat,
          ih (by omega), hp.2.2.2.2.2.2.2.2.2.2.2.2.1, he.1, he.2.1, he.2.2.1, he.2.2.2]
        rfl
    exact haux d.m le_rfl
  have hdual_eq : (d.Qp : ℝ) * d.dualObj pG =
      (sVal ((List.range d.n).foldl (dualVertStep (x, PStar)) (0, 0)) : ℝ) +
      (sVal ((List.range d.m).foldl (dualEdgeStep (x, PStar)) (0, 0)) : ℝ) := by
    rw [hdVert, hdEdge]
    unfold ExactMCData.dualObj
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Int.cast_sum, Int.cast_sum]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => by
        dsimp only [pG]; push_cast; field_simp [hQpPos.ne']
    · refine Finset.sum_congr rfl fun e _ => by
        dsimp only [pG]; push_cast
        rw [← mul_assoc, mul_comm (d.Qp : ℝ) (d.cap e : ℝ), mul_assoc,
          mul_min_of_nonneg _ _ hQpPos.le, mul_zero]
        congr 2; field_simp [hQpPos.ne']
  set lhs := sMulNat d.Qp ((List.range d.m).foldl (primalCostStep (x, fList)) (0, 0))
  set rhs := sAdd (sAdd ((List.range d.n).foldl (dualVertStep (x, PStar)) (0, 0))
    ((List.range d.m).foldl (dualEdgeStep (x, PStar)) (0, 0))) (d.Qp, 0)
  have hgap_iff : lhs.1 + rhs.2 < rhs.1 + lhs.2 ↔
      (d.flowCost (fun e => (fG e : ℤ)) : ℝ) < d.dualObj pG + 1 := by
    have h1 : lhs.1 + rhs.2 < rhs.1 + lhs.2 ↔ sVal lhs < sVal rhs := by unfold sVal; omega
    rw [h1]
    have hlhs : (sVal lhs : ℝ) = (d.Qp : ℝ) * (d.flowCost (fun e => (fG e : ℤ)) : ℝ) := by
      dsimp only [lhs]; rw [sVal_sMulNat, hpCost]; push_cast; rfl
    have hrhs : (sVal rhs : ℝ) = (d.Qp : ℝ) * (d.dualObj pG + 1) := by
      dsimp only [rhs]; rw [sVal_sAdd, sVal_sAdd]
      have hQpPair : sVal (d.Qp, 0) = (d.Qp : ℤ) := by unfold sVal; omega
      rw [hQpPair]; push_cast; linarith [hdual_eq]
    constructor
    · intro hlt
      have hR : (sVal lhs : ℝ) < (sVal rhs : ℝ) := Int.cast_lt.mpr hlt
      rw [hlhs, hrhs] at hR
      exact lt_of_mul_lt_mul_left hR hQpPos.le
    · intro hlt
      have hR : (sVal lhs : ℝ) < (sVal rhs : ℝ) := by
        rw [hlhs, hrhs]; exact mul_lt_mul_of_pos_left hlt hQpPos
      exact Int.cast_lt.mp hR
  have hout_eq : out =
      let ok := if (List.range d.m).foldl (capOkStep (x, fList)) 1 = 1 ∧
         (List.range d.n).foldl (balOkStep (x, inSum, outSum)) 1 = 1 ∧
         lhs.1 + rhs.2 < rhs.1 + lhs.2 then 1 else 0
      (ok, ok, fList) := by
    unfold out verifyExactOut; dsimp only
    rw [hp.1, hp.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hiff : out.1 = 1 ↔ d.Feasible fG ∧ (d.flowCost (fun e => (fG e : ℤ)) : ℝ) < d.dualObj pG + 1 := by
    rw [hout_eq]; dsimp only
    split_ifs with hcond
    · simp only [true_iff]
      exact ⟨⟨hcap.mp hcond.1, hbal.mp hcond.2.1⟩, hgap_iff.mp hcond.2.2⟩
    · simp only [zero_ne_one, false_iff]
      rintro ⟨⟨hc, hb⟩, hg⟩
      exact hcond ⟨hcap.mpr hc, hbal.mpr hb, hgap_iff.mpr hg⟩
  refine ⟨hiff, fun h1 => ?_⟩
  obtain ⟨hfeas, hgap⟩ := hiff.mp h1
  refine ⟨?_, hfeas, d.optimal_of_dual_gap_lt_one hfeas pG hgap⟩
  rw [hout_eq]; dsimp only
  rw [if_pos ⟨hcap.mpr hfeas.1, hbal.mpr hfeas.2, hgap_iff.mpr hgap⟩, hfList_eq]

end Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost
