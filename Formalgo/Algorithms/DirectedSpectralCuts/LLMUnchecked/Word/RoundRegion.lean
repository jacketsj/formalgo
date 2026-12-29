import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.RoundMath
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DualCertRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SweepRegion
import BlockFlow.Word.Applications.Multi.Pipeline
import MachineKit.MovingRegion

set_option linter.all false

/-!
# Compiled Word-RAM Theorem 8.4 (`ROUND`) & `TSpectralRound` (`RoundRegion.lean`)

Compiles the near-linear spectral rounding algorithm of `RoundMath.lean` (`THEORY.md` §3.2,
Theorem 8.4) into verified small-word `MachineKit` regions:

1. **`natIntSqrtRegion`**: exact integer square root `Nat.sqrt` in `O(log x + 1)` word-RAM steps.
2. **`roundComputeNormKeepRegion`**: exact `qNum = ⌊√(1024 · normDen)⌋`,
   `qDen = ⌊√(1024 · normNum)⌋ + 1` normalization (`3/4 ≤ ‖f̃‖_π² ≤ 1`) in
   `O((n + 1)(k + 1) + log R)` steps.
3. **`roundCoreRegion (a : ℕ)`**: reusable compiled rounding core taking flat in-memory
   `RoundCoreFlat × List ℕ → Output` in `O((n + m + 1)(k + 1) · (log R)^d)` word-RAM steps
   with Monte Carlo failure probability `≤ 1 / I.R ^ a`.
4. **`solvesNearLinearMC_of_region`**: general Monte Carlo near-linear word-RAM compilation
   theorem (shared by `TSpectralRound` and `TDirectedSpectralCut`).
5. **`tSpectralRound (a : ℕ) : TSpectralRound a`**: complete public word-RAM proof of
   Theorem 8.4 (`ROUND`).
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

/-! ## 0. Primitive IR Helpers -/

private def rMax (a b : ℕ) : ℕ := if a ≤ b then b else a
private def rMin (a b : ℕ) : ℕ := if a ≤ b then a else b

private theorem rMax_eq (a b : ℕ) : rMax a b = max a b := by unfold rMax; split_ifs <;> omega
private theorem rMin_eq (a b : ℕ) : rMin a b = min a b := by unfold rMin; split_ifs <;> omega

private theorem log2_le_poly {C d R : ℕ} (x : ℕ) (hx : x ≤ C * R ^ d) :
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

/-! ## 1. Exact Integer Square Root (`natIntSqrtRegion`) -/

private abbrev SqrtState := ℕ × ℕ × ℕ × ℕ
private def sqrtRem (s : SqrtState) : ℕ := s.1
private def sqrtFlag (_s : SqrtState) : ℕ := 0

private def sqrtStep (s : SqrtState) : SqrtState :=
  let rem := s.1; let lo := s.2.1; let hi := s.2.2.1; let target := s.2.2.2
  let mid := (lo + hi) / 2
  if mid * mid ≤ target then (rem - 1, mid, hi, target)
  else (rem - 1, lo, mid, target)

private noncomputable def sqrtStepReg : VerifiedRegion sqrtStep :=
  verified_action(sqrtStep)

private noncomputable def sqrtProbe : CheckedProbe (Countdown.more sqrtRem sqrtFlag) :=
  compile_checked_probe(Countdown.more sqrtRem sqrtFlag)

private def sqrtBound : IterationBound (Kernel.call sqrtStep sqrtStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1 ∧ SizeOK (m + k) s.2.1 ∧ SizeOK (m + k) s.2.2.1 ∧
      SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h1; omega
    exact ⟨hm, h1.widen (by omega), h21.widen (by omega), h221.widen (by omega), h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, hlo, hhi, ht⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hlov := SizeOK.nat_iff.mp hlo
    have hhiv := SizeOK.nat_iff.mp hhi
    unfold sqrtStep; dsimp only
    split_ifs <;> dsimp only <;>
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), ht⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hr, hlo, hhi, ht⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
      SizeOK.pair_iff.mpr ⟨hlo.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hhi.widen (by omega), ht.widen (by omega)⟩⟩⟩

private instance : Growth sqrtRem := by unfold sqrtRem; infer_instance

private noncomputable def sqrtLoopReg :
    VerifiedRegion (Countdown.output sqrtRem sqrtFlag sqrtStep) :=
  VerifiedRegion.countdown sqrtRem sqrtFlag sqrtStep sqrtStepReg sqrtProbe
    (fun s _ => by unfold sqrtRem sqrtStep; dsimp only; split_ifs <;> rfl) sqrtBound

private theorem sqrtLoop_eq (x : ℕ) :
    (Countdown.output sqrtRem sqrtFlag sqrtStep (Nat.clog 2 (x + 1) + 2, 0, x + 1, x)).2.1 =
      Nat.sqrt x := by
  have hinv : ∀ (rem lo hi : ℕ),
      lo < hi → lo * lo ≤ x → x < hi * hi → hi - lo ≤ 2 ^ rem →
      (Countdown.run sqrtFlag sqrtStep rem (rem, lo, hi, x)).2.1 = Nat.sqrt x := by
    intro rem
    induction rem with
    | zero =>
      intro lo hi hlt hlo hhi hdiff
      simp only [Countdown.run, pow_zero] at hdiff ⊢
      have heq : hi = lo + 1 := by omega
      rw [heq] at hhi
      apply le_antisymm
      · by_contra hlt'
        have hge : Nat.sqrt x + 1 ≤ lo := by omega
        have h1 : (Nat.sqrt x + 1) * (Nat.sqrt x + 1) ≤ lo * lo := Nat.mul_le_mul hge hge
        have h2 : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := Nat.lt_succ_sqrt x
        omega
      · by_contra hlt'
        have hge : lo + 1 ≤ Nat.sqrt x := by omega
        have h1 : (lo + 1) * (lo + 1) ≤ Nat.sqrt x * Nat.sqrt x := Nat.mul_le_mul hge hge
        have h2 : Nat.sqrt x * Nat.sqrt x ≤ x := Nat.sqrt_le x
        omega
    | succ rem ih =>
      intro lo hi hlt hlo hhi hdiff
      simp only [Countdown.run, sqrtFlag, ↓reduceIte, sqrtStep]
      set mid := (lo + hi) / 2
      have hpow : 2 ^ (rem + 1) = 2 * 2 ^ rem := by rw [pow_succ, Nat.mul_comm]
      by_cases hle : mid * mid ≤ x
      · rw [if_pos hle]
        by_cases h1 : lo + 1 = hi
        · have hmid : mid = lo := by dsimp only [mid]; omega
          rw [hmid]
          exact ih lo hi hlt hlo hhi (by have : 1 ≤ 2 ^ rem := Nat.one_le_pow _ _ (by decide); omega)
        · exact ih mid hi (by dsimp only [mid]; omega) hle hhi (by dsimp only [mid]; omega)
      · rw [if_neg hle]
        exact ih lo mid (by
          by_cases h1 : lo + 1 = hi
          · have hmid : mid = lo := by dsimp only [mid]; omega
            rw [hmid] at hle; exact absurd hlo hle
          · dsimp only [mid]; omega) hlo (by omega) (by dsimp only [mid]; omega)
  apply hinv (Nat.clog 2 (x + 1) + 2) 0 (x + 1) (by omega) (by omega) (by nlinarith)
  have h1 : x + 1 ≤ 2 ^ Nat.clog 2 (x + 1) := Nat.le_pow_clog (by decide) (x + 1)
  have h2 : 2 ^ Nat.clog 2 (x + 1) ≤ 2 ^ (Nat.clog 2 (x + 1) + 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Exact compiled `O(log(x + 1) + 1)` region computing `Nat.sqrt`. -/
noncomputable def natIntSqrtRegion : VerifiedRegion Nat.sqrt :=
  ((verified_action(fun x : ℕ => (x + 1, x)))
    |>.thenDo (ceilLogRegion.first ℕ)
    |>.thenDo (verified_action(fun z : ℕ × ℕ => ((z.1 + 2, 0, z.2 + 1, z.2) : SqrtState)))
    |>.thenDo sqrtLoopReg
    |>.thenDo (verified_action(fun s : SqrtState => s.2.1))).congr sqrtLoop_eq

theorem natIntSqrtRegion_cost (x : ℕ) :
    natIntSqrtRegion.plan.cost x ≤ 5 * (x + 1).log2 + 25 := by
  have hcl : ceilLogRegion.plan.cost (x + 1) = 2 * (x + 1).log2 + 6 := rfl
  have hlp : sqrtLoopReg.plan.cost (Nat.clog 2 (x + 1) + 2, 0, x + 1, x) ≤
      3 * (Nat.clog 2 (x + 1) + 2) + 1 :=
    countdown_charge_le_const_one sqrtFlag sqrtStep (Nat.clog 2 (x + 1) + 2)
      (Nat.clog 2 (x + 1) + 2, 0, x + 1, x)
  have hclog : Nat.clog 2 (x + 1) ≤ (x + 1).log2 + 1 := by
    rw [Nat.log2_eq_log_two]
    have h1 : x + 1 ≤ 2 ^ (Nat.log 2 (x + 1) + 1) :=
      le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x + 1))
    exact Nat.clog_le_of_le_pow h1
  dsimp only [natIntSqrtRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change (((1 + ceilLogRegion.plan.cost (x + 1)) + 1) +
    sqrtLoopReg.plan.cost (Nat.clog 2 (x + 1) + 2, 0, x + 1, x)) + 1 ≤ _
  rw [hcl]; omega

/-! ## 2. Compiled Normalization Region (`roundComputeNormKeepRegion`) -/

private def piTotStep (x : RoundCoreFlat) (acc v : ℕ) : ℕ :=
  acc + x.2.2.2.1.getD v 0

private def piTotWork (z : RoundCoreFlat × ℕ) : ℕ := 4 * z.1.1.1.1 + 3
private instance : Growth piTotWork := by unfold piTotWork; infer_instance

private noncomputable def piTotFoldReg :
    VerifiedRegion (fun z : RoundCoreFlat × ℕ =>
      (z.1, (List.range z.1.1.1.1).foldl (piTotStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun x : RoundCoreFlat => x.1.1.1) piTotStep,
    piTotWork, foldPlan_cost (fun x : RoundCoreFlat => x.1.1.1) piTotStep)

private def eMaxStep (x : RoundCoreFlat) (acc idx : ℕ) : ℕ :=
  rMax acc (rMax (x.2.2.2.2.2.2.1.getD idx 0) (x.2.2.2.2.2.2.2.getD idx 0))

private def eMaxWork (z : RoundCoreFlat × ℕ) : ℕ := 4 * (z.1.1.1.1 * z.1.1.1.2.2.2.1) + 3
private instance : Growth eMaxWork := by unfold eMaxWork; infer_instance

private noncomputable def eMaxFoldReg :
    VerifiedRegion (fun z : RoundCoreFlat × ℕ =>
      (z.1, (List.range (z.1.1.1.1 * z.1.1.1.2.2.2.1)).foldl (eMaxStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun x : RoundCoreFlat => x.1.1.1 * x.1.1.2.2.2.1) eMaxStep,
    eMaxWork, foldPlan_cost (fun x : RoundCoreFlat => x.1.1.1 * x.1.1.2.2.2.1) eMaxStep)

private theorem eMaxFold_eq (x : RoundCoreFlat) :
    (List.range (x.1.1.1 * x.1.1.2.2.2.1)).foldl (eMaxStep x) 0 =
      (List.range (x.1.1.1 * x.1.1.2.2.2.1)).foldl (fun acc idx =>
        max acc (max (x.2.2.2.2.2.2.1.getD idx 0) (x.2.2.2.2.2.2.2.getD idx 0))) 0 := by
  exact congrArg (fun f => (List.range (x.1.1.1 * x.1.1.2.2.2.1)).foldl f 0)
    (funext fun acc => funext fun idx => by unfold eMaxStep; rw [rMax_eq, rMax_eq])

/-- State for single-pass `O(n * k)` computation of `vSqNum`:
`((rem, v, j, acc, k, cap), (ePos, eNeg, out))`. -/
private abbrev VSqState := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
private def vSqRem (s : VSqState) : ℕ := s.1.1
private def vSqFlag (_s : VSqState) : ℕ := 0

private def vSqStep (s : VSqState) : VSqState :=
  let rem := s.1.1; let v := s.1.2.1; let j := s.1.2.2.1; let acc := s.1.2.2.2.1
  let k := s.1.2.2.2.2.1; let cap := s.1.2.2.2.2.2
  let ePos := s.2.1; let eNeg := s.2.2.1; let out := s.2.2.2
  let idx := v * k + j
  let a := ePos.getD idx 0; let b := eNeg.getD idx 0
  let d := if a ≤ b then b - a else a - b
  let acc' := rMin (acc + d * d) cap
  if j + 1 < k then
    ((rem - 1, v, j + 1, acc', k, cap), (ePos, eNeg, out))
  else
    ((rem - 1, v + 1, 0, 0, k, cap), (ePos, eNeg, out.set v acc'))

private noncomputable def vSqStepReg : VerifiedRegion vSqStep := verified_action(vSqStep)
private noncomputable def vSqProbe : CheckedProbe (Countdown.more vSqRem vSqFlag) :=
  compile_checked_probe(Countdown.more vSqRem vSqFlag)

private def vSqBound : IterationBound (Kernel.call vSqStep vSqStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧ SizeOK (m + t) s.1.2.2.1 ∧
      SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h122221, h122222⟩ := SizeOK.pair_iff.mp h12222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h1221.widen (by omega),
      h12221, h122221, h122222, h21, h221, h222⟩
  step := by
    intro m t s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, hv, hj, hacc, hk, hcap, hep, hen, hout⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hvv := SizeOK.nat_iff.mp hv
    have hjv := SizeOK.nat_iff.mp hj
    have hcapv := SizeOK.nat_iff.mp hcap
    have hmin_lt : ∀ u, rMin u s.1.2.2.2.2.2 < m := fun u => by
      rw [rMin_eq]; exact lt_of_le_of_lt (min_le_right _ _) hcapv
    unfold vSqStep; dsimp only
    split_ifs <;> dsimp only <;>
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by first | exact hmin_lt _ | omega),
        hk, hcap, hep, hen,
        by first | exact hout | exact SizeOK.rowSet hout (SizeOK.nat_iff.mpr (hmin_lt _))⟩
  fits := by
    intro m t s _ hst
    obtain ⟨_, hr, hv, hj, hacc, hk, hcap, hep, hen, hout⟩ := hst
    change SizeOK (m + 2 * t) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hj.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hacc.widen (by omega),
           SizeOK.pair_iff.mpr ⟨hk.widen (by omega), hcap.widen (by omega)⟩⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hep.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hen.widen (by omega), hout.widen (by omega)⟩⟩⟩

private instance : Growth vSqRem := by unfold vSqRem; infer_instance

private noncomputable def vSqLoopReg :
    VerifiedRegion (Countdown.output vSqRem vSqFlag vSqStep) :=
  VerifiedRegion.countdown vSqRem vSqFlag vSqStep vSqStepReg vSqProbe
    (fun s _ => by unfold vSqRem vSqStep; dsimp only; split_ifs <;> rfl) vSqBound

private theorem vSqLoop_eq (n k eMax : ℕ) (ePos eNeg : List ℕ)
    (heMax : ∀ idx < n * k, ePos.getD idx 0 ≤ eMax ∧ eNeg.getD idx 0 ≤ eMax) :
    let cap := k * eMax * eMax + 2
    let fin := Countdown.output vSqRem vSqFlag vSqStep
      ((n * k, 0, 0, 0, k, cap), (ePos, eNeg, List.replicate n 0))
    fin.2.1 = ePos ∧ fin.2.2.1 = eNeg ∧
    fin.2.2.2 = (List.range n).map fun v =>
      (List.range k).foldl (fun acc j =>
        let d := roundNatAbsDiff (ePos.getD (v * k + j) 0) (eNeg.getD (v * k + j) 0)
        acc + d * d) 0 := by
  intro cap fin
  by_cases hk0 : k = 0
  · subst hk0
    simp only [fin, Countdown.output, vSqRem, Nat.mul_zero, Countdown.run, List.range_zero,
      List.foldl_nil, List.map_const', List.length_range, true_and]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    let rowSum : ℕ → ℕ → ℕ := fun v j =>
      (List.range j).foldl (fun acc i =>
        let d := roundNatAbsDiff (ePos.getD (v * k + i) 0) (eNeg.getD (v * k + i) 0)
        acc + d * d) 0
    have hrow_le : ∀ v < n, ∀ j ≤ k, rowSum v j ≤ j * (eMax * eMax) := by
      intro v hv j hj
      induction j with
      | zero => simp [rowSum]
      | succ j ih =>
        simp only [rowSum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hlt : v * k + j < n * k := by
          calc v * k + j < v * k + k := by omega
            _ = (v + 1) * k := by ring
            _ ≤ n * k := Nat.mul_le_mul_right k hv
        have hb := heMax (v * k + j) hlt
        have hd : roundNatAbsDiff (ePos.getD (v * k + j) 0) (eNeg.getD (v * k + j) 0) ≤ eMax := by
          unfold roundNatAbsDiff; split_ifs <;> omega
        have hdsq : roundNatAbsDiff (ePos.getD (v * k + j) 0) (eNeg.getD (v * k + j) 0) *
            roundNatAbsDiff (ePos.getD (v * k + j) 0) (eNeg.getD (v * k + j) 0) ≤ eMax * eMax :=
          Nat.mul_le_mul hd hd
        have hih := ih (by omega)
        calc _ ≤ j * (eMax * eMax) + eMax * eMax := Nat.add_le_add hih hdsq
          _ = (j + 1) * (eMax * eMax) := by ring
    have hinv : ∀ (rem v j : ℕ) (out : List ℕ),
        v * k + j + rem = n * k → j < k → out.length = n →
        (∀ u < v, out.getD u 0 = rowSum u k) →
        let res := Countdown.run vSqFlag vSqStep rem ((rem, v, j, rowSum v j, k, cap), (ePos, eNeg, out))
        res.2.1 = ePos ∧ res.2.2.1 = eNeg ∧ res.2.2.2 = (List.range n).map (fun u => rowSum u k) := by
      intro rem
      induction rem with
      | zero =>
        intro v j out hsum hj hlen hout
        have hv_eq : v = n := by
          have : v * k ≤ n * k := by omega
          have : v ≤ n := Nat.le_of_mul_le_mul_right this hk_pos
          by_contra hne
          have hvlt : v + 1 ≤ n := by omega
          have : (v + 1) * k ≤ n * k := Nat.mul_le_mul_right k hvlt
          nlinarith
        simp only [Countdown.run]
        refine ⟨trivial, trivial, ?_⟩
        apply List.ext_getElem (by simp [hlen])
        intro u hu1 hu2
        rw [List.getElem_map, List.getElem_range]
        have hgd := hout u (by omega)
        rwa [List.getD_eq_getElem _ _ (by omega)] at hgd
      | succ rem ih =>
        intro v j out hsum hj hlen hout
        have hvlt : v < n := by
          have : v * k < n * k := by omega
          exact Nat.lt_of_mul_lt_mul_right this
        simp only [Countdown.run, vSqFlag, ↓reduceIte, vSqStep]
        have hstep_val : rowSum v j +
            (if ePos.getD (v * k + j) 0 ≤ eNeg.getD (v * k + j) 0 then
              eNeg.getD (v * k + j) 0 - ePos.getD (v * k + j) 0
             else ePos.getD (v * k + j) 0 - eNeg.getD (v * k + j) 0) *
            (if ePos.getD (v * k + j) 0 ≤ eNeg.getD (v * k + j) 0 then
              eNeg.getD (v * k + j) 0 - ePos.getD (v * k + j) 0
             else ePos.getD (v * k + j) 0 - eNeg.getD (v * k + j) 0) = rowSum v (j + 1) := by
          simp only [rowSum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            roundNatAbsDiff]
        rw [hstep_val]
        have hle_cap : rowSum v (j + 1) ≤ cap := by
          have h1 := hrow_le v hvlt (j + 1) (by omega)
          have h2 : (j + 1) * (eMax * eMax) ≤ k * (eMax * eMax) := Nat.mul_le_mul_right _ (by omega)
          dsimp only [cap]; rw [Nat.mul_assoc]; omega
        rw [rMin_eq, Nat.min_eq_left hle_cap]
        by_cases hj1 : j + 1 < k
        · rw [if_pos hj1]
          exact ih v (j + 1) out (by omega) hj1 hlen hout
        · rw [if_neg hj1]
          have hj_eq : j + 1 = k := by omega
          rw [hj_eq]
          have hsum' : (v + 1) * k + 0 + rem = n * k := by
            have : (v + 1) * k = v * k + k := by ring
            omega
          have hres := ih (v + 1) 0 (out.set v (rowSum v k)) hsum' hk_pos (by simp [hlen])
            (fun u hu => by
              rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega)]
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hult | rfl
              · rw [List.getElem_set_ne (by omega)]
                have hgd := hout u hult
                rwa [List.getD_eq_getElem _ _ (by omega)] at hgd
              · rw [List.getElem_set_self])
          simpa [rowSum] using hres
    exact hinv (n * k) 0 0 (List.replicate n 0) (by omega) hk_pos (by simp) (fun u hu => by omega)

private def normNumStep (z : RoundCoreFlat × List ℕ) (acc v : ℕ) : ℕ :=
  acc + z.1.2.2.2.1.getD v 0 * z.2.getD v 0

private def normNumWork (z : (RoundCoreFlat × List ℕ) × ℕ) : ℕ := 4 * z.1.1.1.1.1 + 3
private instance : Growth normNumWork := by unfold normNumWork; infer_instance

private noncomputable def normNumFoldReg :
    VerifiedRegion (fun z : (RoundCoreFlat × List ℕ) × ℕ =>
      (z.1, (List.range z.1.1.1.1.1).foldl (normNumStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : RoundCoreFlat × List ℕ => u.1.1.1.1) normNumStep,
    normNumWork, foldPlan_cost (fun u : RoundCoreFlat × List ℕ => u.1.1.1.1) normNumStep)

private def vSqMaxStep (z : ℕ × List ℕ) (acc v : ℕ) : ℕ :=
  rMax acc (z.2.getD v 0)

private def vSqMaxWork (z : (ℕ × List ℕ) × ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth vSqMaxWork := by unfold vSqMaxWork; infer_instance

private noncomputable def vSqMaxFoldReg :
    VerifiedRegion (fun z : (ℕ × List ℕ) × ℕ =>
      (z.1, (List.range z.1.1).foldl (vSqMaxStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : ℕ × List ℕ => u.1) vSqMaxStep,
    vSqMaxWork, foldPlan_cost (fun u : ℕ × List ℕ => u.1) vSqMaxStep)

private theorem vSqMaxFold_eq (n : ℕ) (vSq : List ℕ) :
    (List.range n).foldl (vSqMaxStep (n, vSq)) 0 =
      (List.range n).foldl (fun acc v => max acc (vSq.getD v 0)) 0 :=
  congrArg (fun f => (List.range n).foldl f 0)
    (funext fun _ => funext fun _ => rMax_eq _ _)

/-- Compiled retaining `O((n + 1)(k + 1) + log(normDen + normNum + 2))` region for
`roundComputeNorm`. -/
noncomputable def roundComputeNormKeepRegion :
    VerifiedRegion (fun x : RoundCoreFlat => (x, roundComputeNorm x)) :=
  let s1 := verified_action(fun x : RoundCoreFlat => (x, (0 : ℕ)))
  let s2 := s1.thenDo piTotFoldReg
  let s3 := s2.thenDo (verified_action(fun z : RoundCoreFlat × ℕ => ((z.1, (0 : ℕ)), z.2)))
  let s4 := s3.thenDo (eMaxFoldReg.first ℕ)
  let s5 := s4.thenDo (verified_action(fun z : (RoundCoreFlat × ℕ) × ℕ => (z.1.1.1.1.1, z)))
  let s6 := s5.thenDo (zerosRegion.first ((RoundCoreFlat × ℕ) × ℕ))
  let s7 := s6.thenDo (verified_moving_action
    (fun z : List ℕ × ((RoundCoreFlat × ℕ) × ℕ) =>
      let out := z.1; let x := z.2.1.1; let eMax := z.2.1.2; let piTot := z.2.2
      let n := x.1.1.1; let k := x.1.1.2.2.2.1
      let cap := k * eMax * eMax + 2
      ((((n * k, 0, 0, 0, k, cap), (x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, out)) : VSqState),
       (x.1, (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1), eMax, piTot))))
  let s8 := s7.thenDo (vSqLoopReg.first
    (RoundCoreMeta × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × ℕ × ℕ))
  let s9 := s8.thenDo (verified_moving_action
    (fun z : VSqState × (RoundCoreMeta × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × ℕ × ℕ) =>
      let ePos := z.1.2.1; let eNeg := z.1.2.2.1; let vSq := z.1.2.2.2
      let md := z.2.1; let arrs5 := z.2.2.1; let eMax := z.2.2.2.1; let piTot := z.2.2.2.2
      let x : RoundCoreFlat := (md, (arrs5.1, arrs5.2.1, arrs5.2.2.1, arrs5.2.2.2.1,
        arrs5.2.2.2.2, ePos, eNeg))
      (((x, vSq), (0 : ℕ)), (eMax, piTot))))
  let s10 := s9.thenDo (normNumFoldReg.first (ℕ × ℕ))
  let s11 := s10.thenDo (verified_moving_action
    (fun z : ((RoundCoreFlat × List ℕ) × ℕ) × (ℕ × ℕ) =>
      (((z.1.1.1.1.1.1, z.1.1.2), (0 : ℕ)), (z.1.1.1, z.1.2, z.2.1, z.2.2))))
  let s12 := s11.thenDo (vSqMaxFoldReg.first (RoundCoreFlat × ℕ × ℕ × ℕ))
  let s13 := s12.thenDo (verified_moving_action
    (fun z : ((ℕ × List ℕ) × ℕ) × (RoundCoreFlat × ℕ × ℕ × ℕ) =>
      let vSq := z.1.1.2; let vSqMax := z.1.2
      let x := z.2.1; let normNum := z.2.2.1; let eMax := z.2.2.2.1; let piTot := z.2.2.2.2
      let den := x.1.1.2.2.2.2
      let normDen := piTot * (den * den)
      (1024 * normDen, (1024 * normNum, (x, vSq, piTot, normNum, normDen, vSqMax, eMax)))))
  let s14 := s13.thenDo (natIntSqrtRegion.first
    (ℕ × (RoundCoreFlat × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)))
  let s15 := s14.thenDo (verified_action
    (fun z : ℕ × (ℕ × (RoundCoreFlat × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) =>
      (z.2.1, (z.1, z.2.2))))
  let s16 := s15.thenDo (natIntSqrtRegion.first
    (ℕ × (RoundCoreFlat × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)))
  let s17 := s16.thenDo (verified_moving_action
    (fun z : ℕ × (ℕ × (RoundCoreFlat × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) =>
      let qDen := z.1 + 1; let qNum := z.2.1
      let x := z.2.2.1; let vSq := z.2.2.2.1; let piTot := z.2.2.2.2.1
      let normNum := z.2.2.2.2.2.1; let normDen := z.2.2.2.2.2.2.1
      let vSqMax := z.2.2.2.2.2.2.2.1; let eMax := z.2.2.2.2.2.2.2.2
      let k := x.1.1.2.2.2.1; let den := x.1.1.2.2.2.2
      let D_g := piTot * (qDen * qDen) * (den * den)
      let gMaxCap := piTot * qNum * qDen * den * (k * eMax) +
        piTot * (qNum * qNum) * vSqMax + (qNum * qNum) * normNum + 1
      (x, (((piTot, normNum, normDen, qNum, qDen, D_g, gMaxCap, eMax), vSq) : RoundNormData))))
  s17.congr (fun x => by
    dsimp only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]
    rw [eMaxFold_eq x]
    have heMax_ge : ∀ idx < x.1.1.1 * x.1.1.2.2.2.1,
        x.2.2.2.2.2.2.1.getD idx 0 ≤
          (List.range (x.1.1.1 * x.1.1.2.2.2.1)).foldl (fun acc i =>
            max acc (max (x.2.2.2.2.2.2.1.getD i 0) (x.2.2.2.2.2.2.2.getD i 0))) 0 ∧
        x.2.2.2.2.2.2.2.getD idx 0 ≤
          (List.range (x.1.1.1 * x.1.1.2.2.2.1)).foldl (fun acc i =>
            max acc (max (x.2.2.2.2.2.2.1.getD i 0) (x.2.2.2.2.2.2.2.getD i 0))) 0 := by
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
    have hv := vSqLoop_eq x.1.1.1 x.1.1.2.2.2.1 _ x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 heMax_ge
    rw [hv.1, hv.2.1, hv.2.2, vSqMaxFold_eq]
    rfl)

theorem roundComputeNormKeepRegion_cost (x : RoundCoreFlat) :
    let norm := roundComputeNorm x
    roundComputeNormKeepRegion.plan.cost x ≤
      20 * x.1.1.1 + 10 * (x.1.1.1 * x.1.1.2.2.2.1) +
      5 * (1024 * norm.1.2.2.1 + 1).log2 + 5 * (1024 * norm.1.2.1 + 1).log2 + 90 := by
  intro norm
  have h1 := natIntSqrtRegion_cost (1024 * norm.1.2.2.1)
  have h2 := natIntSqrtRegion_cost (1024 * norm.1.2.1)
  have hlp : vSqLoopReg.plan.cost
      ((x.1.1.1 * x.1.1.2.2.2.1, 0, 0, 0, x.1.1.2.2.2.1,
        x.1.1.2.2.2.1 * ((List.range (x.1.1.1 * x.1.1.2.2.2.1)).foldl (eMaxStep x) 0) *
          ((List.range (x.1.1.1 * x.1.1.2.2.2.1)).foldl (eMaxStep x) 0) + 2),
       (x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, List.replicate x.1.1.1 0)) ≤
      3 * (x.1.1.1 * x.1.1.2.2.2.1) + 1 :=
    countdown_charge_le_const_one vSqFlag vSqStep (x.1.1.1 * x.1.1.2.2.2.1)
      ((x.1.1.1 * x.1.1.2.2.2.1, 0, 0, 0, x.1.1.2.2.2.1,
        x.1.1.2.2.2.1 * ((List.range (x.1.1.1 * x.1.1.2.2.2.1)).foldl (eMaxStep x) 0) *
          ((List.range (x.1.1.1 * x.1.1.2.2.2.1)).foldl (eMaxStep x) 0) + 2),
       (x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, List.replicate x.1.1.1 0))
  have heMax_eq := eMaxFold_eq x
  have heMax_ge : ∀ idx < x.1.1.1 * x.1.1.2.2.2.1,
      x.2.2.2.2.2.2.1.getD idx 0 ≤
        (List.range (x.1.1.1 * x.1.1.2.2.2.1)).foldl (fun acc i =>
          max acc (max (x.2.2.2.2.2.2.1.getD i 0) (x.2.2.2.2.2.2.2.getD i 0))) 0 ∧
      x.2.2.2.2.2.2.2.getD idx 0 ≤
        (List.range (x.1.1.1 * x.1.1.2.2.2.1)).foldl (fun acc i =>
          max acc (max (x.2.2.2.2.2.2.1.getD i 0) (x.2.2.2.2.2.2.2.getD i 0))) 0 := by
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
  have hv := vSqLoop_eq x.1.1.1 x.1.1.2.2.2.1 _ x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 heMax_ge
  dsimp only [roundComputeNormKeepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  rw [heMax_eq] at hlp ⊢
  rw [hv.1, hv.2.1, hv.2.2]
  dsimp only [norm, roundComputeNorm] at h1 h2 ⊢
  change (((((((((((((((1 + (4 * x.1.1.1 + 3)) + 1) + (4 * (x.1.1.1 * x.1.1.2.2.2.1) + 3)) + 1) +
    (6 * x.1.1.1 + 5)) + 1) + vSqLoopReg.plan.cost _) + 1) + (4 * x.1.1.1 + 3)) + 1) +
    (4 * x.1.1.1 + 3)) + 1) + natIntSqrtRegion.plan.cost _) + 1) + natIntSqrtRegion.plan.cost _) + 1 ≤ _
  have hpi : piTotStep x = fun acc v => acc + x.2.2.2.1.getD v 0 := rfl
  have hnn : ∀ l : List ℕ, normNumStep (x, l) = fun acc v => acc + x.2.2.2.1.getD v 0 * l.getD v 0 :=
    fun _ => rfl
  rw [hpi, hnn]
  omega

/-! ## 3. Single-Trial Kernels (`roundBuildGKeepRegion`, `roundBuildEllKeepRegion`, `roundBuildScoresKeepRegion`) -/

/-- State for single-pass `O(n * k)` computation of `(lPos, lNeg)`:
`((rem, v, j, accP, accN, k, cap), (ePos, eNeg, xiBits, outP, outN))`. -/
private abbrev LinState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)
private def linRem (s : LinState) : ℕ := s.1.1
private def linFlag (_s : LinState) : ℕ := 0

private def linStep (s : LinState) : LinState :=
  let rem := s.1.1; let v := s.1.2.1; let j := s.1.2.2.1
  let accP := s.1.2.2.2.1; let accN := s.1.2.2.2.2.1
  let k := s.1.2.2.2.2.2.1; let cap := s.1.2.2.2.2.2.2
  let ePos := s.2.1; let eNeg := s.2.2.1; let xi := s.2.2.2.1
  let outP := s.2.2.2.2.1; let outN := s.2.2.2.2.2
  let idx := v * k + j
  let ep := ePos.getD idx 0; let en := eNeg.getD idx 0
  let addP := if xi.getD j 0 = 0 then en else ep
  let addN := if xi.getD j 0 = 0 then ep else en
  let accP' := rMin (accP + addP) cap
  let accN' := rMin (accN + addN) cap
  if j + 1 < k then
    ((rem - 1, v, j + 1, accP', accN', k, cap), (ePos, eNeg, xi, outP, outN))
  else
    ((rem - 1, v + 1, 0, 0, 0, k, cap), (ePos, eNeg, xi, outP.set v accP', outN.set v accN'))

private noncomputable def linStepReg : VerifiedRegion linStep := verified_action(linStep)
private noncomputable def linProbe : CheckedProbe (Countdown.more linRem linFlag) :=
  compile_checked_probe(Countdown.more linRem linFlag)

private def linBound : IterationBound (Kernel.call linStep linStepReg.plan.cost) where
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
    have hmin_lt : ∀ u, rMin u s.1.2.2.2.2.2.2 < m := fun u => by
      rw [rMin_eq]; exact lt_of_le_of_lt (min_le_right _ _) hcapv
    unfold linStep; dsimp only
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

private instance : Growth linRem := by unfold linRem; infer_instance

private noncomputable def linLoopReg :
    VerifiedRegion (Countdown.output linRem linFlag linStep) :=
  VerifiedRegion.countdown linRem linFlag linStep linStepReg linProbe
    (fun s _ => by unfold linRem linStep; dsimp only; split_ifs <;> rfl) linBound

private theorem linLoop_eq (n k eMax : ℕ) (ePos eNeg xi : List ℕ)
    (heMax : ∀ idx < n * k, ePos.getD idx 0 ≤ eMax ∧ eNeg.getD idx 0 ≤ eMax) :
    let cap := k * eMax + 2
    let fin := Countdown.output linRem linFlag linStep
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
    simp only [fin, Countdown.output, linRem, Nat.mul_zero, Countdown.run, List.range_zero,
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
        let res := Countdown.run linFlag linStep rem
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
        simp only [Countdown.run, linFlag, ↓reduceIte, linStep]
        have hsp : rowP v j + (if xi.getD j 0 = 0 then eNeg.getD (v * k + j) 0 else ePos.getD (v * k + j) 0) =
            rowP v (j + 1) := by
          simp only [rowP, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hsn : rowN v j + (if xi.getD j 0 = 0 then ePos.getD (v * k + j) 0 else eNeg.getD (v * k + j) 0) =
            rowN v (j + 1) := by
          simp only [rowN, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hsp, hsn]
        have hleP : rowP v (j + 1) ≤ cap :=
          (hrow_le v hvlt (j + 1) (by omega)).1.trans
            ((Nat.mul_le_mul_right eMax (by omega : j + 1 ≤ k)).trans (by dsimp only [cap]; omega))
        have hleN : rowN v (j + 1) ≤ cap :=
          (hrow_le v hvlt (j + 1) (by omega)).2.trans
            ((Nat.mul_le_mul_right eMax (by omega : j + 1 ≤ k)).trans (by dsimp only [cap]; omega))
        rw [rMin_eq, Nat.min_eq_left hleP, rMin_eq, Nat.min_eq_left hleN]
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

private abbrev GScaleCtx := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)

private def gPosWord (c : GScaleCtx) (v : ℕ) : ℕ :=
  c.1.2.1 * c.2.1.getD v 0 + c.1.2.2.1 * c.2.2.2.getD v 0

private def gNegWord (c : GScaleCtx) (v : ℕ) : ℕ :=
  c.1.2.1 * c.2.2.1.getD v 0 + c.1.2.2.2

private def gScaleWork (c : GScaleCtx) : ℕ := 3 * c.1.1 + 4
private instance : Growth gScaleWork := by unfold gScaleWork; infer_instance

private noncomputable def gPosFillReg :
    VerifiedRegion (fun c : GScaleCtx => (c, (List.range c.1.1).map (gPosWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : GScaleCtx => c.1.1) gPosWord,
    gScaleWork, fill_cost (fun c : GScaleCtx => c.1.1) gPosWord)

private noncomputable def gNegFillReg :
    VerifiedRegion (fun c : GScaleCtx => (c, (List.range c.1.1).map (gNegWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : GScaleCtx => c.1.1) gNegWord,
    gScaleWork, fill_cost (fun c : GScaleCtx => c.1.1) gNegWord)

private abbrev EllCtx := ℕ × (List ℕ × List ℕ × List ℕ × List ℕ)

private def ellWord (c : EllCtx) (e : ℕ) : ℕ :=
  let u := c.2.1.getD e 0; let v := c.2.2.1.getD e 0
  let a := c.2.2.2.1.getD u 0 + c.2.2.2.2.getD v 0
  let b := c.2.2.2.2.getD u 0 + c.2.2.2.1.getD v 0
  if a ≤ b then b - a else a - b

private def ellWork (c : EllCtx) : ℕ := 3 * c.1 + 4
private instance : Growth ellWork := by unfold ellWork; infer_instance

private noncomputable def ellFillReg :
    VerifiedRegion (fun c : EllCtx => (c, (List.range c.1).map (ellWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : EllCtx => c.1) ellWord,
    ellWork, fill_cost (fun c : EllCtx => c.1) ellWord)

private abbrev BuildGEIn := (RoundCoreFlat × RoundNormData) × List ℕ

/-- Retaining `O((n + m + 1) * (k + 1))` region computing `(gPos, gNeg, ellNum)` from
`((x, norm), xiBits)` (requires `eMax` valid for `x`, true whenever `norm = roundComputeNorm x`). -/
private def buildGEFn (u : BuildGEIn) : BuildGEIn × (List ℕ × List ℕ × List ℕ) :=
  let x := u.1.1; let norm := u.1.2; let xi := u.2
  let n := x.1.1.1; let k := x.1.1.2.2.2.1; let den := x.1.1.2.2.2.2
  let eMax := norm.1.2.2.2.2.2.2.2
  let cap := k * eMax + 2
  let fin := Countdown.output linRem linFlag linStep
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

private theorem buildGEFn_eq (x : RoundCoreFlat) (xi : List ℕ) :
    let norm := roundComputeNorm x
    let g := roundBuildG x norm xi
    buildGEFn ((x, norm), xi) = (((x, norm), xi), (g.1, g.2, roundBuildEll x g.1 g.2)) := by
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
  have hl := linLoop_eq x.1.1.1 x.1.1.2.2.2.1 norm.1.2.2.2.2.2.2.2
    x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 xi heMax_ge
  unfold buildGEFn; dsimp only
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

private noncomputable def buildGERegion : VerifiedRegion buildGEFn :=
  let s1 := verified_action(fun u : BuildGEIn => (u.1.1.1.1.1, u))
  let s2 := s1.thenDo (zerosRegion.first BuildGEIn)
  let s3 := s2.thenDo (verified_action(fun z : List ℕ × BuildGEIn => (z.2.1.1.1.1.1, z)))
  let s4 := s3.thenDo (zerosRegion.first (List ℕ × BuildGEIn))
  let s5 := s4.thenDo (verified_moving_action
    (fun z : List ℕ × (List ℕ × BuildGEIn) =>
      let outN := z.1; let outP := z.2.1; let u := z.2.2
      let x := u.1.1; let norm := u.1.2; let xi := u.2
      let n := x.1.1.1; let k := x.1.1.2.2.2.1; let eMax := norm.1.2.2.2.2.2.2.2
      let cap := k * eMax + 2
      ((((n * k, 0, 0, 0, 0, k, cap),
         (x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, xi, outP, outN)) : LinState),
       (x.1, (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1), norm))))
  let s6 := s5.thenDo (linLoopReg.first
    (RoundCoreMeta × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × RoundNormData))
  let s7 := s6.thenDo (verified_moving_action
    (fun z : LinState × (RoundCoreMeta × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × RoundNormData) =>
      let ePos := z.1.2.1; let eNeg := z.1.2.2.1; let xi := z.1.2.2.2.1
      let lPos := z.1.2.2.2.2.1; let lNeg := z.1.2.2.2.2.2
      let md := z.2.1; let a5 := z.2.2.1; let norm := z.2.2.2
      let n := md.1.1; let den := md.1.2.2.2.2
      let piTot := norm.1.1; let normNum := norm.1.2.1
      let qNum := norm.1.2.2.2.1; let qDen := norm.1.2.2.2.2.1
      let linScale := piTot * qNum * qDen * den
      let quadScale := piTot * (qNum * qNum)
      let constNeg := (qNum * qNum) * normNum
      ((((n, linScale, quadScale, constNeg), (lPos, lNeg, norm.2)) : GScaleCtx),
       (md, a5, ePos, eNeg, norm.1, xi))))
  let s8 := s7.thenDo (gPosFillReg.first
    (RoundCoreMeta × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ × List ℕ ×
      RoundNormMeta × List ℕ))
  let s9 := s8.thenDo (verified_moving_action
    (fun z : (GScaleCtx × List ℕ) ×
        (RoundCoreMeta × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ × List ℕ ×
          RoundNormMeta × List ℕ) => (z.1.1, (z.1.2, z.2))))
  let s10 := s9.thenDo (gNegFillReg.first
    (List ℕ × (RoundCoreMeta × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ × List ℕ ×
      RoundNormMeta × List ℕ)))
  let s11 := s10.thenDo (verified_moving_action
    (fun z : (GScaleCtx × List ℕ) ×
        (List ℕ × (RoundCoreMeta × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ × List ℕ ×
          RoundNormMeta × List ℕ)) =>
      let vSq := z.1.1.2.2.2; let gNeg := z.1.2; let gPos := z.2.1
      let md := z.2.2.1; let a5 := z.2.2.2.1; let ePos := z.2.2.2.2.1
      let eNeg := z.2.2.2.2.2.1; let nm := z.2.2.2.2.2.2.1; let xi := z.2.2.2.2.2.2.2
      ((((md.1.2.1, (a5.1, a5.2.1, gPos, gNeg)) : EllCtx),
        (md, a5.2.2.1, a5.2.2.2.1, a5.2.2.2.2, ePos, eNeg, nm, vSq, xi)))))
  let s12 := s11.thenDo (ellFillReg.first
    (RoundCoreMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × RoundNormMeta × List ℕ × List ℕ))
  let s13 := s12.thenDo (verified_moving_action
    (fun z : (EllCtx × List ℕ) ×
        (RoundCoreMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × RoundNormMeta × List ℕ × List ℕ) =>
      let tail := z.1.1.2.1; let head := z.1.1.2.2.1
      let gPos := z.1.1.2.2.2.1; let gNeg := z.1.1.2.2.2.2; let ell := z.1.2
      let md := z.2.1; let piN := z.2.2.1; let cVN := z.2.2.2.1; let cEN := z.2.2.2.2.1
      let ePos := z.2.2.2.2.2.1; let eNeg := z.2.2.2.2.2.2.1
      let nm := z.2.2.2.2.2.2.2.1; let vSq := z.2.2.2.2.2.2.2.2.1; let xi := z.2.2.2.2.2.2.2.2.2
      let x : RoundCoreFlat := (md, (tail, head, piN, cVN, cEN, ePos, eNeg))
      ((((x, (nm, vSq)), xi) : BuildGEIn), (gPos, gNeg, ell))))
  s13.congr (fun u => by
    dsimp only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, buildGEFn]
    have hpres : ∀ (rem : ℕ) (s : LinState),
        (Countdown.run linFlag linStep rem s).2.1 = s.2.1 ∧
        (Countdown.run linFlag linStep rem s).2.2.1 = s.2.2.1 ∧
        (Countdown.run linFlag linStep rem s).2.2.2.1 = s.2.2.2.1 := by
      intro rem
      induction rem with
      | zero => intro s; exact ⟨rfl, rfl, rfl⟩
      | succ rem ih =>
        intro s; simp only [Countdown.run, linFlag, ↓reduceIte]
        have h := ih (linStep s)
        have hs : (linStep s).2.1 = s.2.1 ∧ (linStep s).2.2.1 = s.2.2.1 ∧
            (linStep s).2.2.2.1 = s.2.2.2.1 := by unfold linStep; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
        exact ⟨h.1.trans hs.1, h.2.1.trans hs.2.1, h.2.2.trans hs.2.2⟩
    have hp := hpres (u.1.1.1.1.1 * u.1.1.1.1.2.2.2.1)
      ((u.1.1.1.1.1 * u.1.1.1.1.2.2.2.1, 0, 0, 0, 0, u.1.1.1.1.2.2.2.1,
        u.1.1.1.1.2.2.2.1 * u.1.2.1.2.2.2.2.2.2.2 + 2),
       (u.1.1.2.2.2.2.2.2.1, u.1.1.2.2.2.2.2.2.2, u.2,
        List.replicate u.1.1.1.1.1 0, List.replicate u.1.1.1.1.1 0))
    dsimp only [Countdown.output, linRem] at hp ⊢
    rw [hp.1, hp.2.1, hp.2.2]
    rfl)

private theorem buildGERegion_cost (u : BuildGEIn) :
    buildGERegion.plan.cost u ≤
      20 * u.1.1.1.1.1 + 4 * u.1.1.1.1.2.1 + 4 * (u.1.1.1.1.1 * u.1.1.1.1.2.2.2.1) + 45 := by
  have hlp : linLoopReg.plan.cost
      ((u.1.1.1.1.1 * u.1.1.1.1.2.2.2.1, 0, 0, 0, 0, u.1.1.1.1.2.2.2.1,
        u.1.1.1.1.2.2.2.1 * u.1.2.1.2.2.2.2.2.2.2 + 2),
       (u.1.1.2.2.2.2.2.2.1, u.1.1.2.2.2.2.2.2.2, u.2,
        List.replicate u.1.1.1.1.1 0, List.replicate u.1.1.1.1.1 0)) ≤
      3 * (u.1.1.1.1.1 * u.1.1.1.1.2.2.2.1) + 1 :=
    countdown_charge_le_const_one linFlag linStep (u.1.1.1.1.1 * u.1.1.1.1.2.2.2.1)
      ((u.1.1.1.1.1 * u.1.1.1.1.2.2.2.1, 0, 0, 0, 0, u.1.1.1.1.2.2.2.1,
        u.1.1.1.1.2.2.2.1 * u.1.2.1.2.2.2.2.2.2.2 + 2),
       (u.1.1.2.2.2.2.2.2.1, u.1.1.2.2.2.2.2.2.2, u.2,
        List.replicate u.1.1.1.1.1 0, List.replicate u.1.1.1.1.1 0))
  dsimp only [buildGERegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  change (((((((((((1 + (6 * u.1.1.1.1.1 + 5)) + 1) + (6 * u.1.1.1.1.1 + 5)) + 1) +
    linLoopReg.plan.cost _) + 1) + (3 * u.1.1.1.1.1 + 4)) + 1) +
    (3 * u.1.1.1.1.1 + 4)) + 1) + (3 * u.1.1.1.1.2.1 + 4)) + 1 ≤ _
  omega

/-! ### Shifted Score Builder (`roundBuildScoresRegion`) -/

private abbrev ScoreIn := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)

private def negMaxPlusStep (c : ScoreIn) (acc v : ℕ) : ℕ :=
  rMax acc (c.2.2.2.2.getD v 0 * c.1.2.1 + c.2.2.1.getD v 0 * c.1.2.2)

private def negMaxMinusStep (c : ScoreIn) (acc v : ℕ) : ℕ :=
  rMax acc (c.2.2.2.2.getD v 0 * c.1.2.1 + c.2.1.getD v 0 * c.1.2.2)

private def scoreFoldWork (z : ScoreIn × ℕ) : ℕ := 4 * z.1.1.1 + 3
private instance : Growth scoreFoldWork := by unfold scoreFoldWork; infer_instance

private noncomputable def negMaxPlusFoldReg :
    VerifiedRegion (fun z : ScoreIn × ℕ => (z.1, (List.range z.1.1.1).foldl (negMaxPlusStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun c : ScoreIn => c.1.1) negMaxPlusStep,
    scoreFoldWork, foldPlan_cost (fun c : ScoreIn => c.1.1) negMaxPlusStep)

private noncomputable def negMaxMinusFoldReg :
    VerifiedRegion (fun z : ScoreIn × ℕ => (z.1, (List.range z.1.1.1).foldl (negMaxMinusStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun c : ScoreIn => c.1.1) negMaxMinusStep,
    scoreFoldWork, foldPlan_cost (fun c : ScoreIn => c.1.1) negMaxMinusStep)

private abbrev ScoreFillCtx := ScoreIn × ℕ × ℕ

private def scorePlusWord (c : ScoreFillCtx) (v : ℕ) : ℕ :=
  let D_g := c.1.1.2.1; let D_phi := c.1.1.2.2
  let gPos := c.1.2.1; let gNeg := c.1.2.2.1; let pPos := c.1.2.2.2.1; let pNeg := c.1.2.2.2.2
  (pPos.getD v 0 * D_g + gPos.getD v 0 * D_phi + c.2.1) - (pNeg.getD v 0 * D_g + gNeg.getD v 0 * D_phi)

private def scoreMinusWord (c : ScoreFillCtx) (v : ℕ) : ℕ :=
  let D_g := c.1.1.2.1; let D_phi := c.1.1.2.2
  let gPos := c.1.2.1; let gNeg := c.1.2.2.1; let pPos := c.1.2.2.2.1; let pNeg := c.1.2.2.2.2
  (pPos.getD v 0 * D_g + gNeg.getD v 0 * D_phi + c.2.2) - (pNeg.getD v 0 * D_g + gPos.getD v 0 * D_phi)

private def scoreFillWork (c : ScoreFillCtx) : ℕ := 3 * c.1.1.1 + 4
private instance : Growth scoreFillWork := by unfold scoreFillWork; infer_instance

private noncomputable def scorePlusFillReg :
    VerifiedRegion (fun c : ScoreFillCtx => (c, (List.range c.1.1.1).map (scorePlusWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : ScoreFillCtx => c.1.1.1) scorePlusWord,
    scoreFillWork, fill_cost (fun c : ScoreFillCtx => c.1.1.1) scorePlusWord)

private noncomputable def scoreMinusFillReg :
    VerifiedRegion (fun c : ScoreFillCtx => (c, (List.range c.1.1.1).map (scoreMinusWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : ScoreFillCtx => c.1.1.1) scoreMinusWord,
    scoreFillWork, fill_cost (fun c : ScoreFillCtx => c.1.1.1) scoreMinusWord)

/-- Compiled `O(n + 1)` region computing `roundBuildScores`. -/
noncomputable def roundBuildScoresRegion :
    VerifiedRegion (fun u : (ℕ × ℕ) × (List ℕ × List ℕ) × DualCertOut =>
      roundBuildScores u.1.1 u.1.2 u.2.1.1 u.2.1.2 u.2.2) :=
  ((verified_moving_action
      (fun u : (ℕ × ℕ) × (List ℕ × List ℕ) × DualCertOut =>
        ((((u.1.1, u.1.2, u.2.2.1.2), (u.2.1.1, u.2.1.2, u.2.2.2.1, u.2.2.2.2)) : ScoreIn), (0 : ℕ))))
    |>.thenDo negMaxPlusFoldReg
    |>.thenDo (verified_action(fun z : ScoreIn × ℕ => ((z.1, (0 : ℕ)), z.2)))
    |>.thenDo (negMaxMinusFoldReg.first ℕ)
    |>.thenDo (verified_action(fun z : (ScoreIn × ℕ) × ℕ => (((z.1.1, z.2, z.1.2) : ScoreFillCtx))))
    |>.thenDo scorePlusFillReg
    |>.thenDo (verified_moving_action (fun z : ScoreFillCtx × List ℕ => (z.1, z.2)))
    |>.thenDo (scoreMinusFillReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (ScoreFillCtx × List ℕ) × List ℕ =>
        (((z.1.1.1.1.1, z.2), (0 : ℕ)), (z.1.1.1.1.1, z.1.2))))
    |>.thenDo (vSqMaxFoldReg.first (ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × ℕ) × (ℕ × List ℕ) =>
        ((z.2, (0 : ℕ)), (z.1.2, z.1.1.2))))
    |>.thenDo (vSqMaxFoldReg.first (ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × ℕ) × (ℕ × List ℕ) => (z.2, (z.1.2, z.1.1.2)))))
    |>.congr (fun u => by
      unfold roundBuildScores
      dsimp only [scorePlusWord, scoreMinusWord]
      have h1 : (List.range u.1.1).foldl
          (negMaxPlusStep ((u.1.1, u.1.2, u.2.2.1.2), (u.2.1.1, u.2.1.2, u.2.2.2.1, u.2.2.2.2))) 0 =
          (List.range u.1.1).foldl (fun acc v =>
            max acc (u.2.2.2.2.getD v 0 * u.1.2 + u.2.1.2.getD v 0 * u.2.2.1.2)) 0 :=
        congrArg (fun f => (List.range u.1.1).foldl f 0)
          (funext fun acc => funext fun v => rMax_eq _ _)
      have h2 : (List.range u.1.1).foldl
          (negMaxMinusStep ((u.1.1, u.1.2, u.2.2.1.2), (u.2.1.1, u.2.1.2, u.2.2.2.1, u.2.2.2.2))) 0 =
          (List.range u.1.1).foldl (fun acc v =>
            max acc (u.2.2.2.2.getD v 0 * u.1.2 + u.2.1.1.getD v 0 * u.2.2.1.2)) 0 :=
        congrArg (fun f => (List.range u.1.1).foldl f 0)
          (funext fun acc => funext fun v => rMax_eq _ _)
      have hscP : ∀ c : ScoreFillCtx, scorePlusWord c = fun v =>
          (c.1.2.2.2.1.getD v 0 * c.1.1.2.1 + c.1.2.1.getD v 0 * c.1.1.2.2 + c.2.1) -
            (c.1.2.2.2.2.getD v 0 * c.1.1.2.1 + c.1.2.2.1.getD v 0 * c.1.1.2.2) := fun _ => rfl
      have hscM : ∀ c : ScoreFillCtx, scoreMinusWord c = fun v =>
          (c.1.2.2.2.1.getD v 0 * c.1.1.2.1 + c.1.2.2.1.getD v 0 * c.1.1.2.2 + c.2.2) -
            (c.1.2.2.2.2.getD v 0 * c.1.1.2.1 + c.1.2.1.getD v 0 * c.1.1.2.2) := fun _ => rfl
      simp only [h1, h2, vSqMaxFold_eq, hscP, hscM])

theorem roundBuildScoresRegion_cost (u : (ℕ × ℕ) × (List ℕ × List ℕ) × DualCertOut) :
    roundBuildScoresRegion.plan.cost u ≤ 25 * u.1.1 + 35 := by
  dsimp only [roundBuildScoresRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change (((((((((((1 + (4 * u.1.1 + 3)) + 1) + (4 * u.1.1 + 3)) + 1) +
    (3 * u.1.1 + 4)) + 1) + (3 * u.1.1 + 4)) + 1) + (4 * u.1.1 + 3)) + 1) +
    (4 * u.1.1 + 3)) + 1 ≤ _
  omega

/-! ## 4. Outer Trial Loop & Reusable `roundCoreRegion (a : ℕ)` -/

/-- Precomputed immutable environment for the `T`-trial rounding loop:
`((pad, cutCap, balCap, dcSliceLen, trialSliceLen, numTrials), (x, norm, xs))`. -/
abbrev RoundEnv :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (RoundCoreFlat × RoundNormData × List ℕ)

/-- Loop state for the `T`-trial rounding loop:
`((rem, trialIdx), bestCut, env)`. -/
abbrev RoundLoopState := (ℕ × ℕ) × BestCutState × RoundEnv

private def roundLoopRem (s : RoundLoopState) : ℕ := s.1.1
private def roundLoopFlag (_s : RoundLoopState) : ℕ := 0

/-- Slice a length-`len` window starting at `off` from `xs`, normalized to `{0, 1}`. -/
def roundSliceBits (off len : ℕ) (xs : List ℕ) : List ℕ :=
  (List.range len).map fun i => if xs.getD (off + i) 0 = 0 then 0 else 1

private def sliceWinWord (z : (ℕ × ℕ) × List ℕ) (i : ℕ) : ℕ :=
  if z.2.getD (z.1.1 + i) 0 = 0 then 0 else 1

private def sliceWinWork (z : (ℕ × ℕ) × List ℕ) : ℕ := 3 * z.1.2 + 4
private instance : Growth sliceWinWork := by unfold sliceWinWork; infer_instance

private noncomputable def sliceWinReg :
    VerifiedRegion (fun z : (ℕ × ℕ) × List ℕ => (z, (List.range z.1.2).map (sliceWinWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : (ℕ × ℕ) × List ℕ => z.1.2) sliceWinWord,
    sliceWinWork, fill_cost (fun z : (ℕ × ℕ) × List ℕ => z.1.2) sliceWinWord)

/-- Output type of `thresholdSweep`: `((found, bestJ, bestCut, bestBal), cutInd)`. -/
abbrev ThresholdSweepOut := (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ)

private theorem foldl_range_nat_sum_eq' (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Fin.sum_univ_castSucc]
    rfl

/-- Clamp a `ThresholdSweepOut` against `(cutCap, balCap)` into a `BestCutState` (no-op on
valid inputs by `thresholdSweep_cut_bal_lt`). -/
def sweepToBestClamped (cutCap balCap : ℕ) (out : ThresholdSweepOut) : BestCutState :=
  ((if out.1.1 = 1 ∧ out.1.2.2.1 < cutCap ∧ out.1.2.2.2 < balCap then 1 else 0,
    if out.1.1 = 1 ∧ out.1.2.2.1 < cutCap ∧ out.1.2.2.2 < balCap then out.1.2.2.1 else 0,
    if out.1.1 = 1 ∧ out.1.2.2.1 < cutCap ∧ out.1.2.2.2 < balCap then out.1.2.2.2 else 0),
   out.2)

/-- Pure functional single trial step parameterized by `dcRun`. -/
def roundTrialStep (dcRun : DualCertFlat × List ℕ → DualCertOut)
    (s : RoundLoopState) : RoundLoopState :=
  let rem := s.1.1; let r := s.1.2; let cur := s.2.1; let env := s.2.2
  let pad := env.1.1; let cutCap := env.1.2.1; let balCap := env.1.2.2.1
  let dcLen := env.1.2.2.2.1; let slLen := env.1.2.2.2.2.1
  let x := env.2.1; let norm := env.2.2.1; let xs := env.2.2.2
  let n := x.1.1.1; let m := x.1.1.2.1; let k := x.1.1.2.2.2.1
  let kapNum := x.1.2.1; let kapDen := x.1.2.2.1
  let xiBits := roundSliceBits (r * slLen) k xs
  let dcBits := roundSliceBits (r * slLen + k) dcLen xs
  let ge := (buildGEFn ((x, norm), xiBits)).2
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

private theorem roundTrialStep_preserves_env (dcRun : DualCertFlat × List ℕ → DualCertOut)
    (s : RoundLoopState) :
    (roundTrialStep dcRun s).2.2 = s.2.2 := rfl

private abbrev DcOkIn := DualCertOut × (List ℕ × List ℕ) × RoundLoopState
private def dcOkTest (z : DcOkIn) : Prop := z.1.1.1 = 1 ∧ 1 ≤ z.1.1.2
private instance : DecidablePred dcOkTest :=
  fun z => inferInstanceAs (Decidable (z.1.1.1 = 1 ∧ 1 ≤ z.1.1.2))
private noncomputable def dcOkProbe : CheckedProbe dcOkTest :=
  compile_checked_probe(dcOkTest)

private noncomputable def copy5NatListRegion :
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
    |>.thenDo (copyNatListRegion.first (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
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

private theorem copy5NatListRegion_cost (a : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) :
    copy5NatListRegion.plan.cost a ≤
      7 * (a.1.length + a.2.1.length + a.2.2.1.length + a.2.2.2.1.length + a.2.2.2.2.length) + 30 := by
  dsimp only [copy5NatListRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, copyNatListRegion_cost]
  omega

private noncomputable def copy4NatListRegion :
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

private theorem copy4NatListRegion_cost (a : List ℕ × List ℕ × List ℕ × List ℕ) :
    copy4NatListRegion.plan.cost a ≤
      7 * (a.1.length + a.2.1.length + a.2.2.1.length + a.2.2.2.length) + 25 := by
  dsimp only [copy4NatListRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, copyNatListRegion_cost]
  omega

private def takeCandPred (z : BestCutState × BestCutState) : Prop :=
  z.2.1.1 = 1 ∧ (z.1.1.1 = 0 ∨ z.2.1.2.1 * z.1.1.2.2 < z.1.1.2.1 * z.2.1.2.2)

private instance : DecidablePred takeCandPred := fun z =>
  inferInstanceAs
    (Decidable (z.2.1.1 = 1 ∧ (z.1.1.1 = 0 ∨ z.2.1.2.1 * z.1.1.2.2 < z.1.1.2.1 * z.2.1.2.2)))

private noncomputable def takeCandProbe : CheckedProbe takeCandPred :=
  compile_checked_probe(takeCandPred)

private noncomputable def bestCutUpdateRegion :
    VerifiedRegion (fun z : BestCutState × BestCutState => bestCutUpdate z.1 z.2) :=
  (VerifiedRegion.branch takeCandPred takeCandProbe
    (verified_moving_action(fun z : BestCutState × BestCutState => z.2))
    (verified_moving_action(fun z : BestCutState × BestCutState => z.1)))
    |>.congr (fun z => by
      unfold bestCutUpdate takeCandPred
      by_cases h1 : z.2.1.1 = 1
      · by_cases h2 : z.1.1.1 = 0
        · simp [h1, h2]
        · by_cases h3 : z.2.1.2.1 * z.1.1.2.2 < z.1.1.2.1 * z.2.1.2.2 <;> simp [h1, h2, h3]
      · simp [h1])

private theorem bestCutUpdateRegion_cost (z : BestCutState × BestCutState) :
    bestCutUpdateRegion.plan.cost z = 2 := by
  dsimp only [bestCutUpdateRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost, VerifiedRegion.action_cost]
  split_ifs <;> rfl

private abbrev SweepMidRest :=
  (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × (ℕ × List ℕ) × (ℕ × ℕ) ×
    (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreMeta × List ℕ × List ℕ × RoundNormData × List ℕ

private abbrev SweepMidState := BestCutState × SweepMidRest

private def roundTrialSweep1Fn (z : DcOkIn) : SweepMidState :=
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

private noncomputable def roundTrialSweep1Reg : VerifiedRegion roundTrialSweep1Fn :=
  ((verified_moving_action(fun z : DcOkIn =>
      (((z.2.2.2.2.2.1.1.1.1, z.2.2.2.2.2.2.1.1.2.2.2.2.2.1), z.2.1, z.1), z.2.2)))
    |>.thenDo (roundBuildScoresRegion.first RoundLoopState)
    |>.thenDo (verified_moving_action(fun z : ((ℕ × List ℕ) × (ℕ × List ℕ)) × RoundLoopState =>
      let x := z.2.2.2.2.1
      ((x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1),
       (z.1, z.2.1, z.2.2.1, z.2.2.2.1, x.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2,
        z.2.2.2.2.2.1, z.2.2.2.2.2.2))))
    |>.thenDo (copy5NatListRegion.first
      (((ℕ × List ℕ) × (ℕ × List ℕ)) × (ℕ × ℕ) × BestCutState ×
        (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreMeta × List ℕ × List ℕ × RoundNormData × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) ×
          (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
          (((ℕ × List ℕ) × (ℕ × List ℕ)) × (ℕ × ℕ) × BestCutState ×
            (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreMeta × List ℕ × List ℕ × RoundNormData × List ℕ) =>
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
        ((cur, candP), ((a2, scM, rest.1, caps, rest.2.2.2) : SweepMidRest))))
    |>.thenDo (bestCutUpdateRegion.first SweepMidRest))
    |>.congr (fun _ => rfl)

private theorem roundTrialSweep1Reg_cost (z : DcOkIn) :
    let dcOut := z.1; let gs := z.2.1; let s := z.2.2
    let x := s.2.2.2.1; let norm := s.2.2.2.2.1
    let n := x.1.1.1; let m := x.1.1.2.1
    let kapNum := x.1.2.1; let kapDen := x.1.2.2.1
    let sc := roundBuildScores n norm.1.2.2.2.2.2.1 gs.1 gs.2 dcOut
    roundTrialSweep1Reg.plan.cost z ≤
      roundBuildScoresRegion.plan.cost ((n, norm.1.2.2.2.2.2.1), gs, dcOut) +
      copy5NatListRegion.plan.cost
        (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1) +
      thresholdSweepRegion.plan.cost
        ((n, m, sc.1.1, kapDen, 65536 * kapNum),
         (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, sc.1.2)) + 8 := by
  dsimp only [roundTrialSweep1Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, bestCutUpdateRegion_cost]
  omega

private abbrev SweepEndRest :=
  (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × (ℕ × ℕ) ×
    (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreMeta × List ℕ × List ℕ × RoundNormData × List ℕ

private def roundTrialSweep2Fn (u : SweepMidState) : RoundLoopState :=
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

private noncomputable def roundTrialSweep2Reg : VerifiedRegion roundTrialSweep2Fn :=
  ((verified_moving_action(fun u : SweepMidState =>
      (u.2.1, (u.1, u.2.2))))
    |>.thenDo (copy5NatListRegion.first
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
            (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreMeta × List ℕ × List ℕ × RoundNormData × List ℕ) =>
        let swM := z.1; let a2 := z.2.1; let b1 := z.2.2.1; let rest := z.2.2.2
        let caps := rest.2.1
        let candM := sweepToBestClamped caps.2.1 caps.2.2.1 swM
        ((b1, candM), ((a2, rest) : SweepEndRest))))
    |>.thenDo (bestCutUpdateRegion.first SweepEndRest)
    |>.thenDo (verified_moving_action(fun z : BestCutState × SweepEndRest =>
      let b2 := z.1; let a2 := z.2.1; let hdr := z.2.2.1
      let caps := z.2.2.2.1; let md := z.2.2.2.2.1
      let ePos := z.2.2.2.2.2.1; let eNeg := z.2.2.2.2.2.2.1
      let norm := z.2.2.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2.2.2
      let x : RoundCoreFlat := (md, (a2.1, a2.2.1, a2.2.2.1, a2.2.2.2.1, a2.2.2.2.2, ePos, eNeg))
      (((hdr.1 - 1, hdr.2 + 1), b2, (caps, (x, norm, xs))) : RoundLoopState))))
    |>.congr (fun _ => rfl)

private theorem roundTrialSweep2Reg_cost (u : SweepMidState) :
    let a5 := u.2.1; let scM := u.2.2.1; let md := u.2.2.2.2.2.1
    roundTrialSweep2Reg.plan.cost u ≤
      copy5NatListRegion.plan.cost a5 +
      thresholdSweepRegion.plan.cost
        ((md.1.1, md.1.2.1, scM.1, md.2.2.1, 65536 * md.2.1),
         (a5.1, a5.2.1, a5.2.2.1, a5.2.2.2.1, a5.2.2.2.2, scM.2)) + 7 := by
  dsimp only [roundTrialSweep2Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, bestCutUpdateRegion_cost]
  omega

private def roundTrialSweepFn (z : DcOkIn) : RoundLoopState :=
  roundTrialSweep2Fn (roundTrialSweep1Fn z)

private noncomputable def roundTrialSweepReg : VerifiedRegion roundTrialSweepFn :=
  (roundTrialSweep1Reg.thenDo roundTrialSweep2Reg).congr (fun _ => rfl)

private theorem roundTrialSweepReg_cost (z : DcOkIn) :
    let dcOut := z.1; let gs := z.2.1; let s := z.2.2
    let x := s.2.2.2.1; let norm := s.2.2.2.2.1
    let n := x.1.1.1; let m := x.1.1.2.1
    let kapNum := x.1.2.1; let kapDen := x.1.2.2.1
    let sc := roundBuildScores n norm.1.2.2.2.2.2.1 gs.1 gs.2 dcOut
    roundTrialSweepReg.plan.cost z ≤
      roundBuildScoresRegion.plan.cost ((n, norm.1.2.2.2.2.2.1), gs, dcOut) +
      2 * copy5NatListRegion.plan.cost
        (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1) +
      thresholdSweepRegion.plan.cost
        ((n, m, sc.1.1, kapDen, 65536 * kapNum),
         (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, sc.1.2)) +
      thresholdSweepRegion.plan.cost
        ((n, m, sc.2.1, kapDen, 65536 * kapNum),
         (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, sc.2.2)) + 15 := by
  have h1 := roundTrialSweep1Reg_cost z
  have h2 := roundTrialSweep2Reg_cost (roundTrialSweep1Fn z)
  dsimp only [roundTrialSweepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
  dsimp only [roundTrialSweep1Fn] at h2 ⊢
  omega

private def roundTrialFailFn (z : DcOkIn) : RoundLoopState :=
  let s := z.2.2; (((s.1.1 - 1, s.1.2 + 1), s.2.1, s.2.2) : RoundLoopState)

private noncomputable def roundTrialFailReg : VerifiedRegion roundTrialFailFn :=
  verified_moving_action(roundTrialFailFn)

private theorem roundTrialFailReg_cost (z : DcOkIn) :
    roundTrialFailReg.plan.cost z = 1 := rfl

private def roundTrialPrepFn (s : RoundLoopState) :
    (DualCertFlat × List ℕ) × (List ℕ × List ℕ) × RoundLoopState :=
  let r := s.1.2; let env := s.2.2
  let pad := env.1.1; let dcLen := env.1.2.2.2.1; let slLen := env.1.2.2.2.2.1
  let x := env.2.1; let norm := env.2.2.1; let xs := env.2.2.2
  let k := x.1.1.2.2.2.1
  let xiBits := roundSliceBits (r * slLen) k xs
  let dcBits := roundSliceBits (r * slLen + k) dcLen xs
  let ge := (buildGEFn ((x, norm), xiBits)).2
  let dcIn := roundMakeDualCertFlat x norm ge.2.2 pad
  ((dcIn, dcBits), ((ge.1, ge.2.1), s))

private noncomputable def roundTrialPrepReg : VerifiedRegion roundTrialPrepFn :=
  ((verified_moving_action (fun s : RoundLoopState =>
      let r := s.1.2; let slLen := s.2.2.1.2.2.2.2.1; let k := s.2.2.2.1.1.1.2.2.2.1
      (((r * slLen, k), s.2.2.2.2.2), (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1))))
    |>.thenDo (sliceWinReg.first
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
    |>.thenDo (sliceWinReg.first
      (List ℕ × (ℕ × ℕ) × BestCutState × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreFlat × RoundNormData))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          (List ℕ × (ℕ × ℕ) × BestCutState × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × RoundCoreFlat × RoundNormData) =>
        let xs := z.1.1.2; let dcBits := z.1.2; let xi := z.2.1
        let hdr := z.2.2.1; let cur := z.2.2.2.1; let caps := z.2.2.2.2.1
        let x := z.2.2.2.2.2.1; let norm := z.2.2.2.2.2.2
        ((((x, norm), xi) : BuildGEIn), (dcBits, hdr, cur, caps, xs))))
    |>.thenDo (buildGERegion.first
      (List ℕ × (ℕ × ℕ) × BestCutState × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (BuildGEIn × (List ℕ × List ℕ × List ℕ)) ×
          (List ℕ × (ℕ × ℕ) × BestCutState × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ) =>
        let x := z.1.1.1.1; let norm := z.1.1.1.2
        let gPos := z.1.2.1; let gNeg := z.1.2.2.1; let ell := z.1.2.2.2
        let dcBits := z.2.1; let hdr := z.2.2.1; let cur := z.2.2.2.1
        let caps := z.2.2.2.2.1; let xs := z.2.2.2.2.2
        ((x.2.1, x.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1),
         (x.1, x.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, norm, gPos, gNeg, ell, dcBits,
          hdr, cur, caps, xs))))
    |>.thenDo (copy4NatListRegion.first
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

private theorem roundTrialPrepReg_cost (s : RoundLoopState) :
    let r := s.1.2; let env := s.2.2
    let dcLen := env.1.2.2.2.1; let slLen := env.1.2.2.2.2.1
    let x := env.2.1; let norm := env.2.2.1; let xs := env.2.2.2
    let k := x.1.1.2.2.2.1
    let xiBits := roundSliceBits (r * slLen) k xs
    roundTrialPrepReg.plan.cost s ≤
      (3 * k + 4) + (3 * dcLen + 4) +
      buildGERegion.plan.cost ((x, norm), xiBits) +
      copy4NatListRegion.plan.cost (x.2.1, x.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1) + 15 := by
  dsimp only [roundTrialPrepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((((((1 + (3 * s.2.2.2.1.1.1.2.2.2.1 + 4)) + 1) +
    (3 * s.2.2.1.2.2.2.1 + 4)) + 1) +
    buildGERegion.plan.cost ((s.2.2.2.1, s.2.2.2.2.1),
      roundSliceBits (s.1.2 * s.2.2.1.2.2.2.2.1) s.2.2.2.1.1.1.2.2.2.1 s.2.2.2.2.2)) + 1) +
    copy4NatListRegion.plan.cost (s.2.2.2.1.2.1, s.2.2.2.1.2.2.1,
      s.2.2.2.1.2.2.2.2.1, s.2.2.2.1.2.2.2.2.2.1)) + 1) ≤ _
  omega

/-- Compiled single-trial step region given any compiled `dcReg`. -/
noncomputable def roundTrialStepRegion {dcRun : DualCertFlat × List ℕ → DualCertOut}
    (dcReg : VerifiedRegion dcRun) : VerifiedRegion (roundTrialStep dcRun) :=
  (roundTrialPrepReg
    |>.thenDo (dcReg.first ((List ℕ × List ℕ) × RoundLoopState))
    |>.thenDo (VerifiedRegion.branch dcOkTest dcOkProbe roundTrialSweepReg roundTrialFailReg))
    |>.congr (fun s => by
      unfold roundTrialStep roundTrialPrepFn roundTrialSweepFn roundTrialSweep1Fn
        roundTrialSweep2Fn roundTrialFailFn dcOkTest
      dsimp only
      split_ifs <;> rfl)

private theorem roundTrialStepRegion_cost_eq {dcRun : DualCertFlat × List ℕ → DualCertOut}
    (dcReg : VerifiedRegion dcRun) (s : RoundLoopState) :
    (roundTrialStepRegion dcReg).plan.cost s =
      let p := roundTrialPrepFn s
      let dcOut := dcRun p.1
      roundTrialPrepReg.plan.cost s + dcReg.plan.cost p.1 + 1 +
        (if dcOkTest (dcOut, p.2) then roundTrialSweepReg.plan.cost (dcOut, p.2)
         else roundTrialFailReg.plan.cost (dcOut, p.2)) := by
  dsimp only [roundTrialStepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.branch_cost]
  omega

private theorem sizeOK_pairList {M : ℕ} {xs : List (ℕ × ℕ)}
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

private theorem sweepToBestClamped_sizeOK {m : ℕ} (hm : 0 < m) (cutCap balCap : ℕ)
    (hcut : cutCap < m) (hbal : balCap < m) (out : ThresholdSweepOut)
    (hlen : out.2.length < m)
    (h01 : ∀ p ∈ out.2, p = (0, 0) ∨ p = (1, 0)) :
    SizeOK (4 * m) (sweepToBestClamped cutCap balCap out) := by
  have hlist : SizeOK (4 * m) out.2 :=
    sizeOK_pairList (by omega) (by omega) fun p hp => by
      rcases h01 p hp with rfl | rfl <;> exact ⟨by omega, by omega⟩
  unfold sweepToBestClamped
  refine SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ?_,
    SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ?_, SizeOK.nat_iff.mpr ?_⟩⟩, hlist⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

private theorem thresholdSweep_out_01 (x : ThresholdSweepInput) :
    (thresholdSweep x).2.length = x.1.1 ∧
    ∀ p ∈ (thresholdSweep x).2, p = (0, 0) ∨ p = (1, 0) := by
  unfold thresholdSweep
  dsimp only
  refine ⟨by simp, fun p hp => ?_⟩
  simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨v, _, rfl⟩ := hp
  split_ifs <;> simp

private def roundLoopBound {dcRun : DualCertFlat × List ℕ → DualCertOut}
    (dcReg : VerifiedRegion dcRun) :
    IterationBound (Kernel.call (roundTrialStep dcRun) (roundTrialStepRegion dcReg).plan.cost) where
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
    have hcut_lt : s.2.2.1.2.1 < m := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hcaps).2).1
    have hbal_lt : s.2.2.1.2.2.1 < m :=
      SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hcaps).2).2).1
    have hn_lt : s.2.2.2.1.1.1.1 < m := by
      have h1 := (SizeOK.pair_iff.mp henv).2
      have h2 := (SizeOK.pair_iff.mp h1).1
      have h3 := (SizeOK.pair_iff.mp h2).1
      have h4 := (SizeOK.pair_iff.mp h3).1
      exact SizeOK.nat_iff.mp (SizeOK.pair_iff.mp h4).1
    have hupd : ∀ a b : BestCutState, SizeOK (4 * m) a → SizeOK (4 * m) b →
        SizeOK (4 * m) (bestCutUpdate a b) := by
      intro a b ha hb; unfold bestCutUpdate; split_ifs <;> assumption
    unfold roundTrialStep; dsimp only
    refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), ?_, henv⟩
    split_ifs
    · set x := s.2.2.2.1
      set norm := s.2.2.2.2.1
      set xs := s.2.2.2.2.2
      set xiBits := roundSliceBits (s.1.2 * s.2.2.1.2.2.2.2.1) x.1.1.2.2.2.1 xs
      set dcBits := roundSliceBits (s.1.2 * s.2.2.1.2.2.2.2.1 + x.1.1.2.2.2.1) s.2.2.1.2.2.2.1 xs
      set ge := (buildGEFn ((x, norm), xiBits)).2
      set dcOut := dcRun (roundMakeDualCertFlat x norm ge.2.2 s.2.2.1.1, dcBits)
      set sc := roundBuildScores x.1.1.1 norm.1.2.2.2.2.2.1 ge.1 ge.2.1 dcOut
      have hp := thresholdSweep_out_01
        ((x.1.1.1, x.1.1.2.1, sc.1.1, x.1.2.2.1, 65536 * x.1.2.1),
         (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, sc.1.2))
      have hP := sweepToBestClamped_sizeOK hm s.2.2.1.2.1 s.2.2.1.2.2.1 hcut_lt hbal_lt _
        (by rw [hp.1]; exact hn_lt) hp.2
      have hm' := thresholdSweep_out_01
        ((x.1.1.1, x.1.1.2.1, sc.2.1, x.1.2.2.1, 65536 * x.1.2.1),
         (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, sc.2.2))
      have hM := sweepToBestClamped_sizeOK hm s.2.2.1.2.1 s.2.2.1.2.2.1 hcut_lt hbal_lt _
        (by rw [hm'.1]; exact hn_lt) hm'.2
      exact hupd _ _ (hupd _ _ hcur hP) hM
    · exact hcur
  fits := by
    intro m t s _ hst
    obtain ⟨_, hrem, hr, hcur, henv⟩ := hst
    change SizeOK (((m + m) + (m + m)) + 2 * t) s
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), hr.widen (by omega)⟩,
      SizeOK.pair_iff.mpr ⟨hcur.widen (by omega), henv.widen (by omega)⟩⟩

private instance : Growth roundLoopRem := by unfold roundLoopRem; infer_instance

private noncomputable def roundLoopRegion {dcRun : DualCertFlat × List ℕ → DualCertOut}
    (dcReg : VerifiedRegion dcRun) :
    VerifiedRegion (Countdown.output roundLoopRem roundLoopFlag (roundTrialStep dcRun)) :=
  VerifiedRegion.countdown roundLoopRem roundLoopFlag (roundTrialStep dcRun)
    (roundTrialStepRegion dcReg)
    (compile_checked_probe(Countdown.more roundLoopRem roundLoopFlag))
    (fun s _ => by unfold roundLoopRem roundTrialStep; rfl)
    (roundLoopBound dcReg)

private def sumCVCapStep (x : RoundCoreFlat) (acc v : ℕ) : ℕ := acc + x.2.2.2.2.1.getD v 0
private def sumCECapStep (x : RoundCoreFlat) (acc e : ℕ) : ℕ := acc + x.2.2.2.2.2.1.getD e 0
private def sumCVWork (z : RoundCoreFlat × ℕ) : ℕ := 4 * z.1.1.1.1 + 3
private def sumCEWork (z : RoundCoreFlat × ℕ) : ℕ := 4 * z.1.1.1.2.1 + 3
private instance : Growth sumCVWork := by unfold sumCVWork; infer_instance
private instance : Growth sumCEWork := by unfold sumCEWork; infer_instance

private noncomputable def sumCVFoldReg :
    VerifiedRegion (fun z : RoundCoreFlat × ℕ => (z.1, (List.range z.1.1.1.1).foldl (sumCVCapStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun x : RoundCoreFlat => x.1.1.1) sumCVCapStep,
    sumCVWork, foldPlan_cost (fun x : RoundCoreFlat => x.1.1.1) sumCVCapStep)

private noncomputable def sumCEFoldReg :
    VerifiedRegion (fun z : RoundCoreFlat × ℕ => (z.1, (List.range z.1.1.1.2.1).foldl (sumCECapStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun x : RoundCoreFlat => x.1.1.2.1) sumCECapStep,
    sumCEWork, foldPlan_cost (fun x : RoundCoreFlat => x.1.1.2.1) sumCECapStep)

private def zeroPairWord (_n _i : ℕ) : ℕ × ℕ := (0, 0)
private def zeroPairWork (n : ℕ) : ℕ := 3 * n + 4
private instance : Growth zeroPairWork := by unfold zeroPairWork; infer_instance

private noncomputable def zeroPairFillReg :
    VerifiedRegion (fun n : ℕ => (n, (List.range n).map (zeroPairWord n))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) zeroPairWord,
    zeroPairWork, fill_cost (fun n : ℕ => n) zeroPairWord)

private def roundCorePrep1Fn (p : RoundCoreFlat × List ℕ) :
    ℕ × (ℕ × ℕ × ℕ × RoundCoreFlat × RoundNormData × List ℕ) :=
  let x := p.1; let xs := p.2
  let norm := roundComputeNorm x
  let n := x.1.1.1; let m := x.1.1.2.1; let U := x.1.1.2.2.1; let k := x.1.1.2.2.2.1
  let den := x.1.1.2.2.2.2; let kapNum := x.1.2.1; let kapDen := x.1.2.2.1
  let delNum := x.1.2.2.2.1; let delDen := x.1.2.2.2.2
  let cVSum := (List.range n).foldl (sumCVCapStep x) 0
  let cESum := (List.range m).foldl (sumCECapStep x) 0
  let dR := 2 * (2 + n + m + U)
  let pad := 128 + dR + 2 * k + den + kapNum + kapDen + delNum + delDen + norm.1.2.2.2.2.2.2.2
  let rDcCap := roundDcRCap x norm pad
  (rDcCap, (pad, cVSum + cESum + 2, norm.1.1 + 2, x, norm, xs))

private noncomputable def roundCorePrep1Region : VerifiedRegion roundCorePrep1Fn :=
  ((roundComputeNormKeepRegion.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (RoundCoreFlat × RoundNormData) × List ℕ => ((z.1.1, (0 : ℕ)), (z.1.2, z.2))))
    |>.thenDo (sumCVFoldReg.first (RoundNormData × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (RoundCoreFlat × ℕ) × (RoundNormData × List ℕ) =>
        ((z.1.1, (0 : ℕ)), (z.1.2, z.2.1, z.2.2))))
    |>.thenDo (sumCEFoldReg.first (ℕ × RoundNormData × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (RoundCoreFlat × ℕ) × (ℕ × RoundNormData × List ℕ) =>
        let x := z.1.1; let cESum := z.1.2; let cVSum := z.2.1
        let norm := z.2.2.1; let xs := z.2.2.2
        let n := x.1.1.1; let m := x.1.1.2.1; let U := x.1.1.2.2.1; let k := x.1.1.2.2.2.1
        let den := x.1.1.2.2.2.2; let kapNum := x.1.2.1; let kapDen := x.1.2.2.1
        let delNum := x.1.2.2.2.1; let delDen := x.1.2.2.2.2
        let dR := 2 * (2 + n + m + U)
        let pad := 128 + dR + 2 * k + den + kapNum + kapDen + delNum + delDen + norm.1.2.2.2.2.2.2.2
        let rDcCap := roundDcRCap x norm pad
        (rDcCap, (pad, cVSum + cESum + 2, norm.1.1 + 2, x, norm, xs)))))
    |>.congr (fun _ => rfl)

private theorem roundCorePrep1Region_cost (p : RoundCoreFlat × List ℕ) :
    roundCorePrep1Region.plan.cost p ≤
      roundComputeNormKeepRegion.plan.cost p.1 + (4 * p.1.1.1.1 + 3) + (4 * p.1.1.1.2.1 + 3) + 5 := by
  dsimp only [roundCorePrep1Region]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((roundComputeNormKeepRegion.plan.cost p.1 + 1) + (4 * p.1.1.1.1 + 3)) + 1) +
    (4 * p.1.1.1.2.1 + 3)) + 1 ≤ _
  omega

private def roundCorePrep2Fn (a C_dc d_dc : ℕ)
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

private noncomputable def roundCorePrep2Region (a C_dc d_dc : ℕ) :
    VerifiedRegion (roundCorePrep2Fn a C_dc d_dc) :=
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
    |>.thenDo (zeroPairFillReg.first RoundEnv)
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List (ℕ × ℕ)) × RoundEnv =>
        (((z.2.1.2.2.2.2.2, 0), ((0, 0, 0), z.1.2), z.2) : RoundLoopState))))
    |>.congr (fun _ => rfl)

private theorem roundCorePrep2Region_cost (a C_dc d_dc : ℕ)
    (u : ℕ × (ℕ × ℕ × ℕ × RoundCoreFlat × RoundNormData × List ℕ)) :
    (roundCorePrep2Region a C_dc d_dc).plan.cost u ≤
      ceilLogRegion.plan.cost u.1 + (powNatRegion d_dc).plan.cost (Nat.clog 2 u.1 + 1) +
      ceilLogRegion.plan.cost u.2.1 + (3 * u.2.2.2.2.1.1.1.1 + 4) + 12 := by
  dsimp only [roundCorePrep2Region]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, BlockFlow.MaxFlow.Public.Write.scalar_cost]
  change ((((((((((ceilLogRegion.plan.cost u.1 + 1) +
    (powNatRegion d_dc).plan.cost (Nat.clog 2 u.1 + 1)) + 1) +
    ceilLogRegion.plan.cost u.2.1) + 1) + 1) + 1) + 1) + 1) +
    (3 * u.2.2.2.2.1.1.1.1 + 4)) + 1 ≤ _
  omega

private def roundCorePostFn (s : RoundLoopState) : Output :=
  (s.2.1.1.1, 1, s.2.1.2, [])

private noncomputable def roundCorePostRegion : VerifiedRegion roundCorePostFn :=
  ((verified_moving_action(fun s : RoundLoopState => ((0 : ℕ), (s.2.1.1.1, s.2.1.2))))
    |>.thenDo (zeroPairFillReg.first (ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ)) =>
        (((z.2.1, 1, z.2.2, z.1.2)) : Output))))
    |>.congr (fun _ => rfl)

private theorem roundCorePostRegion_cost (s : RoundLoopState) :
    roundCorePostRegion.plan.cost s = 6 := by
  dsimp only [roundCorePostRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((1 + (3 * 0 + 4)) + 1) = 6
  rfl

/-- Pure functional rounding core: `((x, xs) : RoundCoreFlat × List ℕ) ↦ Output`. -/
def roundCoreFn (a C_dc d_dc : ℕ) (dcRun : DualCertFlat × List ℕ → DualCertOut)
    (p : RoundCoreFlat × List ℕ) : Output :=
  let s0 := roundCorePrep2Fn a C_dc d_dc (roundCorePrep1Fn p)
  roundCorePostFn (Countdown.output roundLoopRem roundLoopFlag (roundTrialStep dcRun) s0)

/-- Compiled `VerifiedRegion` implementing `roundCoreFn`. -/
noncomputable def roundCoreRegionImpl (a C_dc d_dc : ℕ)
    {dcRun : DualCertFlat × List ℕ → DualCertOut} (dcReg : VerifiedRegion dcRun) :
    VerifiedRegion (roundCoreFn a C_dc d_dc dcRun) :=
  ((roundCorePrep1Region.thenDo (roundCorePrep2Region a C_dc d_dc))
    |>.thenDo (roundLoopRegion dcReg)
    |>.thenDo roundCorePostRegion)
    |>.congr (fun _ => rfl)

private theorem roundCoreRegionImpl_cost_eq (a C_dc d_dc : ℕ)
    {dcRun : DualCertFlat × List ℕ → DualCertOut} (dcReg : VerifiedRegion dcRun)
    (p : RoundCoreFlat × List ℕ) :
    (roundCoreRegionImpl a C_dc d_dc dcReg).plan.cost p =
      roundCorePrep1Region.plan.cost p +
      (roundCorePrep2Region a C_dc d_dc).plan.cost (roundCorePrep1Fn p) +
      (roundLoopRegion dcReg).plan.cost (roundCorePrep2Fn a C_dc d_dc (roundCorePrep1Fn p)) + 6 := by
  dsimp only [roundCoreRegionImpl]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, roundCorePostRegion_cost]

private theorem roundCore_pad_and_cap (I : RoundCoreData) (hI : I.Valid) :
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

private theorem roundCore_bits_to_xi (k : ℕ) (xs : List ℕ) (off : ℕ) :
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

private theorem roundCore_binary_flag (a C_dc d_dc : ℕ)
    (dcRun : DualCertFlat × List ℕ → DualCertOut) (p : RoundCoreFlat × List ℕ) :
    (roundCoreFn a C_dc d_dc dcRun p).1 = 0 ∨ (roundCoreFn a C_dc d_dc dcRun p).1 = 1 := by
  have hinv : ∀ (t : ℕ) (s : RoundLoopState),
      (s.2.1.1.1 = 0 ∨ s.2.1.1.1 = 1) →
      (Countdown.run roundLoopFlag (roundTrialStep dcRun) t s).2.1.1.1 = 0 ∨
      (Countdown.run roundLoopFlag (roundTrialStep dcRun) t s).2.1.1.1 = 1 := by
    intro t
    induction t with
    | zero => intro s hs; exact hs
    | succ t ih =>
      intro s hs
      simp only [Countdown.run, roundLoopFlag, ↓reduceIte]
      apply ih
      unfold roundTrialStep; dsimp only
      split_ifs
      · have hcl : ∀ c b sw, (sweepToBestClamped c b sw).1.1 = 0 ∨
            (sweepToBestClamped c b sw).1.1 = 1 := by
          intro c b sw; unfold sweepToBestClamped; dsimp only; split_ifs <;> simp
        have hup : ∀ a b : BestCutState, (a.1.1 = 0 ∨ a.1.1 = 1) → (b.1.1 = 0 ∨ b.1.1 = 1) →
            (bestCutUpdate a b).1.1 = 0 ∨ (bestCutUpdate a b).1.1 = 1 := by
          intro a b ha hb; unfold bestCutUpdate; split_ifs <;> assumption
        exact hup _ _ (hup _ _ hs (hcl _ _ _)) (hcl _ _ _)
      · exact hs
  unfold roundCoreFn; dsimp only [roundCorePostFn, Countdown.output, roundLoopRem]
  exact hinv _ _ (Or.inl rfl)

private theorem dualCertOut_le_inputMetric (o : DualCertOut) :
    o.1.2 ≤ inputMetric o ∧
    (∀ v : ℕ, o.2.1.getD v 0 ≤ inputMetric o) ∧
    (∀ v : ℕ, o.2.2.getD v 0 ≤ inputMetric o) := by
  rcases o with ⟨⟨flag, Dphi⟩, ⟨phiP, phiN⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · have h1 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_fst_le (flag, Dphi) (phiP, phiN)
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
      have h3 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le (flag, Dphi) (phiP, phiN)
      exact (h1.trans h2).trans h3
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  · intro v
    dsimp only
    by_cases hv : v < phiN.length
    · rw [List.getD_eq_getElem _ _ hv]
      have h1 := BlockFlow.Word.Program.RefineRegion.ReplayHelpers.list_mem_le_inputMetric_nat
        (List.getElem_mem hv)
      have h2 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le phiP phiN
      have h3 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le (flag, Dphi) (phiP, phiN)
      exact (h1.trans h2).trans h3
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

private theorem roundCore_sweep_step_cost (C_dcm d_dcm d_dcc d_dc : ℕ)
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
    roundTrialSweepReg.plan.cost
      (dcOut, (((buildGEFn ((I.toFlat, norm), xiBits)).2.1,
        (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1), (hdr, cur, env))) ≤
      (1500 + 100 * (C_sc.log2 + d_sc + 5)) * (I.d.n + I.d.m + 1) * (I.k + 1) *
        (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := by
  intro norm env d_sc C_sc
  have hR128 : 128 ≤ I.R := hI.R_ge_128
  have hlog1 : 1 ≤ Nat.clog 2 I.R + 1 := by omega
  have hlog1_zero : (1 : ℕ).log2 = 0 := rfl
  have hnorm_poly := roundComputeNorm_poly I hI
  have hge_eq := buildGEFn_eq I.toFlat xiBits
  have hpow_1 : Nat.clog 2 I.R + 1 ≤ (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := by
    calc Nat.clog 2 I.R + 1 = (Nat.clog 2 I.R + 1) ^ 1 := (pow_one _).symm
      _ ≤ (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := Nat.pow_le_pow_right hlog1 (by omega)
  have hmet := dualCertOut_le_inputMetric dcOut
  have hDphi_le : dcOut.1.2 ≤ inputMetric dcOut := hmet.1
  have hphiP_le : ∀ v : ℕ, dcOut.2.1.getD v 0 ≤ inputMetric dcOut := hmet.2.1
  have hphiN_le : ∀ v : ℕ, dcOut.2.2.getD v 0 ≤ inputMetric dcOut := hmet.2.2
  have hg_ub := (roundBuildG_eq I hI ξ).2
  have hsc_le :
      let sc := roundBuildScores I.d.n norm.1.2.2.2.2.2.1
        (buildGEFn ((I.toFlat, norm), xiBits)).2.1
        (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1 dcOut
      sc.1.1 ≤ C_sc * I.R ^ d_sc ∧ sc.2.1 ≤ C_sc * I.R ^ d_sc := by
    intro sc
    have hDg_le : norm.1.2.2.2.2.2.1 ≤ 1100 * I.R ^ 11 := hnorm_poly.2.2.2.2.2.1
    have hgM_le : norm.1.2.2.2.2.2.2.1 ≤ 200000 * I.R ^ 13 := hnorm_poly.2.2.2.2.2.2.2
    have hterm_le : ∀ v < I.d.n,
        (dcOut.2.1.getD v 0 + dcOut.2.2.getD v 0) * norm.1.2.2.2.2.2.1 +
        ((buildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 +
         (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0) * dcOut.1.2 ≤
        450000 * C_dcm * 3 ^ d_dcm * I.R ^ d_sc := by
      intro v hv
      have hp1 := (hphiP_le v).trans hdcOut_met
      have hp2 := (hphiN_le v).trans hdcOut_met
      have hd1 := hDphi_le.trans hdcOut_met
      have hg12 : (buildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 ≤ norm.1.2.2.2.2.2.2.1 ∧
          (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0 ≤ norm.1.2.2.2.2.2.2.1 := by
        rw [hge_eq]; simpa [hxi_eq] using hg_ub ⟨v, hv⟩
      have ha : (dcOut.2.1.getD v 0 + dcOut.2.2.getD v 0) * norm.1.2.2.2.2.2.1 ≤
          2200 * C_dcm * 3 ^ d_dcm * I.R ^ (16 * d_dcm + 11) := by
        calc _ ≤ (2 * (C_dcm * 3 ^ d_dcm * I.R ^ (16 * d_dcm))) * (1100 * I.R ^ 11) :=
              Nat.mul_le_mul (by omega) hDg_le
          _ = 2200 * C_dcm * 3 ^ d_dcm * I.R ^ (16 * d_dcm + 11) := by rw [pow_add]; ring
      have hb : ((buildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 +
          (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0) * dcOut.1.2 ≤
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
      have aux : ∀ m0, m0 ≤ I.d.n → (List.range m0).foldl (fun acc v => max acc (f v)) 0 ≤ B := by
        intro m0 hm0; induction m0 with
        | zero => simp
        | succ m0 ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact max_le (ih (by omega)) (hf m0 (by omega))
      exact aux I.d.n le_rfl
    have hnmP : (List.range I.d.n).foldl (fun acc v =>
        max acc (dcOut.2.2.getD v 0 * norm.1.2.2.2.2.2.1 +
          (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0 * dcOut.1.2)) 0 ≤
        450000 * C_dcm * 3 ^ d_dcm * I.R ^ d_sc :=
      hfold_ub _ _ fun v hv => by
        have ht := hterm_le v hv
        have h1 : dcOut.2.2.getD v 0 * norm.1.2.2.2.2.2.1 ≤
            (dcOut.2.1.getD v 0 + dcOut.2.2.getD v 0) * norm.1.2.2.2.2.2.1 :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0 * dcOut.1.2 ≤
            ((buildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 +
             (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0) * dcOut.1.2 :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    have hnmM : (List.range I.d.n).foldl (fun acc v =>
        max acc (dcOut.2.2.getD v 0 * norm.1.2.2.2.2.2.1 +
          (buildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 * dcOut.1.2)) 0 ≤
        450000 * C_dcm * 3 ^ d_dcm * I.R ^ d_sc :=
      hfold_ub _ _ fun v hv => by
        have ht := hterm_le v hv
        have h1 : dcOut.2.2.getD v 0 * norm.1.2.2.2.2.2.1 ≤
            (dcOut.2.1.getD v 0 + dcOut.2.2.getD v 0) * norm.1.2.2.2.2.2.1 :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (buildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 * dcOut.1.2 ≤
            ((buildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 +
             (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0) * dcOut.1.2 :=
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
      have h2 : (buildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 * dcOut.1.2 ≤
          ((buildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 +
           (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0) * dcOut.1.2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · refine (hfold_ub _ _ fun v hv => ?_).trans hC_ge
      rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
      have ht := hterm_le v hv
      have h1 : dcOut.2.1.getD v 0 * norm.1.2.2.2.2.2.1 ≤
          (dcOut.2.1.getD v 0 + dcOut.2.2.getD v 0) * norm.1.2.2.2.2.2.1 :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0 * dcOut.1.2 ≤
          ((buildGEFn ((I.toFlat, norm), xiBits)).2.1.getD v 0 +
           (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1.getD v 0) * dcOut.1.2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  have hsc_c := roundBuildScoresRegion_cost
    ((I.d.n, norm.1.2.2.2.2.2.1),
     ((buildGEFn ((I.toFlat, norm), xiBits)).2.1, (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1),
     dcOut)
  have hcp5 := copy5NatListRegion_cost
    (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1, I.toFlat.2.2.2.2.2.1)
  set sc := roundBuildScores I.d.n norm.1.2.2.2.2.2.1
    (buildGEFn ((I.toFlat, norm), xiBits)).2.1 (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1 dcOut
  have hsw_reg : roundTrialSweepReg.plan.cost
      (dcOut, (((buildGEFn ((I.toFlat, norm), xiBits)).2.1,
        (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1), (hdr, cur, env))) ≤
      roundBuildScoresRegion.plan.cost
        ((I.d.n, norm.1.2.2.2.2.2.1),
         ((buildGEFn ((I.toFlat, norm), xiBits)).2.1,
          (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1), dcOut) +
      2 * copy5NatListRegion.plan.cost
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
    roundTrialSweepReg_cost
      (dcOut, (((buildGEFn ((I.toFlat, norm), xiBits)).2.1,
        (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1), (hdr, cur, env)))
  have hswP := thresholdSweepRegion_cost
    ((I.d.n, I.d.m, sc.1.1, I.kapDen, 65536 * I.kapNum),
     (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
      I.toFlat.2.2.2.2.2.1, sc.1.2))
  have hswM := thresholdSweepRegion_cost
    ((I.d.n, I.d.m, sc.2.1, I.kapDen, 65536 * I.kapNum),
     (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
      I.toFlat.2.2.2.2.2.1, sc.2.2))
  have hlogP : sc.1.1.log2 + 1 ≤ (C_sc.log2 + d_sc + 2) * (Nat.clog 2 I.R + 1) := by
    have h := log2_le_poly _ hsc_le.1
    have h1 : C_sc.log2 + 2 ≤ (C_sc.log2 + 2) * (Nat.clog 2 I.R + 1) :=
      Nat.le_mul_of_pos_right _ hlog1
    have h2 : d_sc * Nat.clog 2 I.R ≤ d_sc * (Nat.clog 2 I.R + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hd : (C_sc.log2 + d_sc + 2) * (Nat.clog 2 I.R + 1) =
        (C_sc.log2 + 2) * (Nat.clog 2 I.R + 1) + d_sc * (Nat.clog 2 I.R + 1) := by ring
    omega
  have hlogM : sc.2.1.log2 + 1 ≤ (C_sc.log2 + d_sc + 2) * (Nat.clog 2 I.R + 1) := by
    have h := log2_le_poly _ hsc_le.2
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
    have h := log2_le_poly _ hnR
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
       ((buildGEFn ((I.toFlat, norm), xiBits)).2.1, (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1),
       dcOut) +
      2 * copy5NatListRegion.plan.cost
        (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.1, I.toFlat.2.2.2.2.1,
          I.toFlat.2.2.2.2.2.1) + 15 ≤
      500 * ((I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1)) := by
    dsimp only at hsc_c hcp5
    rw [hlen5.1, hlen5.2.1, hlen5.2.2.1, hlen5.2.2.2.1, hlen5.2.2.2.2] at hcp5
    have := Nat.mul_le_mul_left 500 hnm_log; omega
  have htot1 : roundTrialSweepReg.plan.cost
      (dcOut, (((buildGEFn ((I.toFlat, norm), xiBits)).2.1,
        (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1), (hdr, cur, env))) ≤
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
  calc _ ≤ (1500 + 100 * (C_sc.log2 + d_sc + 5)) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) := htot1
    _ ≤ (1500 + 100 * (C_sc.log2 + d_sc + 5)) * ((I.d.n + I.d.m + 1) * (I.k + 1)) *
          (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hmul_k) hpow_1
    _ = _ := by ring

private theorem roundCore_trialStep_cost (a C_dc0 d_dc0 C_dcc0 d_dcc0 C_dcm0 d_dcm0 : ℕ)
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
    let cVSum := (List.range I.d.n).foldl (sumCVCapStep I.toFlat) 0
    let cESum := (List.range I.d.m).foldl (sumCECapStep I.toFlat) 0
    let env : RoundEnv := ((pad, cVSum + cESum + 2, norm.1.1 + 2, dcLen, slLen, numTrials), (I.toFlat, norm, xs))
    s.2.2 = env →
    (roundTrialStepRegion dcReg).plan.cost s ≤
      C_step * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := by
  intro C_dc d_dc C_dcc d_dcc C_dcm d_dcm d_sc C_sc C_step norm pad rDcCap dcLen slLen
    numTrials cVSum cESum env hs_env
  have hR128 : 128 ≤ I.R := hI.R_ge_128
  have hlog1 : 1 ≤ Nat.clog 2 I.R + 1 := by omega
  have hpc := roundCore_pad_and_cap I hI
  have hpad_eq : pad = I.R := hpc.1
  have hrDcCap_le : rDcCap ≤ I.R ^ 16 := hpc.2.1
  have hlogDcCap : Nat.clog 2 rDcCap + 1 ≤ 17 * (Nat.clog 2 I.R + 1) := hpc.2.2
  have hdcLen_le : dcLen ≤ C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by
    dsimp only [dcLen]
    calc C_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 rDcCap + 1) ^ d_dc
        ≤ C_dc * (I.d.n + I.d.m + 1) * (17 * (Nat.clog 2 I.R + 1)) ^ d_dc :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlogDcCap d_dc)
      _ = C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by
          rw [Nat.mul_pow]; ring
  rcases s with ⟨hdr, cur, env'⟩
  dsimp only at hs_env
  subst hs_env
  rw [roundTrialStepRegion_cost_eq dcReg (hdr, cur, env)]
  set r := hdr.2
  set xiBits := roundSliceBits (r * slLen) I.k xs
  set dcBits := roundSliceBits (r * slLen + I.k) dcLen xs
  have hxi_eq : xiBits =
      (List.ofFn fun j : Fin I.k => decide (xs.getD (r * slLen + j.val) 0 ≠ 0)).map
        (fun b => if b then 1 else 0) := roundCore_bits_to_xi I.k xs (r * slLen)
  set ξ : Fin I.k → Bool := fun j => decide (xs.getD (r * slLen + j.val) 0 ≠ 0)
  set I_dc := roundMakeDualCertData I norm xiBits pad
  have hIdc_v : I_dc.Valid := roundMakeDualCertData_valid I hI xiBits (pad := pad) (by omega)
  have hge_eq := buildGEFn_eq I.toFlat xiBits
  have hdcFlat_eq : roundMakeDualCertFlat I.toFlat norm
      (buildGEFn ((I.toFlat, norm), xiBits)).2.2.2 pad = I_dc.toFlat := by
    rw [hge_eq]; exact roundMakeDualCertFlat_eq I norm xiBits pad
  have hIdc_R : I_dc.R ≤ rDcCap := by
    have := (roundMakeDualCertData_R_bounds I hI ξ (pad := pad) (by omega)).2
    simpa [I_dc, hxi_eq] using this
  have hlogIdc : Nat.clog 2 I_dc.R + 1 ≤ 17 * (Nat.clog 2 I.R + 1) :=
    (Nat.add_le_add_right (Nat.clog_mono_right 2 hIdc_R) 1).trans hlogDcCap
  have hdc_cost := hDC_cost I_dc hIdc_v dcBits
  have hdc_met := hDC_met I_dc hIdc_v dcBits
  have hprep_c := roundTrialPrepReg_cost (hdr, cur, env)
  have hge_c := buildGERegion_cost ((I.toFlat, norm), xiBits)
  have hcp4 := copy4NatListRegion_cost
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
        ≤ C_dcc0 * (I.d.n + I.d.m + dcBits.length + 1) * (Nat.clog 2 I_dc.R + 1) ^ d_dcc0 := hdc_cost
      _ ≤ C_dcc * ((C_dc + 2) * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc) *
            (17 ^ d_dcc * (Nat.clog 2 I.R + 1) ^ d_dcc) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) hsum) hpow_c
      _ = C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc) * (I.d.n + I.d.m + 1) *
            (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc) := by rw [pow_add, pow_add]; ring
  have hpre_bound :
      roundTrialPrepReg.plan.cost (hdr, cur, env) + dcReg.plan.cost (I_dc.toFlat, dcBits) + 2 ≤
      (500 + 10 * C_dc * 17 ^ d_dc + 100 * C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc)) *
        (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := by
    have hlen4 : I.toFlat.2.1.length = I.d.m ∧ I.toFlat.2.2.1.length = I.d.m ∧
        I.toFlat.2.2.2.2.1.length = I.d.n ∧ I.toFlat.2.2.2.2.2.1.length = I.d.m := by
      simp [RoundCoreData.toFlat]
    have hdc_fin : dcReg.plan.cost (I_dc.toFlat, dcBits) ≤
        C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc) * (I.d.n + I.d.m + 1) * (I.k + 1) *
          (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := by
      have h1 : (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc) ≤ (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) :=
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
    have hlin_fin : (3 * I.k + 4) + 4 + buildGERegion.plan.cost ((I.toFlat, norm), xiBits) +
        copy4NatListRegion.plan.cost (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.2.1,
          I.toFlat.2.2.2.2.2.1) + 17 ≤
        500 * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := by
      have h0 : (3 * I.k + 4) + 4 + buildGERegion.plan.cost ((I.toFlat, norm), xiBits) +
          copy4NatListRegion.plan.cost (I.toFlat.2.1, I.toFlat.2.2.1, I.toFlat.2.2.2.2.1,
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
        have hcp4' : copy4NatListRegion.plan.cost (I.toFlat.2.1, I.toFlat.2.2.1,
            I.toFlat.2.2.2.2.1, I.toFlat.2.2.2.2.2.1) ≤
            7 * (I.d.m + I.d.m + I.d.n + I.d.m) + 25 := by
          rw [hlen4.1, hlen4.2.1, hlen4.2.2.1, hlen4.2.2.2] at hcp4; exact hcp4
        have hge' : buildGERegion.plan.cost ((I.toFlat, norm), xiBits) ≤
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
    have hprep' : roundTrialPrepReg.plan.cost (hdr, cur, env) ≤
        (3 * I.k + 4) + (3 * dcLen + 4) +
        buildGERegion.plan.cost ((I.toFlat, norm), xiBits) +
        copy4NatListRegion.plan.cost (I.toFlat.2.1, I.toFlat.2.2.1,
          I.toFlat.2.2.2.2.1, I.toFlat.2.2.2.2.2.1) + 15 := hprep_c
    omega
  dsimp only [roundTrialPrepFn, env]
  change roundTrialPrepReg.plan.cost (hdr, cur, env) +
    dcReg.plan.cost (roundMakeDualCertFlat I.toFlat norm
      (buildGEFn ((I.toFlat, norm), xiBits)).2.2.2 pad, dcBits) + 1 +
    (if dcOkTest (dcRun (roundMakeDualCertFlat I.toFlat norm
        (buildGEFn ((I.toFlat, norm), xiBits)).2.2.2 pad, dcBits),
        (((buildGEFn ((I.toFlat, norm), xiBits)).2.1,
          (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1), (hdr, cur, env)))
      then roundTrialSweepReg.plan.cost (dcRun (roundMakeDualCertFlat I.toFlat norm
        (buildGEFn ((I.toFlat, norm), xiBits)).2.2.2 pad, dcBits),
        (((buildGEFn ((I.toFlat, norm), xiBits)).2.1,
          (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1), (hdr, cur, env)))
      else roundTrialFailReg.plan.cost (dcRun (roundMakeDualCertFlat I.toFlat norm
        (buildGEFn ((I.toFlat, norm), xiBits)).2.2.2 pad, dcBits),
        (((buildGEFn ((I.toFlat, norm), xiBits)).2.1,
          (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1), (hdr, cur, env)))) ≤ _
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
        roundTrialSweepReg.plan.cost
          (dcOut, (((buildGEFn ((I.toFlat, norm), xiBits)).2.1,
            (buildGEFn ((I.toFlat, norm), xiBits)).2.2.1), (hdr, cur, env))) ≤
        (1500 + 100 * (C_sc.log2 + d_sc + 5)) * (I.d.n + I.d.m + 1) * (I.k + 1) *
          (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) :=
      roundCore_sweep_step_cost C_dcm d_dcm d_dcc d_dc I hI hdr cur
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
  · rw [roundTrialFailReg_cost]
    have hle : 500 + 10 * C_dc * 17 ^ d_dc + 100 * C_dcc * (C_dc + 2) * 17 ^ (d_dcc + d_dc) ≤
        C_step := by dsimp only [C_step]; omega
    have hmul := Nat.mul_le_mul_right ((Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1))
      (Nat.mul_le_mul_right (I.k + 1) (Nat.mul_le_mul_right (I.d.n + I.d.m + 1) hle))
    omega

private theorem roundCore_cost_bound (a C_dc0 d_dc0 C_dcc0 d_dcc0 C_dcm0 d_dcm0 : ℕ)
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
    (roundCoreRegionImpl a C_dc d_dc dcReg).plan.cost (I.toFlat, xs) ≤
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
  have hpc := roundCore_pad_and_cap I hI
  have hpad_eq : pad = I.R := hpc.1
  have hrDcCap_le : rDcCap ≤ I.R ^ 16 := hpc.2.1
  have hlogDcCap : Nat.clog 2 rDcCap + 1 ≤ 17 * (Nat.clog 2 I.R + 1) := hpc.2.2
  set dcLen := C_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 rDcCap + 1) ^ d_dc
  set slLen := I.k + dcLen
  set numTrials := 8192 * (a + 1) * (Nat.clog 2 pad + 1)
  set cVSum := (List.range I.d.n).foldl (sumCVCapStep I.toFlat) 0
  set cESum := (List.range I.d.m).foldl (sumCECapStep I.toFlat) 0
  set cutCap := cVSum + cESum + 2
  set balCap := norm.1.1 + 2
  set env : RoundEnv := ((pad, cutCap, balCap, dcLen, slLen, numTrials), (I.toFlat, norm, xs))
  have hstep_cost : ∀ s : RoundLoopState, s.2.2 = env →
      (roundTrialStepRegion dcReg).plan.cost s ≤
        C_step * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) :=
    fun s hse => roundCore_trialStep_cost a C_dc0 d_dc0 C_dcc0 d_dcc0 C_dcm0 d_dcm0 dcReg
      hDC_cost hDC_met I hI xs s hse
  -- Sum per-trial step costs across `numTrials` using `Countdown.charge`.
  set s0 : RoundLoopState :=
    ((numTrials, 0), ((0, 0, 0), (List.range I.d.n).map (fun _ => (0, 0))), env)
  have hloop_cost : (roundLoopRegion dcReg).plan.cost s0 ≤
      numTrials * (C_step * (I.d.n + I.d.m + 1) * (I.k + 1) *
        (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) + 3) + 1 := by
    have hcharge : ∀ (t : ℕ) (s : RoundLoopState), s.2.2 = env →
        Countdown.charge roundLoopFlag (roundTrialStep dcRun)
          (roundTrialStepRegion dcReg).plan.cost t s ≤
          t * (C_step * (I.d.n + I.d.m + 1) * (I.k + 1) *
            (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) + 3) + 1 := by
      intro t
      induction t with
      | zero => intro s _; simp [Countdown.charge]
      | succ t ih =>
        intro s hse
        simp only [Countdown.charge, roundLoopFlag, ↓reduceIte]
        have h1 := hstep_cost s hse
        have h2 := ih (roundTrialStep dcRun s) hse
        have hdist : (t + 1) * (C_step * (I.d.n + I.d.m + 1) * (I.k + 1) *
            (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) + 3) + 1 =
            (C_step * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) + 3) +
            (t * (C_step * (I.d.n + I.d.m + 1) * (I.k + 1) *
              (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) + 3) + 1) := by ring
        omega
    exact hcharge numTrials s0 rfl
  -- Pre-loop + loop + post-loop total cost.
  have hnorm_c := roundComputeNormKeepRegion_cost I.toFlat
  have hlogD : (1024 * norm.1.2.2.1 + 1).log2 ≤ 12 * (Nat.clog 2 I.R + 1) := by
    have h1 : 1024 * norm.1.2.2.1 + 1 ≤ 2048 * I.R ^ 5 := by
      have := hnorm_poly.2.1; have := Nat.one_le_pow 5 I.R (by omega); omega
    have h2 := log2_le_poly _ h1
    have : (2048 : ℕ).log2 = 11 := by decide
    rw [this] at h2; omega
  have hlogN : (1024 * norm.1.2.1 + 1).log2 ≤ 12 * (Nat.clog 2 I.R + 1) := by
    have h1 : 1024 * norm.1.2.1 + 1 ≤ 2048 * I.R ^ 6 := by
      have := hnorm_poly.2.2.1; have := Nat.one_le_pow 6 I.R (by omega); omega
    have h2 := log2_le_poly _ h1
    have : (2048 : ℕ).log2 = 11 := by decide
    rw [this] at h2; omega
  have hcl1 : ceilLogRegion.plan.cost rDcCap = 2 * rDcCap.log2 + 6 := rfl
  have hcl2 : ceilLogRegion.plan.cost pad = 2 * pad.log2 + 6 := rfl
  have hlog_rDc : rDcCap.log2 ≤ 17 * (Nat.clog 2 I.R + 1) := by
    have h1 : rDcCap ≤ 1 * I.R ^ 16 := by simpa using hrDcCap_le
    have h := log2_le_poly _ h1; rw [hlog1_zero] at h; omega
  have hlog_pad : pad.log2 ≤ 2 * (Nat.clog 2 I.R + 1) := by
    rw [hpad_eq]
    have h1 : I.R ≤ 1 * I.R ^ 1 := by simp
    have h := log2_le_poly _ h1; rw [hlog1_zero] at h; omega
  have hp_dc := powNatRegion_cost_le d_dc (Nat.clog 2 rDcCap + 1)
  have hpow_d : (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 2) ≤ (Nat.clog 2 I.R + 1) ^ d_cost :=
    Nat.pow_le_pow_right hlog1 (le_max_left _ _)
  have hpow_1d : Nat.clog 2 I.R + 1 ≤ (Nat.clog 2 I.R + 1) ^ d_cost := by
    calc Nat.clog 2 I.R + 1 = (Nat.clog 2 I.R + 1) ^ 1 := (pow_one _).symm
      _ ≤ (Nat.clog 2 I.R + 1) ^ d_cost := Nat.pow_le_pow_right hlog1 (by dsimp only [d_cost]; omega)
  have hloop_fin : (roundLoopRegion dcReg).plan.cost s0 ≤
      8192 * (a + 1) * (C_step + 10) * (I.d.n + I.d.m + 1) * (I.k + 1) *
        (Nat.clog 2 I.R + 1) ^ d_cost := by
    have hge_sub : 1 ≤ (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.one_le_pow _ _ hlog1)
    have h1 : C_step * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) + 3 ≤
        (C_step + 3) * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) := by
      have hd : (C_step + 3) * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) =
          C_step * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1) +
          3 * ((I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dcc + d_dc + 1)) := by ring
      omega
    have hge1 : 1 ≤ (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cost :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.one_le_pow _ _ hlog1)
    calc (roundLoopRegion dcReg).plan.cost s0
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
  have hp1 : roundCorePrep1Region.plan.cost (I.toFlat, xs) ≤
      roundComputeNormKeepRegion.plan.cost I.toFlat + (4 * I.d.n + 3) + (4 * I.d.m + 3) + 5 :=
    roundCorePrep1Region_cost (I.toFlat, xs)
  have hp2 : (roundCorePrep2Region a C_dc d_dc).plan.cost (roundCorePrep1Fn (I.toFlat, xs)) ≤
      ceilLogRegion.plan.cost rDcCap + (powNatRegion d_dc).plan.cost (Nat.clog 2 rDcCap + 1) +
      ceilLogRegion.plan.cost pad + (3 * I.d.n + 4) + 12 :=
    roundCorePrep2Region_cost a C_dc d_dc (roundCorePrep1Fn (I.toFlat, xs))
  have hnorm_c' : roundComputeNormKeepRegion.plan.cost I.toFlat ≤
      20 * I.d.n + 10 * (I.d.n * I.k) + 5 * (1024 * norm.1.2.2.1 + 1).log2 +
      5 * (1024 * norm.1.2.1 + 1).log2 + 90 := hnorm_c
  have hpre_fin : roundCorePrep1Region.plan.cost (I.toFlat, xs) +
      (roundCorePrep2Region a C_dc d_dc).plan.cost (roundCorePrep1Fn (I.toFlat, xs)) + 6 ≤
      (5000 + 20 * d_dc) * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cost := by
    have h0 : roundCorePrep1Region.plan.cost (I.toFlat, xs) +
        (roundCorePrep2Region a C_dc d_dc).plan.cost (roundCorePrep1Fn (I.toFlat, xs)) + 6 ≤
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
      have hddc : 4 * d_dc ≤ 20 * d_dc * ((I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1)) := by
        have := Nat.le_mul_of_pos_right (20 * d_dc) (Nat.mul_pos h1 hlog1); omega
      have hd : (5000 + 20 * d_dc) * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) =
          5000 * ((I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1)) +
          20 * d_dc * ((I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1)) := by ring
      omega
    exact h0.trans (Nat.mul_le_mul_left _ hpow_1d)
  have hdist : (5000 + 20 * d_dc) * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cost +
      8192 * (a + 1) * (C_step + 10) * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cost =
      C_cost * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cost := by
    dsimp only [C_cost]; ring
  rw [roundCoreRegionImpl_cost_eq]
  have hs0_eq : roundCorePrep2Fn a C_dc d_dc (roundCorePrep1Fn (I.toFlat, xs)) = s0 := rfl
  rw [hs0_eq]
  omega

private theorem bestCutUpdate_of_two (I : RoundCoreData) (hI : I.Valid)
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

private theorem roundCore_risk_bound (a C_dc0 d_dc0 : ℕ)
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
        let y := roundCoreFn a (C_dc0 + 1) d_dc0 dcRun (I.toFlat, bs.map fun b => if b then 1 else 0)
        y.1 = 1 ∧ I.AcceptsCut hI y.2.2.1 := by
  let C_dc := C_dc0 + 1
  let d_dc := d_dc0
  have hR128 : 128 ≤ I.R := hI.R_ge_128
  have hlog1 : 1 ≤ Nat.clog 2 I.R + 1 := by omega
  have hnorm_sp := roundComputeNorm_spec I hI
  set norm := roundComputeNorm I.toFlat
  set pad := 128 + 2 * (2 + I.d.n + I.d.m + I.d.U) + 2 * I.k + I.embedDen +
    I.kapNum + I.kapDen + I.deltaNum + I.deltaDen + norm.1.2.2.2.2.2.2.2
  set rDcCap := roundDcRCap I.toFlat norm pad
  have hpc := roundCore_pad_and_cap I hI
  have hpad_eq : pad = I.R := hpc.1
  have hlogDcCap : Nat.clog 2 rDcCap + 1 ≤ 17 * (Nat.clog 2 I.R + 1) := hpc.2.2
  set dcLen := C_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 rDcCap + 1) ^ d_dc
  set slLen := I.k + dcLen
  set numTrials := 8192 * (a + 1) * (Nat.clog 2 pad + 1)
  have hdcLen_le : dcLen ≤ C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by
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
    have h3 : dcLen ≤ C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by
      calc dcLen ≤ C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := hdcLen_le
        _ ≤ C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by
            have := Nat.le_mul_of_pos_right (C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1)) (by omega : 0 < I.k + 1)
            exact Nat.mul_le_mul_right _ this
    have hsl : slLen ≤ (1 + C_dc * 17 ^ d_dc) * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by
      have hd : (1 + C_dc * 17 ^ d_dc) * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_dc =
          (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_dc +
          C_dc * 17 ^ d_dc * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_dc := by ring
      dsimp only [slLen]; omega
    calc numTrials * slLen
        = 8192 * (a + 1) * (Nat.clog 2 I.R + 1) * slLen := by dsimp only [numTrials]; rw [hpad_eq]
      _ ≤ 8192 * (a + 1) * (Nat.clog 2 I.R + 1) *
            ((1 + C_dc * 17 ^ d_dc) * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_dc) :=
          Nat.mul_le_mul_left _ hsl
      _ = 8192 * (a + 1) * (1 + (C_dc0 + 1) * 17 ^ d_dc0) *
            (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ (d_dc0 + 1) := by
          dsimp only [C_dc, d_dc]; rw [pow_succ]; ring
      _ ≤ N := hN
  set cVSum := (List.range I.d.n).foldl (sumCVCapStep I.toFlat) 0
  set cESum := (List.range I.d.m).foldl (sumCECapStep I.toFlat) 0
  have hcVSum_eq : cVSum = ∑ v : Fin I.d.n, I.d.cVNum v := by
    change (List.range I.d.n).foldl (fun acc v => acc + I.toFlat.2.2.2.2.1.getD v 0) 0 = _
    rw [foldl_range_nat_sum_eq']
    refine Finset.sum_congr rfl fun v _ => by
      dsimp only [RoundCoreData.toFlat]
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]
  have hcESum_eq : cESum = ∑ e : Fin I.d.m, I.d.cENum e := by
    change (List.range I.d.m).foldl (fun acc e => acc + I.toFlat.2.2.2.2.2.1.getD e 0) 0 = _
    rw [foldl_range_nat_sum_eq']
    refine Finset.sum_congr rfl fun e _ => by
      dsimp only [RoundCoreData.toFlat]
      rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn]
  set cutCap := cVSum + cESum + 2
  set balCap := norm.1.1 + 2
  set G := I.d.toDigraph
  set π := I.d.toMeasure hI.d_valid
  set c := I.d.toCapacities hI.d_valid
  set fT := roundScaledEmbed I
  set B_exp := 896 * Real.sqrt (embedCost G c fT * capRatioMax G π c *
    ballEntropyProfile π (shadowGraph G c)) + 64 * I.deltaReal
  -- Single-slice predicate `goodTrial` on length `slLen = I.k + dcLen`:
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
    (singleCut sl).1.1 = 1 ∧ I.AcceptsCut hI (singleCut sl).2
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
        IsDualCert G c (fun e => |gRad π fT ξ (G.tail e) - gRad π fT ξ (G.head e)|)
          yV yE dcOut.phi ∧
        dualObj G c yV yE ≤
          2 * circCost G c (fun e => |gRad π fT ξ (G.tail e) - gRad π fT ξ (G.head e)|) +
            I.deltaReal := by
    intro ξ w hgd xiN I_dc dcOut
    have hIv := roundMakeDualCertData_valid I hI xiN (pad := pad) (by omega)
    have hacc := hDC_sound I_dc hIv (w.map fun b => if b then 1 else 0) hgd
    have hell := (roundBuildEll_eq I hI ξ pad).1
    have hdel := roundMakeDualCertData_deltaReal I norm xiN (by omega : 1 ≤ pad)
    have hell_fun : I_dc.ellReal =
        fun e => |gRad π fT ξ (G.tail e) - gRad π fT ξ (G.head e)| := funext hell
    obtain ⟨hDphi, _, _, yV, yE, hcert, hobj⟩ := hacc
    change IsDualCert G c I_dc.ellReal yV yE dcOut.phi at hcert
    change dualObj G c yV yE ≤ 2 * circCost G c I_dc.ellReal + I_dc.deltaReal at hobj
    rw [hell_fun] at hcert hobj
    rw [hdel] at hobj
    exact ⟨hDphi, yV, yE, hcert, hobj⟩
  let yV_fn (ξ : Fin I.k → Bool) (w : List Bool) : Fin I.d.n → ℝ :=
    if h : goodDC ξ w then Classical.choose (hDC_cert_ex ξ w h).2 else fun _ => 0
  let yE_fn (ξ : Fin I.k → Bool) (w : List Bool) : Fin I.d.m → ℝ :=
    if h : goodDC ξ w then Classical.choose (Classical.choose_spec (hDC_cert_ex ξ w h).2) else fun _ => 0
  let φ_fn (ξ : Fin I.k → Bool) (w : List Bool) : Fin I.d.n → ℝ :=
    let xiN := (List.ofFn ξ).map fun b => if b then 1 else 0
    (dcRun ((roundMakeDualCertData I norm xiN pad).toFlat, w.map fun b => if b then 1 else 0)).phi
  have hsingle_fail : (tapeFraction (I.k + dcLen) (fun sl => ¬ goodTrial sl) : ℝ) ≤ 8191 / 8192 := by
    refine round_single_trial_fail_le I hI dcLen goodDC yV_fn yE_fn φ_fn ?_ ?_ goodTrial ?_
    · -- `tapeFraction dcLen (fun w => ¬ goodDC ξ w) ≤ 1 / 16384`.
      intro ξ
      set xiN := (List.ofFn ξ).map fun b => if b then 1 else 0
      set I_dc := roundMakeDualCertData I norm xiN pad
      have hIv := roundMakeDualCertData_valid I hI xiN (pad := pad) (by omega)
      have hR_b := roundMakeDualCertData_R_bounds I hI ξ (pad := pad) (by omega)
      have hneed : C_dc0 * (I_dc.d.n + I_dc.d.m + 1) * (Nat.clog 2 I_dc.R + 1) ^ d_dc0 ≤ dcLen := by
        have h1 : Nat.clog 2 I_dc.R + 1 ≤ Nat.clog 2 rDcCap + 1 :=
          Nat.add_le_add_right (Nat.clog_mono_right 2 hR_b.2) 1
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by dsimp only [C_dc]; omega))
          (Nat.pow_le_pow_left h1 d_dc0)
      obtain ⟨badW, hfracW, hokW⟩ := hDC_risk I_dc hIv dcLen hneed
      have hsub : (tapeFraction dcLen (fun w => ¬ goodDC ξ w) : ℝ) ≤ (tapeFraction dcLen badW : ℝ) := by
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
    · -- Certificate validity when `goodDC ξ w`.
      intro ξ w _ hgd
      dsimp only [yV_fn, yE_fn, φ_fn]
      rw [dif_pos hgd, dif_pos hgd]
      exact Classical.choose_spec (Classical.choose_spec (hDC_cert_ex ξ w hgd).2)
    · -- Cut sweep extracts an accepted cut whenever `goodDC ξ w` and a good threshold cut exists.
      intro ξ w _ hgd ⟨sgn, t, hbal_t, hexp_t⟩
      set xiN := (List.ofFn ξ).map fun b => if b then 1 else 0
      set g := roundBuildG I.toFlat norm xiN
      set ell := roundBuildEll I.toFlat g.1 g.2
      set I_dc := roundMakeDualCertData I norm xiN pad
      set dcOut := dcRun (I_dc.toFlat, w.map fun b => if b then 1 else 0)
      have hDphi : 1 ≤ dcOut.1.2 := (hDC_cert_ex ξ w hgd).1
      have htk : (List.ofFn ξ ++ w).take I.k = List.ofFn ξ := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hdr : (List.ofFn ξ ++ w).drop I.k = w := by
        rw [List.drop_append_of_le_length (by simp)]; simp
      have hsc := roundBuildScores_spec (n := I.d.n) norm.1.2.2.2.2.2.1 hnorm_sp.2.2.2.2.2.1 g.1 g.2 dcOut hDphi
      set sc := roundBuildScores I.d.n norm.1.2.2.2.2.2.1 g.1 g.2 dcOut
      have hbalDen_pos : 1 ≤ 65536 * I.kapNum := by
        have : 1 ≤ I.kapNum := le_trans hI.kapDen_pos hI.kapDen_le_kapNum; omega
      have hbal_ratio : (I.kapDen : ℝ) / ((65536 * I.kapNum : ℕ) : ℝ) = 1 / (65536 * I.kappaReal) := by
        unfold RoundCoreData.kappaReal
        have h1 : (I.kapDen : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hI.kapDen_pos
        have h2 : (I.kapNum : ℝ) ≠ 0 := by
          have := le_trans hI.kapDen_pos hI.kapDen_le_kapNum
          exact_mod_cast Nat.ne_of_gt this
        push_cast; field_simp [h1, h2]
      have hswP_sp := thresholdSweep_spec I.d hI.d_valid (balNum := I.kapDen) hbalDen_pos sc.1.2 hsc.1
      have hswM_sp := thresholdSweep_spec I.d hI.d_valid (balNum := I.kapDen) hbalDen_pos sc.2.2 hsc.2.1
      have hswP_lt := thresholdSweep_cut_bal_lt I.d hI.d_valid (balNum := I.kapDen) hbalDen_pos sc.1.2 hsc.1
      have hswM_lt := thresholdSweep_cut_bal_lt I.d hI.d_valid (balNum := I.kapDen) hbalDen_pos sc.2.2 hsc.2.1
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
        intro sw hlen hok
        unfold sweepToBestClamped
        by_cases hok1 : sw.1.1 = 1 ∧ sw.1.2.2.1 < cutCap ∧ sw.1.2.2.2 < balCap
        · simp only [hok1, and_self, ↓reduceIte]
          refine ⟨Or.inr rfl, hlen, fun _ => ?_⟩
          have := hok hok1.1; rwa [hbal_ratio] at this
        · simp only [hok1, ↓reduceIte]
          exact ⟨Or.inl rfl, hlen, fun h => by dsimp only at h; omega⟩
      have hinvP : BestCutInv I hI (sweepToBestClamped cutCap balCap swP) :=
        hinv_cl swP hswP_sp.1 hswP_sp.2.1
      have hinvM : BestCutInv I hI (sweepToBestClamped cutCap balCap swM) :=
        hinv_cl swM hswM_sp.1 hswM_sp.2.1
      have hupd := bestCutUpdate_spec I hI hinvP hinvM
      have hcut_eq : singleCut (List.ofFn ξ ++ w) =
          bestCutUpdate (sweepToBestClamped cutCap balCap swP) (sweepToBestClamped cutCap balCap swM) := by
        dsimp only [singleCut]
        rw [htk, hdr, roundMakeDualCertFlat_eq I norm xiN pad]
        have hok : dcOut.1.1 = 1 ∧ 1 ≤ dcOut.1.2 := ⟨hgd, hDphi⟩
        rw [if_pos hok]; rfl
      have hκ_pos : 0 < I.kappaReal := lt_of_lt_of_le zero_lt_one hI.kappaReal_ge_one
      have hpos_t : 0 < min (π.measure (Finset.univ.filter fun v : Fin I.d.n =>
          (if sgn then dcOut.phi v + gRad π fT ξ v else dcOut.phi v - gRad π fT ξ v) ≤ t))
          (π.measure (Finset.univ.filter fun v : Fin I.d.n =>
          (if sgn then dcOut.phi v + gRad π fT ξ v else dcOut.phi v - gRad π fT ξ v) ≤ t)ᶜ) :=
        lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (65536 * I.kappaReal)) hbal_t
      have hcost_mono : B_exp ≤ 896 * Real.sqrt (embedCost G c (normalizeEmbed π I.toEmbedding) *
          capRatioMax G π c * ballEntropyProfile π (shadowGraph G c)) + 64 * I.deltaReal := by
        have hM_nn := capRatioMax_nonneg G π c
        have hXi_nn : 0 ≤ ballEntropyProfile π (shadowGraph G c) :=
          le_of_lt (lt_trans zero_lt_one (one_lt_ballEntropyProfile π (shadowGraph G c)))
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnorm_sp.2.2.2.2.2.2.2.2.2.2.2.2 hM_nn) hXi_nn
        have h2 := Real.sqrt_le_sqrt h1
        dsimp only [B_exp]; linarith
      have hg_eq : (fun v : Fin I.d.n => ((g.1.getD v.val 0 : ℝ) - (g.2.getD v.val 0 : ℝ)) /
          (norm.1.2.2.2.2.2.1 : ℝ)) = gRad π fT ξ := funext (roundBuildG_eq I hI ξ).1
      dsimp only [goodTrial]
      rw [hcut_eq]
      cases sgn
      · -- `sgn = false`: `φ - g_ξ`, captured by `swM`!
        obtain ⟨t', ht'⟩ := hsc.2.2.2 t
        rw [hg_eq] at ht'
        simp only [Bool.false_eq_true, ↓reduceIte] at hbal_t hexp_t hpos_t
        rw [ht'] at hbal_t hexp_t hpos_t
        obtain ⟨hM1, hMexp⟩ := hswM_sp.2.2 t' hpos_t (by rwa [hbal_ratio])
        have hclM : (sweepToBestClamped cutCap balCap swM).1.1 = 1 ∧
            (sweepToBestClamped cutCap balCap swM).2 = swM.2 := by
          have hlt := hswM_lt hM1
          have hc : swM.1.2.2.1 < cutCap := by dsimp only [cutCap]; rw [hcVSum_eq, hcESum_eq]; exact hlt.1
          have hb : swM.1.2.2.2 < balCap := by dsimp only [balCap]; rw [hnorm_sp.1]; exact hlt.2
          have hM1' : swM.1.1 = 1 := hM1
          unfold sweepToBestClamped
          exact ⟨by rw [if_pos ⟨hM1', hc, hb⟩], rfl⟩
        obtain ⟨hres1, hresexp⟩ := hupd.2.2 hclM.1
        rw [hclM.2] at hresexp
        refine ⟨hres1, hupd.1.2.1, (hupd.1.2.2 hres1).1, ?_⟩
        exact hresexp.trans (hMexp.trans (hexp_t.trans hcost_mono))
      · -- `sgn = true`: `φ + g_ξ`, captured by `swP`!
        obtain ⟨t', ht'⟩ := hsc.2.2.1 t
        rw [hg_eq] at ht'
        simp only [↓reduceIte] at hbal_t hexp_t hpos_t
        rw [ht'] at hbal_t hexp_t hpos_t
        obtain ⟨hP1, hPexp⟩ := hswP_sp.2.2 t' hpos_t (by rwa [hbal_ratio])
        have hclP : (sweepToBestClamped cutCap balCap swP).1.1 = 1 ∧
            (sweepToBestClamped cutCap balCap swP).2 = swP.2 := by
          have hlt := hswP_lt hP1
          have hc : swP.1.2.2.1 < cutCap := by dsimp only [cutCap]; rw [hcVSum_eq, hcESum_eq]; exact hlt.1
          have hb : swP.1.2.2.2 < balCap := by dsimp only [balCap]; rw [hnorm_sp.1]; exact hlt.2
          have hP1' : swP.1.1 = 1 := hP1
          unfold sweepToBestClamped
          exact ⟨by rw [if_pos ⟨hP1', hc, hb⟩], rfl⟩
        obtain ⟨hres1, hresexp⟩ := hupd.2.1 hclP.1
        rw [hclP.2] at hresexp
        refine ⟨hres1, hupd.1.2.1, (hupd.1.2.2 hres1).1, ?_⟩
        exact hresexp.trans (hPexp.trans (hexp_t.trans hcost_mono))
  -- Amplify across `numTrials` disjoint slices of length `slLen`!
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
  · -- Off `badAll`, some trial `r0 < numTrials` succeeds, so the best-cut tracker accepts!
    intro bs hbs hnb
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
        let fin := Countdown.run roundLoopFlag (roundTrialStep dcRun) t s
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
        simp only [Countdown.run, roundLoopFlag, ↓reduceIte]
        set s' := roundTrialStep dcRun (hdr, cur, env)
        have hse' : s'.2.2 = env := rfl
        have hstep_ok : BestCutInv I hI s'.2.1 ∧
            (cur.1.1 = 1 → s'.2.1.1.1 = 1 ∧
              expansion G π c (Finset.univ.filter fun v => s'.2.1.2.getD v.val (0, 0) = (1, 0)) ≤
              expansion G π c (Finset.univ.filter fun v => cur.2.getD v.val (0, 0) = (1, 0))) ∧
            (goodTrial ((bs.drop (hdr.2 * slLen)).take slLen) →
              s'.2.1.1.1 = 1 ∧
              expansion G π c (Finset.univ.filter fun v => s'.2.1.2.getD v.val (0, 0) = (1, 0)) ≤
              expansion G π c (Finset.univ.filter fun v =>
                (singleCut ((bs.drop (hdr.2 * slLen)).take slLen)).2.getD v.val (0, 0) = (1, 0))) := by
          have hoff_le : (hdr.2 + 1) * slLen ≤ bs.length := by
            have h1 : hdr.2 + 1 ≤ numTrials := by omega
            have h2 : (hdr.2 + 1) * slLen ≤ numTrials * slLen := Nat.mul_le_mul_right _ h1
            omega
          have hmul_sl : (hdr.2 + 1) * slLen = hdr.2 * slLen + slLen := by ring
          have hsl_eq : ∀ off len, off + len ≤ bs.length →
              roundSliceBits off len xs = ((bs.drop off).take len).map fun b => if b then 1 else 0 := by
            intro off len hoff
            apply List.ext_getElem (by simp [roundSliceBits]; omega)
            intro i hi1 hi2
            have hilt : i < len := by simpa [roundSliceBits] using hi1
            simp only [roundSliceBits, List.getElem_map, List.getElem_range, List.getElem_take,
              List.getElem_drop]
            rw [List.getD_eq_getElem _ _ (by simp [xs]; omega), List.getElem_map]
            cases bs[off + i] <;> simp
          set xiN := (((bs.drop (hdr.2 * slLen)).take slLen).take I.k).map fun b => if b then 1 else 0
          set dcN := (((bs.drop (hdr.2 * slLen)).take slLen).drop I.k).map fun b => if b then 1 else 0
          set g := roundBuildG I.toFlat norm xiN
          set ell := roundBuildEll I.toFlat g.1 g.2
          set dcOut := dcRun (roundMakeDualCertFlat I.toFlat norm ell pad, dcN)
          have hxi_sl : roundSliceBits (hdr.2 * slLen) I.k xs = xiN := by
            rw [hsl_eq (hdr.2 * slLen) I.k (by dsimp only [slLen] at hmul_sl hoff_le ⊢; omega)]
            dsimp only [xiN]
            rw [List.take_take, Nat.min_eq_left (by dsimp only [slLen]; omega)]
          have hdc_sl : roundSliceBits (hdr.2 * slLen + I.k) dcLen xs = dcN := by
            rw [hsl_eq (hdr.2 * slLen + I.k) dcLen (by dsimp only [slLen] at hmul_sl hoff_le ⊢; omega)]
            dsimp only [dcN]
            rw [List.drop_take, List.drop_drop, show slLen - I.k = dcLen by dsimp only [slLen]; omega]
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
            have h3 : (buildGEFn ((I.toFlat, norm), xiN)).2 = (g.1, g.2, ell) := by
              rw [buildGEFn_eq]
            dsimp only [s', roundTrialStep, env, targetCut]
            simp only [h1, h2, h3]
            rfl
          suffices htarget : BestCutInv I hI targetCut ∧
              (cur.1.1 = 1 → targetCut.1.1 = 1 ∧
                expansion G π c (Finset.univ.filter fun v => targetCut.2.getD v.val (0, 0) = (1, 0)) ≤
                expansion G π c (Finset.univ.filter fun v => cur.2.getD v.val (0, 0) = (1, 0))) ∧
              (goodTrial ((bs.drop (hdr.2 * slLen)).take slLen) →
                targetCut.1.1 = 1 ∧
                expansion G π c (Finset.univ.filter fun v => targetCut.2.getD v.val (0, 0) = (1, 0)) ≤
                expansion G π c (Finset.univ.filter fun v =>
                  (singleCut ((bs.drop (hdr.2 * slLen)).take slLen)).2.getD v.val (0, 0) = (1, 0))) by
            exact Eq.subst (motive := fun b : BestCutState =>
              BestCutInv I hI b ∧
              (cur.1.1 = 1 → b.1.1 = 1 ∧
                expansion G π c (Finset.univ.filter fun v => b.2.getD v.val (0, 0) = (1, 0)) ≤
                expansion G π c (Finset.univ.filter fun v => cur.2.getD v.val (0, 0) = (1, 0))) ∧
              (goodTrial ((bs.drop (hdr.2 * slLen)).take slLen) →
                b.1.1 = 1 ∧
                expansion G π c (Finset.univ.filter fun v => b.2.getD v.val (0, 0) = (1, 0)) ≤
                expansion G π c (Finset.univ.filter fun v =>
                  (singleCut ((bs.drop (hdr.2 * slLen)).take slLen)).2.getD v.val (0, 0) = (1, 0))))
              hs'_eq.symm htarget
          have hbalDen_pos : 1 ≤ 65536 * I.kapNum := by
            have := le_trans hI.kapDen_pos hI.kapDen_le_kapNum; omega
          have hbal_ratio : (I.kapDen : ℝ) / ((65536 * I.kapNum : ℕ) : ℝ) = 1 / (65536 * I.kappaReal) := by
            unfold RoundCoreData.kappaReal
            have h1 : (I.kapDen : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hI.kapDen_pos
            have h2 : (I.kapNum : ℝ) ≠ 0 := by
              have := le_trans hI.kapDen_pos hI.kapDen_le_kapNum; exact_mod_cast Nat.ne_of_gt this
            push_cast; field_simp [h1, h2]
          dsimp only [targetCut]
          split_ifs with hok
          · have hsc := roundBuildScores_spec (n := I.d.n) norm.1.2.2.2.2.2.1 hnorm_sp.2.2.2.2.2.1 g.1 g.2 dcOut hok.2
            set sc := roundBuildScores I.d.n norm.1.2.2.2.2.2.1 g.1 g.2 dcOut
            have hswP_sp := thresholdSweep_spec I.d hI.d_valid (balNum := I.kapDen) hbalDen_pos sc.1.2 hsc.1
            have hswM_sp := thresholdSweep_spec I.d hI.d_valid (balNum := I.kapDen) hbalDen_pos sc.2.2 hsc.2.1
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
              have htwo := bestCutUpdate_of_two I hI cur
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
        have hih := ih s' hse' (by dsimp only [s', roundTrialStep]; omega) hstep_ok.1
        refine ⟨hih.1, fun h1 => ?_, fun r hr1 hr2 hgr => ?_⟩
        · obtain ⟨ha, hea⟩ := hstep_ok.2.1 h1
          obtain ⟨hb, heb⟩ := hih.2.1 ha
          exact ⟨hb, heb.trans hea⟩
        · rcases eq_or_lt_of_le hr1 with rfl | hlt
          · obtain ⟨ha, hea⟩ := hstep_ok.2.2 hgr
            obtain ⟨hb, heb⟩ := hih.2.1 ha
            exact ⟨hb, heb.trans hea⟩
          · exact hih.2.2 r (by dsimp only [s', roundTrialStep]; omega) hr2 hgr
    have hinit_inv : BestCutInv I hI ((0, 0, 0), (List.range I.d.n).map (fun _ => (0, 0))) :=
      ⟨Or.inl rfl, by simp, fun h => by dsimp only at h; omega⟩
    have hfin := hloop_inv numTrials s0 rfl (by dsimp only [s0]; omega) hinit_inv
    obtain ⟨hflag1, hexp_le⟩ :=
      hfin.2.2 r0 (by dsimp only [s0]; exact Nat.zero_le _) hr0 hgood_r0
    have hacc_r0 := hgood_r0.2
    have hout_eq :
        roundCoreFn a (C_dc0 + 1) d_dc0 dcRun (I.toFlat, bs.map fun b => if b then 1 else 0) =
        roundCorePostFn (Countdown.run roundLoopFlag (roundTrialStep dcRun) numTrials s0) := by
      unfold roundCoreFn
      have hs0_eq :
          roundCorePrep2Fn a (C_dc0 + 1) d_dc0
            (roundCorePrep1Fn (I.toFlat, bs.map fun b => if b then 1 else 0)) = s0 := rfl
      rw [hs0_eq]
      rfl
    dsimp only
    rw [hout_eq]
    dsimp only [roundCorePostFn]
    exact ⟨hflag1, hfin.1.2.1, (hfin.1.2.2 hflag1).1, hexp_le.trans hacc_r0.2.2⟩

/-- **Reusable compiled small-word `VerifiedRegion` Rounding Core (Theorem 8.4, `ROUND`)**:
given any valid `RoundCoreData` `I` in flat RAM form, returns a balanced directed cut in
`O((n + m + 1)(k + 1) · (log I.R)^d)` word-RAM time with Monte Carlo failure probability
`≤ 1 / I.R ^ a`. Reusable directly by both `TSpectralRound` and `TDirectedSpectralCut`. -/
theorem roundCoreRegion (a : ℕ) :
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
              y.1 = 1 ∧ I.AcceptsCut hI y.2.2.1) := by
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
  refine ⟨roundCoreFn a C_dc d_dc dcRun, roundCoreRegionImpl a C_dc d_dc dcReg,
    C_tape, d_tape, C_cost, d_cost, fun I hI => ⟨?_, ?_, ?_⟩⟩
  · intro xs
    exact roundCore_binary_flag a C_dc d_dc dcRun (I.toFlat, xs)
  · intro xs
    exact roundCore_cost_bound a C_dc0 d_dc0 C_dcc0 d_dcc0 C_dcm0 d_dcm0 dcReg
      (fun J hJ w => (hDC J hJ).2.2.1 w) (fun J hJ w => (hDC J hJ).2.2.2.1 w) I hI xs
  · intro N hN
    dsimp only [C_dc, d_dc, C_tape, d_tape] at hN ⊢
    exact roundCore_risk_bound a C_dc0 d_dc0 dcRun
      (fun J hJ w h1 => (hDC J hJ).1 w h1) (fun J hJ N' hN' => (hDC J hJ).2.2.2.2 N' hN')
      I hI N hN

/-! ## 5. General Monte Carlo Compilation Wrapper & `TSpectralRound` -/

/-- **General Monte Carlo Near-Linear Word-RAM Compilation Theorem**:
lifts any compiled `VerifiedRegion run` with near-linear cost and Monte Carlo risk
`≤ 1 / R^a` to `SolvesNearLinearMC α accepts a`. Reusable by both `TSpectralRound`
and `TDirectedSpectralCut`. -/
theorem solvesNearLinearMC_of_region {α : Type} [PublicInput α]
    {accepts : α → Output → Prop} {a : ℕ}
    {run : List ℕ × List ℕ → Output}
    (R_reg : VerifiedRegion run)
    (C_tape d_tape C_cost d_cost C_enc d_enc C_sz : ℕ)
    (hsize_pos : ∀ x : α, 1 ≤ PublicInput.size x)
    (hR_two : ∀ x : α, 2 ≤ PublicInput.R x)
    (hsize_le_R : ∀ x : α, PublicInput.size x ≤ (PublicInput.R x + 2) ^ C_sz)
    (henc_len : ∀ x : α,
      (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
        C_enc * (PublicInput.size x + 1) * (logScale x) ^ d_enc)
    (henc_met : ∀ x : α,
      inputMetric (PublicInput.encode x) ≤
        C_enc * (PublicInput.R x + PublicInput.size x + 2) ^ d_enc)
    (hcost : ∀ (x : α) (xs : List ℕ),
      R_reg.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
        C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost)
    (hrisk : ∀ (x : α) (N : ℕ),
      C_tape * PublicInput.size x * (logScale x) ^ d_tape ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
              bs.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ accepts x y) :
    SolvesNearLinearMC α accepts a := by
  classical
  let C_b : ℕ := max 1 C_tape
  let bits : Budget := ⟨C_b, d_tape⟩
  have hbits_ge : ∀ x : α, C_tape * PublicInput.size x * (logScale x) ^ d_tape ≤ bits.eval x :=
    fun x => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 C_tape))
  let C_ld : ℕ := 3
  let badBool (x : α) : List Bool → Prop :=
    Classical.choose (hrisk x (bits.eval x) (hbits_ge x))
  let goodTape (x : α) (fs : List (Fin 2)) : Prop :=
    ¬ badBool x (fs.map fun c => decide (c.val = 1))
  let bad : Trial α bits.eval → Prop := fun t => ¬ goodTape t.input (List.ofFn t.bits)
  let d_time : ℕ := max d_enc (d_cost + d_tape)
  let C_time : ℕ := C_b + C_ld * (2 * C_enc + C_b + C_cost * (C_b + 2) + 2) + 2
  let time : Budget := ⟨C_time, d_time⟩
  have fin2_rt : ∀ c : Fin 2, (if decide (c.val = 1) then (1 : ℕ) else 0) = c.val := by
    intro c; fin_cases c <;> decide
  have fin2_bt : ∀ b : Bool, decide ((if b then (1 : Fin 2) else 0).val = 1) = b := by
    intro b; cases b <;> decide
  have hcert : MachineKit.Portable.Certificate R_reg.code.program ⟨fun z y => y = run z⟩
      (MachineKit.Control.total R_reg.plan.cost) := by
    letI := R_reg.growth
    exact R_reg.code.certificate R_reg.plan.correct
  refine ⟨time, bits, bad, run, R_reg.code.program, MachineKit.Control.total R_reg.plan.cost,
    ⟨hcert⟩, ?_, ?_, ?_, ?_⟩
  · -- `bits ≤ time`
    intro x
    unfold Budget.eval
    have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
    have hC : C_b ≤ C_time := by dsimp only [C_time]; omega
    have hd : d_tape ≤ d_time := le_trans (Nat.le_add_left _ _) (le_max_right _ _)
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (Nat.pow_le_pow_right hlog1 hd)
  · -- `failureProbability bad x ≤ 1 / R^a`
    intro x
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
    exact CoreExitMag.failureProbability_le_of_tapeFraction (goodTape x) x a
      (by rw [heq_pred]; exact ENNReal.ofReal_le_ofReal hspec.1)
  · -- Soundness outside `bad`
    intro t hnb
    have hgood : goodTape t.input (List.ofFn t.bits) := by
      dsimp only [bad] at hnb; exact not_not.mp hnb
    have hspec := Classical.choose_spec (hrisk t.input (bits.eval t.input) (hbits_ge t.input))
    let bs : List Bool := (List.ofFn t.bits).map fun c => decide (c.val = 1)
    have hbs_len : bs.length = bits.eval t.input := by simp [bs]
    have hmap : bs.map (fun b => if b then (1 : ℕ) else 0) = (List.ofFn t.bits).map Fin.val := by
      dsimp only [bs]; rw [List.map_map]; congr 1; funext c; exact fin2_rt c
    have hok := hspec.2 bs hbs_len hgood
    rwa [hmap] at hok
  · -- `total R_reg.plan.cost ≤ time.eval`
    intro t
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
        rw [CoreRawLoader.code_list_nat, CoreRawLoader.code_list_nat]
        simp; omega
      rw [hlen]; dsimp only [C_ld]; omega
    refine htot.trans ?_
    have hxs : xs.length = bits.eval x := by simp [xs, x]
    have hS1 : 1 ≤ PublicInput.size x := hsize_pos x
    have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
    have hraw : raw.length ≤ 2 * C_enc * PublicInput.size x * (logScale x) ^ d_time := by
      refine (henc_len x).trans ?_
      have h1 : PublicInput.size x + 1 ≤ 2 * PublicInput.size x := by omega
      have h2 : (logScale x) ^ d_enc ≤ (logScale x) ^ d_time :=
        Nat.pow_le_pow_right hlog1 (le_max_left _ _)
      calc C_enc * (PublicInput.size x + 1) * (logScale x) ^ d_enc
          ≤ C_enc * (2 * PublicInput.size x) * (logScale x) ^ d_time :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
        _ = 2 * C_enc * PublicInput.size x * (logScale x) ^ d_time := by ring
    have hxs_le : xs.length ≤ C_b * PublicInput.size x * (logScale x) ^ d_time := by
      rw [hxs]; unfold Budget.eval
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1
        (le_trans (Nat.le_add_left _ _) (le_max_right _ _)))
    have hcost_le : R_reg.plan.cost (raw, xs) ≤
        C_cost * (C_b + 2) * PublicInput.size x * (logScale x) ^ d_time := by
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
      calc C_cost * (PublicInput.size x + bits.eval x + 1) * (logScale x) ^ d_cost
          ≤ C_cost * ((C_b + 2) * PublicInput.size x * (logScale x) ^ d_tape) *
              (logScale x) ^ d_cost := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum)
        _ = C_cost * (C_b + 2) * PublicInput.size x * (logScale x) ^ (d_tape + d_cost) := by
            rw [pow_add]; ring
        _ ≤ C_cost * (C_b + 2) * PublicInput.size x * (logScale x) ^ d_time :=
            Nat.mul_le_mul_left _ hd
    have h1_le : 1 ≤ PublicInput.size x * (logScale x) ^ d_time :=
      Nat.mul_pos hS1 (Nat.one_le_pow _ _ hlog1)
    have hsum_all : raw.length + xs.length + R_reg.plan.cost (raw, xs) + 1 ≤
        (2 * C_enc + C_b + C_cost * (C_b + 2) + 2) * PublicInput.size x * (logScale x) ^ d_time := by
      have hdist : (2 * C_enc + C_b + C_cost * (C_b + 2) + 2) * PublicInput.size x * (logScale x) ^ d_time =
          2 * C_enc * PublicInput.size x * (logScale x) ^ d_time +
          C_b * PublicInput.size x * (logScale x) ^ d_time +
          C_cost * (C_b + 2) * PublicInput.size x * (logScale x) ^ d_time +
          2 * (PublicInput.size x * (logScale x) ^ d_time) := by ring
      omega
    unfold Budget.eval
    calc C_ld * (raw.length + xs.length + R_reg.plan.cost (raw, xs) + 1)
        ≤ C_ld * ((2 * C_enc + C_b + C_cost * (C_b + 2) + 2) * PublicInput.size x *
            (logScale x) ^ d_time) := Nat.mul_le_mul_left _ hsum_all
      _ = (C_ld * (2 * C_enc + C_b + C_cost * (C_b + 2) + 2)) * PublicInput.size x *
            (logScale x) ^ d_time := by ring
      _ ≤ C_time * PublicInput.size x * (logScale x) ^ d_time :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_time]; omega))

/-! ### Compiled Flat Parser `parseSpectralRoundRegion` & Public Theorem `tSpectralRound` -/

private abbrev SRHeader := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev SRState := SRHeader × List ℕ

private def srExtractHdr (raw : List ℕ) : SRState :=
  let n := raw.getD 3 0; let m := raw.getD 4 0; let U := raw.getD 5 0
  let delta := raw.getD 6 0; let kapN := raw.getD 7 0; let kapD := raw.getD 8 0
  let off3 := (10 + 4 * m) + 1 + 3 * n
  let k := raw.getD (off3 + 2) 0; let den := raw.getD (off3 + 3) 0
  ((n, m, U, delta, kapN, kapD, k, den, n * k, off3), raw)

private def srTailWord (p : SRState) (e : ℕ) : ℕ := p.2.getD (10 + 4 * e + 1) 0
private def srHeadWord (p : SRState) (e : ℕ) : ℕ := p.2.getD (10 + 4 * e + 2) 0
private def srCEWord (p : SRState) (e : ℕ) : ℕ := p.2.getD (10 + 4 * e + 3) 0
private def srPiWord (p : SRState) (v : ℕ) : ℕ :=
  p.2.getD ((10 + 4 * p.1.2.1) + 1 + 3 * v + 1) 0
private def srCVWord (p : SRState) (v : ℕ) : ℕ :=
  p.2.getD ((10 + 4 * p.1.2.1) + 1 + 3 * v + 2) 0
private def srEPosWord (p : SRState) (idx : ℕ) : ℕ :=
  let k := p.1.2.2.2.2.2.2.1
  let off4 := p.1.2.2.2.2.2.2.2.2.2 + 4
  p.2.getD (off4 + 1 + (idx / k) * (k + 1) + 1 + idx % k) 0
private def srENegWord (p : SRState) (idx : ℕ) : ℕ :=
  let n := p.1.1; let k := p.1.2.2.2.2.2.2.1
  let off5 := (p.1.2.2.2.2.2.2.2.2.2 + 4) + 1 + n * (k + 1)
  p.2.getD (off5 + 1 + (idx / k) * (k + 1) + 1 + idx % k) 0

private def srMWork (p : SRState) : ℕ := 3 * p.1.2.1 + 4
private def srNWork (p : SRState) : ℕ := 3 * p.1.1 + 4
private def srNKWork (p : SRState) : ℕ := 3 * p.1.2.2.2.2.2.2.2.2.1 + 4

private instance : Growth srMWork := by unfold srMWork; infer_instance
private instance : Growth srNWork := by unfold srNWork; infer_instance
private instance : Growth srNKWork := by unfold srNKWork; infer_instance

private noncomputable def srTailReg :
    VerifiedRegion (fun p : SRState => (p, (List.range p.1.2.1).map (srTailWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : SRState => p.1.2.1) srTailWord,
    srMWork, fill_cost (fun p : SRState => p.1.2.1) srTailWord)

private noncomputable def srHeadReg :
    VerifiedRegion (fun p : SRState => (p, (List.range p.1.2.1).map (srHeadWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : SRState => p.1.2.1) srHeadWord,
    srMWork, fill_cost (fun p : SRState => p.1.2.1) srHeadWord)

private noncomputable def srCEReg :
    VerifiedRegion (fun p : SRState => (p, (List.range p.1.2.1).map (srCEWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : SRState => p.1.2.1) srCEWord,
    srMWork, fill_cost (fun p : SRState => p.1.2.1) srCEWord)

private noncomputable def srPiReg :
    VerifiedRegion (fun p : SRState => (p, (List.range p.1.1).map (srPiWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : SRState => p.1.1) srPiWord,
    srNWork, fill_cost (fun p : SRState => p.1.1) srPiWord)

private noncomputable def srCVReg :
    VerifiedRegion (fun p : SRState => (p, (List.range p.1.1).map (srCVWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : SRState => p.1.1) srCVWord,
    srNWork, fill_cost (fun p : SRState => p.1.1) srCVWord)

private noncomputable def srEPosReg :
    VerifiedRegion (fun p : SRState =>
      (p, (List.range p.1.2.2.2.2.2.2.2.2.1).map (srEPosWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : SRState => p.1.2.2.2.2.2.2.2.2.1) srEPosWord,
    srNKWork, fill_cost (fun p : SRState => p.1.2.2.2.2.2.2.2.2.1) srEPosWord)

private noncomputable def srENegReg :
    VerifiedRegion (fun p : SRState =>
      (p, (List.range p.1.2.2.2.2.2.2.2.2.1).map (srENegWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : SRState => p.1.2.2.2.2.2.2.2.2.1) srENegWord,
    srNKWork, fill_cost (fun p : SRState => p.1.2.2.2.2.2.2.2.2.1) srENegWord)

private def srPiSumStep (z : ℕ × List ℕ) (acc v : ℕ) : ℕ := acc + z.2.getD v 0
private def srPiSumWork (z : (ℕ × List ℕ) × ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth srPiSumWork := by unfold srPiSumWork; infer_instance

private noncomputable def srPiSumFoldReg :
    VerifiedRegion (fun z : (ℕ × List ℕ) × ℕ => (z.1, (List.range z.1.1).foldl (srPiSumStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : ℕ × List ℕ => u.1) srPiSumStep,
    srPiSumWork, foldPlan_cost (fun u : ℕ × List ℕ => u.1) srPiSumStep)

/-- Compiled `O((n + m + 1) · (k + 1))` parser from flat `Code.encode d.sections` to `RoundCoreFlat`. -/
noncomputable def parseSpectralRoundRegion : VerifiedRegion parseSpectralRound :=
  (verified_moving_action(srExtractHdr)
    |>.thenDo srTailReg
    |>.thenDo (srHeadReg.first (List ℕ))
    |>.thenDo (verified_moving_action (fun z : (SRState × List ℕ) × List ℕ => (z.1.1, (z.2, z.1.2))))
    |>.thenDo (srCEReg.first (List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (SRState × List ℕ) × (List ℕ × List ℕ) => (z.1.1, (z.2.1, z.2.2, z.1.2))))
    |>.thenDo (srPiReg.first (List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (SRState × List ℕ) × (List ℕ × List ℕ × List ℕ) =>
        (z.1.1, (z.2.1, z.2.2.1, z.1.2, z.2.2.2))))
    |>.thenDo (srCVReg.first (List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (SRState × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ) =>
        (z.1.1, (z.2.1, z.2.2.1, z.2.2.2.1, z.1.2, z.2.2.2.2))))
    |>.thenDo (srEPosReg.first (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (SRState × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
        (z.1.1, (z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2, z.1.2))))
    |>.thenDo (srENegReg.first (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (SRState × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let h := z.1.1.1; let eNeg := z.1.2
        let tail := z.2.1; let head := z.2.2.1; let piN := z.2.2.2.1
        let cVN := z.2.2.2.2.1; let cEN := z.2.2.2.2.2.1; let ePos := z.2.2.2.2.2.2
        (((h.1, piN), (0 : ℕ)),
         (h, (tail, head, cVN, cEN, ePos, eNeg)))))
    |>.thenDo (srPiSumFoldReg.first
      (SRHeader × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × ℕ) ×
          (SRHeader × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) =>
        let piN := z.1.1.2; let piTot := z.1.2
        let s := z.2.1; let a := z.2.2
        let n := s.1; let m := s.2.1; let U := s.2.2.1; let delta := s.2.2.2.1
        let kapN := s.2.2.2.2.1; let kapD := s.2.2.2.2.2.1
        let k := s.2.2.2.2.2.2.1; let den := s.2.2.2.2.2.2.2.1
        let effN := if kapN = 0 then piTot else kapN
        let effD := if kapN = 0 then 1 else kapD
        ((((n, m, U, k, den), (effN, effD, delta, U)),
          (a.1, a.2.1, piN, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2)) : RoundCoreFlat))))
    |>.congr (fun _ => rfl)

theorem parseSpectralRoundRegion_cost (raw : List ℕ) :
    let n := raw.getD 3 0
    let m := raw.getD 4 0
    let k := raw.getD (((10 + 4 * m) + 1 + 3 * n) + 2) 0
    parseSpectralRoundRegion.plan.cost raw ≤ 10 * n + 9 * m + 6 * (n * k) + 45 := by
  dsimp only [parseSpectralRoundRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((((((((((((1 + (3 * raw.getD 4 0 + 4)) + (3 * raw.getD 4 0 + 4)) + 1) +
    (3 * raw.getD 4 0 + 4)) + 1) + (3 * raw.getD 3 0 + 4)) + 1) +
    (3 * raw.getD 3 0 + 4)) + 1) +
    (3 * (raw.getD 3 0 * raw.getD (((10 + 4 * raw.getD 4 0) + 1 + 3 * raw.getD 3 0) + 2) 0) + 4)) + 1) +
    (3 * (raw.getD 3 0 * raw.getD (((10 + 4 * raw.getD 4 0) + 1 + 3 * raw.getD 3 0) + 2) 0) + 4)) + 1) +
    (4 * raw.getD 3 0 + 3)) + 1 ≤ _
  omega

/-- **Theorem 8.4 (`tSpectralRound`)**: rounds any centred `k`-dimensional rational embedding
into a balanced directed cut in `Õ((n + m) · k)` Monte Carlo word-RAM time with failure
probability at most `R⁻ᵃ`. -/
theorem tSpectralRound (a : ℕ) : TSpectralRound a := by
  obtain ⟨coreRun, coreReg, C_t0, d_t0, C_c0, d_c0, hCore⟩ := roundCoreRegion a
  let fullRun : List ℕ × List ℕ → Output := fun p => coreRun (parseSpectralRound p.1, p.2)
  let fullReg : VerifiedRegion fullRun :=
    ((parseSpectralRoundRegion.first (List ℕ)).thenDo coreReg).congr (fun _ => rfl)
  -- `fromSpectralRound d` has `I.R ≤ 50 * d.R ^ 3 ≤ d.R ^ 6`, so `Nat.clog 2 I.R + 1 ≤ 7 * logScale x`.
  let C_tape := C_t0 * 7 ^ d_t0
  let d_tape := d_t0
  let C_cost := 50 + C_c0 * 7 ^ d_c0
  let d_cost := d_c0
  have hlog_ratio : ∀ x : SpectralRoundInput,
      Nat.clog 2 (RoundCoreData.fromSpectralRound x.1).R + 1 ≤ 7 * logScale x := by
    intro x
    have hR4 : 4 ≤ PublicInput.R x := by
      change 4 ≤ 2 * (2 + x.1.n + x.1.m + x.1.k + x.1.U); omega
    have h50 : 50 ≤ (PublicInput.R x) ^ 3 := by
      have : (4 : ℕ) ^ 3 ≤ (PublicInput.R x) ^ 3 := Nat.pow_le_pow_left hR4 3; omega
    have hRpow : (RoundCoreData.fromSpectralRound x.1).R ≤ (PublicInput.R x) ^ 6 := by
      calc (RoundCoreData.fromSpectralRound x.1).R
          ≤ 50 * x.1.R ^ 3 := RoundCoreData.fromSpectralRound_R_le x.1 x.2
        _ ≤ (PublicInput.R x) ^ 3 * (PublicInput.R x) ^ 3 := Nat.mul_le_mul_right _ h50
        _ = (PublicInput.R x) ^ 6 := by ring
    have h2 : (RoundCoreData.fromSpectralRound x.1).R ≤ 2 ^ (6 * Nat.clog 2 (PublicInput.R x)) := by
      have h1 : PublicInput.R x ≤ 2 ^ Nat.clog 2 (PublicInput.R x) := Nat.le_pow_clog (by decide) _
      calc _ ≤ (PublicInput.R x) ^ 6 := hRpow
        _ ≤ (2 ^ Nat.clog 2 (PublicInput.R x)) ^ 6 := Nat.pow_le_pow_left h1 6
        _ = 2 ^ (6 * Nat.clog 2 (PublicInput.R x)) := by rw [← pow_mul, Nat.mul_comm]
    have hc := Nat.clog_le_of_le_pow h2
    unfold logScale; omega
  refine solvesNearLinearMC_of_region fullReg C_tape d_tape C_cost d_cost 30 2 3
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
      have h1 := spectralRound_encode_len_le x
      have hlog1 : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ (by unfold logScale; omega)
      calc (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length
          ≤ 20 * (PublicInput.size x + 1) := h1
        _ ≤ 30 * (PublicInput.size x + 1) * 1 := by omega
        _ ≤ 30 * (PublicInput.size x + 1) * (logScale x) ^ 2 := Nat.mul_le_mul_left _ hlog1)
    spectralRound_encode_metric_le
    (fun x xs => by
      set I := RoundCoreData.fromSpectralRound x.1
      have hI : I.Valid := RoundCoreData.fromSpectralRound_valid x.1 x.2
      have hparse := parseSpectralRound_eq x.1 x.2
      have henc : PublicInput.encode x = x.1.sections := rfl
      have hpc := parseSpectralRoundRegion_cost (Formalgo.Code.encode (Value := ℕ) x.1.sections)
      have hhdr : (Formalgo.Code.encode (Value := ℕ) x.1.sections).getD 3 0 = x.1.n ∧
          (Formalgo.Code.encode (Value := ℕ) x.1.sections).getD 4 0 = x.1.m ∧
          (Formalgo.Code.encode (Value := ℕ) x.1.sections).getD
            (((10 + 4 * (Formalgo.Code.encode (Value := ℕ) x.1.sections).getD 4 0) + 1 +
              3 * (Formalgo.Code.encode (Value := ℕ) x.1.sections).getD 3 0) + 2) 0 = x.1.k := by
        have h1 := congrArg (fun f : RoundCoreFlat => (f.1.1.1, f.1.1.2.1, f.1.1.2.2.2.1)) hparse
        simpa only [parseSpectralRound, RoundCoreData.toFlat, RoundCoreData.fromSpectralRound,
          Prod.mk.injEq] using h1
      have hcc := (hCore I hI).2.1 xs
      have hlog := hlog_ratio x
      have hlog1 : 1 ≤ (logScale x) ^ d_cost := Nat.one_le_pow _ _ (by unfold logScale; omega)
      dsimp only [fullReg]
      simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost]
      rw [henc, hparse]
      have hparse_le : parseSpectralRoundRegion.plan.cost
          (Formalgo.Code.encode (Value := ℕ) x.1.sections) ≤
          50 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
        have h0 : parseSpectralRoundRegion.plan.cost
            (Formalgo.Code.encode (Value := ℕ) x.1.sections) ≤
            50 * ((x.1.n + x.1.m + 1) * (x.1.k + 1) + xs.length + 1) := by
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
      have hcore_le : coreReg.plan.cost (I.toFlat, xs) ≤
          (C_c0 * 7 ^ d_c0) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
        have hpow : (Nat.clog 2 I.R + 1) ^ d_c0 ≤ 7 ^ d_c0 * (logScale x) ^ d_cost := by
          rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlog d_c0
        have hsz : (I.d.n + I.d.m + 1) * (I.k + 1) ≤ PublicInput.size x + xs.length + 1 := by
          change (x.1.n + x.1.m + 1) * (x.1.k + 1) ≤ (x.1.n + x.1.m + 1) * (x.1.k + 1) + xs.length + 1
          omega
        calc coreReg.plan.cost (I.toFlat, xs)
            ≤ C_c0 * ((I.d.n + I.d.m + 1) * (I.k + 1)) * (Nat.clog 2 I.R + 1) ^ d_c0 := by
              simpa [Nat.mul_assoc] using hcc
          _ ≤ C_c0 * (PublicInput.size x + xs.length + 1) * (7 ^ d_c0 * (logScale x) ^ d_cost) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz) hpow
          _ = (C_c0 * 7 ^ d_c0) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by ring
      have hdist : 50 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
          (C_c0 * 7 ^ d_c0) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost =
          C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
        dsimp only [C_cost]; ring
      dsimp only [I] at hcore_le
      omega)
    (fun x N hN => by
      set I := RoundCoreData.fromSpectralRound x.1
      have hI : I.Valid := RoundCoreData.fromSpectralRound_valid x.1 x.2
      have hneed : C_t0 * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_t0 ≤ N := by
        have hpow : (Nat.clog 2 I.R + 1) ^ d_t0 ≤ 7 ^ d_t0 * (logScale x) ^ d_tape := by
          rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (hlog_ratio x) d_t0
        calc C_t0 * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_t0
            = C_t0 * PublicInput.size x * (Nat.clog 2 I.R + 1) ^ d_t0 := by
              change C_t0 * (x.1.n + x.1.m + 1) * (x.1.k + 1) * _ =
                C_t0 * ((x.1.n + x.1.m + 1) * (x.1.k + 1)) * _; ring
          _ ≤ C_t0 * PublicInput.size x * (7 ^ d_t0 * (logScale x) ^ d_tape) :=
              Nat.mul_le_mul_left _ hpow
          _ = C_tape * PublicInput.size x * (logScale x) ^ d_tape := by dsimp only [C_tape]; ring
          _ ≤ N := hN
      obtain ⟨bad, hfrac, hok⟩ := (hCore I hI).2.2 N hneed
      refine ⟨bad, ?_, ?_⟩
      · have hRge : (PublicInput.R x : ℝ) ≤ (I.R : ℝ) := by
          exact_mod_cast RoundCoreData.fromSpectralRound_R_ge x.1
        have hRpos : (0 : ℝ) < (PublicInput.R x : ℝ) ^ a :=
          pow_pos (by exact_mod_cast (by change 0 < 2 * (2 + x.1.n + x.1.m + x.1.k + x.1.U); omega)) a
        have hdiv : 1 / (I.R : ℝ) ^ a ≤ 1 / (PublicInput.R x : ℝ) ^ a :=
          one_div_le_one_div_of_le hRpos (pow_le_pow_left₀ (by positivity) hRge a)
        exact hfrac.trans hdiv
      · intro bs hbs hnb
        dsimp only [fullRun]
        have henc : PublicInput.encode x = x.1.sections := rfl
        rw [henc, parseSpectralRound_eq x.1 x.2]
        obtain ⟨h1, hacc⟩ := hok bs hbs hnb
        exact ⟨h1, (RoundCoreData.fromSpectralRound_accepts_iff x.1 x.2 _).mp hacc⟩)

end BlockFlow.Word.DirectedSpectral
