import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SpectralSolvePrep
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SketchRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.QOLOracleRegion

set_option linter.all false

/-!
# Compiled Word-RAM Theorem 5.1 (`spectralSolveCoreRegion` & `tSpectralSolve`)

Composes the verified small-word regions of:
- `SpectralSolvePrep` (`parseDirectedSpectralRegion`, `sumListKeepRegion`,
  `trivialEmbedPairsKeepRegion`, `sigmaGridNumCappedRegion`, `scaleWitPairsRegion`,
  `computeOuterParamsRegion`),
- `SCCTopo` (`sccTopoRegion` for exact `O(n + m + 1)` DAG fast-path dispatch),
- `SpectralSolveMMWU` (`mmwuCheckKeepRegion`, `mmwuCheck_risk_and_soundness`),
- `SketchRegion` (`sketchRegion`) and `QOLOracleRegion` (`qolOracleRegion`),
- `RoundRegion` (`solvesNearLinearMC_of_region`),

to export:
1. **`spectralSolveCoreRegion (a : ℕ)`**: reusable flat-RAM compiled solver for Part I's
   `DirectedSpectralCutRegion.lean` (`Theorem 2`), with near-linear cost, polynomial
   `inputMetric`, explicit embedding-dimension bound `O((U/eps)^2 · (log R)^2)`, and
   Monte Carlo failure probability `≤ 1 / R^a`.
2. **`tSpectralSolve (a : ℕ) : TSpectralSolve a`**: complete public word-RAM proof of
   Theorem 5.1 (Balanced Reweighted Spectral Solver).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine Engine.Library MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open BlockFlow.Word.Program.CoreSeedPoly
open BlockFlow.Word.Exit.Pass

/-! ## 1. Elementary `inputMetric` Extraction Helpers -/

private theorem mem_le_foldr_max {ws : List ℕ} {init w : ℕ} (hw : w ∈ ws) :
    w ≤ ws.foldr max init := by
  induction ws with
  | nil => simp at hw
  | cons a rest ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hw with rfl | hrest
    · exact le_max_left _ _
    · exact (ih hrest).trans (le_max_right _ _)

private theorem le_inputMetric_of_mem {A : Type*} [Formalgo.Code A ℕ] {x : A} {w : ℕ}
    (hw : w ∈ Formalgo.Code.encode (Value := ℕ) x) : w ≤ inputMetric x :=
  mem_le_foldr_max hw

private theorem output_entries_le_inputMetric (y : Output) (idx : ℕ) :
    (y.2.2.2.getD idx (0, 0)).1 ≤ inputMetric y ∧
    (y.2.2.2.getD idx (0, 0)).2 ≤ inputMetric y := by
  by_cases hlt : idx < y.2.2.2.length
  · rw [List.getD_eq_getElem _ _ hlt]
    set p := y.2.2.2[idx]
    have hp : p ∈ y.2.2.2 := List.getElem_mem hlt
    have hmem : ∀ w ∈ Formalgo.Code.encode (Value := ℕ) p,
        w ∈ Formalgo.Code.encode (Value := ℕ) y := by
      intro w hw
      have h1 : w ∈ Formalgo.Code.encode (Value := ℕ) y.2.2.2 := by
        change w ∈ y.2.2.2.length :: y.2.2.2.flatMap (Formalgo.Code.encode (Value := ℕ))
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, hw⟩)
      have h2 : w ∈ Formalgo.Code.encode (Value := ℕ) y.2.2 :=
        List.mem_append_right _ h1
      have h3 : w ∈ Formalgo.Code.encode (Value := ℕ) y.2 :=
        List.mem_append_right _ h2
      exact List.mem_append_right _ h3
    exact ⟨le_inputMetric_of_mem (hmem p.1 (by simp [Formalgo.Code.encode])),
           le_inputMetric_of_mem (hmem p.2 (by simp [Formalgo.Code.encode]))⟩
  · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem qolOut_entries_le_inputMetric (q : QOLOut) :
    q.1.2.2 ≤ inputMetric q ∧ ∀ p ∈ q.2.2.2, p.1 ≤ inputMetric q ∧ p.2 ≤ inputMetric q := by
  constructor
  · apply le_inputMetric_of_mem
    have h1 : q.1.2.2 ∈ Formalgo.Code.encode (Value := ℕ) q.1.2 :=
      List.mem_append_right _ (by simp [Formalgo.Code.encode])
    have h2 : q.1.2.2 ∈ Formalgo.Code.encode (Value := ℕ) q.1 :=
      List.mem_append_right _ h1
    exact List.mem_append_left _ h2
  · intro p hp
    have hmem : ∀ w ∈ Formalgo.Code.encode (Value := ℕ) p,
        w ∈ Formalgo.Code.encode (Value := ℕ) q := by
      intro w hw
      have h1 : w ∈ Formalgo.Code.encode (Value := ℕ) q.2.2.2 := by
        change w ∈ q.2.2.2.length :: q.2.2.2.flatMap (Formalgo.Code.encode (Value := ℕ))
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, hw⟩)
      have h2 : w ∈ Formalgo.Code.encode (Value := ℕ) q.2.2 := List.mem_append_right _ h1
      have h3 : w ∈ Formalgo.Code.encode (Value := ℕ) q.2 := List.mem_append_right _ h2
      exact List.mem_append_right _ h3
    exact ⟨le_inputMetric_of_mem (hmem p.1 (by simp [Formalgo.Code.encode])),
           le_inputMetric_of_mem (hmem p.2 (by simp [Formalgo.Code.encode]))⟩

private theorem inputMetric_le_of_code_le {A : Type*} [Formalgo.Code A ℕ] (x : A) (M : ℕ)
    (hlen : (Formalgo.Code.encode (Value := ℕ) x).length ≤ M)
    (hwords : ∀ w ∈ Formalgo.Code.encode (Value := ℕ) x, w ≤ M) :
    inputMetric x ≤ M := by
  unfold inputMetric; dsimp only
  have aux : ∀ (ws : List ℕ) (init : ℕ), init ≤ M → (∀ w ∈ ws, w ≤ M) → ws.foldr max init ≤ M := by
    intro ws
    induction ws with
    | nil => intro init hi _; exact hi
    | cons a rest ih =>
      intro init hi hw
      simp only [List.foldr_cons]
      exact max_le (hw a List.mem_cons_self) (ih init hi fun w h => hw w (List.mem_cons_of_mem a h))
  exact aux _ _ hlen hwords

private theorem code_encode_listNat (L : List ℕ) :
    Formalgo.Code.encode (Value := ℕ) L = L.length :: L := by
  change L.length :: L.flatMap (fun w => [w]) = L.length :: L
  congr 1
  induction L with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_cons, ih]

private theorem inputMetric_listNat_le (L : List ℕ) (M : ℕ)
    (hlen : L.length + 1 ≤ M) (hwords : ∀ w ∈ L, w ≤ M) :
    inputMetric L ≤ M := by
  refine inputMetric_le_of_code_le L M ?_ ?_
  · rw [code_encode_listNat]; simp; omega
  · intro w hw
    rw [code_encode_listNat] at hw
    rcases List.mem_cons.mp hw with rfl | hm
    · omega
    · exact hwords w hm

private theorem inputMetric_output_le (y : Output) (M : ℕ)
    (h1 : y.1 ≤ M) (h2 : y.2.1 ≤ M)
    (hl1 : y.2.2.1.length ≤ M) (hp1 : ∀ p ∈ y.2.2.1, p.1 ≤ M ∧ p.2 ≤ M)
    (hl2 : y.2.2.2.length ≤ M) (hp2 : ∀ p ∈ y.2.2.2, p.1 ≤ M ∧ p.2 ≤ M)
    (hlen : 4 + 2 * y.2.2.1.length + 2 * y.2.2.2.length ≤ M) :
    inputMetric y ≤ M := by
  have hcode_len : (Formalgo.Code.encode (Value := ℕ) y).length =
      4 + 2 * y.2.2.1.length + 2 * y.2.2.2.length := by
    have hfl : ∀ L : List (ℕ × ℕ),
        (L.flatMap (Formalgo.Code.encode (Value := ℕ))).length = 2 * L.length := by
      intro L; induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
        have ha : (Formalgo.Code.encode (Value := ℕ) a).length = 2 := by
          change ([a.1] ++ [a.2]).length = 2; rfl
        omega
    change ([y.1] ++ ([y.2.1] ++ ((y.2.2.1.length ::
      y.2.2.1.flatMap (Formalgo.Code.encode (Value := ℕ))) ++
      (y.2.2.2.length :: y.2.2.2.flatMap (Formalgo.Code.encode (Value := ℕ)))))).length = _
    simp only [List.length_append, List.length_cons, List.length_nil, hfl]; omega
  refine inputMetric_le_of_code_le y M (by omega) fun w hw => ?_
  change w ∈ [y.1] ++ ([y.2.1] ++ ((y.2.2.1.length ::
      y.2.2.1.flatMap (Formalgo.Code.encode (Value := ℕ))) ++
      (y.2.2.2.length :: y.2.2.2.flatMap (Formalgo.Code.encode (Value := ℕ))))) at hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hw
  rcases hw with rfl | rfl | (rfl | ⟨p, hp, hwp⟩) | (rfl | ⟨p, hp, hwp⟩)
  · exact h1
  · exact h2
  · exact hl1
  · simp only [Formalgo.Code.encode, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hwp
    rcases hwp with rfl | rfl
    · exact (hp1 p hp).1
    · exact (hp1 p hp).2
  · exact hl2
  · simp only [Formalgo.Code.encode, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hwp
    rcases hwp with rfl | rfl
    · exact (hp2 p hp).1
    · exact (hp2 p hp).2

private theorem log2_le_of_mul_pow {C d R : ℕ} (x : ℕ) (hx : x ≤ C * R ^ d) :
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

private theorem clog_le_of_mul_pow {C d R : ℕ} (x : ℕ) (hx : x ≤ C * R ^ d) :
    Nat.clog 2 x ≤ (C.log2 + 1) + d * Nat.clog 2 R := by
  have h1 : C ≤ 2 ^ (Nat.log 2 C + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C)
  have h2 : R ≤ 2 ^ Nat.clog 2 R := Nat.le_pow_clog (by decide) R
  rw [Nat.log2_eq_log_two]
  have hpow : x ≤ 2 ^ ((Nat.log 2 C + 1) + d * Nat.clog 2 R) := by
    calc x ≤ C * R ^ d := hx
      _ ≤ 2 ^ (Nat.log 2 C + 1) * (2 ^ Nat.clog 2 R) ^ d :=
          Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 d)
      _ = 2 ^ ((Nat.log 2 C + 1) + d * Nat.clog 2 R) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  exact Nat.clog_le_of_le_pow hpow

/-! ## 2. Compiled Outer Binary-Search `Countdown` Loop (`bsLoopRegion`) -/

/-- State of the compiled outer binary-search loop:
`((rem, lo, hi, failFlag, tapeOff), bestWit, (outerParams, mmwuGraph, xs))`. -/
abbrev BSState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × MMWUWit × (OuterParams × MMWUGraph × List ℕ)

def bsRem (s : BSState) : ℕ := s.1.1
def bsDone (s : BSState) : ℕ :=
  if s.1.2.2.2.1 = 0 ∧ s.1.2.1 + 1 < s.1.2.2.1 then 0 else 1

/-- Construct `MMWUScalars` from `OuterParams` and a grid threshold numerator `σNum`. -/
def outerToMMWUScalars (op : OuterParams) (σNum : ℕ) : MMWUScalars :=
  let g1 := op.1; let g3 := op.2.2.1; let g4 := op.2.2.2
  (((g1.1, g1.2.1, g1.2.2.1, g1.2.2.2.2.2.1), (σNum, g3.1, g3.2.1, g3.2.2.1)),
   ((g3.2.2.2.1, g3.2.2.2.2, g4.1, g4.2.1), (g4.2.2.1, g4.2.2.2.1, g4.2.2.2.2.1, g4.2.2.2.2.2)))

/-- Pure single binary-search step invoking `mmwuCheckKeepFn` at `mid = (lo + hi) / 2`. -/
def bsStepFn (skRun : List ℕ × List ℕ → Output) (qolRun : QOLFlat × List ℕ → QOLOut)
    (s : BSState) : BSState :=
  let rem := s.1.1; let lo := s.1.2.1; let hi := s.1.2.2.1
  let fl := s.1.2.2.2.1; let off := s.1.2.2.2.2
  if fl = 0 ∧ lo + 1 < hi then
    let op := s.2.2.1; let gr := s.2.2.2.1; let xs := s.2.2.2.2
    let mid := (lo + hi) / 2
    let σNum := sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 mid
    let par : MMWUParams := (outerToMMWUScalars op σNum, gr)
    let out := (mmwuCheckKeepFn skRun qolRun (off, par, xs)).2
    let nextOff := off + op.2.2.2.2.1 * (op.2.2.2.2.2.2.1 + op.2.2.2.2.2.2.2.1)
    if out.1.1 = 1 ∧ out.1.2 = 1 then
      ((rem - 1, lo, mid, 0, nextOff), out.2, (op, gr, xs))
    else if out.1.1 = 1 ∧ out.1.2 = 2 then
      ((rem - 1, mid, hi, 0, nextOff), s.2.1, (op, gr, xs))
    else
      ((rem - 1, lo, hi, 1, nextOff), s.2.1, (op, gr, xs))
  else s

private def bsRunTest (s : BSState) : Prop := s.1.2.2.2.1 = 0 ∧ s.1.2.1 + 1 < s.1.2.2.1
private instance : DecidablePred bsRunTest := fun s => by unfold bsRunTest; infer_instance
private noncomputable def bsRunProbe : CheckedProbe bsRunTest := compile_checked_probe(bsRunTest)

private noncomputable def bsStepBodyReg {skRun : List ℕ × List ℕ → Output}
    (skReg : VerifiedRegion skRun) {qolRun : QOLFlat × List ℕ → QOLOut}
    (qolReg : VerifiedRegion qolRun) :
    VerifiedRegion (fun s : BSState =>
      let rem := s.1.1; let lo := s.1.2.1; let hi := s.1.2.2.1; let off := s.1.2.2.2.2
      let op := s.2.2.1; let gr := s.2.2.2.1; let xs := s.2.2.2.2
      let mid := (lo + hi) / 2
      let σNum := sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 mid
      let par : MMWUParams := (outerToMMWUScalars op σNum, gr)
      let out := (mmwuCheckKeepFn skRun qolRun (off, par, xs)).2
      let nextOff := off + op.2.2.2.2.1 * (op.2.2.2.2.2.2.1 + op.2.2.2.2.2.2.2.1)
      if out.1.1 = 1 ∧ out.1.2 = 1 then
        (((rem - 1, lo, mid, 0, nextOff), out.2, (op, gr, xs)) : BSState)
      else if out.1.1 = 1 ∧ out.1.2 = 2 then
        (((rem - 1, mid, hi, 0, nextOff), s.2.1, (op, gr, xs)) : BSState)
      else
        (((rem - 1, lo, hi, 1, nextOff), s.2.1, (op, gr, xs)) : BSState)) :=
  ((verified_moving_action(fun s : BSState =>
      let op := s.2.2.1; let mid := (s.1.2.1 + s.1.2.2.1) / 2
      ((op.1.2.2.2.2.1, op.2.1.1, op.2.1.2.2.2, mid), s)))
    |>.thenDo (sigmaGridNumCappedRegion.first BSState)
    |>.thenDo (verified_moving_action(fun z : ℕ × BSState =>
      let σNum := z.1; let s := z.2
      let op := s.2.2.1; let gr := s.2.2.2.1; let xs := s.2.2.2.2
      ((s.1.2.2.2.2, (outerToMMWUScalars op σNum, gr), xs), (s.1, s.2.1, op))))
    |>.thenDo ((mmwuCheckKeepRegion skReg qolReg).first
      ((ℕ × ℕ × ℕ × ℕ × ℕ) × MMWUWit × OuterParams))
    |>.thenDo (verified_moving_action(fun z :
        ((MMWUParams × List ℕ) × MMWUOut) × ((ℕ × ℕ × ℕ × ℕ × ℕ) × MMWUWit × OuterParams) =>
      let gr := z.1.1.1.2; let xs := z.1.1.2; let out := z.1.2
      let ctrl := z.2.1; let wit := z.2.2.1; let op := z.2.2.2
      let rem := ctrl.1; let lo := ctrl.2.1; let hi := ctrl.2.2.1; let off := ctrl.2.2.2.2
      let mid := (lo + hi) / 2
      let nextOff := off + op.2.2.2.2.1 * (op.2.2.2.2.2.2.1 + op.2.2.2.2.2.2.2.1)
      if out.1.1 = 1 ∧ out.1.2 = 1 then
        (((rem - 1, lo, mid, 0, nextOff), out.2, (op, gr, xs)) : BSState)
      else if out.1.1 = 1 ∧ out.1.2 = 2 then
        (((rem - 1, mid, hi, 0, nextOff), wit, (op, gr, xs)) : BSState)
      else
        (((rem - 1, lo, hi, 1, nextOff), wit, (op, gr, xs)) : BSState)))).congr (fun s => by
          dsimp only
          have h1 := (mmwuCheckKeepFn_inv skRun qolRun
            (outerToMMWUScalars s.2.2.1
              (sigmaGridNumCapped s.2.2.1.1.2.2.2.2.1 s.2.2.1.2.1.1 s.2.2.1.2.1.2.2.2
                ((s.1.2.1 + s.1.2.2.1) / 2)), s.2.2.2.1) s.1.2.2.2.2 s.2.2.2.2).1
          rw [h1])

private noncomputable def bsStepRegion {skRun : List ℕ × List ℕ → Output}
    (skReg : VerifiedRegion skRun) {qolRun : QOLFlat × List ℕ → QOLOut}
    (qolReg : VerifiedRegion qolRun) : VerifiedRegion (bsStepFn skRun qolRun) :=
  (VerifiedRegion.branch bsRunTest bsRunProbe (bsStepBodyReg skReg qolReg)
    (verified_moving_action(fun s : BSState => s))).congr (fun s => by
      unfold bsStepFn bsRunTest; dsimp only; split_ifs <;> rfl)

private instance : DecidablePred (Countdown.more bsRem bsDone) :=
  fun s => by unfold Countdown.more bsRem bsDone; infer_instance

private noncomputable def bsProbe : CheckedProbe (Countdown.more bsRem bsDone) :=
  compile_checked_probe(Countdown.more bsRem bsDone)

private def bsLoopEnv : Envelope where
  eval m i := 4 * (m + i) * (m + i) * (m + i) + 4
  mono := fun {m₁ m₂ i₁ i₂} hm hi => by
    have h1 : m₁ + i₁ ≤ m₂ + i₂ := Nat.add_le_add hm hi
    exact Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) h1) h1) 4
  covers m i := by
    have h1 : m ≤ m + i := Nat.le_add_right m i
    by_cases h0 : m = 0
    · subst h0; omega
    · have hmi : 1 ≤ m + i := by omega
      have h2 : m + i ≤ (m + i) * (m + i) := Nat.le_mul_self _
      have h3 : (m + i) * (m + i) ≤ (m + i) * (m + i) * (m + i) := Nat.le_mul_of_pos_right _ hmi
      have h4 : 4 * (m + i) * (m + i) * (m + i) = 4 * ((m + i) * (m + i) * (m + i)) := by ring
      omega
  small {_ _ f g} hf hg := by
    letI := hf; letI := hg
    haveI : Growth (fun x => f x + g x) := Growth.add
    haveI : Growth (fun x => 4 * (f x + g x)) := inferInstance
    haveI : Growth (fun x => 4 * (f x + g x) * (f x + g x)) := inferInstance
    haveI : Growth (fun x => 4 * (f x + g x) * (f x + g x) * (f x + g x)) := inferInstance
    exact Growth.add (g := fun _ => 4)

private theorem bsSizeOK_pairList {M : ℕ} {xs : List (ℕ × ℕ)}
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

private def bsLoopBound {skRun : List ℕ × List ℕ → Output} (skReg : VerifiedRegion skRun)
    {qolRun : QOLFlat × List ℕ → QOLOut} (qolReg : VerifiedRegion qolRun) :
    IterationBound (Kernel.call (bsStepFn skRun qolRun) (bsStepRegion skReg qolReg).plan.cost) where
  cap := bsLoopEnv
  inv m i s :=
    0 < m ∧
    SizeOK (m + i) s.1.1 ∧ SizeOK m s.1.2.1 ∧ SizeOK m s.1.2.2.1 ∧
    SizeOK (m + 1) s.1.2.2.2.1 ∧ s.1.2.2.2.2 < m + 2 * i * m * m ∧
    SizeOK (2 * m * m + m + 2) s.2.1 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    have hoff := SizeOK.nat_iff.mp h12222
    have hm2 : m ≤ 2 * m * m + m + 2 := by omega
    exact ⟨hm, by simpa using h11, h121, h1221, h12221.widen (by omega), by simp; omega,
      h21.widen hm2, h22⟩
  step := by
    intro m i s _ _ hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hlo, hhi, hfl, hoff, hwit, hrest⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hlov := SizeOK.nat_iff.mp hlo
    have hhiv := SizeOK.nat_iff.mp hhi
    unfold bsStepFn; dsimp only
    by_cases hgo : s.1.2.2.2.1 = 0 ∧ s.1.2.1 + 1 < s.1.2.2.1
    · rw [if_pos hgo]
      obtain ⟨hop, _⟩ := SizeOK.pair_iff.mp hrest
      obtain ⟨hg1, h234⟩ := SizeOK.pair_iff.mp hop
      obtain ⟨hn, _⟩ := SizeOK.pair_iff.mp hg1
      obtain ⟨_, h34⟩ := SizeOK.pair_iff.mp h234
      obtain ⟨_, hg4⟩ := SizeOK.pair_iff.mp h34
      obtain ⟨_, hg42⟩ := SizeOK.pair_iff.mp hg4
      obtain ⟨hT, hg43⟩ := SizeOK.pair_iff.mp hg42
      obtain ⟨hkC, hg44⟩ := SizeOK.pair_iff.mp hg43
      obtain ⟨hskS, hg45⟩ := SizeOK.pair_iff.mp hg44
      obtain ⟨hqS, hwC⟩ := SizeOK.pair_iff.mp hg45
      have hnv : s.2.2.1.1.1 < m := SizeOK.nat_iff.mp hn
      have hTv : s.2.2.1.2.2.2.2.1 < m := SizeOK.nat_iff.mp hT
      have hkCv : s.2.2.1.2.2.2.2.2.1 < m := SizeOK.nat_iff.mp hkC
      have hskSv : s.2.2.1.2.2.2.2.2.2.1 < m := SizeOK.nat_iff.mp hskS
      have hqSv : s.2.2.1.2.2.2.2.2.2.2.1 < m := SizeOK.nat_iff.mp hqS
      have hwCv : s.2.2.1.2.2.2.2.2.2.2.2 < m := SizeOK.nat_iff.mp hwC
      have hnextOff : s.1.2.2.2.2 + s.2.2.1.2.2.2.2.1 *
          (s.2.2.1.2.2.2.2.2.2.1 + s.2.2.1.2.2.2.2.2.2.2.1) < m + 2 * (i + 1) * m * m := by
        have hmul : s.2.2.1.2.2.2.2.1 * (s.2.2.1.2.2.2.2.2.2.1 + s.2.2.1.2.2.2.2.2.2.2.1) ≤
            m * (2 * m) := Nat.mul_le_mul (le_of_lt hTv) (by omega)
        have hrew : m + 2 * (i + 1) * m * m = m + 2 * i * m * m + m * (2 * m) := by ring
        omega
      set op := s.2.2.1; set gr := s.2.2.2.1; set xs := s.2.2.2.2
      set mid := (s.1.2.1 + s.1.2.2.1) / 2
      set σNum := sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 mid
      set par : MMWUParams := (outerToMMWUScalars op σNum, gr)
      have hinv := mmwuCheckKeepFn_inv skRun qolRun par s.1.2.2.2.2 xs
      obtain ⟨res, hres⟩ : ∃ res, mmwuCheckKeepFn skRun qolRun (s.1.2.2.2.2, par, xs) = res := ⟨_, rfl⟩
      rw [hres] at hinv ⊢
      have hm2 : m ≤ m * m := Nat.le_mul_self m
      have h2mm : 2 * m * m = 2 * (m * m) := by ring
      split_ifs with h1 h2 <;> dsimp only
      · obtain ⟨_, hk_le, _, hden_le, hlen_eq, hent⟩ := hinv.2.2.2 h1
        have hk_le' : res.2.2.1.1 ≤ op.2.2.2.2.2.1 := hk_le
        have hden_le' : res.2.2.1.2 ≤ op.2.2.2.2.2.2.2.2 := hden_le
        have hlen_eq' : res.2.2.2.length = op.1.1 * res.2.2.1.1 := hlen_eq
        have hnk : op.1.1 * res.2.2.1.1 ≤ m * m :=
          Nat.mul_le_mul (by omega) (by omega)
        have hwit' : SizeOK (2 * m * m + m + 2) res.2.2 := by
          refine SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr
            ⟨SizeOK.nat_iff.mpr (lt_of_le_of_lt hk_le' (by omega)),
             SizeOK.nat_iff.mpr (lt_of_le_of_lt hden_le' (by omega))⟩, ?_⟩
          refine bsSizeOK_pairList (by rw [hlen_eq']; omega) (by rw [hlen_eq']; omega) fun p hp => ?_
          obtain ⟨hp1, hp2⟩ := hent p hp
          have hp1' : p.1 ≤ op.2.2.2.2.2.2.2.2 := hp1
          have hp2' : p.2 ≤ op.2.2.2.2.2.2.2.2 := hp2
          exact ⟨by omega, by omega⟩
        exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hlo, SizeOK.nat_iff.mpr (by omega),
          SizeOK.nat_iff.mpr (by omega), hnextOff, hwit', hrest⟩
      · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hhi,
          SizeOK.nat_iff.mpr (by omega), hnextOff, hwit, hrest⟩
      · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hlo, hhi,
          SizeOK.nat_iff.mpr (by omega), hnextOff, hwit, hrest⟩
    · rw [if_neg hgo]
      exact ⟨hm, hrem.widen (by omega), hlo, hhi, hfl, by
        have hstep : 2 * i * m * m ≤ 2 * (i + 1) * m * m := by
          have : 2 * (i + 1) * m * m = 2 * i * m * m + 2 * m * m := by ring
          omega
        omega, hwit, hrest⟩
  fits := by
    intro m i s _ hst
    obtain ⟨hm, hrem, hlo, hhi, hfl, hoff, hwit, hrest⟩ := hst
    change SizeOK (4 * (m + i) * (m + i) * (m + i) + 4) s
    have hmi : 1 ≤ m + i := by omega
    have hpow3 : 4 * (m + i) * (m + i) * (m + i) = 4 * ((m + i) * (m + i) * (m + i)) := by ring
    have hmi2 : m + i ≤ (m + i) * (m + i) := Nat.le_mul_self _
    have hmi3 : (m + i) * (m + i) ≤ (m + i) * (m + i) * (m + i) := Nat.le_mul_of_pos_right _ hmi
    have hle1 : m + i ≤ 4 * (m + i) * (m + i) * (m + i) + 4 := by omega
    have hle2 : m + 2 * i * m * m ≤ 4 * (m + i) * (m + i) * (m + i) + 4 := by
      have h1 : m * m ≤ (m + i) * (m + i) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : i * (m * m) ≤ (m + i) * ((m + i) * (m + i)) := Nat.mul_le_mul (by omega) h1
      have h3 : 2 * i * m * m = 2 * (i * (m * m)) := by ring
      have h4 : (m + i) * ((m + i) * (m + i)) = (m + i) * (m + i) * (m + i) := by ring
      omega
    have hle3 : 2 * m * m + m + 2 ≤ 4 * (m + i) * (m + i) * (m + i) + 4 := by
      have h1 : m * m ≤ (m + i) * (m + i) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : 2 * m * m = 2 * (m * m) := by ring
      omega
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen hle1, SizeOK.pair_iff.mpr ⟨hlo.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hhi.widen (by omega), SizeOK.pair_iff.mpr
          ⟨hfl.widen (by omega), SizeOK.nat_iff.mpr (lt_of_lt_of_le hoff hle2)⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hwit.widen hle3, hrest.widen (by omega)⟩⟩

private instance : Growth bsRem := by unfold bsRem; infer_instance

private noncomputable def bsLoopRegion {skRun : List ℕ × List ℕ → Output}
    (skReg : VerifiedRegion skRun) {qolRun : QOLFlat × List ℕ → QOLOut}
    (qolReg : VerifiedRegion qolRun) :
    VerifiedRegion (Countdown.output bsRem bsDone (bsStepFn skRun qolRun)) :=
  VerifiedRegion.countdown bsRem bsDone (bsStepFn skRun qolRun) (bsStepRegion skReg qolReg) bsProbe
    (fun s hmore => by
      have h1 : bsDone s = 0 := hmore.2
      have hgo : s.1.2.2.2.1 = 0 ∧ s.1.2.1 + 1 < s.1.2.2.1 := by
        unfold bsDone at h1; by_contra hc; rw [if_neg hc] at h1; exact absurd h1 (by decide)
      unfold bsRem bsStepFn; dsimp only; rw [if_pos hgo]; split_ifs <;> rfl)
    (bsLoopBound skReg qolReg)

/-! ## 3. Full Flat-RAM Solver Pipeline (`spectralSolveCoreImpl`) -/

/-- Shared body of `spectralSolveCoreFn` parameterized by precomputed DAG flag,
trivial witness, outer parameters, and MMWU graph (avoids unfolding `Countdown.output`). -/
private def spectralSolveCoreBody (skRun : List ℕ × List ℕ → Output)
    (qolRun : QOLFlat × List ℕ → QOLOut) (xs : List ℕ)
    (intraSum : ℕ) (trivPairs : List (ℕ × ℕ)) (op : OuterParams) (gr : MMWUGraph) : Output :=
  if intraSum = 0 then
    (1, 1, [(0, 0), (1, 0)], trivPairs)
  else
    let initSt : BSState :=
      ((op.2.1.2.2.1, 0, op.2.1.2.1, 0, 0), ((1, 1), trivPairs), (op, gr, xs))
    let finSt := Countdown.output bsRem bsDone (bsStepFn skRun qolRun) initSt
    if finSt.1.2.2.2.1 = 0 then
      let σHi := sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 finSt.1.2.2.1
      let gNum := (op.2.2.1.2.1 + 11) * σHi
      let gDen := op.2.2.1.2.1 * op.2.2.1.1
      let witK := finSt.2.1.1.1; let witDen := finSt.2.1.1.2; let witPairs := finSt.2.1.2
      let scaled := (List.range witPairs.length).map fun i =>
        let pr := witPairs.getD i (0, 0)
        (gDen * pr.1, gDen * pr.2)
      (1, gDen * witDen, [(gNum * witDen, 0), (witK, 0)], scaled)
    else
      (0, 1, [], [])

/-- Pure flat-RAM solver function implementing DAG dispatch + binary search over `mmwuCheckKeepFn`. -/
def spectralSolveCoreFn (K : SolveConsts) (skRun : List ℕ × List ℕ → Output)
    (qolRun : QOLFlat × List ℕ → QOLOut) (inp : DirectedSpectralFlat × List ℕ) : Output :=
  let dFlat := inp.1; let xs := inp.2
  let n := dFlat.1.1; let m := dFlat.1.2.1
  let piNum := dFlat.2.2.2.2.1
  let piTot := sumListFn n piNum
  let topo := sccTopo ((n, m), (dFlat.2.1, dFlat.2.2.1))
  let intraSum := sumListFn m topo.2.2
  let trivPairs := trivialEmbedPairs n piTot piNum
  let op := computeOuterParams K dFlat piTot
  let gr : MMWUGraph := ((dFlat.2.1, dFlat.2.2.1), (piNum, dFlat.2.2.2.2.2, dFlat.2.2.2.1))
  spectralSolveCoreBody skRun qolRun xs intraSum trivPairs op gr

-- Stage A: `piTot`, `sccTopo`, `intraSum`, `trivPairs`.
private abbrev DSHdr := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev SolvePrepOut := (ℕ × ℕ × List (ℕ × ℕ)) × (DirectedSpectralFlat × List ℕ)

private def cloneNatWork (L : List ℕ) : ℕ := 3 * L.length + 4
private instance : Growth cloneNatWork := by unfold cloneNatWork; infer_instance
private def cloneNatEntry (L : List ℕ) (i : ℕ) : ℕ := L.getD i 0

private noncomputable def cloneNatListKeepReg :
    VerifiedRegion (fun L : List ℕ => (L, L)) :=
  (verified_bounded(Algorithm.fillRows (fun L : List ℕ => L.length) cloneNatEntry,
    cloneNatWork, fill_cost (fun L : List ℕ => L.length) cloneNatEntry)).congr (fun L => by
      refine Prod.ext rfl (List.ext_getElem (by simp) fun i hi _ => ?_)
      simp only [cloneNatEntry, List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem L 0 (by simpa using hi))

private theorem cloneNatListKeepReg_cost (L : List ℕ) :
    cloneNatListKeepReg.plan.cost L ≤ 3 * L.length + 4 := by
  dsimp only [cloneNatListKeepReg, VerifiedRegion.congr_cost]
  exact le_rfl

private noncomputable def solvePrepS1Reg :
    VerifiedRegion (fun inp : DirectedSpectralFlat × List ℕ =>
      let dFlat := inp.1
      let piTot := sumListFn dFlat.1.1 dFlat.2.2.2.2.1
      let topo := sccTopo ((dFlat.1.1, dFlat.1.2.1), (dFlat.2.1, dFlat.2.2.1))
      ((piTot, topo), inp)) :=
  ((verified_moving_action(fun inp : DirectedSpectralFlat × List ℕ =>
      ((inp.1.1.1, inp.1.2.2.2.2.1),
       (inp.1.1, (inp.1.2.1, inp.1.2.2.1, inp.1.2.2.2.1, inp.1.2.2.2.2.2), inp.2))))
    |>.thenDo (sumListKeepRegion.first
      (DSHdr × (List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ))
    |>.thenDo (verified_moving_action(fun z :
        ((ℕ × List ℕ) × ℕ) × (DSHdr × (List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ) =>
      (z.2.2.1.1, (z.1.2, z.2.1, (z.2.2.1.2.1, z.2.2.1.2.2.1, z.1.1.2, z.2.2.1.2.2.2), z.2.2.2))))
    |>.thenDo (cloneNatListKeepReg.first
      (ℕ × DSHdr × (List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ))
    |>.thenDo (verified_moving_action(fun z :
        (List ℕ × List ℕ) × (ℕ × DSHdr × (List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ) =>
      (z.2.2.2.1.1,
        (z.1.1, z.1.2, z.2.1, z.2.2.1,
          (z.2.2.2.1.2.1, z.2.2.2.1.2.2.1, z.2.2.2.1.2.2.2), z.2.2.2.2))))
    |>.thenDo (cloneNatListKeepReg.first
      (List ℕ × List ℕ × ℕ × DSHdr × (List ℕ × List ℕ × List ℕ) × List ℕ))
    |>.thenDo (verified_moving_action(fun z :
        (List ℕ × List ℕ) ×
        (List ℕ × List ℕ × ℕ × DSHdr × (List ℕ × List ℕ × List ℕ) × List ℕ) =>
      let headOrig := z.1.1; let headCopy := z.1.2
      let tailOrig := z.2.1; let tailCopy := z.2.2.1
      let piTot := z.2.2.2.1; let hdr := z.2.2.2.2.1
      let rest := z.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2
      let dFlat : DirectedSpectralFlat := (hdr, (tailOrig, headOrig, rest.1, rest.2.1, rest.2.2))
      (((hdr.1, hdr.2.1), (tailCopy, headCopy)), (piTot, dFlat, xs))))
    |>.thenDo (sccTopoRegion.first (ℕ × DirectedSpectralFlat × List ℕ))
    |>.thenDo (verified_moving_action(fun z : SccTopoOut × (ℕ × DirectedSpectralFlat × List ℕ) =>
      ((z.2.1, z.1), (z.2.2.1, z.2.2.2))))).congr (fun _ => rfl)

private noncomputable def solvePrepS2Reg :
    VerifiedRegion (fun z : (ℕ × SccTopoOut) × (DirectedSpectralFlat × List ℕ) =>
      let piTot := z.1.1; let topo := z.1.2; let dFlat := z.2.1; let xs := z.2.2
      let intraSum := sumListFn dFlat.1.2.1 topo.2.2
      let trivPairs := trivialEmbedPairs dFlat.1.1 piTot dFlat.2.2.2.2.1
      (((intraSum, piTot, trivPairs), (dFlat, xs)) : SolvePrepOut)) :=
  ((verified_moving_action(fun z : (ℕ × SccTopoOut) × (DirectedSpectralFlat × List ℕ) =>
      ((z.2.1.1.2.1, z.1.2.2.2), (z.1.1, z.2.1, z.2.2))))
    |>.thenDo (sumListKeepRegion.first (ℕ × DirectedSpectralFlat × List ℕ))
    |>.thenDo (verified_moving_action(fun z :
        ((ℕ × List ℕ) × ℕ) × (ℕ × DirectedSpectralFlat × List ℕ) =>
      let intraSum := z.1.2; let piTot := z.2.1; let dFlat := z.2.2.1; let xs := z.2.2.2
      (((dFlat.1.1, piTot), dFlat.2.2.2.2.1),
       (intraSum, dFlat.1, (dFlat.2.1, dFlat.2.2.1, dFlat.2.2.2.1, dFlat.2.2.2.2.2), xs))))
    |>.thenDo (trivialEmbedPairsKeepRegion.first
      (ℕ × DSHdr × (List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ))
    |>.thenDo (verified_moving_action(fun z :
        (((ℕ × ℕ) × List ℕ) × List (ℕ × ℕ)) ×
        (ℕ × DSHdr × (List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ) =>
      let piTot := z.1.1.1.2; let piNum := z.1.1.2; let trivPairs := z.1.2
      let intraSum := z.2.1; let hdr := z.2.2.1; let arr := z.2.2.2.1; let xs := z.2.2.2.2
      let dFlat : DirectedSpectralFlat := (hdr, (arr.1, arr.2.1, arr.2.2.1, piNum, arr.2.2.2))
      (((intraSum, piTot, trivPairs), (dFlat, xs)) : SolvePrepOut)))).congr (fun _ => rfl)

private def isDagTest (z : SolvePrepOut) : Prop := z.1.1 = 0
private instance : DecidablePred isDagTest := fun z => by unfold isDagTest; infer_instance
private noncomputable def isDagProbe : CheckedProbe isDagTest := compile_checked_probe(isDagTest)

private noncomputable def solveDagOutReg :
    VerifiedRegion (fun z : SolvePrepOut =>
      ((1, 1, [(0, 0), (1, 0)], z.1.2.2) : Output)) :=
  ((verified_moving_action(fun z : SolvePrepOut => (((0, 0), (1, 0)), z.1.2.2)))
    |>.thenDo (pair2Region.first (List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action(fun z : List (ℕ × ℕ) × List (ℕ × ℕ) =>
      ((1, 1, z.1, z.2) : Output)))).congr (fun _ => rfl)

private def bsOkTest (s : BSState) : Prop := s.1.2.2.2.1 = 0
private instance : DecidablePred bsOkTest := fun s => by unfold bsOkTest; infer_instance
private noncomputable def bsOkProbe : CheckedProbe bsOkTest := compile_checked_probe(bsOkTest)

private def solvePackOkFn (finSt : BSState) : Output :=
  let op := finSt.2.2.1
  let σHi := sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 finSt.1.2.2.1
  let gNum := (op.2.2.1.2.1 + 11) * σHi
  let gDen := op.2.2.1.2.1 * op.2.2.1.1
  let witK := finSt.2.1.1.1; let witDen := finSt.2.1.1.2; let witPairs := finSt.2.1.2
  let scaled := (List.range witPairs.length).map fun i =>
    let pr := witPairs.getD i (0, 0)
    (gDen * pr.1, gDen * pr.2)
  (1, gDen * witDen, [(gNum * witDen, 0), (witK, 0)], scaled)

private noncomputable def solvePackOkReg :
    VerifiedRegion solvePackOkFn :=
  ((verified_moving_action(fun s : BSState =>
      let op := s.2.2.1
      ((op.1.2.2.2.2.1, op.2.1.1, op.2.1.2.2.2, s.1.2.2.1),
       (op.2.2.1.2.1, op.2.2.1.1, s.2.1))))
    |>.thenDo (sigmaGridNumCappedRegion.first (ℕ × ℕ × MMWUWit))
    |>.thenDo (verified_moving_action(fun z : ℕ × (ℕ × ℕ × MMWUWit) =>
      let σHi := z.1; let eps0Den := z.2.1; let sigDen := z.2.2.1; let wit := z.2.2.2
      let gNum := (eps0Den + 11) * σHi; let gDen := eps0Den * sigDen
      (((wit.2.length, gDen), wit.2), (gNum, gDen, wit.1))))
    |>.thenDo (scaleWitPairsRegion.first (ℕ × ℕ × (ℕ × ℕ)))
    |>.thenDo (verified_moving_action(fun z : List (ℕ × ℕ) × (ℕ × ℕ × (ℕ × ℕ)) =>
      let scaled := z.1; let gNum := z.2.1; let gDen := z.2.2.1
      let witK := z.2.2.2.1; let witDen := z.2.2.2.2
      (((gNum * witDen, 0), (witK, 0)), (gDen * witDen, scaled))))
    |>.thenDo (pair2Region.first (ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action(fun z : List (ℕ × ℕ) × (ℕ × List (ℕ × ℕ)) =>
      ((1, z.2.1, z.1, z.2.2) : Output)))).congr
    (fun _ => rfl)

private noncomputable def solvePackFailReg :
    VerifiedRegion (fun _ : BSState => ((0, 1, [], []) : Output)) :=
  ((verified_moving_action(fun _ : BSState => ((0 : ℕ), (0 : ℕ))))
    |>.thenDo (emptyPairsRegion.first ℕ)
    |>.thenDo (verified_moving_action(fun z : List (ℕ × ℕ) × ℕ => ((0 : ℕ), z.1)))
    |>.thenDo (emptyPairsRegion.first (List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action(fun z : List (ℕ × ℕ) × List (ℕ × ℕ) =>
      ((0, 1, z.2, z.1) : Output)))).congr (fun _ => rfl)

private theorem bsRun_op_eq (skRun : List ℕ × List ℕ → Output)
    (qolRun : QOLFlat × List ℕ → QOLOut) (n : ℕ) (s : BSState) :
    (Countdown.run bsDone (bsStepFn skRun qolRun) n s).2.2.1 = s.2.2.1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    by_cases hd : bsDone s = 0
    · simp only [Countdown.run, if_pos hd]
      rw [ih]
      unfold bsStepFn; dsimp only; split_ifs <;> rfl
    · simp only [Countdown.run, if_neg hd]

private theorem computeOuterParams_hdr_eq (K : SolveConsts) (dFlat : DirectedSpectralFlat)
    (piTot : ℕ) :
    computeOuterParams K (dFlat.1, ([], [], [], [], [])) piTot =
      computeOuterParams K dFlat piTot := by
  rcases dFlat with ⟨hdr, arr⟩
  unfold computeOuterParams
  rfl

private theorem solvePackBranch_eq (op : OuterParams) (finSt : BSState)
    (heq : finSt.2.2.1 = op) :
    (if bsOkTest finSt then solvePackOkFn finSt else ((0, 1, [], []) : Output)) =
    (if finSt.1.2.2.2.1 = 0 then
      let σHi := sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 finSt.1.2.2.1
      let gNum := (op.2.2.1.2.1 + 11) * σHi
      let gDen := op.2.2.1.2.1 * op.2.2.1.1
      let witK := finSt.2.1.1.1; let witDen := finSt.2.1.1.2; let witPairs := finSt.2.1.2
      let scaled := (List.range witPairs.length).map fun i =>
        let pr := witPairs.getD i (0, 0)
        (gDen * pr.1, gDen * pr.2)
      ((1, gDen * witDen, [(gNum * witDen, 0), (witK, 0)], scaled) : Output)
    else ((0, 1, [], []) : Output)) := by
  by_cases h0 : finSt.1.2.2.2.1 = 0
  · have h0' : bsOkTest finSt := h0
    rw [if_pos h0', if_pos h0]
    unfold solvePackOkFn
    rw [heq]
  · have h0' : ¬ bsOkTest finSt := h0
    rw [if_neg h0', if_neg h0]

private theorem bsOutput_op_eq (skRun : List ℕ × List ℕ → Output)
    (qolRun : QOLFlat × List ℕ → QOLOut) (s : BSState) :
    (Countdown.output bsRem bsDone (bsStepFn skRun qolRun) s).2.2.1 = s.2.2.1 :=
  bsRun_op_eq skRun qolRun (bsRem s) s

private theorem bsOutput_eq_run (skRun : List ℕ × List ℕ → Output)
    (qolRun : QOLFlat × List ℕ → QOLOut) (rem lo hi fl off : ℕ) (w : MMWUWit)
    (rest : OuterParams × MMWUGraph × List ℕ) :
    Countdown.output bsRem bsDone (bsStepFn skRun qolRun) ((rem, lo, hi, fl, off), w, rest) =
      Countdown.run bsDone (bsStepFn skRun qolRun) rem ((rem, lo, hi, fl, off), w, rest) := rfl

private theorem solveNonDag_congr_aux
    (skRun : List ℕ × List ℕ → Output) (qolRun : QOLFlat × List ℕ → QOLOut)
    (trivPairs : List (ℕ × ℕ)) (gr : MMWUGraph) (xs : List ℕ)
    (op0 op : OuterParams) (hop : op0 = op) :
    let initSt0 : BSState :=
      ((op0.2.1.2.2.1, 0, op0.2.1.2.1, 0, 0), ((1, 1), trivPairs), (op0, gr, xs))
    let finSt0 := Countdown.output bsRem bsDone (bsStepFn skRun qolRun) initSt0
    let initSt : BSState :=
      ((op.2.1.2.2.1, 0, op.2.1.2.1, 0, 0), ((1, 1), trivPairs), (op, gr, xs))
    let finSt := Countdown.output bsRem bsDone (bsStepFn skRun qolRun) initSt
    (if bsOkTest finSt0 then solvePackOkFn finSt0 else ((0, 1, [], []) : Output)) =
    (if finSt.1.2.2.2.1 = 0 then
      let σHi := sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 finSt.1.2.2.1
      let gNum := (op.2.2.1.2.1 + 11) * σHi
      let gDen := op.2.2.1.2.1 * op.2.2.1.1
      let witK := finSt.2.1.1.1; let witDen := finSt.2.1.1.2; let witPairs := finSt.2.1.2
      let scaled := (List.range witPairs.length).map fun i =>
        let pr := witPairs.getD i (0, 0)
        (gDen * pr.1, gDen * pr.2)
      ((1, gDen * witDen, [(gNum * witDen, 0), (witK, 0)], scaled) : Output)
    else ((0, 1, [], []) : Output)) := by
  subst hop
  exact solvePackBranch_eq op0 _ (bsOutput_op_eq skRun qolRun _)

private theorem solveNonDag_congr (K : SolveConsts)
    (skRun : List ℕ × List ℕ → Output) (qolRun : QOLFlat × List ℕ → QOLOut)
    (z : SolvePrepOut) :
    let piTot := z.1.2.1; let trivPairs := z.1.2.2; let dFlat := z.2.1; let xs := z.2.2
    let op0 := computeOuterParams K (dFlat.1, ([], [], [], [], [])) piTot
    let gr : MMWUGraph := ((dFlat.2.1, dFlat.2.2.1), (dFlat.2.2.2.2.1, dFlat.2.2.2.2.2, dFlat.2.2.2.1))
    let initSt0 : BSState :=
      ((op0.2.1.2.2.1, 0, op0.2.1.2.1, 0, 0), ((1, 1), trivPairs), (op0, gr, xs))
    let finSt0 := Countdown.output bsRem bsDone (bsStepFn skRun qolRun) initSt0
    let op := computeOuterParams K dFlat piTot
    let initSt : BSState :=
      ((op.2.1.2.2.1, 0, op.2.1.2.1, 0, 0), ((1, 1), trivPairs), (op, gr, xs))
    let finSt := Countdown.output bsRem bsDone (bsStepFn skRun qolRun) initSt
    (if bsOkTest finSt0 then solvePackOkFn finSt0 else ((0, 1, [], []) : Output)) =
    (if finSt.1.2.2.2.1 = 0 then
      let σHi := sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 finSt.1.2.2.1
      let gNum := (op.2.2.1.2.1 + 11) * σHi
      let gDen := op.2.2.1.2.1 * op.2.2.1.1
      let witK := finSt.2.1.1.1; let witDen := finSt.2.1.1.2; let witPairs := finSt.2.1.2
      let scaled := (List.range witPairs.length).map fun i =>
        let pr := witPairs.getD i (0, 0)
        (gDen * pr.1, gDen * pr.2)
      ((1, gDen * witDen, [(gNum * witDen, 0), (witK, 0)], scaled) : Output)
    else ((0, 1, [], []) : Output)) :=
  solveNonDag_congr_aux skRun qolRun z.1.2.2
    ((z.2.1.2.1, z.2.1.2.2.1), (z.2.1.2.2.2.2.1, z.2.1.2.2.2.2.2, z.2.1.2.2.2.1)) z.2.2
    (computeOuterParams K (z.2.1.1, ([], [], [], [], [])) z.1.2.1)
    (computeOuterParams K z.2.1 z.1.2.1)
    (computeOuterParams_hdr_eq K z.2.1 z.1.2.1)

private def solveNonDagBody (skRun : List ℕ × List ℕ → Output)
    (qolRun : QOLFlat × List ℕ → QOLOut)
    (trivPairs : List (ℕ × ℕ)) (op : OuterParams) (gr : MMWUGraph) (xs : List ℕ) : Output :=
  let initSt : BSState :=
    ((op.2.1.2.2.1, 0, op.2.1.2.1, 0, 0), ((1, 1), trivPairs), (op, gr, xs))
  let finSt := Countdown.output bsRem bsDone (bsStepFn skRun qolRun) initSt
  if finSt.1.2.2.2.1 = 0 then
    let σHi := sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 finSt.1.2.2.1
    let gNum := (op.2.2.1.2.1 + 11) * σHi
    let gDen := op.2.2.1.2.1 * op.2.2.1.1
    let witK := finSt.2.1.1.1; let witDen := finSt.2.1.1.2; let witPairs := finSt.2.1.2
    let scaled := (List.range witPairs.length).map fun i =>
      let pr := witPairs.getD i (0, 0)
      (gDen * pr.1, gDen * pr.2)
    (1, gDen * witDen, [(gNum * witDen, 0), (witK, 0)], scaled)
  else (0, 1, [], [])

private def solveNonDagFn (K : SolveConsts)
    (skRun : List ℕ × List ℕ → Output) (qolRun : QOLFlat × List ℕ → QOLOut)
    (z : SolvePrepOut) : Output :=
  let piTot := z.1.2.1; let trivPairs := z.1.2.2; let dFlat := z.2.1; let xs := z.2.2
  let op := computeOuterParams K dFlat piTot
  let gr : MMWUGraph := ((dFlat.2.1, dFlat.2.2.1), (dFlat.2.2.2.2.1, dFlat.2.2.2.2.2, dFlat.2.2.2.1))
  solveNonDagBody skRun qolRun trivPairs op gr xs

private noncomputable def solveNonDagReg (K : SolveConsts)
    {skRun : List ℕ × List ℕ → Output} (skReg : VerifiedRegion skRun)
    {qolRun : QOLFlat × List ℕ → QOLOut} (qolReg : VerifiedRegion qolRun) :
    VerifiedRegion (solveNonDagFn K skRun qolRun) :=
  ((verified_moving_action(fun z : SolvePrepOut =>
      let piTot := z.1.2.1; let trivPairs := z.1.2.2; let dFlat := z.2.1; let xs := z.2.2
      let gr : MMWUGraph := ((dFlat.2.1, dFlat.2.2.1), (dFlat.2.2.2.2.1, dFlat.2.2.2.2.2, dFlat.2.2.2.1))
      ((dFlat.1, piTot), (trivPairs, gr, xs))))
    |>.thenDo ((computeOuterParamsRegion K).first (List (ℕ × ℕ) × MMWUGraph × List ℕ))
    |>.thenDo (verified_moving_action(fun z : OuterParams × (List (ℕ × ℕ) × MMWUGraph × List ℕ) =>
      let op := z.1; let trivPairs := z.2.1; let gr := z.2.2.1; let xs := z.2.2.2
      (((op.2.1.2.2.1, 0, op.2.1.2.1, 0, 0), ((1, 1), trivPairs), (op, gr, xs)) : BSState)))
    |>.thenDo (bsLoopRegion skReg qolReg)
    |>.thenDo (VerifiedRegion.branch bsOkTest bsOkProbe solvePackOkReg solvePackFailReg)).congr
      (solveNonDag_congr K skRun qolRun)

private theorem solveNonDagReg_cost_eq (K : SolveConsts)
    {skRun : List ℕ × List ℕ → Output} (skReg : VerifiedRegion skRun)
    {qolRun : QOLFlat × List ℕ → QOLOut} (qolReg : VerifiedRegion qolRun)
    (z : SolvePrepOut) (op : OuterParams)
    (hop : computeOuterParams K (z.2.1.1, ([], [], [], [], [])) z.1.2.1 = op) :
    let trivPairs := z.1.2.2; let dFlat := z.2.1; let xs := z.2.2
    let gr : MMWUGraph := ((dFlat.2.1, dFlat.2.2.1), (dFlat.2.2.2.2.1, dFlat.2.2.2.2.2, dFlat.2.2.2.1))
    let initSt : BSState := ((op.2.1.2.2.1, 0, op.2.1.2.1, 0, 0), ((1, 1), trivPairs), (op, gr, xs))
    let finSt := Countdown.output bsRem bsDone (bsStepFn skRun qolRun) initSt
    (solveNonDagReg K skReg qolReg).plan.cost z =
      (((1 + (computeOuterParamsRegion K).plan.cost (dFlat.1, z.1.2.1)) + 1) +
       (bsLoopRegion skReg qolReg).plan.cost initSt) +
      (VerifiedRegion.branch bsOkTest bsOkProbe solvePackOkReg solvePackFailReg).plan.cost finSt := by
  dsimp only [solveNonDagReg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  change (((1 + (computeOuterParamsRegion K).plan.cost (z.2.1.1, z.1.2.1)) + 1) +
    (bsLoopRegion skReg qolReg).plan.cost
      (((computeOuterParams K (z.2.1.1, ([], [], [], [], [])) z.1.2.1).2.1.2.2.1, 0,
        (computeOuterParams K (z.2.1.1, ([], [], [], [], [])) z.1.2.1).2.1.2.1, 0, 0),
       ((1, 1), z.1.2.2),
       (computeOuterParams K (z.2.1.1, ([], [], [], [], [])) z.1.2.1,
        ((z.2.1.2.1, z.2.1.2.2.1), (z.2.1.2.2.2.2.1, z.2.1.2.2.2.2.2, z.2.1.2.2.2.1)), z.2.2))) +
    (VerifiedRegion.branch bsOkTest bsOkProbe solvePackOkReg solvePackFailReg).plan.cost
      (Countdown.output bsRem bsDone (bsStepFn skRun qolRun)
        (((computeOuterParams K (z.2.1.1, ([], [], [], [], [])) z.1.2.1).2.1.2.2.1, 0,
          (computeOuterParams K (z.2.1.1, ([], [], [], [], [])) z.1.2.1).2.1.2.1, 0, 0),
         ((1, 1), z.1.2.2),
         (computeOuterParams K (z.2.1.1, ([], [], [], [], [])) z.1.2.1,
          ((z.2.1.2.1, z.2.1.2.2.1), (z.2.1.2.2.2.2.1, z.2.1.2.2.2.2.2, z.2.1.2.2.2.1)), z.2.2))) = _
  rw [hop]

private theorem solveNonDagBody_eq_coreBody
    (skRun : List ℕ × List ℕ → Output) (qolRun : QOLFlat × List ℕ → QOLOut)
    (xs : List ℕ) (intraSum : ℕ) (h0 : intraSum ≠ 0)
    (trivPairs : List (ℕ × ℕ)) (op : OuterParams) (gr : MMWUGraph) :
    solveNonDagBody skRun qolRun trivPairs op gr xs =
      spectralSolveCoreBody skRun qolRun xs intraSum trivPairs op gr := by
  unfold spectralSolveCoreBody solveNonDagBody
  rw [if_neg h0]

private theorem spectralSolveCore_congr (K : SolveConsts)
    (skRun : List ℕ × List ℕ → Output) (qolRun : QOLFlat × List ℕ → QOLOut)
    (inp : DirectedSpectralFlat × List ℕ) :
    let dFlat := inp.1; let xs := inp.2
    let piTot := sumListFn dFlat.1.1 dFlat.2.2.2.2.1
    let gF : FlatGraph := ((dFlat.1.1, dFlat.1.2.1), (dFlat.2.1, dFlat.2.2.1))
    let topo := sccTopo gF
    let intraSum := sumListFn dFlat.1.2.1 topo.2.2
    let trivPairs := trivialEmbedPairs dFlat.1.1 piTot dFlat.2.2.2.2.1
    let s2 : SolvePrepOut := ((intraSum, piTot, trivPairs), (dFlat, xs))
    (if isDagTest s2 then ((1, 1, [(0, 0), (1, 0)], s2.1.2.2) : Output)
     else solveNonDagFn K skRun qolRun s2) =
      spectralSolveCoreFn K skRun qolRun inp := by
  unfold spectralSolveCoreFn
  by_cases h0 : sumListFn inp.1.1.2.1
      (sccTopo ((inp.1.1.1, inp.1.1.2.1), (inp.1.2.1, inp.1.2.2.1))).2.2 = 0
  · have h0' : isDagTest (((sumListFn inp.1.1.2.1
        (sccTopo ((inp.1.1.1, inp.1.1.2.1), (inp.1.2.1, inp.1.2.2.1))).2.2,
        sumListFn inp.1.1.1 inp.1.2.2.2.2.1,
        trivialEmbedPairs inp.1.1.1 (sumListFn inp.1.1.1 inp.1.2.2.2.2.1) inp.1.2.2.2.2.1),
        (inp.1, inp.2)) : SolvePrepOut) := h0
    dsimp only
    rw [if_pos h0']
    unfold spectralSolveCoreBody
    rw [if_pos h0]
  · have h0' : ¬ isDagTest (((sumListFn inp.1.1.2.1
        (sccTopo ((inp.1.1.1, inp.1.1.2.1), (inp.1.2.1, inp.1.2.2.1))).2.2,
        sumListFn inp.1.1.1 inp.1.2.2.2.2.1,
        trivialEmbedPairs inp.1.1.1 (sumListFn inp.1.1.1 inp.1.2.2.2.2.1) inp.1.2.2.2.2.1),
        (inp.1, inp.2)) : SolvePrepOut) := h0
    dsimp only
    rw [if_neg h0']
    unfold solveNonDagFn
    exact solveNonDagBody_eq_coreBody skRun qolRun inp.2 _ h0 _ _ _

/-- Complete compiled flat-RAM `VerifiedRegion` for `spectralSolveCoreFn`. -/
noncomputable def spectralSolveCoreRegionImpl (K : SolveConsts)
    {skRun : List ℕ × List ℕ → Output} (skReg : VerifiedRegion skRun)
    {qolRun : QOLFlat × List ℕ → QOLOut} (qolReg : VerifiedRegion qolRun) :
    VerifiedRegion (spectralSolveCoreFn K skRun qolRun) :=
  (solvePrepS1Reg.thenDo solvePrepS2Reg
    |>.thenDo (VerifiedRegion.branch isDagTest isDagProbe solveDagOutReg
      (solveNonDagReg K skReg qolReg))).congr (spectralSolveCore_congr K skRun qolRun)

private theorem prep_branch_congr_cost {α β γ δ : Type}
    [Layout α] [Layout β] [Layout γ] [Layout δ]
    [Formalgo.Code α ℕ] [Formalgo.Code β ℕ] [Formalgo.Code γ ℕ] [Formalgo.Code δ ℕ]
    [Loader α] [MetricBound β] [MetricBound γ]
    {f₁ : α → β} {f₂ : β → γ} {f₃ f₄ : γ → δ} {g : α → δ}
    (r₁ : VerifiedRegion f₁) (r₂ : VerifiedRegion f₂)
    (p : γ → Prop) [DecidablePred p] (pr : CheckedProbe p)
    (r₃ : VerifiedRegion f₃) (r₄ : VerifiedRegion f₄)
    (h : ∀ x, (if p (f₂ (f₁ x)) then f₃ (f₂ (f₁ x)) else f₄ (f₂ (f₁ x))) = g x)
    (x : α) (y : β) (z : γ) (hy : f₁ x = y) (hz : f₂ y = z) :
    (((r₁.thenDo r₂).thenDo (VerifiedRegion.branch p pr r₃ r₄)).congr h).plan.cost x =
      (r₁.plan.cost x + r₂.plan.cost y) +
        (1 + if p z then r₃.plan.cost z else r₄.plan.cost z) := by
  subst hy; subst hz
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.branch_cost]

private theorem spectralSolveCoreRegionImpl_cost_eq (K : SolveConsts)
    {skRun : List ℕ × List ℕ → Output} (skReg : VerifiedRegion skRun)
    {qolRun : QOLFlat × List ℕ → QOLOut} (qolReg : VerifiedRegion qolRun)
    (inp : DirectedSpectralFlat × List ℕ) :
    let dFlat := inp.1; let xs := inp.2
    let piTot := sumListFn dFlat.1.1 dFlat.2.2.2.2.1
    let gF : FlatGraph := ((dFlat.1.1, dFlat.1.2.1), (dFlat.2.1, dFlat.2.2.1))
    let topo := sccTopo gF
    let s1 : (ℕ × SccTopoOut) × (DirectedSpectralFlat × List ℕ) := ((piTot, topo), (dFlat, xs))
    let intraSum := sumListFn dFlat.1.2.1 topo.2.2
    let trivPairs := trivialEmbedPairs dFlat.1.1 piTot dFlat.2.2.2.2.1
    let s2 : SolvePrepOut := ((intraSum, piTot, trivPairs), (dFlat, xs))
    (spectralSolveCoreRegionImpl K skReg qolReg).plan.cost inp =
      (solvePrepS1Reg.plan.cost inp + solvePrepS2Reg.plan.cost s1) +
        (1 + if isDagTest s2 then solveDagOutReg.plan.cost s2
             else (solveNonDagReg K skReg qolReg).plan.cost s2) := by
  unfold spectralSolveCoreRegionImpl
  exact prep_branch_congr_cost solvePrepS1Reg solvePrepS2Reg isDagTest isDagProbe
    solveDagOutReg (solveNonDagReg K skReg qolReg) (spectralSolveCore_congr K skRun qolRun)
    inp _ _ rfl rfl

/-! ## 4. Uniform Unconditional `BSState` Invariant, Cost & Polynomial Bounds -/

private def BSStateInv (op : OuterParams) (gr : MMWUGraph) (xs : List ℕ) (s : BSState) : Prop :=
  s.2.2 = (op, gr, xs) ∧
  s.1.2.1 ≤ op.2.1.2.1 ∧ s.1.2.2.1 ≤ op.2.1.2.1 ∧
  (s.1.2.2.2.1 = 0 ∨ s.1.2.2.2.1 = 1) ∧
  1 ≤ s.2.1.1.1 ∧ s.2.1.1.1 ≤ max 1 op.2.2.2.2.2.1 ∧
  0 < s.2.1.1.2 ∧ s.2.1.1.2 ≤ max 1 op.2.2.2.2.2.2.2.2 ∧
  s.2.1.2.length = op.1.1 * s.2.1.1.1 ∧
  ∀ p ∈ s.2.1.2,
    p.1 ≤ max op.1.2.2.2.2.2.1 op.2.2.2.2.2.2.2.2 ∧
    p.2 ≤ max op.1.2.2.2.2.2.1 op.2.2.2.2.2.2.2.2

private theorem bsStep_preserves_inv (skRun : List ℕ × List ℕ → Output)
    (qolRun : QOLFlat × List ℕ → QOLOut) (op : OuterParams) (gr : MMWUGraph) (xs : List ℕ)
    (s : BSState) (hinv : BSStateInv op gr xs s) :
    BSStateInv op gr xs (bsStepFn skRun qolRun s) := by
  obtain ⟨hrest, hlo, hhi, hfl, hk1, hkLe, hd1, hdLe, hlen, hent⟩ := hinv
  have hop : s.2.2.1 = op := congrArg Prod.fst hrest
  have hgr : s.2.2.2.1 = gr := congrArg (fun z => z.2.1) hrest
  have hxs : s.2.2.2.2 = xs := congrArg (fun z => z.2.2) hrest
  unfold bsStepFn; dsimp only
  split_ifs with hgo h1 h2
  · rw [hop, hgr, hxs] at h1 ⊢
    have hmi := mmwuCheckKeepFn_inv skRun qolRun
      (outerToMMWUScalars op (sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2
        ((s.1.2.1 + s.1.2.2.1) / 2)), gr) s.1.2.2.2.2 xs
    obtain ⟨hk1', hkLe', hd1', hdLe', hlen', hent'⟩ := hmi.2.2.2 h1
    refine ⟨rfl, hlo, by dsimp only; omega, Or.inl rfl, hk1', hkLe'.trans (le_max_right _ _),
      hd1', hdLe'.trans (le_max_right _ _), hlen', fun p hp => ?_⟩
    exact ⟨(hent' p hp).1.trans (le_max_right _ _), (hent' p hp).2.trans (le_max_right _ _)⟩
  · rw [hop, hgr, hxs]
    exact ⟨rfl, by dsimp only; omega, hhi, Or.inl rfl, hk1, hkLe, hd1, hdLe, hlen, hent⟩
  · rw [hop, hgr, hxs]
    exact ⟨rfl, hlo, hhi, Or.inr rfl, hk1, hkLe, hd1, hdLe, hlen, hent⟩
  · exact ⟨hrest, hlo, hhi, hfl, hk1, hkLe, hd1, hdLe, hlen, hent⟩

private theorem bsRun_preserves_inv (skRun : List ℕ × List ℕ → Output)
    (qolRun : QOLFlat × List ℕ → QOLOut) (op : OuterParams) (gr : MMWUGraph) (xs : List ℕ) :
    ∀ (k : ℕ) (s : BSState), BSStateInv op gr xs s →
      BSStateInv op gr xs (Countdown.run bsDone (bsStepFn skRun qolRun) k s) := by
  intro k; induction k with
  | zero => intro s h; simpa [Countdown.run] using h
  | succ k ih =>
    intro s h; simp only [Countdown.run]
    split_ifs
    · exact ih _ (bsStep_preserves_inv skRun qolRun op gr xs s h)
    · exact h

/-- Polynomial upper bounds on all `computeOuterParams K (DirectedSpectralData.toFlat d) d.piTotal` quantities. -/
private theorem outerParams_bounds (K : SolveConsts)
    (hCK : 1 ≤ K.C_tSk ∧ 1 ≤ K.C_mSk ∧ 1 ≤ K.C_kSk ∧ 1 ≤ K.C_tQ ∧ 1 ≤ K.C_mQ)
    {d : DirectedSpectralData} (h : d.Valid) :
    let op := computeOuterParams K (DirectedSpectralData.toFlat d) d.piTotal
    let E := d.U / d.eps + 1
    let L := Nat.clog 2 d.R + 1
    let kCap := op.2.2.2.2.2.1
    let skSl := op.2.2.2.2.2.2.1
    let qolSl := op.2.2.2.2.2.2.2.1
    let witCap := op.2.2.2.2.2.2.2.2
    let T := op.2.2.2.2.1
    let Bst := op.2.1.2.2.1
    let skArg := 200 * (T + 1) * (d.n + d.m + 1) + skSl + 3 * ((d.R + 2) ^ 26) + 100
    let yCap := K.C_mSk * (skArg ^ K.d_mSk)
    let qolRCap := 100000000 * ((d.R + kCap + yCap + 2) ^ 14)
    op.1 = (d.n, d.m, d.U, d.eps, d.delta, d.piTotal, d.R) ∧
    op.2.1 = (sigmaGridB d, sigmaGridJMax d, binarySearchSteps d, (4 * d.R) ^ 10) ∧
    op.2.2.1 = (sigmaGridDen d, solveEps0Den d.U d.eps, solveDZeta d.U d.eps,
      solveEffKappaNum d, solveEffKappaDen d) ∧
    op.2.2.2.1 = solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps) ∧
    T = mmwuRoundCount d.n d.U d.eps ∧
    Bst ≤ 30 * L ∧
    T ≤ 34848 * E ^ 2 * L ∧
    kCap ≤ (905969664 * K.C_kSk) * E ^ 2 * L ∧
    skSl ≤ (200000000000000 * 54 ^ K.d_tSk * K.C_tSk) * (d.n + d.m + 1) * E ^ 5 * L ^ (K.d_tSk + 2) ∧
    (∃ (C_qR d_qR : ℕ),
      qolRCap ≤ C_qR * (d.R + 2) ^ d_qR ∧
      (∀ (d' : DirectedSpectralData), d'.Valid →
        let op' := computeOuterParams K (DirectedSpectralData.toFlat d') d'.piTotal
        let skArg' := 200 * (op'.2.2.2.2.1 + 1) * (d'.n + d'.m + 1) + op'.2.2.2.2.2.2.1 +
          3 * ((d'.R + 2) ^ 26) + 100
        let yCap' := K.C_mSk * (skArg' ^ K.d_mSk)
        100000000 * ((d'.R + op'.2.2.2.2.2.1 + yCap' + 2) ^ 14) ≤ C_qR * (d'.R + 2) ^ d_qR)) := by
  intro op E L kCap skSl qolSl witCap T Bst skArg yCap qolRCap
  have hR4 : 4 ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hL1 : 1 ≤ L := by omega
  have hE1 : 1 ≤ E := Nat.succ_pos _
  have hclog_n : Nat.clog 2 d.n + 1 ≤ L := by
    have hnR : d.n ≤ d.R := by unfold DirectedSpectralData.R; omega
    have := Nat.clog_mono_right 2 hnR; omega
  have hBst_le : Bst ≤ 30 * L := by
    have hB : sigmaGridB d ≤ 17 * d.R := (sigmaGrid_poly_bounds h (le_refl _)).1
    have hL_R : L ≤ d.R := by
      have : Nat.clog 2 d.R ≤ d.R - 1 :=
        Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := d.R - 1); omega)
      dsimp only [L]; omega
    have hJ : sigmaGridJMax d + 1 ≤ 200 * d.R ^ 2 := by
      unfold sigmaGridJMax sigmaGridPMax
      have h1 : 10 * L * sigmaGridB d ≤ 10 * d.R * (17 * d.R) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 10 hL_R) hB
      have h2 : 10 * d.R * (17 * d.R) = 170 * d.R ^ 2 := by ring
      have h3 : 1 ≤ d.R ^ 2 := Nat.one_le_pow 2 _ (by omega)
      dsimp only [L] at h1; omega
    have hcl := clog_le_of_mul_pow (C := 200) (d := 2) (R := d.R) (sigmaGridJMax d + 1) hJ
    have h200 : (200 : ℕ).log2 = 7 := by decide
    rw [h200] at hcl
    change Nat.clog 2 (sigmaGridJMax d + 1) + 1 ≤ 30 * L
    omega
  have hT_le : T ≤ 34848 * E ^ 2 * L := by
    have h1 : 32 * d.U / d.eps + 1 ≤ 33 * E := by
      have := solveEps0Den_le h; unfold solveEps0Den at this; dsimp only [E]; omega
    change 32 * (Nat.clog 2 d.n + 1) * (32 * d.U / d.eps + 1) ^ 2 ≤ _
    calc 32 * (Nat.clog 2 d.n + 1) * (32 * d.U / d.eps + 1) ^ 2
        ≤ 32 * L * (33 * E) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 32 hclog_n) (Nat.pow_le_pow_left h1 2)
      _ = 34848 * E ^ 2 * L := by ring
  have hkC_le : kCap ≤ (905969664 * K.C_kSk) * E ^ 2 * L := by
    have hDζ : solveDZeta d.U d.eps ≤ 4096 * E := by
      unfold solveDZeta; have := solveEps0Den_le h; dsimp only [E]; omega
    change K.C_kSk * (solveDZeta d.U d.eps * solveDZeta d.U d.eps) * (54 * L) ≤ _
    calc K.C_kSk * (solveDZeta d.U d.eps * solveDZeta d.U d.eps) * (54 * L)
        ≤ K.C_kSk * ((4096 * E) * (4096 * E)) * (54 * L) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hDζ hDζ))
      _ = (905969664 * K.C_kSk) * E ^ 2 * L := by ring
  have hskSl_le : skSl ≤
      (200000000000000 * 54 ^ K.d_tSk * K.C_tSk) * (d.n + d.m + 1) * E ^ 5 * L ^ (K.d_tSk + 2) := by
    change K.C_tSk * (200000000000000 * (d.n + d.m + 1) * E ^ 5 * (L * L)) * (54 * L) ^ K.d_tSk ≤ _
    rw [Nat.mul_pow, pow_add]
    have heq : K.C_tSk * (200000000000000 * (d.n + d.m + 1) * E ^ 5 * (L * L)) *
        (54 ^ K.d_tSk * L ^ K.d_tSk) =
        (200000000000000 * 54 ^ K.d_tSk * K.C_tSk) * (d.n + d.m + 1) * E ^ 5 *
          (L ^ K.d_tSk * L ^ 2) := by ring
    exact heq.le
  -- Uniform polynomial bound on `qolRCap` independent of `d`!
  let C_skP := 200000000000000 * 54 ^ K.d_tSk * K.C_tSk
  let d_arg := max 26 (K.d_tSk + 8)
  let C_arg := 10000000 + C_skP + 100
  let C_yP := K.C_mSk * C_arg ^ K.d_mSk
  let d_yP := d_arg * K.d_mSk
  let C_q1 := 1000000000 * K.C_kSk + C_yP + 4
  let d_q1 := max 3 d_yP
  let C_qR := 100000000 * C_q1 ^ 14
  let d_qR := 14 * d_q1
  have hpoly_all : ∀ (d' : DirectedSpectralData), d'.Valid →
      let op' := computeOuterParams K (DirectedSpectralData.toFlat d') d'.piTotal
      let skArg' := 200 * (op'.2.2.2.2.1 + 1) * (d'.n + d'.m + 1) + op'.2.2.2.2.2.2.1 +
        3 * ((d'.R + 2) ^ 26) + 100
      let yCap' := K.C_mSk * (skArg' ^ K.d_mSk)
      100000000 * ((d'.R + op'.2.2.2.2.2.1 + yCap' + 2) ^ 14) ≤ C_qR * (d'.R + 2) ^ d_qR := by
    intro d' h' op' skArg' yCap'
    set R' := d'.R + 2
    have hR'6 : 6 ≤ R' := by dsimp [R']; unfold DirectedSpectralData.R; omega
    have hR'1 : 1 ≤ R' := by omega
    have hE' : d'.U / d'.eps + 1 ≤ R' := by
      have : d'.U / d'.eps ≤ d'.U := Nat.div_le_self _ _
      dsimp [R']; unfold DirectedSpectralData.R; omega
    have hL' : Nat.clog 2 d'.R + 1 ≤ R' := by
      have : Nat.clog 2 d'.R ≤ d'.R := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
      dsimp [R']; omega
    have hnm' : d'.n + d'.m + 1 ≤ R' := by dsimp [R']; unfold DirectedSpectralData.R; omega
    have hcln' : Nat.clog 2 d'.n + 1 ≤ R' := by
      have : Nat.clog 2 d'.n ≤ d'.R :=
        (Nat.clog_mono_right 2 (by unfold DirectedSpectralData.R; omega)).trans
          (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
      dsimp [R']; omega
    have hT' : op'.2.2.2.2.1 ≤ 34848 * R' ^ 3 := by
      have h1 : 32 * d'.U / d'.eps + 1 ≤ 33 * (d'.U / d'.eps + 1) := by
        have h2 : 32 * d'.U / d'.eps ≤ 32 * (d'.U / d'.eps + 1) := solveEps0Den_le h'
        calc 32 * d'.U / d'.eps + 1 ≤ 32 * (d'.U / d'.eps + 1) + 1 := Nat.add_le_add_right h2 1
          _ ≤ 33 * (d'.U / d'.eps + 1) := by
            have : 1 ≤ d'.U / d'.eps + 1 := Nat.succ_pos _
            linarith only [this]
      change 32 * (Nat.clog 2 d'.n + 1) * (32 * d'.U / d'.eps + 1) ^ 2 ≤ _
      calc 32 * (Nat.clog 2 d'.n + 1) * (32 * d'.U / d'.eps + 1) ^ 2
          ≤ 32 * R' * (33 * R') ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 32 hcln') (Nat.pow_le_pow_left (by omega) 2)
        _ = 34848 * R' ^ 3 := by ring
    have hkC' : op'.2.2.2.2.2.1 ≤ (905969664 * K.C_kSk) * R' ^ 3 := by
      have hDζ : solveDZeta d'.U d'.eps ≤ 4096 * R' := by
        unfold solveDZeta; have := solveEps0Den_le h'; omega
      change K.C_kSk * (solveDZeta d'.U d'.eps * solveDZeta d'.U d'.eps) *
          (54 * (Nat.clog 2 d'.R + 1)) ≤ _
      calc _ ≤ K.C_kSk * ((4096 * R') * (4096 * R')) * (54 * R') :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul hDζ hDζ))
              (Nat.mul_le_mul_left 54 hL')
        _ = (905969664 * K.C_kSk) * R' ^ 3 := by ring
    have hskS' : op'.2.2.2.2.2.2.1 ≤ C_skP * R' ^ (K.d_tSk + 8) := by
      change K.C_tSk * (200000000000000 * (d'.n + d'.m + 1) * (d'.U / d'.eps + 1) ^ 5 *
          ((Nat.clog 2 d'.R + 1) * (Nat.clog 2 d'.R + 1))) *
          (54 * (Nat.clog 2 d'.R + 1)) ^ K.d_tSk ≤ _
      rw [Nat.mul_pow]
      calc _ ≤ K.C_tSk * (200000000000000 * R' * R' ^ 5 * (R' * R')) *
            (54 ^ K.d_tSk * R' ^ K.d_tSk) := by
            refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left _ hnm') (Nat.pow_le_pow_left hE' 5))
              (Nat.mul_le_mul hL' hL')))
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL' K.d_tSk))
        _ = C_skP * R' ^ (K.d_tSk + 8) := by dsimp only [C_skP]; rw [pow_add]; ring
    have harg_le : skArg' ≤ C_arg * R' ^ d_arg := by
      have h1 : 200 * (op'.2.2.2.2.1 + 1) * (d'.n + d'.m + 1) ≤ 7000000 * R' ^ d_arg := by
        have hT1 : op'.2.2.2.2.1 + 1 ≤ 35000 * R' ^ 3 := by
          have : 1 ≤ R' ^ 3 := Nat.one_le_pow 3 _ hR'1; omega
        calc 200 * (op'.2.2.2.2.1 + 1) * (d'.n + d'.m + 1)
            ≤ 200 * (35000 * R' ^ 3) * R' := Nat.mul_le_mul (Nat.mul_le_mul_left 200 hT1) hnm'
          _ = 7000000 * R' ^ 4 := by ring
          _ ≤ 7000000 * R' ^ d_arg :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR'1 (le_trans (by decide) (le_max_left 26 _)))
      have h2 : op'.2.2.2.2.2.2.1 ≤ C_skP * R' ^ d_arg :=
        hskS'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR'1 (le_max_right 26 _)))
      have h3 : 3 * R' ^ 26 ≤ 3 * R' ^ d_arg :=
        Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hR'1 (le_max_left 26 _))
      have h4 : 100 ≤ 100 * R' ^ d_arg := Nat.le_mul_of_pos_right 100 (Nat.one_le_pow _ _ hR'1)
      have hdist : C_arg * R' ^ d_arg =
          10000000 * R' ^ d_arg + C_skP * R' ^ d_arg + 100 * R' ^ d_arg := by dsimp [C_arg]; ring
      dsimp only [skArg', R'] at h1 h2 h3 h4 hdist ⊢; omega
    have hyC' : yCap' ≤ C_yP * R' ^ d_yP := by
      calc K.C_mSk * skArg' ^ K.d_mSk
          ≤ K.C_mSk * (C_arg * R' ^ d_arg) ^ K.d_mSk :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg_le _)
        _ = C_yP * R' ^ d_yP := by rw [Nat.mul_pow, ← pow_mul]; dsimp [C_yP, d_yP]; ring
    have hbase : d'.R + op'.2.2.2.2.2.1 + yCap' + 2 ≤ C_q1 * R' ^ d_q1 := by
      have h1 : d'.R + 2 ≤ R' ^ d_q1 := by
        simpa only [pow_one] using Nat.pow_le_pow_right hR'1
          (le_trans (by decide : 1 ≤ 3) (le_max_left 3 d_yP))
      have h2 : op'.2.2.2.2.2.1 ≤ (905969664 * K.C_kSk) * R' ^ d_q1 :=
        hkC'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR'1 (le_max_left 3 d_yP)))
      have h3 : yCap' ≤ C_yP * R' ^ d_q1 :=
        hyC'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR'1 (le_max_right 3 d_yP)))
      have hdist : C_q1 * R' ^ d_q1 =
          1000000000 * K.C_kSk * R' ^ d_q1 + C_yP * R' ^ d_q1 + 4 * R' ^ d_q1 := by
        dsimp [C_q1]; ring
      have hk1 : 905969664 * K.C_kSk * R' ^ d_q1 ≤ 1000000000 * K.C_kSk * R' ^ d_q1 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      omega
    calc 100000000 * (d'.R + op'.2.2.2.2.2.1 + yCap' + 2) ^ 14
        ≤ 100000000 * (C_q1 * R' ^ d_q1) ^ 14 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase 14)
      _ = C_qR * R' ^ d_qR := by rw [Nat.mul_pow, ← pow_mul, mul_comm d_q1 14]; dsimp [C_qR, d_qR]; ring
  refine ⟨rfl, rfl, rfl, rfl, rfl, hBst_le, hT_le, hkC_le, hskSl_le,
    ⟨C_qR, d_qR, hpoly_all d h, hpoly_all⟩⟩

/-! ## 5. Adaptive Binary-Search Risk & Soundness Lemma -/

private theorem bs_tapeFraction_eq_zero_of_false {n : ℕ} {P : List Bool → Prop}
    (h : ∀ bs, ¬ P bs) : tapeFraction n P = 0 := by
  classical
  unfold tapeFraction
  have hempty : (Finset.univ.filter fun bits : Fin n → Fin 2 =>
      P ((List.ofFn bits).map finTwoEquiv)) = ∅ := by
    ext bits; simp [h]
  rw [hempty]; simp

private theorem bs_tapeFraction_exists_fin_le {N T : ℕ} (P : Fin T → List Bool → Prop) (B : ℝ)
    (hP : ∀ r : Fin T, (tapeFraction N (P r) : ℝ) ≤ B) :
    (tapeFraction N (fun bs => ∃ r : Fin T, P r bs) : ℝ) ≤ (T : ℝ) * B := by
  classical
  have hcard : (Finset.univ.filter fun bits : Fin N → Fin 2 =>
        ∃ r : Fin T, P r ((List.ofFn bits).map finTwoEquiv)).card ≤
      ∑ r : Fin T,
        (Finset.univ.filter fun bits : Fin N → Fin 2 => P r ((List.ofFn bits).map finTwoEquiv)).card := by
    have hsub : (Finset.univ.filter fun bits : Fin N → Fin 2 =>
          ∃ r : Fin T, P r ((List.ofFn bits).map finTwoEquiv)) ⊆
        Finset.univ.biUnion fun r : Fin T =>
          Finset.univ.filter fun bits : Fin N → Fin 2 => P r ((List.ofFn bits).map finTwoEquiv) := by
      intro bits hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      obtain ⟨r, hr⟩ := hb
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hr⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hcard_r : ((Finset.univ.filter fun bits : Fin N → Fin 2 =>
        ∃ r : Fin T, P r ((List.ofFn bits).map finTwoEquiv)).card : ℝ) ≤
      ∑ r : Fin T,
        ((Finset.univ.filter fun bits : Fin N → Fin 2 => P r ((List.ofFn bits).map finTwoEquiv)).card : ℝ) := by
    exact_mod_cast hcard
  unfold tapeFraction at hP ⊢
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  have hcard_r' : ((@Finset.filter _ (fun bits : Fin N → Fin 2 =>
        (fun bs => ∃ r : Fin T, P r bs) ((List.ofFn bits).map finTwoEquiv))
        (Classical.decPred _) Finset.univ).card : ℝ) ≤
      ∑ r : Fin T,
        ((Finset.univ.filter fun bits : Fin N → Fin 2 => P r ((List.ofFn bits).map finTwoEquiv)).card : ℝ) := by
    refine le_trans (le_of_eq (congrArg (fun s : Finset _ => (s.card : ℝ))
      (Finset.filter_congr_decidable _ _ _))) hcard_r
  refine le_trans (div_le_div_of_nonneg_right hcard_r' (le_of_lt hden_pos)) ?_
  rw [Finset.sum_div]
  calc ∑ r : Fin T,
          (((Finset.univ.filter fun bits : Fin N → Fin 2 =>
            P r ((List.ofFn bits).map finTwoEquiv)).card : ℝ) / (2 : ℝ) ^ N)
      ≤ ∑ _r : Fin T, B := by
          refine Finset.sum_le_sum fun r _ => ?_
          have h1 := hP r
          rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at h1
          exact le_trans (le_of_eq (congrArg (fun s : Finset _ => (s.card : ℝ) / (2 : ℝ) ^ N)
            (Finset.filter_congr_decidable _ _ _))) h1
    _ = (T : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem bsRun_step (skRun : List ℕ × List ℕ → Output)
    (qolRun : QOLFlat × List ℕ → QOLOut) (m : ℕ) (s : BSState) :
    Countdown.run bsDone (bsStepFn skRun qolRun) (m + 1) s =
      if bsDone (Countdown.run bsDone (bsStepFn skRun qolRun) m s) = 0 then
        bsStepFn skRun qolRun (Countdown.run bsDone (bsStepFn skRun qolRun) m s)
      else Countdown.run bsDone (bsStepFn skRun qolRun) m s := by
  induction m generalizing s with
  | zero => simp [Countdown.run]
  | succ m ih =>
    by_cases hd : bsDone s = 0
    · simp only [Countdown.run, if_pos hd]; exact ih (bsStepFn skRun qolRun s)
    · simp only [Countdown.run, if_neg hd]

private theorem mmwuRun_step' (f : MMWUState → MMWUState) (k : ℕ) (s : MMWUState) :
    Countdown.run mmwuDone f (k + 1) s =
      if mmwuDone (Countdown.run mmwuDone f k s) = 0 then f (Countdown.run mmwuDone f k s)
      else Countdown.run mmwuDone f k s := by
  induction k generalizing s with
  | zero => simp [Countdown.run]
  | succ k ih =>
    by_cases hd : mmwuDone s = 0
    · simp only [Countdown.run, if_pos hd]; exact ih (f s)
    · simp only [Countdown.run, if_neg hd]

private theorem mmwuStep_shift_eq
    (skRun : List ℕ × List ℕ → Output) (qolRun : QOLFlat × List ℕ → QOLOut)
    (par : MMWUParams) (off : ℕ) (xs1 xs2 : List ℕ)
    (s1 s2 : MMWUState)
    (h1 : s1.1.1 = s2.1.1) (h2 : s1.1.2.1 = s2.1.2.1)
    (hst0_1 : s1.1.2.2.1 = 0) (hst0_2 : s2.1.2.2.1 = 0)
    (h4 : s1.1.2.2.2 = off + s2.1.2.2.2)
    (h5 : s1.2.1 = s2.2.1) (h6 : s1.2.2.1 = s2.2.2.1)
    (hp1 : s1.2.2.2.1 = par) (hp2 : s2.2.2.2.1 = par)
    (hx1 : s1.2.2.2.2 = xs1) (hx2 : s2.2.2.2.2 = xs2)
    (hsl1 : mmwuSliceBitsFn ((s1.1.2.2.2, par.1.2.2.2.1), xs1) =
      mmwuSliceBitsFn ((s2.1.2.2.2, par.1.2.2.2.1), xs2))
    (hsl2 : mmwuSliceBitsFn ((s1.1.2.2.2 + par.1.2.2.2.1, par.1.2.2.2.2.1), xs1) =
      mmwuSliceBitsFn ((s2.1.2.2.2 + par.1.2.2.2.1, par.1.2.2.2.2.1), xs2)) :
    let r1 := mmwuStepFn skRun qolRun s1
    let r2 := mmwuStepFn skRun qolRun s2
    r1.1.1 = r2.1.1 ∧ r1.1.2.1 = r2.1.2.1 ∧ r1.1.2.2.1 = r2.1.2.2.1 ∧
    r1.1.2.2.2 = off + r2.1.2.2.2 ∧ r1.2.1 = r2.2.1 ∧ r1.2.2.1 = r2.2.2.1 := by
  rcases s1 with ⟨⟨rem1, t1, st1, o1⟩, w1, hist1, ⟨p1, x1⟩⟩
  rcases s2 with ⟨⟨rem2, t2, st2, o2⟩, w2, hist2, ⟨p2, x2⟩⟩
  dsimp only at h1 h2 hst0_1 hst0_2 h4 h5 h6 hp1 hp2 hx1 hx2 hsl1 hsl2
  subst h1; subst h2; subst hst0_1; subst hst0_2; subst h4; subst h5; subst h6
  subst hp1; subst hp2; subst hx1; subst hx2
  unfold mmwuStepFn; dsimp only
  rw [if_pos rfl, if_pos rfl, hsl1, hsl2]
  split_ifs <;> exact ⟨rfl, rfl, rfl, by dsimp only; omega, rfl, rfl⟩

private theorem mmwuCheck_slice_det
    (skRun : List ℕ × List ℕ → Output) (qolRun : QOLFlat × List ℕ → QOLOut)
    (par : MMWUParams) (off : ℕ) (xs1 xs2 : List ℕ)
    (hagree : ∀ i < par.1.2.1.2.2.2 * (par.1.2.2.2.1 + par.1.2.2.2.2.1),
      xs1.getD (off + i) 0 = xs2.getD (off + i) 0) :
    (mmwuCheckKeepFn skRun qolRun (off, par, xs1)).2 =
      (mmwuCheckKeepFn skRun qolRun (0, par, (List.range (par.1.2.1.2.2.2 *
        (par.1.2.2.2.1 + par.1.2.2.2.2.1))).map fun i => xs2.getD (off + i) 0)).2 := by
  set T := par.1.2.1.2.2.2; set m := par.1.1.1.2.1; set n := par.1.1.1.1
  set skSl := par.1.2.2.2.1; set qolSl := par.1.2.2.2.2.1
  set sl2 := (List.range (T * (skSl + qolSl))).map fun i => xs2.getD (off + i) 0
  have haux : ∀ k ≤ T,
      let s1 := Countdown.run mmwuDone (mmwuStepFn skRun qolRun) k
        ((T, 0, 0, off), ((0, 1), []), (List.replicate (T * m) 0, List.replicate (T * n) 0), (par, xs1))
      let s2 := Countdown.run mmwuDone (mmwuStepFn skRun qolRun) k
        ((T, 0, 0, 0), ((0, 1), []), (List.replicate (T * m) 0, List.replicate (T * n) 0), (par, sl2))
      s1.1.1 = s2.1.1 ∧ s1.1.2.1 = s2.1.2.1 ∧ s1.1.2.2.1 = s2.1.2.2.1 ∧
      s1.1.2.2.2 = off + s2.1.2.2.2 ∧ s1.2.1 = s2.2.1 ∧ s1.2.2.1 = s2.2.2.1 ∧
      MMWUHistInv par.1 par xs1 off s1 ∧ MMWUHistInv par.1 par sl2 0 s2 ∧
      s2.1.2.1 ≤ k := by
    intro k
    induction k with
    | zero =>
      intro _
      have hi : ∀ (xs' : List ℕ) (o' : ℕ), MMWUHistInv par.1 par xs' o'
          ((T, 0, 0, o'), ((0, 1), []), (List.replicate (T * m) 0, List.replicate (T * n) 0), (par, xs')) := by
        intro xs' o'
        unfold MMWUHistInv; dsimp only [T, m, n]
        refine ⟨rfl, by omega, fun _ => ⟨by omega, by simp⟩, by simp, by simp, ?_, ?_, fun hc => by omega⟩
        · intro i; by_cases hlt : i < par.1.2.1.2.2.2 * par.1.1.1.2.1
          · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]; exact Nat.zero_le _
          · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
        · intro i; by_cases hlt : i < par.1.2.1.2.2.2 * par.1.1.1.1
          · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]; exact Nat.zero_le _
          · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
      exact ⟨rfl, rfl, rfl, (Nat.add_zero off).symm, rfl, rfl, hi xs1 off, hi sl2 0, le_rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2, h3, h4, h5, h6, hi1, hi2, ht2⟩ := ih (by omega)
      rw [mmwuRun_step', mmwuRun_step']
      set s1 := Countdown.run mmwuDone (mmwuStepFn skRun qolRun) k _
      set s2 := Countdown.run mmwuDone (mmwuStepFn skRun qolRun) k _
      have hdone : mmwuDone s1 = mmwuDone s2 := by unfold mmwuDone; rw [h3]
      rw [hdone]
      by_cases hd : mmwuDone s2 = 0
      · rw [if_pos hd, if_pos hd]
        have hst0_2 : s2.1.2.2.1 = 0 := by
          unfold mmwuDone at hd; by_contra hne; rw [if_neg hne] at hd; exact absurd hd (by decide)
        have hst0_1 : s1.1.2.2.1 = 0 := by rw [h3]; exact hst0_2
        have hoff2 : s2.1.2.2.2 = s2.1.2.1 * (skSl + qolSl) := by
          have := (hi2.2.2.1 hst0_2).2; dsimp only [skSl, qolSl]; omega
        have hrem2 : 1 ≤ s2.1.1 := by
          have := (hi2.2.2.1 hst0_2).1; dsimp only [T] at hk; omega
        have hsl1 : mmwuSliceBitsFn ((s1.1.2.2.2, skSl), xs1) =
            mmwuSliceBitsFn ((s2.1.2.2.2, skSl), sl2) := by
          apply List.ext_getElem (by simp [mmwuSliceBitsFn])
          intro i ha _
          have hilt : i < skSl := by simpa [mmwuSliceBitsFn] using ha
          simp only [mmwuSliceBitsFn, List.getElem_map, List.getElem_range]
          rw [h4, Nat.add_assoc]
          have hlt_blk : s2.1.2.2.2 + i < T * (skSl + qolSl) := by
            have hm1 : (k + 1) * (skSl + qolSl) ≤ T * (skSl + qolSl) := Nat.mul_le_mul_right _ hk
            have hm2 : s2.1.2.1 * (skSl + qolSl) ≤ k * (skSl + qolSl) := Nat.mul_le_mul_right _ ht2
            have hring : (k + 1) * (skSl + qolSl) = k * (skSl + qolSl) + skSl + qolSl := by ring
            omega
          rw [hagree (s2.1.2.2.2 + i) hlt_blk]
          rw [List.getD_eq_getElem sl2 _ (by dsimp only [sl2]; rw [List.length_map, List.length_range]; exact hlt_blk)]
          dsimp only [sl2]
          rw [List.getElem_map, List.getElem_range]
        have hsl2 : mmwuSliceBitsFn ((s1.1.2.2.2 + skSl, qolSl), xs1) =
            mmwuSliceBitsFn ((s2.1.2.2.2 + skSl, qolSl), sl2) := by
          apply List.ext_getElem (by simp [mmwuSliceBitsFn])
          intro i ha _
          have hilt : i < qolSl := by simpa [mmwuSliceBitsFn] using ha
          simp only [mmwuSliceBitsFn, List.getElem_map, List.getElem_range]
          rw [h4, show off + s2.1.2.2.2 + skSl + i = off + (s2.1.2.2.2 + skSl + i) by omega]
          have hlt_blk : s2.1.2.2.2 + skSl + i < T * (skSl + qolSl) := by
            have hm1 : (k + 1) * (skSl + qolSl) ≤ T * (skSl + qolSl) := Nat.mul_le_mul_right _ hk
            have hm2 : s2.1.2.1 * (skSl + qolSl) ≤ k * (skSl + qolSl) := Nat.mul_le_mul_right _ ht2
            have hring : (k + 1) * (skSl + qolSl) = k * (skSl + qolSl) + skSl + qolSl := by ring
            omega
          rw [hagree (s2.1.2.2.2 + skSl + i) hlt_blk]
          rw [List.getD_eq_getElem sl2 _ (by dsimp only [sl2]; rw [List.length_map, List.length_range]; exact hlt_blk)]
          dsimp only [sl2]
          rw [List.getElem_map, List.getElem_range]
        have hhi1' := mmwuStep_preserves_inv skRun qolRun par xs1 off s1 hi1 (by omega)
        have hhi2' := mmwuStep_preserves_inv skRun qolRun par sl2 0 s2 hi2 hrem2
        have hsh := mmwuStep_shift_eq skRun qolRun par off xs1 sl2 s1 s2 h1 h2 hst0_1 hst0_2 h4 h5 h6
          (congrArg Prod.fst hi1.1) (congrArg Prod.fst hi2.1)
          (congrArg Prod.snd hi1.1) (congrArg Prod.snd hi2.1) hsl1 hsl2
        have ht2' : (mmwuStepFn skRun qolRun s2).1.2.1 ≤ k + 1 := by
          have hstep_t : (mmwuStepFn skRun qolRun s2).1.2.1 ≤ s2.1.2.1 + 1 := by
            unfold mmwuStepFn; dsimp only; rw [if_pos hst0_2]; split_ifs <;> dsimp only <;> omega
          omega
        exact ⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2.1, hsh.2.2.2.2.2, hhi1', hhi2', ht2'⟩
      · rw [if_neg hd, if_neg hd]
        exact ⟨h1, h2, h3, h4, h5, h6, hi1, hi2, Nat.le_succ_of_le ht2⟩
  have hf := haux T le_rfl
  unfold mmwuCheckKeepFn; dsimp only [Countdown.output, mmwuRem]
  rw [hf.2.2.1, hf.2.2.2.2.1]

private theorem bsRun_prefix_agree
    (skRun : List ℕ × List ℕ → Output) (qolRun : QOLFlat × List ℕ → QOLOut)
    (op : OuterParams) (gr : MMWUGraph) (Bst Jm : ℕ) (trivPairs : List (ℕ × ℕ))
    (k : ℕ) (xs1 xs2 : List ℕ)
    (hagree : ∀ i < k * (op.2.2.2.2.1 * (op.2.2.2.2.2.2.1 + op.2.2.2.2.2.2.2.1)),
      xs1.getD i 0 = xs2.getD i 0) :
    let blk := op.2.2.2.2.1 * (op.2.2.2.2.2.2.1 + op.2.2.2.2.2.2.2.1)
    let s1 := Countdown.run bsDone (bsStepFn skRun qolRun) k
      ((Bst, 0, Jm, 0, 0), ((1, 1), trivPairs), (op, gr, xs1))
    let s2 := Countdown.run bsDone (bsStepFn skRun qolRun) k
      ((Bst, 0, Jm, 0, 0), ((1, 1), trivPairs), (op, gr, xs2))
    s1.1 = s2.1 ∧ s1.2.1 = s2.2.1 ∧ s1.1.2.2.2.2 ≤ k * blk ∧
    s1.2.2 = (op, gr, xs1) ∧ s2.2.2 = (op, gr, xs2) := by
  set blk := op.2.2.2.2.1 * (op.2.2.2.2.2.2.1 + op.2.2.2.2.2.2.2.1)
  induction k with
  | zero => exact ⟨rfl, rfl, Nat.zero_le _, rfl, rfl⟩
  | succ k ih =>
    have hprev := ih fun i hi => hagree i (by
      have : k * blk ≤ (k + 1) * blk := Nat.mul_le_mul_right blk (Nat.le_succ k); omega)
    obtain ⟨h1, h2, hoff1, hr1, hr2⟩ := hprev
    rw [bsRun_step, bsRun_step]
    set s1 := Countdown.run bsDone (bsStepFn skRun qolRun) k _
    set s2 := Countdown.run bsDone (bsStepFn skRun qolRun) k _
    have hdone : bsDone s1 = bsDone s2 := by unfold bsDone; rw [h1]
    rw [hdone]
    by_cases hd : bsDone s2 = 0
    · rw [if_pos hd, if_pos hd]
      have hgo2 : s2.1.2.2.2.1 = 0 ∧ s2.1.2.1 + 1 < s2.1.2.2.1 := by
        unfold bsDone at hd; by_contra hc; rw [if_neg hc] at hd; exact absurd hd (by decide)
      have hgo1 : s1.1.2.2.2.1 = 0 ∧ s1.1.2.1 + 1 < s1.1.2.2.1 := by rw [h1]; exact hgo2
      have hp1 : s1.2.2.1 = op := congrArg Prod.fst hr1
      have hp2 : s2.2.2.1 = op := congrArg Prod.fst hr2
      have hg1 : s1.2.2.2.1 = gr := congrArg (fun z => z.2.1) hr1
      have hg2 : s2.2.2.2.1 = gr := congrArg (fun z => z.2.1) hr2
      have hx1 : s1.2.2.2.2 = xs1 := congrArg (fun z => z.2.2) hr1
      have hx2 : s2.2.2.2.2 = xs2 := congrArg (fun z => z.2.2) hr2
      have hmm_eq : ∀ par : MMWUParams,
          par.1.2.1.2.2.2 * (par.1.2.2.2.1 + par.1.2.2.2.2.1) = blk →
          (mmwuCheckKeepFn skRun qolRun (s2.1.2.2.2.2, par, xs1)).2 =
            (mmwuCheckKeepFn skRun qolRun (s2.1.2.2.2.2, par, xs2)).2 := by
        intro par hblk_p
        have hoff2 : s2.1.2.2.2.2 ≤ k * blk := by rw [← h1]; exact hoff1
        have he1 := mmwuCheck_slice_det skRun qolRun par s2.1.2.2.2.2 xs1 xs2 fun i hi => by
          apply hagree; rw [hblk_p] at hi
          have hring : (k + 1) * blk = k * blk + blk := by ring
          change s2.1.2.2.2.2 + i < (k + 1) * blk; omega
        have he2 := mmwuCheck_slice_det skRun qolRun par s2.1.2.2.2.2 xs2 xs2 fun _ _ => rfl
        exact he1.trans he2.symm
      unfold bsStepFn; dsimp only
      rw [if_pos hgo1, if_pos hgo2, hp1, hp2, hg1, hg2, hx1, hx2, h1, h2]
      rw [hmm_eq _ rfl]
      have hblk_step : s2.1.2.2.2.2 + blk ≤ (k + 1) * blk := by
        have hring : (k + 1) * blk = k * blk + blk := by ring
        rw [← h1]; omega
      split_ifs <;> exact ⟨rfl, rfl, by dsimp only [blk] at hblk_step ⊢; exact hblk_step, rfl, rfl⟩
    · rw [if_neg hd, if_neg hd]
      have hle : k * blk ≤ (k + 1) * blk := Nat.mul_le_mul_right blk (Nat.le_succ k)
      exact ⟨h1, h2, hoff1.trans hle, hr1, hr2⟩

private theorem bsStepFn_eq_of_out
    (skRun : List ℕ × List ℕ → Output) (qolRun : QOLFlat × List ℕ → QOLOut)
    (s : BSState) (op : OuterParams) (gr : MMWUGraph) (xs : List ℕ) (σNum : ℕ)
    (hgo : s.1.2.2.2.1 = 0 ∧ s.1.2.1 + 1 < s.1.2.2.1)
    (hop : s.2.2.1 = op) (hgr : s.2.2.2.1 = gr) (hxs : s.2.2.2.2 = xs)
    (hσ : sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 ((s.1.2.1 + s.1.2.2.1) / 2) = σNum) :
    let mid := (s.1.2.1 + s.1.2.2.1) / 2
    let par : MMWUParams := (outerToMMWUScalars op σNum, gr)
    let out := (mmwuCheckKeepFn skRun qolRun (s.1.2.2.2.2, par, xs)).2
    let blk := op.2.2.2.2.1 * (op.2.2.2.2.2.2.1 + op.2.2.2.2.2.2.2.1)
    bsStepFn skRun qolRun s =
      if out.1.1 = 1 ∧ out.1.2 = 1 then
        ((s.1.1 - 1, s.1.2.1, mid, 0, s.1.2.2.2.2 + blk), out.2, (op, gr, xs))
      else if out.1.1 = 1 ∧ out.1.2 = 2 then
        ((s.1.1 - 1, mid, s.1.2.2.1, 0, s.1.2.2.2.2 + blk), s.2.1, (op, gr, xs))
      else
        ((s.1.1 - 1, s.1.2.1, s.1.2.2.1, 1, s.1.2.2.2.2 + blk), s.2.1, (op, gr, xs)) := by
  unfold bsStepFn; dsimp only; rw [if_pos hgo, hop, hgr, hxs, hσ]

private theorem bs_good_bracket_accepts
    {skRun : List ℕ × List ℕ → Output} {qolRun : QOLFlat × List ℕ → QOLOut}
    (x : SpectralSolveInput)
    (op : OuterParams) (gr : MMWUGraph) (xs : List ℕ)
    (hdel_eq : op.1.2.2.2.2.1 = x.1.delta)
    (hB_eq : op.2.1.1 = sigmaGridB x.1)
    (hJm_eq : op.2.1.2.1 = sigmaGridJMax x.1)
    (hBst_eq : op.2.1.2.2.1 = binarySearchSteps x.1)
    (hpc_eq : op.2.1.2.2.2 = (4 * x.1.R) ^ 10)
    (hsD_eq : op.2.2.1.1 = sigmaGridDen x.1)
    (heD_eq : op.2.2.1.2.1 = solveEps0Den x.1.U x.1.eps)
    (hst_rest : ∀ r : ℕ,
      (Countdown.run bsDone (bsStepFn skRun qolRun) r
        ((binarySearchSteps x.1, 0, sigmaGridJMax x.1, 0, 0),
         ((1, 1), trivialEmbedPairs x.1.n x.1.piTotal (List.ofFn x.1.piNum)), (op, gr, xs))).2.2 =
        (op, gr, xs))
    (hstep_ok : ∀ (r : ℕ), r < binarySearchSteps x.1 →
      ∀ (s : BSState),
        s = Countdown.run bsDone (bsStepFn skRun qolRun) r
          ((binarySearchSteps x.1, 0, sigmaGridJMax x.1, 0, 0),
           ((1, 1), trivialEmbedPairs x.1.n x.1.piTotal (List.ofFn x.1.piNum)), (op, gr, xs)) →
        s.1.2.2.2.1 = 0 → s.1.2.1 + 1 < s.1.2.2.1 → s.1.2.2.1 ≤ sigmaGridJMax x.1 →
        s.1.2.2.2.2 = r * (op.2.2.2.2.1 * (op.2.2.2.2.2.2.1 + op.2.2.2.2.2.2.2.1)) →
        let mid := (s.1.2.1 + s.1.2.2.1) / 2
        let par : MMWUParams := (outerToMMWUScalars op (sigmaGridNum x.1 mid), gr)
        let out := (mmwuCheckKeepFn skRun qolRun
          (r * (op.2.2.2.2.1 * (op.2.2.2.2.2.2.1 + op.2.2.2.2.2.2.2.1)), par, xs)).2
        out.1.1 = 1 ∧ (out.1.2 = 1 ∨ out.1.2 = 2) ∧
        (out.1.2 = 1 →
          let witK := out.2.1.1; let witDen := out.2.1.2; let witPairs := out.2.2
          1 ≤ witK ∧ witK ≤ par.1.2.2.1 ∧ 0 < witDen ∧ witPairs.length = x.1.n * witK ∧
          let fTilde : Fin x.1.n → Fin witK → ℝ := fun v c =>
            readNumber witDen (witPairs.getD (v.val * witK + c.val) (0, 0))
          IsCentred (x.1.toMeasure x.2) fTilde ∧ 0 < normSq (x.1.toMeasure x.2) fTilde ∧
          IsBalanced (x.1.toMeasure x.2) (8 * x.1.effKappa / solveEps0Real x.1.U x.1.eps)
            (normalizeEmbed (x.1.toMeasure x.2) fTilde) ∧
          embedCost x.1.toDigraph (x.1.toCapacities x.2) (normalizeEmbed (x.1.toMeasure x.2) fTilde) ≤
            (1 + 11 * solveEps0Real x.1.U x.1.eps) * sigmaGrid x.1 mid) ∧
        (out.1.2 = 2 → sigmaGrid x.1 mid ≤ x.1.targetGamma x.2)) :
    let d := x.1
    let trivPairs := trivialEmbedPairs d.n d.piTotal (List.ofFn d.piNum)
    let initSt : BSState := ((op.2.1.2.2.1, 0, op.2.1.2.1, 0, 0), ((1, 1), trivPairs), (op, gr, xs))
    let finSt := Countdown.output bsRem bsDone (bsStepFn skRun qolRun) initSt
    finSt.1.2.2.2.1 = 0 ∧
    let σHi := sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 finSt.1.2.2.1
    let gNum := (op.2.2.1.2.1 + 11) * σHi
    let gDen := op.2.2.1.2.1 * op.2.2.1.1
    let witK := finSt.2.1.1.1; let witDen := finSt.2.1.1.2; let witPairs := finSt.2.1.2
    let scaled := (List.range witPairs.length).map fun i =>
      let pr := witPairs.getD i (0, 0)
      (gDen * pr.1, gDen * pr.2)
    SpectralSolveInput.accepts x (1, gDen * witDen, [(gNum * witDen, 0), (witK, 0)], scaled) := by
  set d := x.1; have h := x.2
  set trivPairs := trivialEmbedPairs d.n d.piTotal (List.ofFn d.piNum)
  obtain ⟨Bst, hBst_def⟩ : ∃ b : ℕ, binarySearchSteps d = b := ⟨_, rfl⟩
  set Jm := sigmaGridJMax d
  set blk := op.2.2.2.2.1 * (op.2.2.2.2.2.2.1 + op.2.2.2.2.2.2.2.1)
  have hBst_eq' : op.2.1.2.2.1 = Bst := hBst_eq.trans hBst_def
  let st : ℕ → BSState := fun r =>
    Countdown.run bsDone (bsStepFn skRun qolRun) r
      ((Bst, 0, Jm, 0, 0), ((1, 1), trivPairs), (op, gr, xs))
  have hind : ∀ r ≤ Bst,
      let s := st r
      s.1.2.2.2.1 = 0 ∧ s.1.2.1 < s.1.2.2.1 ∧ s.1.2.2.1 ≤ Jm ∧
      (s.1.2.1 + 1 < s.1.2.2.1 → s.1.2.2.2.2 = r * blk) ∧
      2 ^ r * (s.1.2.2.1 - s.1.2.1 - 1) ≤ Jm - 1 ∧
      (s.1.2.1 = 0 ∨ sigmaGrid d s.1.2.1 ≤ d.targetGamma h) ∧
      1 ≤ s.2.1.1.1 ∧ 0 < s.2.1.1.2 ∧ s.2.1.2.length = d.n * s.2.1.1.1 ∧
      let fTilde : Fin d.n → Fin s.2.1.1.1 → ℝ := fun v c =>
        readNumber s.2.1.1.2 (s.2.1.2.getD (v.val * s.2.1.1.1 + c.val) (0, 0))
      IsCentred (d.toMeasure h) fTilde ∧ 0 < normSq (d.toMeasure h) fTilde ∧
      IsBalanced (d.toMeasure h) (8 * d.effKappa / solveEps0Real d.U d.eps)
        (normalizeEmbed (d.toMeasure h) fTilde) ∧
      embedCost d.toDigraph (d.toCapacities h) (normalizeEmbed (d.toMeasure h) fTilde) ≤
        (1 + 11 * solveEps0Real d.U d.eps) * sigmaGrid d s.1.2.2.1 := by
    intro r
    induction r with
    | zero =>
      intro _
      have hsp := trivialSolveOutput_spec h 0 1 Nat.one_pos
      obtain ⟨_, _, _, hlenP, _, hcent, hnorm, hbal3, _, hcost⟩ := hsp
      have hbal_e0 : IsBalanced (d.toMeasure h) (8 * d.effKappa / solveEps0Real d.U d.eps)
          (normalizeEmbed (d.toMeasure h)
            (fun (v : Fin d.n) (c : Fin 1) => readNumber 1 (trivPairs.getD (v.val * 1 + c.val) (0, 0)))) := by
        refine ⟨hbal3.1, fun v => (hbal3.2 v).trans ?_⟩
        have he0_pos : 0 < solveEps0Real d.U d.eps := solveEps0Real_pos h
        have he0_le : solveEps0Real d.U d.eps ≤ 1 / 32 := solveEps0Real_le_1_32 h
        have hκ_pos : 0 < d.effKappa := dsd_effKappa_pos h
        rw [le_div_iff₀ he0_pos]; nlinarith only [he0_pos, he0_le, hκ_pos]
      have hcost_grid : embedCost d.toDigraph (d.toCapacities h)
          (normalizeEmbed (d.toMeasure h)
            (fun (v : Fin d.n) (c : Fin 1) => readNumber 1 (trivPairs.getD (v.val * 1 + c.val) (0, 0)))) ≤
          (1 + 11 * solveEps0Real d.U d.eps) * sigmaGrid d Jm := by
        have hcost' : embedCost d.toDigraph (d.toCapacities h)
            (normalizeEmbed (d.toMeasure h)
              (fun (v : Fin d.n) (c : Fin 1) => readNumber 1 (trivPairs.getD (v.val * 1 + c.val) (0, 0)))) ≤
            12 * d.effKappa * (d.m : ℝ) * cBar d.toDigraph (d.toCapacities h) := hcost
        have h1 : 12 * d.effKappa * (d.m : ℝ) * cBar d.toDigraph (d.toCapacities h) ≤
            12 * d.effKappa * (d.m : ℝ) * (((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ)) :=
          mul_le_mul_of_nonneg_left (dsd_cBar_le h) (by have := dsd_effKappa_pos h; positivity)
        have hassoc : 12 * d.effKappa * (d.m : ℝ) * (((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ)) =
            12 * d.effKappa * (d.m : ℝ) * ((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ) := by ring
        have h2 := sigmaGrid_JMax_ge h
        have h3 : sigmaGrid d Jm ≤ (1 + 11 * solveEps0Real d.U d.eps) * sigmaGrid d Jm := by
          nlinarith only [sigmaGrid_pos h Jm, solveEps0Real_pos h]
        linarith only [hcost', h1, hassoc, h2, h3]
      dsimp only [st, Countdown.run]
      refine ⟨rfl, sigmaGridJMax_pos d, le_rfl, fun _ => by simp, by simp, Or.inl rfl,
        le_rfl, Nat.one_pos, hlenP, hcent, hnorm, hbal_e0, hcost_grid⟩
    | succ r ihr =>
      intro hr1
      obtain ⟨hfl, hlt, hhiJm, hoff_eq, hgap, hloInv, hk1, hd1, hlen, hcent, hnorm, hbal, hcost⟩ :=
        ihr (by omega)
      dsimp only [st] at *
      rw [bsRun_step]
      set s := Countdown.run bsDone (bsStepFn skRun qolRun) r
        ((Bst, 0, Jm, 0, 0), ((1, 1), trivPairs), (op, gr, xs))
      by_cases hgap1 : s.1.2.1 + 1 < s.1.2.2.1
      · have hd0 : bsDone s = 0 := by unfold bsDone; rw [if_pos ⟨hfl, hgap1⟩]
        rw [if_pos hd0]
        have hrest_r : s.2.2 = (op, gr, xs) := by
          have := hst_rest r; rw [hBst_def] at this; exact this
        have hop_s : s.2.2.1 = op := congrArg Prod.fst hrest_r
        have hgr_s : s.2.2.2.1 = gr := congrArg (fun z => z.2.1) hrest_r
        have hxs_s : s.2.2.2.2 = xs := congrArg (fun z => z.2.2) hrest_r
        have hoff_r : s.1.2.2.2.2 = r * blk := hoff_eq hgap1
        set mid := (s.1.2.1 + s.1.2.2.1) / 2
        have hmid_le : mid ≤ Jm := by omega
        have hσ_eq : sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 mid =
            sigmaGridNum d mid := by
          rw [hdel_eq, hB_eq, hpc_eq]; exact sigmaGridNumCapped_eq h hmid_le
        have hs_eq_orig : s = Countdown.run bsDone (bsStepFn skRun qolRun) r
            ((binarySearchSteps x.1, 0, sigmaGridJMax x.1, 0, 0),
             ((1, 1), trivialEmbedPairs x.1.n x.1.piTotal (List.ofFn x.1.piNum)), (op, gr, xs)) := by
          dsimp only [s, Jm, trivPairs]; rw [hBst_def]
        obtain ⟨ho1, ho12, ho_wit, ho_inf⟩ :=
          hstep_ok r (by rw [show binarySearchSteps x.1 = Bst from hBst_def]; omega)
            s hs_eq_orig hfl hgap1 hhiJm hoff_r
        have hstep_eq := bsStepFn_eq_of_out skRun qolRun s op gr xs (sigmaGridNum d mid)
          ⟨hfl, hgap1⟩ hop_s hgr_s hxs_s hσ_eq
        dsimp only at hstep_eq
        rw [hoff_r] at hstep_eq
        have h2pow : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [pow_succ]
        rcases ho12 with ho_eq1 | ho_eq2
        · rw [if_pos ⟨ho1, ho_eq1⟩] at hstep_eq
          rw [hstep_eq]; dsimp only
          obtain ⟨wk1, _, wd1, wlen, wcent, wnorm, wbal, wcost⟩ := ho_wit ho_eq1
          refine ⟨rfl, by omega, by omega, fun _ => by dsimp [blk]; ring, ?_, hloInv,
            wk1, wd1, wlen, wcent, wnorm, wbal, wcost⟩
          have hstep : 2 * (mid - s.1.2.1 - 1) ≤ s.1.2.2.1 - s.1.2.1 - 1 := by omega
          calc 2 ^ (r + 1) * (mid - s.1.2.1 - 1)
              = 2 ^ r * (2 * (mid - s.1.2.1 - 1)) := by rw [h2pow, mul_assoc]
            _ ≤ 2 ^ r * (s.1.2.2.1 - s.1.2.1 - 1) := Nat.mul_le_mul_left _ hstep
            _ ≤ Jm - 1 := hgap
        · have hne1 : ¬ ((mmwuCheckKeepFn skRun qolRun
              (r * blk, (outerToMMWUScalars op (sigmaGridNum d mid), gr), xs)).2.1.1 = 1 ∧
              (mmwuCheckKeepFn skRun qolRun
              (r * blk, (outerToMMWUScalars op (sigmaGridNum d mid), gr), xs)).2.1.2 = 1) := by
            intro hc; exact absurd (hc.2.symm.trans ho_eq2) (by decide)
          rw [if_neg hne1, if_pos ⟨ho1, ho_eq2⟩] at hstep_eq
          rw [hstep_eq]; dsimp only
          refine ⟨rfl, by omega, hhiJm, fun _ => by dsimp [blk]; ring, ?_,
            Or.inr (ho_inf ho_eq2), hk1, hd1, hlen, hcent, hnorm, hbal, hcost⟩
          have hstep : 2 * (s.1.2.2.1 - mid - 1) ≤ s.1.2.2.1 - s.1.2.1 - 1 := by omega
          calc 2 ^ (r + 1) * (s.1.2.2.1 - mid - 1)
              = 2 ^ r * (2 * (s.1.2.2.1 - mid - 1)) := by rw [h2pow, mul_assoc]
            _ ≤ 2 ^ r * (s.1.2.2.1 - s.1.2.1 - 1) := Nat.mul_le_mul_left _ hstep
            _ ≤ Jm - 1 := hgap
      · have hd1' : bsDone s ≠ 0 := by unfold bsDone; rw [if_neg (by omega)]; decide
        rw [if_neg hd1']
        have hgap0 : s.1.2.2.1 - s.1.2.1 - 1 = 0 := by omega
        refine ⟨hfl, hlt, hhiJm, fun hc => absurd hc hgap1, by rw [hgap0, mul_zero]; exact Nat.zero_le _,
          hloInv, hk1, hd1, hlen, hcent, hnorm, hbal, hcost⟩
  have hfin := hind Bst le_rfl
  obtain ⟨hfl, hlt, hhiJm, _, hgap, hloInv, hk1, hd1, hlen, hcent, hnorm, hbal, hcost⟩ := hfin
  have hpow_gt : Jm < 2 ^ Bst := by
    rw [← hBst_def]
    have h1 : Jm + 1 ≤ 2 ^ Nat.clog 2 (Jm + 1) := Nat.le_pow_clog (by decide : 1 < 2) (Jm + 1)
    have h2 : 2 ^ Nat.clog 2 (Jm + 1) ≤ 2 ^ (Nat.clog 2 (Jm + 1) + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    change Jm < 2 ^ (Nat.clog 2 (Jm + 1) + 1); omega
  have hhi_eq : (st Bst).1.2.2.1 = (st Bst).1.2.1 + 1 := by
    by_contra hne
    have hpos : 1 ≤ (st Bst).1.2.2.1 - (st Bst).1.2.1 - 1 := by omega
    have hge : 2 ^ Bst ≤ 2 ^ Bst * ((st Bst).1.2.2.1 - (st Bst).1.2.1 - 1) :=
      Nat.le_mul_of_pos_right _ hpos
    omega
  dsimp only
  rw [bsOutput_eq_run, hBst_eq', hJm_eq]
  change (st Bst).1.2.2.2.1 = 0 ∧ _
  refine ⟨hfl, ?_⟩
  have hσ_eq : sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 (st Bst).1.2.2.1 =
      sigmaGridNum d (st Bst).1.2.2.1 := by
    rw [hdel_eq, hB_eq, hpc_eq]; exact sigmaGridNumCapped_eq h hhiJm
  rw [hσ_eq, heD_eq, hsD_eq, scaleWitPairs_eq_map]
  exact bracket_accepts_spectralSolve x hhi_eq hloInv hk1 hd1 (st Bst).2.1.2 hlen
    hcent hnorm hbal hcost

private theorem bs_risk_and_soundness
    (a_sub : ℕ)
    {skRun : List ℕ × List ℕ → Output} {qolRun : QOLFlat × List ℕ → QOLOut}
    (x : SpectralSolveInput)
    (op : OuterParams) (gr : MMWUGraph)
    (hdel_eq : op.1.2.2.2.2.1 = x.1.delta)
    (hB_eq : op.2.1.1 = sigmaGridB x.1)
    (hJm_eq : op.2.1.2.1 = sigmaGridJMax x.1)
    (hBst_eq : op.2.1.2.2.1 = binarySearchSteps x.1)
    (hpc_eq : op.2.1.2.2.2 = (4 * x.1.R) ^ 10)
    (hsD_eq : op.2.2.1.1 = sigmaGridDen x.1)
    (heD_eq : op.2.2.1.2.1 = solveEps0Den x.1.U x.1.eps)
    {N : ℕ}
    (hN : op.2.1.2.2.1 * (op.2.2.2.2.1 * (op.2.2.2.2.2.2.1 + op.2.2.2.2.2.2.2.1)) ≤ N)
    (hMMWU : ∀ (j off0 N' : ℕ), j ≤ sigmaGridJMax x.1 →
      off0 + op.2.2.2.2.1 * (op.2.2.2.2.2.2.1 + op.2.2.2.2.2.2.2.1) ≤ N' →
      let par : MMWUParams := (outerToMMWUScalars op (sigmaGridNum x.1 j), gr)
      ∃ bad : List Bool → Prop,
        (tapeFraction N' bad : ℝ) ≤ 2 * (mmwuRoundCount x.1.n x.1.U x.1.eps : ℝ) / (x.1.R : ℝ) ^ a_sub ∧
        ∀ bs : List Bool, bs.length = N' → ¬ bad bs →
          let out := (mmwuCheckKeepFn skRun qolRun (off0, par, bs.map fun b => if b then 1 else 0)).2
          out.1.1 = 1 ∧ (out.1.2 = 1 ∨ out.1.2 = 2) ∧
          (out.1.2 = 1 →
            let witK := out.2.1.1; let witDen := out.2.1.2; let witPairs := out.2.2
            1 ≤ witK ∧ witK ≤ par.1.2.2.1 ∧ 0 < witDen ∧ witPairs.length = x.1.n * witK ∧
            let fTilde : Fin x.1.n → Fin witK → ℝ := fun v c =>
              readNumber witDen (witPairs.getD (v.val * witK + c.val) (0, 0))
            IsCentred (x.1.toMeasure x.2) fTilde ∧ 0 < normSq (x.1.toMeasure x.2) fTilde ∧
            IsBalanced (x.1.toMeasure x.2) (8 * x.1.effKappa / solveEps0Real x.1.U x.1.eps)
              (normalizeEmbed (x.1.toMeasure x.2) fTilde) ∧
            embedCost x.1.toDigraph (x.1.toCapacities x.2) (normalizeEmbed (x.1.toMeasure x.2) fTilde) ≤
              (1 + 11 * solveEps0Real x.1.U x.1.eps) * sigmaGrid x.1 j) ∧
          (out.1.2 = 2 → sigmaGrid x.1 j ≤ x.1.targetGamma x.2)) :
    let d := x.1
    let trivPairs := trivialEmbedPairs d.n d.piTotal (List.ofFn d.piNum)
    ∃ bad : List Bool → Prop,
      (tapeFraction N bad : ℝ) ≤
        (binarySearchSteps d : ℝ) * (2 * (mmwuRoundCount d.n d.U d.eps : ℝ) / (d.R : ℝ) ^ a_sub) ∧
      ∀ bs : List Bool, bs.length = N → ¬ bad bs →
        let xs := bs.map fun b => if b then 1 else 0
        let initSt : BSState := ((op.2.1.2.2.1, 0, op.2.1.2.1, 0, 0), ((1, 1), trivPairs), (op, gr, xs))
        let finSt := Countdown.output bsRem bsDone (bsStepFn skRun qolRun) initSt
        finSt.1.2.2.2.1 = 0 ∧
        let σHi := sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 finSt.1.2.2.1
        let gNum := (op.2.2.1.2.1 + 11) * σHi
        let gDen := op.2.2.1.2.1 * op.2.2.1.1
        let witK := finSt.2.1.1.1; let witDen := finSt.2.1.1.2; let witPairs := finSt.2.1.2
        let scaled := (List.range witPairs.length).map fun i =>
          let pr := witPairs.getD i (0, 0)
          (gDen * pr.1, gDen * pr.2)
        SpectralSolveInput.accepts x (1, gDen * witDen, [(gNum * witDen, 0), (witK, 0)], scaled) := by
  classical
  set d := x.1
  set trivPairs := trivialEmbedPairs d.n d.piTotal (List.ofFn d.piNum)
  set Bst := binarySearchSteps d
  set Jm := sigmaGridJMax d
  set blk := op.2.2.2.2.1 * (op.2.2.2.2.2.2.1 + op.2.2.2.2.2.2.2.1)
  let stOf : ℕ → List Bool → BSState := fun r pref =>
    let xsp := pref.map fun b => if b then 1 else 0
    Countdown.run bsDone (bsStepFn skRun qolRun) r
      ((Bst, 0, Jm, 0, 0), ((1, 1), trivPairs), (op, gr, xsp))
  have hst_basic : ∀ (r : ℕ) (pref : List Bool),
      let s := stOf r pref
      s.2.2 = (op, gr, pref.map fun b => if b then 1 else 0) ∧
      s.1.2.1 ≤ Jm ∧ s.1.2.2.1 ≤ Jm ∧ s.1.2.2.2.2 ≤ r * blk := by
    intro r pref
    induction r with
    | zero => exact ⟨rfl, Nat.zero_le _, le_rfl, Nat.zero_le _⟩
    | succ r ih =>
      dsimp only [stOf] at ih ⊢
      rw [bsRun_step]
      set s := Countdown.run bsDone (bsStepFn skRun qolRun) r
        ((Bst, 0, Jm, 0, 0), ((1, 1), trivPairs), (op, gr, pref.map fun b => if b then 1 else 0))
      have hop_s : s.2.2.1 = op := congrArg Prod.fst ih.1
      have hgr_s : s.2.2.2.1 = gr := congrArg (fun z => z.2.1) ih.1
      have hxs_s : s.2.2.2.2 = pref.map fun b => if b then 1 else 0 := congrArg (fun z => z.2.2) ih.1
      have hblk_step : r * blk + blk = (r + 1) * blk := by ring
      by_cases hd : bsDone s = 0
      · rw [if_pos hd]
        unfold bsStepFn; dsimp only; rw [hop_s, hgr_s, hxs_s]
        by_cases hgo : s.1.2.2.2.1 = 0 ∧ s.1.2.1 + 1 < s.1.2.2.1
        · rw [if_pos hgo]
          dsimp only [blk] at hblk_step ih ⊢
          split_ifs <;> exact ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
        · rw [if_neg hgo]
          exact ⟨ih.1, ih.2.1, ih.2.2.1, by omega⟩
      · rw [if_neg hd]
        exact ⟨ih.1, ih.2.1, ih.2.2.1, by omega⟩
  let badPred : (r : ℕ) → r < Bst → List Bool → List Bool → Prop := fun r _ pref sl =>
    let s := stOf r pref
    (s.1.2.2.2.1 = 0 ∧ s.1.2.1 + 1 < s.1.2.2.1 ∧ s.1.2.2.2.2 = r * blk) ∧
      let mid := (s.1.2.1 + s.1.2.2.1) / 2
      have hmid : mid ≤ Jm := by
        have hb := hst_basic r pref; dsimp only [s, mid]; omega
      Classical.choose (hMMWU mid 0 blk hmid (by dsimp [blk]; omega)) sl
  let badEv (r : Fin Bst) : List Bool → Prop := fun bs =>
    badPred r.val r.isLt (bs.take (r.val * blk)) ((bs.drop (r.val * blk)).take blk)
  let badAll : List Bool → Prop := fun bs => ∃ r : Fin Bst, badEv r bs
  have hprob_r : ∀ r : Fin Bst,
      (tapeFraction N (badEv r) : ℝ) ≤
        2 * (mmwuRoundCount d.n d.U d.eps : ℝ) / (d.R : ℝ) ^ a_sub := by
    intro r
    have hfit : r.val * blk + blk ≤ N := by
      have h1 : (r.val + 1) * blk ≤ Bst * blk := Nat.mul_le_mul_right blk r.isLt
      have h2 : (r.val + 1) * blk = r.val * blk + blk := by ring
      rw [hBst_eq] at hN; omega
    refine tapeFraction_cond_slice_le (r.val * blk) blk N hfit (badPred r.val r.isLt)
      (2 * (mmwuRoundCount d.n d.U d.eps : ℝ) / (d.R : ℝ) ^ a_sub) fun pref _ => ?_
    dsimp only [badPred]
    set s := stOf r.val pref
    by_cases hgo : s.1.2.2.2.1 = 0 ∧ s.1.2.1 + 1 < s.1.2.2.1 ∧ s.1.2.2.2.2 = r.val * blk
    · set mid := (s.1.2.1 + s.1.2.2.1) / 2
      have hmid : mid ≤ Jm := by have hb := hst_basic r.val pref; dsimp [s, mid]; omega
      have hsp := Classical.choose_spec (hMMWU mid 0 blk hmid (by dsimp [blk]; omega))
      refine (Rat.cast_le.mpr (tapeFraction_mono fun sl _ hsl => hsl.2)).trans hsp.1
    · have h0 := bs_tapeFraction_eq_zero_of_false (n := blk)
        (P := fun sl =>
          (s.1.2.2.2.1 = 0 ∧ s.1.2.1 + 1 < s.1.2.2.1 ∧ s.1.2.2.2.2 = r.val * blk) ∧
          let mid := (s.1.2.1 + s.1.2.2.1) / 2
          have hmid : mid ≤ Jm := by have hb := hst_basic r.val pref; dsimp only [s, mid]; omega
          Classical.choose (hMMWU mid 0 blk hmid (by dsimp [blk]; omega)) sl)
        (fun _ hsl => hgo hsl.1)
      rw [h0]; simp only [Rat.cast_zero]; positivity
  have hprob_all : (tapeFraction N badAll : ℝ) ≤
      (Bst : ℝ) * (2 * (mmwuRoundCount d.n d.U d.eps : ℝ) / (d.R : ℝ) ^ a_sub) :=
    bs_tapeFraction_exists_fin_le badEv _ hprob_r
  refine ⟨badAll, hprob_all, fun bs hbs_len hgood => ?_⟩
  set xs := bs.map fun b => if b then 1 else 0
  have hpref_bs : ∀ r ≤ Bst,
      (stOf r bs).1 = (stOf r (bs.take (r * blk))).1 ∧
      (stOf r bs).2.1 = (stOf r (bs.take (r * blk))).2.1 := by
    intro r hr
    have hres := bsRun_prefix_agree skRun qolRun op gr Bst Jm trivPairs r
      (bs.map fun b => if b then 1 else 0)
      ((bs.take (r * blk)).map fun b => if b then 1 else 0) fun i hi => by
      have hi' : i < r * blk := hi
      have hltN : i < bs.length := by
        have h1 : r * blk ≤ Bst * blk := Nat.mul_le_mul_right blk hr
        rw [hbs_len]; rw [hBst_eq] at hN; omega
      have hltT : i < (bs.take (r * blk)).length := by simp [List.length_take]; omega
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hltN),
        List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hltT),
        List.getElem_map, List.getElem_map, List.getElem_take]
    exact ⟨hres.1, hres.2.1⟩
  refine bs_good_bracket_accepts x op gr xs hdel_eq hB_eq hJm_eq hBst_eq hpc_eq hsD_eq heD_eq
    (fun r => (hst_basic r bs).1) ?_
  intro r hr1 s hs_eq hfl hgap1 hhiJm hoff_r
  have hr1' : r < Bst := hr1
  have hhiJm' : s.1.2.2.1 ≤ Jm := hhiJm
  have hs_st : s = stOf r bs := hs_eq
  set mid := (s.1.2.1 + s.1.2.2.1) / 2
  have hmid_le : mid ≤ Jm := by omega
  let rFin : Fin Bst := ⟨r, hr1'⟩
  have hnot : ¬ badEv rFin bs := fun hc => hgood ⟨rFin, hc⟩
  have hpeq := hpref_bs r (by omega)
  have hfit : r * blk + blk ≤ bs.length := by
    have h1 : (r + 1) * blk ≤ Bst * blk := Nat.mul_le_mul_right blk hr1'
    have h2 : (r + 1) * blk = r * blk + blk := by ring
    rw [hbs_len]; rw [hBst_eq] at hN; omega
  have hnot_ch : ¬ Classical.choose (hMMWU mid 0 blk hmid_le (by dsimp [blk]; omega))
      ((bs.drop (r * blk)).take blk) := by
    intro hc
    apply hnot
    dsimp only [badEv, badPred, rFin]
    have hstP_1 : (stOf r (bs.take (r * blk))).1 = s.1 := by rw [hs_st]; exact hpeq.1.symm
    refine ⟨⟨by rw [hstP_1]; exact hfl, by rw [hstP_1]; exact hgap1, by rw [hstP_1]; exact hoff_r⟩, ?_⟩
    dsimp only [mid] at hc
    convert hc using 2
    rw [hstP_1]
  have hsp := (Classical.choose_spec (hMMWU mid 0 blk hmid_le (by dsimp [blk]; omega))).2
    ((bs.drop (r * blk)).take blk) (by simp [List.length_take]; omega) hnot_ch
  set par : MMWUParams := (outerToMMWUScalars op (sigmaGridNum d mid), gr)
  have hout_eq : (mmwuCheckKeepFn skRun qolRun (r * blk, par, xs)).2 =
      (mmwuCheckKeepFn skRun qolRun (0, par,
        ((bs.drop (r * blk)).take blk).map fun b => if b then 1 else 0)).2 := by
    have hdet := mmwuCheck_slice_det skRun qolRun par (r * blk) xs xs fun _ _ => rfl
    have hpar_blk : par.1.2.1.2.2.2 * (par.1.2.2.2.1 + par.1.2.2.2.2.1) = blk := rfl
    have hmap_eq : (List.range (par.1.2.1.2.2.2 * (par.1.2.2.2.1 + par.1.2.2.2.2.1))).map
        (fun i => xs.getD (r * blk + i) 0) =
        ((bs.drop (r * blk)).take blk).map fun b => if b then 1 else 0 := by
      rw [hpar_blk]
      apply List.ext_getElem (by simp [List.length_take, List.length_drop]; omega)
      intro i ha _
      have hilt : i < blk := by simpa using ha
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
      rw [List.getD_eq_getElem _ _ (by simp [xs]; omega), List.getElem_map]
    rw [hdet, hmap_eq]
  rw [← hout_eq] at hsp
  exact hsp

private theorem emitSketchStream_inputMetric_le {d : DirectedSpectralData} (h : d.Valid)
    {j t : ℕ} (hj : j ≤ sigmaGridJMax d) (ht : t ≤ mmwuRoundCount d.n d.U d.eps)
    (xH dH : List ℕ)
    (hxC : ∀ i, xH.getD i 0 ≤
      solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps) * ((d.n + d.m) * d.U))
    (hdC : ∀ i, dH.getD i 0 ≤
      solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)) :
    let D_h := solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)
    let S := mkMMWUSketchInstance d (sigmaGridNum d j) (sigmaGridDen d) t D_h xH dH
    inputMetric (Formalgo.Code.encode (Value := ℕ) S.sections) ≤
      100 * (mmwuRoundCount d.n d.U d.eps + 1) * (d.n + d.m + 1) + (d.R + 2) ^ 26 + 50 := by
  intro D_h S
  set T := mmwuRoundCount d.n d.U d.eps
  have hraw_eq : emitSketchStream d.n d.m t d.piTotal (sigmaGridNum d j) (sigmaGridDen d)
      (solveEps0Den d.U d.eps) (solveEffKappaNum d) (solveEffKappaDen d) D_h
      (solveDZeta d.U d.eps) (List.ofFn d.piNum) (List.ofFn fun e => (d.tail e).val)
      (List.ofFn fun e => (d.head e).val) xH dH =
      Formalgo.Code.encode (Value := ℕ) S.sections :=
    emitSketchStream_eq d (sigmaGridNum d j) (sigmaGridDen d) t D_h xH dH
  rw [← hraw_eq]
  have hlen_raw : (emitSketchStream d.n d.m t d.piTotal (sigmaGridNum d j) (sigmaGridDen d)
      (solveEps0Den d.U d.eps) (solveEffKappaNum d) (solveEffKappaDen d) D_h
      (solveDZeta d.U d.eps) (List.ofFn d.piNum) (List.ofFn fun e => (d.tail e).val)
      (List.ofFn fun e => (d.head e).val) xH dH).length ≤ 50 * (T + 1) * (d.n + d.m + 1) := by
    unfold emitSketchStream emitSketchHeader emitSketchSegPi emitSketchSegEd
      emitSketchSegX emitSketchSegD
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range]
    have htm : t * d.m ≤ T * (d.n + d.m + 1) := Nat.mul_le_mul ht (by omega)
    have htn : t * d.n ≤ T * (d.n + d.m + 1) := Nat.mul_le_mul ht (by omega)
    have hdist : 50 * (T + 1) * (d.n + d.m + 1) =
        50 * (T * (d.n + d.m + 1)) + 50 * (d.n + d.m + 1) := by ring
    omega
  have hSR : S.R ≤ (d.R + 2) ^ 26 := (mmwuSketchR_le_poly h hj ht hxC hdC).2
  have h50 : 50 * (T + 1) * (d.n + d.m + 1) ≤ 100 * (T + 1) * (d.n + d.m + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  refine inputMetric_listNat_le _ _ (by omega) fun w hmem => ?_
  · unfold emitSketchStream emitSketchHeader emitSketchSegPi emitSketchSegEd
      emitSketchSegX emitSketchSegD at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hmem
    have hSR_def : S.R = 2 + d.n + d.m + t + d.piTotal + sigmaGridNum d j +
        sigmaGridDen d + 1 + solveEps0Den d.U d.eps + solveEffKappaNum d +
        solveEffKappaDen d + 1 + 4 * solveEps0Den d.U d.eps + D_h + D_h +
        solveDZeta d.U d.eps + S.xMaxNum + S.dMaxNum := rfl
    have htm : t * d.m ≤ (T + 1) * (d.n + d.m + 1) := Nat.mul_le_mul (by omega) (by omega)
    have htn : t * d.n ≤ (T + 1) * (d.n + d.m + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h100 : (T + 1) * (d.n + d.m + 1) ≤ 100 * (T + 1) * (d.n + d.m + 1) := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
    rcases hmem with ((((hmem | (rfl | ⟨i, hi, rfl⟩)) | (rfl | ⟨i, hi, rfl⟩)) |
      (rfl | ⟨i, hi, rfl⟩)) | (rfl | ⟨i, hi, rfl⟩))
    · rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · omega
    · split_ifs
      · omega
      · by_cases hlt : i / 2 < d.n
        · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn]
          have : d.piNum ⟨i / 2, hlt⟩ ≤ d.piTotal :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          omega
        · rw [List.getD_eq_default _ _ (by simp; omega)]; omega
    · omega
    · split_ifs
      · omega
      · by_cases hlt : i / 3 < d.m
        · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn]
          have := (d.tail ⟨i / 3, hlt⟩).isLt; omega
        · rw [List.getD_eq_default _ _ (by simp; omega)]; omega
      · by_cases hlt : i / 3 < d.m
        · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn]
          have := (d.head ⟨i / 3, hlt⟩).isLt; omega
        · rw [List.getD_eq_default _ _ (by simp; omega)]; omega
    · omega
    · split_ifs
      · omega
      · have hlt : i / 2 < t * d.m := by omega
        have hm_pos : 0 < d.m := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hlt
        have hdiv : (i / 2) / d.m < t := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
        have hmod : (i / 2) % d.m < d.m := Nat.mod_lt _ hm_pos
        have hle_xm : xH.getD (i / 2) 0 ≤ S.xMaxNum := by
          have hre : (i / 2) / d.m * d.m + (i / 2) % d.m = i / 2 := by
            rw [mul_comm]; exact Nat.div_add_mod _ _
          have := Finset.le_sup (f := fun s0 : Fin t =>
            Finset.univ.sup fun e0 : Fin d.m => S.xNum s0 e0) (Finset.mem_univ ⟨(i / 2) / d.m, hdiv⟩)
          have h2 := Finset.le_sup (f := fun e0 : Fin d.m => S.xNum ⟨(i / 2) / d.m, hdiv⟩ e0)
            (Finset.mem_univ ⟨(i / 2) % d.m, hmod⟩)
          have h3 := h2.trans this
          dsimp only [S, mkMMWUSketchInstance] at h3; rw [hre] at h3; exact h3
        omega
    · omega
    · split_ifs
      · omega
      · have hlt : i / 2 < t * d.n := by omega
        have hn_pos : 0 < d.n := by have := h.n_ge_two; omega
        have hdiv : (i / 2) / d.n < t := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
        have hmod : (i / 2) % d.n < d.n := Nat.mod_lt _ hn_pos
        have hle_dm : dH.getD (i / 2) 0 ≤ S.dMaxNum := by
          have hre : (i / 2) / d.n * d.n + (i / 2) % d.n = i / 2 := by
            rw [mul_comm]; exact Nat.div_add_mod _ _
          have := Finset.le_sup (f := fun s0 : Fin t =>
            Finset.univ.sup fun v0 : Fin d.n => S.dNum s0 v0) (Finset.mem_univ ⟨(i / 2) / d.n, hdiv⟩)
          have h2 := Finset.le_sup (f := fun v0 : Fin d.n => S.dNum ⟨(i / 2) / d.n, hdiv⟩ v0)
            (Finset.mem_univ ⟨(i / 2) % d.n, hmod⟩)
          have h3 := h2.trans this
          dsimp only [S, mkMMWUSketchInstance] at h3; rw [hre] at h3; exact h3
        omega

/-! ## 6. Modular Envelope & Master Helper Lemmas for `spectralSolveCoreRegion` -/

private def envCskP (K : SolveConsts) : ℕ := 200000000000000 * 54 ^ K.d_tSk * K.C_tSk
private def envDarg (K : SolveConsts) : ℕ := max 26 (K.d_tSk + 8)
private def envCarg (K : SolveConsts) : ℕ := 10000000 + envCskP K + 100
private def envCyP (K : SolveConsts) : ℕ := K.C_mSk * (envCarg K) ^ K.d_mSk
private def envDyP (K : SolveConsts) : ℕ := envDarg K * K.d_mSk
private def envCq1 (K : SolveConsts) : ℕ := 1000000000 * K.C_kSk + envCyP K + 4
private def envDq1 (K : SolveConsts) : ℕ := max 3 (envDyP K)
private def envCqR (K : SolveConsts) : ℕ := 100000000 * (envCq1 K) ^ 14
private def envDqR (K : SolveConsts) : ℕ := 14 * envDq1 K
private def envCLq (K : SolveConsts) : ℕ := (envCqR K).log2 + 2 * envDqR K + 4
private def envCk (K : SolveConsts) : ℕ := 905969664 * K.C_kSk + 1
private def envCqSl (K : SolveConsts) : ℕ := K.C_tQ * (envCk K + 1) * 16 * (envCLq K) ^ K.d_tQ
private def envDtape (K : SolveConsts) : ℕ := max (K.d_tSk + 4) (K.d_tQ + 4)
private def envCtape (K : SolveConsts) : ℕ := 30 * 34848 * (envCskP K + envCqSl K + 2)
private def envDcost (K : SolveConsts) (d_cSk d_cQ : ℕ) : ℕ :=
  max (d_cSk + envDtape K + 4) (max (d_cQ + envDtape K + 4) 6)
private def envCskC (K : SolveConsts) (C_cSk d_cSk : ℕ) : ℕ :=
  C_cSk * (200000000000000 + envCskP K + 2) * 54 ^ d_cSk
private def envCqolC (K : SolveConsts) (C_cQ d_cQ : ℕ) : ℕ :=
  C_cQ * ((envCk K + 1) * 16 + envCqSl K + 2) * (envCLq K) ^ d_cQ
private def envCstep (K : SolveConsts) (C_cSk d_cSk C_cQ d_cQ : ℕ) : ℕ :=
  envCskC K C_cSk d_cSk + envCqolC K C_cQ d_cQ + 400000 * envCk K +
    6 * envCskP K + 6 * envCqSl K + 30 * envCLq K + 5000000
private def envCcost (K : SolveConsts) (C_cSk d_cSk C_cQ d_cQ : ℕ) : ℕ :=
  30 * (34848 * (envCstep K C_cSk d_cSk C_cQ d_cQ + 20) + 300) + 4 * envCk K +
    20 * (K.d_tSk + K.d_mSk + K.d_tQ + K.d_mQ) + 40 * envCLq K + 10000
private def envDw (K : SolveConsts) : ℕ := envDqR K * K.d_mQ
private def envCw (K : SolveConsts) : ℕ := K.C_mQ * (envCqR K + 2) ^ K.d_mQ
private def envDmet (K : SolveConsts) : ℕ := max (envDw K + 18) 20
private def envCmet (K : SolveConsts) : ℕ :=
  20000000000000000 * (envCw K + envCk K + 10) * 4 ^ 10 + 10000

private theorem bsOutput_preserves_inv (skRun : List ℕ × List ℕ → Output)
    (qolRun : QOLFlat × List ℕ → QOLOut) (op : OuterParams) (gr : MMWUGraph) (xs : List ℕ)
    (s : BSState) (hinv : BSStateInv op gr xs s) :
    BSStateInv op gr xs (Countdown.output bsRem bsDone (bsStepFn skRun qolRun) s) :=
  bsRun_preserves_inv skRun qolRun op gr xs (bsRem s) s hinv

private theorem spectralSolveCoreFn_toFlat (K : SolveConsts)
    (skRun : List ℕ × List ℕ → Output) (qolRun : QOLFlat × List ℕ → QOLOut)
    (d : DirectedSpectralData) (xs : List ℕ) (op : OuterParams)
    (hop : computeOuterParams K (DirectedSpectralData.toFlat d) d.piTotal = op) :
    let gF : FlatGraph := ((d.n, d.m), (List.ofFn fun e => (d.tail e).val,
      List.ofFn fun e => (d.head e).val))
    let intraSum := sumListFn d.m (sccTopo gF).2.2
    let trivPairs := trivialEmbedPairs d.n d.piTotal (List.ofFn d.piNum)
    let gr : MMWUGraph :=
      ((List.ofFn fun e => (d.tail e).val, List.ofFn fun e => (d.head e).val),
       (List.ofFn d.piNum, List.ofFn d.cVNum, List.ofFn d.cENum))
    let initSt : BSState :=
      ((op.2.1.2.2.1, 0, op.2.1.2.1, 0, 0), ((1, 1), trivPairs), (op, gr, xs))
    let finSt := Countdown.output bsRem bsDone (bsStepFn skRun qolRun) initSt
    spectralSolveCoreFn K skRun qolRun (DirectedSpectralData.toFlat d, xs) =
      if intraSum = 0 then (1, 1, [(0, 0), (1, 0)], trivPairs)
      else if finSt.1.2.2.2.1 = 0 then
        let σHi := sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 finSt.1.2.2.1
        let gNum := (op.2.2.1.2.1 + 11) * σHi
        let gDen := op.2.2.1.2.1 * op.2.2.1.1
        let witK := finSt.2.1.1.1; let witDen := finSt.2.1.1.2; let witPairs := finSt.2.1.2
        let scaled := (List.range witPairs.length).map fun i =>
          let pr := witPairs.getD i (0, 0)
          (gDen * pr.1, gDen * pr.2)
        (1, gDen * witDen, [(gNum * witDen, 0), (witK, 0)], scaled)
      else (0, 1, [], []) := by
  have hpi : sumListFn d.n (List.ofFn d.piNum) = d.piTotal := sumListFn_eq_fin_sum d.piNum
  have htriv : trivialEmbedPairs d.n (sumListFn d.n (List.ofFn d.piNum)) (List.ofFn d.piNum) =
      trivialEmbedPairs d.n d.piTotal (List.ofFn d.piNum) := by rw [hpi]
  have hop' : computeOuterParams K (DirectedSpectralData.toFlat d) (sumListFn d.n (List.ofFn d.piNum)) = op := by
    rw [hpi]; exact hop
  have hstep : spectralSolveCoreFn K skRun qolRun (DirectedSpectralData.toFlat d, xs) =
      spectralSolveCoreBody skRun qolRun xs
        (sumListFn d.m (sccTopo ((d.n, d.m), (List.ofFn fun e => (d.tail e).val,
          List.ofFn fun e => (d.head e).val))).2.2)
        (trivialEmbedPairs d.n d.piTotal (List.ofFn d.piNum)) op
        ((List.ofFn fun e => (d.tail e).val, List.ofFn fun e => (d.head e).val),
         (List.ofFn d.piNum, List.ofFn d.cVNum, List.ofFn d.cENum)) := by
    unfold spectralSolveCoreFn
    have h4 : sumListFn (DirectedSpectralData.toFlat d, xs).1.1.2.1
        (sccTopo (((DirectedSpectralData.toFlat d, xs).1.1.1, (DirectedSpectralData.toFlat d, xs).1.1.2.1),
          (DirectedSpectralData.toFlat d, xs).1.2.1, (DirectedSpectralData.toFlat d, xs).1.2.2.1)).2.2 =
      sumListFn d.m (sccTopo ((d.n, d.m), (List.ofFn fun e => (d.tail e).val,
        List.ofFn fun e => (d.head e).val))).2.2 := rfl
    have h5 : trivialEmbedPairs (DirectedSpectralData.toFlat d, xs).1.1.1
        (sumListFn (DirectedSpectralData.toFlat d, xs).1.1.1 (DirectedSpectralData.toFlat d, xs).1.2.2.2.2.1)
        (DirectedSpectralData.toFlat d, xs).1.2.2.2.2.1 =
      trivialEmbedPairs d.n d.piTotal (List.ofFn d.piNum) := htriv
    have h6 : computeOuterParams K (DirectedSpectralData.toFlat d, xs).1
        (sumListFn (DirectedSpectralData.toFlat d, xs).1.1.1 (DirectedSpectralData.toFlat d, xs).1.2.2.2.2.1) = op := hop'
    have h7 : (((DirectedSpectralData.toFlat d, xs).1.2.1, (DirectedSpectralData.toFlat d, xs).1.2.2.1),
        (DirectedSpectralData.toFlat d, xs).1.2.2.2.2.1, (DirectedSpectralData.toFlat d, xs).1.2.2.2.2.2,
        (DirectedSpectralData.toFlat d, xs).1.2.2.2.1) =
      ((List.ofFn fun e => (d.tail e).val, List.ofFn fun e => (d.head e).val),
       (List.ofFn d.piNum, List.ofFn d.cVNum, List.ofFn d.cENum)) := rfl
    have hprod :
        ((sumListFn (DirectedSpectralData.toFlat d, xs).1.1.2.1
          (sccTopo (((DirectedSpectralData.toFlat d, xs).1.1.1, (DirectedSpectralData.toFlat d, xs).1.1.2.1),
            (DirectedSpectralData.toFlat d, xs).1.2.1, (DirectedSpectralData.toFlat d, xs).1.2.2.1)).2.2,
          trivialEmbedPairs (DirectedSpectralData.toFlat d, xs).1.1.1
            (sumListFn (DirectedSpectralData.toFlat d, xs).1.1.1 (DirectedSpectralData.toFlat d, xs).1.2.2.2.2.1)
            (DirectedSpectralData.toFlat d, xs).1.2.2.2.2.1,
          computeOuterParams K (DirectedSpectralData.toFlat d, xs).1
            (sumListFn (DirectedSpectralData.toFlat d, xs).1.1.1 (DirectedSpectralData.toFlat d, xs).1.2.2.2.2.1),
          (((DirectedSpectralData.toFlat d, xs).1.2.1, (DirectedSpectralData.toFlat d, xs).1.2.2.1),
            (DirectedSpectralData.toFlat d, xs).1.2.2.2.2.1, (DirectedSpectralData.toFlat d, xs).1.2.2.2.2.2,
            (DirectedSpectralData.toFlat d, xs).1.2.2.2.1)) :
            ℕ × List (ℕ × ℕ) × OuterParams × MMWUGraph) =
        (sumListFn d.m (sccTopo ((d.n, d.m), (List.ofFn fun e => (d.tail e).val,
          List.ofFn fun e => (d.head e).val))).2.2,
          trivialEmbedPairs d.n d.piTotal (List.ofFn d.piNum),
          op,
          ((List.ofFn fun e => (d.tail e).val, List.ofFn fun e => (d.head e).val),
           (List.ofFn d.piNum, List.ofFn d.cVNum, List.ofFn d.cENum))) :=
      Prod.ext h4 (Prod.ext h5 (Prod.ext h6 h7))
    exact congrArg (fun z : ℕ × List (ℕ × ℕ) × OuterParams × MMWUGraph =>
      spectralSolveCoreBody skRun qolRun xs z.1 z.2.1 z.2.2.1 z.2.2.2) hprod
  exact hstep

private theorem outerParams_envelopes (K : SolveConsts)
    (hCK : 1 ≤ K.C_tSk ∧ 1 ≤ K.C_mSk ∧ 1 ≤ K.C_kSk ∧ 1 ≤ K.C_tQ ∧ 1 ≤ K.C_mQ)
    {d : DirectedSpectralData} (h : d.Valid) :
    let op := computeOuterParams K (DirectedSpectralData.toFlat d) d.piTotal
    let E := d.U / d.eps + 1
    let L := Nat.clog 2 d.R + 1
    let kCap := op.2.2.2.2.2.1
    let skSl := op.2.2.2.2.2.2.1
    let qolSl := op.2.2.2.2.2.2.2.1
    let witCap := op.2.2.2.2.2.2.2.2
    let T := op.2.2.2.2.1
    let Bst := op.2.1.2.2.1
    let skArg := 200 * (T + 1) * (d.n + d.m + 1) + skSl + 3 * ((d.R + 2) ^ 26) + 100
    let yCap := K.C_mSk * (skArg ^ K.d_mSk)
    let qolRCap := 100000000 * ((d.R + kCap + yCap + 2) ^ 14)
    let trivPairs := trivialEmbedPairs d.n d.piTotal (List.ofFn d.piNum)
    let gr : MMWUGraph :=
      ((List.ofFn fun e => (d.tail e).val, List.ofFn fun e => (d.head e).val),
       (List.ofFn d.piNum, List.ofFn d.cVNum, List.ofFn d.cENum))
    qolRCap ≤ envCqR K * (d.R + 2) ^ envDqR K ∧
    Nat.clog 2 qolRCap + 1 ≤ envCLq K * L ∧
    Nat.sqrt (4 * solveEps0Den d.U d.eps) + 1 ≤ 16 * E ∧
    qolSl ≤ envCqSl K * (d.n + d.m + 1) * E ^ 3 * L ^ (K.d_tQ + 1) ∧
    witCap ≤ envCw K * (d.R + 2) ^ envDw K ∧
    (trivPairs.length = d.n ∧ ∀ p ∈ trivPairs, p.1 ≤ d.piTotal ∧ p.2 ≤ d.piTotal) ∧
    (∀ xs : List ℕ, BSStateInv op gr xs
      ((Bst, 0, op.2.1.2.1, 0, 0), ((1, 1), trivPairs), (op, gr, xs))) ∧
    kCap = K.C_kSk * (solveDZeta d.U d.eps * solveDZeta d.U d.eps) * (54 * L) ∧
    skSl = K.C_tSk * (200000000000000 * (d.n + d.m + 1) * E ^ 5 * (L * L)) * (54 * L) ^ K.d_tSk ∧
    qolSl = K.C_tQ * (kCap * (d.n + d.m) + 1) * (Nat.sqrt (4 * solveEps0Den d.U d.eps) + 1) *
      (Nat.clog 2 qolRCap + 1) ^ K.d_tQ ∧
    witCap = K.C_mQ * ((qolRCap + 2) ^ K.d_mQ) := by
  intro op E L kCap skSl qolSl witCap T Bst skArg yCap qolRCap trivPairs gr
  have hR4 : 4 ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hL1 : 1 ≤ L := by omega
  have hE1 : 1 ≤ E := Nat.succ_pos _
  have hpiSum : sumListFn d.n (List.ofFn d.piNum) = d.piTotal := sumListFn_eq_fin_sum d.piNum
  have hob := outerParams_bounds K hCK h
  dsimp only at hob
  obtain ⟨hop1, _, _, _, _, _, hT_le, hkC_le, hskSl_le, _⟩ := hob
  have hqolRCap_le : qolRCap ≤ envCqR K * (d.R + 2) ^ envDqR K := by
    set R' := d.R + 2
    have hR'1 : 1 ≤ R' := by dsimp [R']; omega
    have hE' : E ≤ R' := by
      have : d.U / d.eps ≤ d.U := Nat.div_le_self _ _
      dsimp [E, R']; unfold DirectedSpectralData.R; omega
    have hL' : L ≤ R' := by
      have : Nat.clog 2 d.R ≤ d.R := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
      dsimp only [L, R']; omega
    have hnm' : d.n + d.m + 1 ≤ R' := by dsimp [R']; unfold DirectedSpectralData.R; omega
    have hT' : T ≤ 34848 * R' ^ 3 :=
      hT_le.trans (by
        calc 34848 * E ^ 2 * L ≤ 34848 * R' ^ 2 * R' :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE' 2)) hL'
          _ = 34848 * R' ^ 3 := by ring)
    have hkC' : kCap ≤ (905969664 * K.C_kSk) * R' ^ 3 :=
      hkC_le.trans (by
        calc _ ≤ (905969664 * K.C_kSk) * R' ^ 2 * R' :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE' 2)) hL'
          _ = (905969664 * K.C_kSk) * R' ^ 3 := by ring)
    have hskS' : skSl ≤ envCskP K * R' ^ (K.d_tSk + 8) :=
      hskSl_le.trans (by
        calc envCskP K * (d.n + d.m + 1) * E ^ 5 * L ^ (K.d_tSk + 2)
            ≤ envCskP K * R' * R' ^ 5 * R' ^ (K.d_tSk + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hnm') (Nat.pow_le_pow_left hE' 5))
                (Nat.pow_le_pow_left hL' _)
          _ = envCskP K * R' ^ (K.d_tSk + 8) := by rw [pow_add]; ring)
    have harg_le : skArg ≤ envCarg K * R' ^ envDarg K := by
      have hT1 : T + 1 ≤ 35000 * R' ^ 3 := by have : 1 ≤ R' ^ 3 := Nat.one_le_pow 3 _ hR'1; omega
      have h1 : 200 * (T + 1) * (d.n + d.m + 1) ≤ 7000000 * R' ^ envDarg K := by
        calc 200 * (T + 1) * (d.n + d.m + 1) ≤ 200 * (35000 * R' ^ 3) * R' :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 200 hT1) hnm'
          _ = 7000000 * R' ^ 4 := by ring
          _ ≤ 7000000 * R' ^ envDarg K :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR'1 (le_trans (by decide) (le_max_left 26 _)))
      have h2 : skSl ≤ envCskP K * R' ^ envDarg K :=
        hskS'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR'1 (le_max_right 26 _)))
      have h3 : 3 * R' ^ 26 ≤ 3 * R' ^ envDarg K :=
        Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hR'1 (le_max_left 26 _))
      have h4 : 100 ≤ 100 * R' ^ envDarg K := Nat.le_mul_of_pos_right 100 (Nat.one_le_pow _ _ hR'1)
      have hdist : envCarg K * R' ^ envDarg K =
          10000000 * R' ^ envDarg K + envCskP K * R' ^ envDarg K + 100 * R' ^ envDarg K := by
        unfold envCarg; ring
      change 200 * (T + 1) * (d.n + d.m + 1) + skSl + 3 * R' ^ 26 + 100 ≤ _; omega
    have hyC' : yCap ≤ envCyP K * R' ^ envDyP K := by
      calc K.C_mSk * skArg ^ K.d_mSk ≤ K.C_mSk * (envCarg K * R' ^ envDarg K) ^ K.d_mSk :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg_le _)
        _ = envCyP K * R' ^ envDyP K := by rw [Nat.mul_pow, ← pow_mul]; unfold envCyP envDyP; ring
    have hbase : d.R + kCap + yCap + 2 ≤ envCq1 K * R' ^ envDq1 K := by
      have h1 : d.R + 2 ≤ R' ^ envDq1 K := by
        unfold envDq1
        simpa only [pow_one] using Nat.pow_le_pow_right hR'1
          (le_trans (by decide : 1 ≤ 3) (le_max_left 3 (envDyP K)))
      have h2 : kCap ≤ (905969664 * K.C_kSk) * R' ^ envDq1 K :=
        hkC'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR'1 (le_max_left 3 (envDyP K))))
      have h3 : yCap ≤ envCyP K * R' ^ envDq1 K :=
        hyC'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR'1 (le_max_right 3 (envDyP K))))
      have hdist : envCq1 K * R' ^ envDq1 K =
          1000000000 * K.C_kSk * R' ^ envDq1 K + envCyP K * R' ^ envDq1 K + 4 * R' ^ envDq1 K := by
        unfold envCq1; ring
      have hk1 : 905969664 * K.C_kSk * R' ^ envDq1 K ≤ 1000000000 * K.C_kSk * R' ^ envDq1 K :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      omega
    calc 100000000 * (d.R + kCap + yCap + 2) ^ 14
        ≤ 100000000 * (envCq1 K * R' ^ envDq1 K) ^ 14 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase 14)
      _ = envCqR K * R' ^ envDqR K := by
          rw [Nat.mul_pow, ← pow_mul, mul_comm (envDq1 K) 14]; unfold envCqR envDqR; ring
  have hLq_le : Nat.clog 2 qolRCap + 1 ≤ envCLq K * L := by
    have hcl := clog_le_of_mul_pow (C := envCqR K) (d := envDqR K) (R := d.R + 2) qolRCap hqolRCap_le
    have hR2_cl : Nat.clog 2 (d.R + 2) ≤ 2 * L := by
      have h1 : d.R + 2 ≤ 2 ^ (Nat.clog 2 d.R + 1) := by
        have h2 := Nat.le_pow_clog (by decide : 1 < 2) d.R; rw [pow_succ]; omega
      have := Nat.clog_le_of_le_pow h1; dsimp only [L]; omega
    have h1 : (envCqR K).log2 + 1 ≤ ((envCqR K).log2 + 1) * L := Nat.le_mul_of_pos_right _ hL1
    have h2 : envDqR K * Nat.clog 2 (d.R + 2) ≤ 2 * envDqR K * L := by
      calc envDqR K * Nat.clog 2 (d.R + 2) ≤ envDqR K * (2 * L) := Nat.mul_le_mul_left _ hR2_cl
        _ = 2 * envDqR K * L := by ring
    have hdist : envCLq K * L = ((envCqR K).log2 + 1) * L + 2 * envDqR K * L + 3 * L := by
      unfold envCLq; ring
    omega
  have hsqrt_e0 : Nat.sqrt (4 * solveEps0Den d.U d.eps) + 1 ≤ 16 * E := by
    have h1 : 4 * solveEps0Den d.U d.eps ≤ (12 * E) * (12 * E) := by
      have h2 := solveEps0Den_le h
      have hE2 : E ≤ E * E := Nat.le_mul_self E
      calc 4 * solveEps0Den d.U d.eps ≤ 4 * (32 * E) := Nat.mul_le_mul_left 4 h2
        _ = 128 * E := by ring
        _ ≤ 144 * (E * E) := Nat.mul_le_mul (by decide) hE2
        _ = (12 * E) * (12 * E) := by ring
    have hsq : Nat.sqrt (4 * solveEps0Den d.U d.eps) ≤ 12 * E :=
      (Nat.sqrt_le_sqrt h1).trans (Nat.sqrt_eq (12 * E)).le
    omega
  have hqolSl_le : qolSl ≤ envCqSl K * (d.n + d.m + 1) * E ^ 3 * L ^ (K.d_tQ + 1) := by
    have hkm : kCap * (d.n + d.m) + 1 ≤ (envCk K + 1) * (d.n + d.m + 1) * E ^ 2 * L := by
      have h1 : kCap ≤ envCk K * E ^ 2 * L := hkC_le.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold envCk; omega)))
      have h2 : kCap * (d.n + d.m) ≤ envCk K * (d.n + d.m + 1) * E ^ 2 * L := by
        calc kCap * (d.n + d.m) ≤ (envCk K * E ^ 2 * L) * (d.n + d.m + 1) :=
              Nat.mul_le_mul h1 (by omega)
          _ = envCk K * (d.n + d.m + 1) * E ^ 2 * L := by ring
      have h3 : 1 ≤ (d.n + d.m + 1) * E ^ 2 * L :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hE1)) hL1
      have hdist : (envCk K + 1) * (d.n + d.m + 1) * E ^ 2 * L =
          envCk K * (d.n + d.m + 1) * E ^ 2 * L + (d.n + d.m + 1) * E ^ 2 * L := by ring
      omega
    have hLp : (Nat.clog 2 qolRCap + 1) ^ K.d_tQ ≤ (envCLq K) ^ K.d_tQ * L ^ K.d_tQ := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hLq_le _
    change K.C_tQ * (kCap * (d.n + d.m) + 1) * (Nat.sqrt (4 * solveEps0Den d.U d.eps) + 1) *
        (Nat.clog 2 qolRCap + 1) ^ K.d_tQ ≤ _
    calc _ ≤ K.C_tQ * ((envCk K + 1) * (d.n + d.m + 1) * E ^ 2 * L) * (16 * E) *
            ((envCLq K) ^ K.d_tQ * L ^ K.d_tQ) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hkm) hsqrt_e0) hLp
      _ = envCqSl K * (d.n + d.m + 1) * E ^ 3 * L ^ (K.d_tQ + 1) := by
          unfold envCqSl; rw [pow_succ]; ring
  have hwitCap_le : witCap ≤ envCw K * (d.R + 2) ^ envDw K := by
    have h1 : qolRCap + 2 ≤ (envCqR K + 2) * (d.R + 2) ^ envDqR K := by
      have hpos : 1 ≤ (d.R + 2) ^ envDqR K := Nat.one_le_pow _ _ (by omega)
      have hdist : (envCqR K + 2) * (d.R + 2) ^ envDqR K =
          envCqR K * (d.R + 2) ^ envDqR K + 2 * (d.R + 2) ^ envDqR K := by ring
      omega
    change K.C_mQ * (qolRCap + 2) ^ K.d_mQ ≤ _
    calc K.C_mQ * (qolRCap + 2) ^ K.d_mQ
        ≤ K.C_mQ * ((envCqR K + 2) * (d.R + 2) ^ envDqR K) ^ K.d_mQ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = envCw K * (d.R + 2) ^ envDw K := by rw [Nat.mul_pow, ← pow_mul]; unfold envCw envDw; ring
  have htriv_b : trivPairs.length = d.n ∧ ∀ p ∈ trivPairs, p.1 ≤ d.piTotal ∧ p.2 ≤ d.piTotal := by
    refine trivialEmbedPairs_len_and_entries d.n d.piTotal (List.ofFn d.piNum) (fun v hv => ?_) (fun k hk => ?_)
    · rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_ofFn]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨v, hv⟩ : Fin d.n))
    · have h1 : (List.range k).foldl (fun acc v => acc + (List.ofFn d.piNum).getD v 0) 0 ≤
          sumListFn d.n (List.ofFn d.piNum) := by
        unfold sumListFn
        have hmono : ∀ a b, a ≤ b →
            (List.range a).foldl (fun acc v => acc + (List.ofFn d.piNum).getD v 0) 0 ≤
            (List.range b).foldl (fun acc v => acc + (List.ofFn d.piNum).getD v 0) 0 := by
          intro a b hab; induction hab with
          | refl => exact le_rfl
          | step _ ih =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; omega
        exact hmono k d.n hk
      rwa [hpiSum] at h1
  have hop_n : op.1.1 = d.n := congrArg Prod.fst hop1
  have hop_pi : op.1.2.2.2.2.2.1 = d.piTotal := congrArg (fun z => z.2.2.2.2.2.1) hop1
  have hbs_init_inv : ∀ xs : List ℕ, BSStateInv op gr xs
      ((Bst, 0, op.2.1.2.1, 0, 0), ((1, 1), trivPairs), (op, gr, xs)) := fun xs =>
    ⟨rfl, Nat.zero_le _, le_rfl, Or.inl rfl, le_rfl, le_max_left _ _, Nat.one_pos, le_max_left _ _,
      by dsimp only; rw [hop_n, Nat.mul_one]; exact htriv_b.1, fun p hp =>
        ⟨(htriv_b.2 p hp).1.trans (by rw [hop_pi]; exact le_max_left _ _),
         (htriv_b.2 p hp).2.trans (by rw [hop_pi]; exact le_max_left _ _)⟩⟩
  exact ⟨hqolRCap_le, hLq_le, hsqrt_e0, hqolSl_le, hwitCap_le, htriv_b, hbs_init_inv,
    rfl, rfl, rfl, rfl⟩

private theorem mmwuStep_cost_bound
    (K : SolveConsts)
    (hCK : 1 ≤ K.C_tSk ∧ 1 ≤ K.C_mSk ∧ 1 ≤ K.C_kSk ∧ 1 ≤ K.C_tQ ∧ 1 ≤ K.C_mQ)
    {skRun : List ℕ × List ℕ → Output} (skReg : VerifiedRegion skRun)
    {qolRun : QOLFlat × List ℕ → QOLOut} (qolReg : VerifiedRegion qolRun)
    (C_cSk0 d_cSk C_mSk0 C_cQ0 d_cQ : ℕ)
    (hCmSk : C_mSk0 ≤ K.C_mSk)
    (hSk_cost_all : ∀ (S : SketchInput) (xs : List ℕ),
      skReg.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode S), xs) ≤
        C_cSk0 * (PublicInput.size S + xs.length + 1) * (logScale S) ^ d_cSk)
    (hSk_met_all : ∀ (S : SketchInput) (xs : List ℕ),
      inputMetric (skRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode S), xs)) ≤
        C_mSk0 * (inputMetric (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode S)) +
          inputMetric xs + PublicInput.R S + 2) ^ K.d_mSk)
    (hQol_cost_all : ∀ (I : QOLQuery) (hI : I.Valid) (xs : List ℕ),
      qolReg.plan.cost (I.toFlat, xs) ≤
        C_cQ0 * ((I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) + xs.length + 1) *
          (Nat.clog 2 I.R + 1) ^ d_cQ)
    (x : SpectralSolveInput) (xs : List ℕ) (op : OuterParams)
    (hop_eq : computeOuterParams K (DirectedSpectralData.toFlat x.1) x.1.piTotal = op)
    (mid off0 : ℕ) (hmid_le : mid ≤ sigmaGridJMax x.1) :
    let d := x.1
    let L := logScale x
    let E := d.U / d.eps + 1
    let C_step := envCstep K (max 1 C_cSk0) d_cSk (max 1 C_cQ0) d_cQ
    let d_cost := envDcost K d_cSk d_cQ
    let gr : MMWUGraph :=
      ((List.ofFn fun e => (d.tail e).val, List.ofFn fun e => (d.head e).val),
       (List.ofFn d.piNum, List.ofFn d.cVNum, List.ofFn d.cENum))
    let par : MMWUParams := (outerToMMWUScalars op (sigmaGridNum d mid), gr)
    ∀ st : MMWUState, MMWUHistInv par.1 par xs off0 st →
      1 ≤ st.1.1 → st.1.2.2.1 = 0 →
      (mmwuStepRegion skReg qolReg).plan.cost st ≤
        C_step * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) := by
  intro d L E C_step d_cost gr par st hst hrem1 hst0
  have h : d.Valid := x.2
  set C_cSk := max 1 C_cSk0
  set C_cQ := max 1 C_cQ0
  set C_skP := envCskP K
  set C_Lq := envCLq K
  set C_k := envCk K
  set C_qSl := envCqSl K
  set C_skC := envCskC K C_cSk d_cSk
  set C_qolC := envCqolC K C_cQ d_cQ
  have hL1 : 1 ≤ L := by unfold L logScale; omega
  have hE1 : 1 ≤ E := Nat.succ_pos _
  have hob := outerParams_bounds K hCK h
  dsimp only at hob; rw [hop_eq] at hob
  obtain ⟨hop1, _, hop3, hop4, hT_eq, _, hT_le, hkC_le, hskSl_le, _⟩ := hob
  have henv := outerParams_envelopes K hCK h
  dsimp only at henv; rw [hop_eq] at henv
  obtain ⟨_, hLq_le, hsqrt_e0, hqolSl_le, _, _, _, _, _, _, _⟩ := henv
  set kCap := op.2.2.2.2.2.1
  set skSl := op.2.2.2.2.2.2.1
  set qolSl := op.2.2.2.2.2.2.2.1
  set T := op.2.2.2.2.1
  set skArg := 200 * (T + 1) * (d.n + d.m + 1) + skSl + 3 * ((d.R + 2) ^ 26) + 100
  set yCap := K.C_mSk * (skArg ^ K.d_mSk)
  set qolRCap := 100000000 * ((d.R + kCap + yCap + 2) ^ 14)
  have hpar_n : par.1.1.1.1 = d.n := congrArg Prod.fst hop1
  have hpar_m : par.1.1.1.2.1 = d.m := congrArg (fun z => z.2.1) hop1
  have hpar_U : par.1.1.1.2.2.1 = d.U := congrArg (fun z => z.2.2.1) hop1
  have hpar_pi : par.1.1.1.2.2.2 = d.piTotal := congrArg (fun z => z.2.2.2.2.2.1) hop1
  have hpar_sD : par.1.1.2.2.1 = sigmaGridDen d := congrArg Prod.fst hop3
  have hpar_eD : par.1.1.2.2.2.1 = solveEps0Den d.U d.eps := congrArg (fun z => z.2.1) hop3
  have hpar_dZ : par.1.1.2.2.2.2 = solveDZeta d.U d.eps := congrArg (fun z => z.2.2.1) hop3
  have hpar_kN : par.1.2.1.1 = solveEffKappaNum d := congrArg (fun z => z.2.2.2.1) hop3
  have hpar_kD : par.1.2.1.2.1 = solveEffKappaDen d := congrArg (fun z => z.2.2.2.2) hop3
  have hpar_Dh : par.1.2.1.2.2.1 =
      solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps) := hop4
  have hpar_T : par.1.2.1.2.2.2 = T := rfl
  have hpar_st : st.2.2.2.1 = par := congrArg Prod.fst hst.1
  have hxs_st : st.2.2.2.2 = xs := congrArg Prod.snd hst.1
  have ht_le : st.1.2.1 ≤ T := by have := hst.2.1; rw [hpar_T] at this; omega
  have ht_le' : st.1.2.1 ≤ mmwuRoundCount d.n d.U d.eps := by rw [← hT_eq]; exact ht_le
  have hxC : ∀ i, st.2.2.1.1.getD i 0 ≤
      solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps) *
        ((d.n + d.m) * d.U) := by
    intro i; have := hst.2.2.2.2.2.1 i; rwa [hpar_Dh, hpar_n, hpar_m, hpar_U] at this
  have hdC : ∀ i, st.2.2.1.2.getD i 0 ≤
      solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps) := by
    intro i; have := hst.2.2.2.2.2.2.1 i; rwa [hpar_Dh] at this
  set D_h := solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)
  set S := mkMMWUSketchInstance d (sigmaGridNum d mid) (sigmaGridDen d) st.1.2.1 D_h
    st.2.2.1.1 st.2.2.1.2
  have hσN_pos : 1 ≤ sigmaGridNum d mid := by
    unfold sigmaGridNum
    exact Nat.mul_pos (Nat.mul_pos h.delta_pos (Nat.one_le_pow _ 2 (by decide)))
      (by have := sigmaGridB_pos d; omega)
  have hS : S.Valid := mkMMWUSketchInstance_valid h hσN_pos (sigmaGridDen_pos h)
    (solveDHist_pos h) st.2.2.1.1 st.2.2.1.2
  have hraw_eq : (emitSketchKeepFn ((par.1, st.1.2.1), (par.2, st.2.2.1.1, st.2.2.1.2))).2 =
      Formalgo.Code.encode (Value := ℕ) S.sections := by
    unfold emitSketchKeepFn; dsimp only
    rw [hpar_n, hpar_m, hpar_pi, hpar_sD, hpar_eD, hpar_kN, hpar_kD, hpar_Dh, hpar_dZ]
    exact emitSketchStream_eq d (sigmaGridNum d mid) (sigmaGridDen d) st.1.2.1 D_h st.2.2.1.1 st.2.2.1.2
  have hSk_cost : skReg.plan.cost
      ((emitSketchKeepFn ((par.1, st.1.2.1), (par.2, st.2.2.1.1, st.2.2.1.2))).2,
       mmwuSliceBitsFn ((st.1.2.2.2, skSl), xs)) ≤
      C_skC * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cSk + K.d_tSk + 2) := by
    rw [hraw_eq]
    have h1 := hSk_cost_all ⟨S, hS⟩ (mmwuSliceBitsFn ((st.1.2.2.2, skSl), xs))
    have hsz := mmwuSketchSize_le h hσN_pos (sigmaGridDen_pos h) (solveDHist_pos h) ht_le'
      st.2.2.1.1 st.2.2.1.2
    have hlg := mmwuSketchLog_le h hmid_le ht_le' hxC hdC
    have hsl_len : (mmwuSliceBitsFn ((st.1.2.2.2, skSl), xs)).length = skSl := by
      simp [mmwuSliceBitsFn]
    rw [hsl_len] at h1
    have hsum_s : PublicInput.size (⟨S, hS⟩ : SketchInput) + skSl + 1 ≤
        (200000000000000 + C_skP + 2) * (d.n + d.m + 1) * E ^ 5 * L ^ (K.d_tSk + 2) := by
      have hL2 : L ^ 2 ≤ L ^ (K.d_tSk + 2) := Nat.pow_le_pow_right hL1 (by omega)
      have hs1 : PublicInput.size (⟨S, hS⟩ : SketchInput) ≤
          200000000000000 * (d.n + d.m + 1) * E ^ 5 * L ^ (K.d_tSk + 2) :=
        hsz.trans (Nat.mul_le_mul_left _ hL2)
      have hpos : 1 ≤ (d.n + d.m + 1) * E ^ 5 * L ^ (K.d_tSk + 2) :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hE1)) (Nat.one_le_pow _ _ hL1)
      have hdist : (200000000000000 + C_skP + 2) * (d.n + d.m + 1) * E ^ 5 * L ^ (K.d_tSk + 2) =
          200000000000000 * (d.n + d.m + 1) * E ^ 5 * L ^ (K.d_tSk + 2) +
          C_skP * (d.n + d.m + 1) * E ^ 5 * L ^ (K.d_tSk + 2) +
          2 * ((d.n + d.m + 1) * E ^ 5 * L ^ (K.d_tSk + 2)) := by ring
      have hskSl_le' : skSl ≤ C_skP * (d.n + d.m + 1) * E ^ 5 * L ^ (K.d_tSk + 2) := hskSl_le
      omega
    have hlg_p : (logScale (⟨S, hS⟩ : SketchInput)) ^ d_cSk ≤ 54 ^ d_cSk * L ^ d_cSk := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlg _
    calc skReg.plan.cost _ ≤ C_cSk0 * (PublicInput.size (⟨S, hS⟩ : SketchInput) + skSl + 1) *
            (logScale (⟨S, hS⟩ : SketchInput)) ^ d_cSk := h1
      _ ≤ C_cSk * ((200000000000000 + C_skP + 2) * (d.n + d.m + 1) * E ^ 5 * L ^ (K.d_tSk + 2)) *
            (54 ^ d_cSk * L ^ d_cSk) :=
          Nat.mul_le_mul (Nat.mul_le_mul (le_max_right _ _) hsum_s) hlg_p
      _ = C_skC * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cSk + K.d_tSk + 2) := by
          dsimp only [C_skC, envCskC, C_skP]; rw [pow_add, pow_add]; ring
  have hySk_entry :
      let ySk := skRun ((emitSketchKeepFn ((par.1, st.1.2.1), (par.2, st.2.2.1.1, st.2.2.1.2))).2,
        mmwuSliceBitsFn ((st.1.2.2.2, skSl), xs))
      ∀ idx, (ySk.2.2.2.getD idx (0, 0)).1 ≤ yCap ∧ (ySk.2.2.2.getD idx (0, 0)).2 ≤ yCap := by
    intro ySk
    have hmet := hSk_met_all ⟨S, hS⟩ (mmwuSliceBitsFn ((st.1.2.2.2, skSl), xs))
    have hraw_met : inputMetric (Formalgo.Code.encode (Value := ℕ) S.sections) ≤
        100 * (mmwuRoundCount d.n d.U d.eps + 1) * (d.n + d.m + 1) + (d.R + 2) ^ 26 + 50 :=
      emitSketchStream_inputMetric_le h hmid_le ht_le' st.2.2.1.1 st.2.2.1.2 hxC hdC
    have hsl_met : inputMetric (mmwuSliceBitsFn ((st.1.2.2.2, skSl), xs)) ≤ skSl + 2 := by
      refine inputMetric_listNat_le _ _ (by simp [mmwuSliceBitsFn]) fun w hm => ?_
      simp only [mmwuSliceBitsFn, List.mem_map, List.mem_range] at hm
      obtain ⟨_, _, rfl⟩ := hm; split_ifs <;> omega
    have hSR : S.R ≤ (d.R + 2) ^ 26 := (mmwuSketchR_le_poly h hmid_le ht_le' hxC hdC).2
    have harg_s : inputMetric (Formalgo.Code.encode (Value := ℕ) S.sections) +
        inputMetric (mmwuSliceBitsFn ((st.1.2.2.2, skSl), xs)) +
        PublicInput.R (⟨S, hS⟩ : SketchInput) + 2 ≤ skArg := by
      dsimp only [skArg]; change _ + _ + S.R + 2 ≤ _; rw [hT_eq]
      have h200 : 100 * (mmwuRoundCount d.n d.U d.eps + 1) * (d.n + d.m + 1) ≤
          200 * (mmwuRoundCount d.n d.U d.eps + 1) * (d.n + d.m + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      omega
    have hy_met_le : inputMetric ySk ≤ yCap := by
      dsimp only [ySk]; rw [hraw_eq]
      exact hmet.trans (Nat.mul_le_mul hCmSk (Nat.pow_le_pow_left harg_s _))
    intro idx
    exact ⟨(output_entries_le_inputMetric ySk idx).1.trans hy_met_le,
           (output_entries_le_inputMetric ySk idx).2.trans hy_met_le⟩
  have hQol_cost :
      let ySk := skRun ((emitSketchKeepFn ((par.1, st.1.2.1), (par.2, st.2.2.1.1, st.2.2.1.2))).2,
        mmwuSliceBitsFn ((st.1.2.2.2, skSl), xs))
      let qRes := (sketchOutToQolKeepFn (par, ySk)).2
      qRes.1 = 1 →
        qolReg.plan.cost (qRes.2.2, mmwuSliceBitsFn ((st.1.2.2.2 + skSl, qolSl), xs)) ≤
          C_qolC * (d.n + d.m + 1) * E ^ 3 * L ^ (d_cQ + K.d_tQ + 1) := by
    intro ySk qRes hq1
    dsimp only [qRes] at hq1 ⊢
    unfold sketchOutToQolKeepFn at hq1; dsimp only at hq1
    split_ifs at hq1 with hgk hsPos
    · set k := (ySk.2.2.1.getD 0 (0, 0)).1
      set I := recenterNormQolQuery d (sigmaGridNum d mid) (sigmaGridDen d) k ySk.2.2.2
      have hsPos' : 0 < skNormSqInt d.n k d.piTotal (List.ofFn d.piNum)
          ((List.range k).map (skMeanPos d.n k (List.ofFn d.piNum) ySk.2.2.2))
          ((List.range k).map (skMeanNeg d.n k (List.ofFn d.piNum) ySk.2.2.2)) ySk.2.2.2 := by
        rw [hpar_n, hpar_pi] at hsPos
        rwa [normAcc_of_meanAcc_eq_skNormSqInt d.n k d.piTotal hgk.2.1 (List.ofFn d.piNum) ySk.2.2.2] at hsPos
      have hI : I.Valid := recenterNormQolQuery_valid h hσN_pos (sigmaGridDen_pos h)
        hgk.2.1 ySk.2.2.2 hsPos'
      have hqRes_eq : (sketchOutToQolKeepFn (par, ySk)).2.2.2 = I.toFlat := by
        have h1 := sketchOutToQolKeepFn_eq d par.1 ySk hpar_n hpar_m hpar_U hpar_pi hpar_eD hpar_kN hpar_kD hgk
        dsimp only at h1
        have h2 : (sketchOutToQolKeepFn (par, ySk)).2 = (1, k, I.toFlat) := by
          change (sketchOutToQolKeepFn ((par.1, gr), ySk)).2 = _
          rw [h1, if_pos hsPos']; dsimp only; rw [hpar_sD]; rfl
        exact congrArg (fun z => z.2.2) h2
      rw [hqRes_eq]
      have hq := hQol_cost_all I hI (mmwuSliceBitsFn ((st.1.2.2.2 + skSl, qolSl), xs))
      have hqlen : (mmwuSliceBitsFn ((st.1.2.2.2 + skSl, qolSl), xs)).length = qolSl := by
        simp [mmwuSliceBitsFn]
      rw [hqlen] at hq
      have hIR := (recenterNormQolQuery_R_le h hmid_le hgk.2.1 ySk.2.2.2 hySk_entry).2
      have hk_cap : k ≤ kCap := hgk.2.2
      have hIR_cap : I.R ≤ qolRCap :=
        hIR.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 14))
      have hIlog : Nat.clog 2 I.R + 1 ≤ C_Lq * L :=
        (Nat.add_le_add_right (Nat.clog_mono_right 2 hIR_cap) 1).trans hLq_le
      have hIkm : (I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) + qolSl + 1 ≤
          ((C_k + 1) * 16 + C_qSl + 2) * (d.n + d.m + 1) * E ^ 3 * L ^ (K.d_tQ + 1) := by
        have hk_le : I.k ≤ C_k * E ^ 2 * L :=
          hk_cap.trans (hkC_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_k]; unfold envCk; omega))))
        have h1 : I.k * (I.n + I.m) + 1 ≤ (C_k + 1) * (d.n + d.m + 1) * E ^ 2 * L := by
          have h1a : I.k * (I.n + I.m) ≤ C_k * (d.n + d.m + 1) * E ^ 2 * L := by
            calc I.k * (I.n + I.m) = I.k * (d.n + d.m) := rfl
              _ ≤ (C_k * E ^ 2 * L) * (d.n + d.m + 1) := Nat.mul_le_mul hk_le (by omega)
              _ = C_k * (d.n + d.m + 1) * E ^ 2 * L := by ring
          have h1b : 1 ≤ (d.n + d.m + 1) * E ^ 2 * L :=
            Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hE1)) hL1
          have hdist : (C_k + 1) * (d.n + d.m + 1) * E ^ 2 * L =
              C_k * (d.n + d.m + 1) * E ^ 2 * L + (d.n + d.m + 1) * E ^ 2 * L := by ring
          omega
        have h2 : (I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) ≤
            (C_k + 1) * 16 * (d.n + d.m + 1) * E ^ 3 * L ^ (K.d_tQ + 1) := by
          have hL1p : L ≤ L ^ (K.d_tQ + 1) := by
            simpa only [pow_one] using Nat.pow_le_pow_right hL1 (Nat.succ_pos _)
          calc _ ≤ ((C_k + 1) * (d.n + d.m + 1) * E ^ 2 * L) * (16 * E) :=
                Nat.mul_le_mul h1 hsqrt_e0
            _ = (C_k + 1) * 16 * (d.n + d.m + 1) * E ^ 3 * L := by ring
            _ ≤ (C_k + 1) * 16 * (d.n + d.m + 1) * E ^ 3 * L ^ (K.d_tQ + 1) :=
                Nat.mul_le_mul_left _ hL1p
        have hpos : 1 ≤ (d.n + d.m + 1) * E ^ 3 * L ^ (K.d_tQ + 1) :=
          Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hE1)) (Nat.one_le_pow _ _ hL1)
        have hdist : ((C_k + 1) * 16 + C_qSl + 2) * (d.n + d.m + 1) * E ^ 3 * L ^ (K.d_tQ + 1) =
            (C_k + 1) * 16 * (d.n + d.m + 1) * E ^ 3 * L ^ (K.d_tQ + 1) +
            C_qSl * (d.n + d.m + 1) * E ^ 3 * L ^ (K.d_tQ + 1) +
            2 * ((d.n + d.m + 1) * E ^ 3 * L ^ (K.d_tQ + 1)) := by ring
        have hqolSl_le' : qolSl ≤ C_qSl * (d.n + d.m + 1) * E ^ 3 * L ^ (K.d_tQ + 1) := hqolSl_le
        omega
      have hLp : (Nat.clog 2 I.R + 1) ^ d_cQ ≤ C_Lq ^ d_cQ * L ^ d_cQ := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hIlog _
      calc qolReg.plan.cost _ ≤ C_cQ0 * ((I.k * (I.n + I.m) + 1) *
              (Nat.sqrt (4 * I.ε₀Den) + 1) + qolSl + 1) * (Nat.clog 2 I.R + 1) ^ d_cQ := hq
        _ ≤ C_cQ * (((C_k + 1) * 16 + C_qSl + 2) * (d.n + d.m + 1) * E ^ 3 * L ^ (K.d_tQ + 1)) *
              (C_Lq ^ d_cQ * L ^ d_cQ) :=
            Nat.mul_le_mul (Nat.mul_le_mul (le_max_right _ _) hIkm) hLp
        _ = C_qolC * (d.n + d.m + 1) * E ^ 3 * L ^ (d_cQ + K.d_tQ + 1) := by
            dsimp only [C_qolC, envCqolC, C_k, C_qSl, C_Lq]; rw [pow_add, pow_add]; ring
  have hst_bound := mmwuStepRegion_cost_le skReg qolReg st
    (C_skC * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cSk + K.d_tSk + 2))
    (C_qolC * (d.n + d.m + 1) * E ^ 3 * L ^ (d_cQ + K.d_tQ + 1))
    (2 * C_Lq * L + 2)
    hst0
    (by dsimp only; rw [hpar_st, hxs_st]; exact hSk_cost)
    (by dsimp only; rw [hpar_st, hxs_st]; exact hQol_cost)
    (by
      dsimp only; rw [hpar_st, hxs_st]; intro hgk
      set ySk := skRun ((emitSketchKeepFn ((par.1, st.1.2.1), (par.2, st.2.2.1.1, st.2.2.1.2))).2,
        mmwuSliceBitsFn ((st.1.2.2.2, par.1.2.2.2.1), xs))
      set k := (ySk.2.2.1.getD 0 (0, 0)).1
      rw [hpar_n, hpar_eD, hpar_pi]
      have hsEq := normAcc_of_meanAcc_eq_skNormSqInt d.n k d.piTotal hgk.2.1 (List.ofFn d.piNum) ySk.2.2.2
      dsimp only at hsEq ⊢
      set I := recenterNormQolQuery d (sigmaGridNum d mid) (sigmaGridDen d) k ySk.2.2.2
      have hIR := (recenterNormQolQuery_R_le h hmid_le hgk.2.1 ySk.2.2.2 hySk_entry).2
      have hk_cap : k ≤ kCap := hgk.2.2
      have hIR_cap : I.R ≤ qolRCap :=
        hIR.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 14))
      have hDf_le_R : I.D_f ≤ qolRCap := by
        have h1 : I.D_f ≤ I.R := by
          unfold QOLQuery.R
          have := le_max_left (2 + I.n + I.m + I.k + I.U_c + I.D_π + I.σNum + I.σDen +
            I.ε₀Num + I.ε₀Den + I.κNum + I.κDen + I.D_f + I.cMax + I.fMaxNum) 3
          omega
        exact h1.trans hIR_cap
      set sInt := skNormSqInt d.n k d.piTotal (List.ofFn d.piNum)
        ((List.range k).map (skMeanPos d.n k (List.ofFn d.piNum) ySk.2.2.2))
        ((List.range k).map (skMeanNeg d.n k (List.ofFn d.piNum) ySk.2.2.2)) ySk.2.2.2
      rw [hsEq]
      set arg := (64 * solveEps0Den d.U d.eps) * (64 * solveEps0Den d.U d.eps) * d.piTotal * sInt
      have harg_lt : arg < (I.D_f + 1) * (I.D_f + 1) := by
        have hDf_def : I.D_f = Nat.sqrt arg := rfl
        rw [hDf_def]; exact Nat.lt_succ_sqrt arg
      have harg_le : arg + 1 ≤ (qolRCap + 1) ^ 2 := by
        rw [sq]; exact (Nat.succ_le_of_lt harg_lt).trans
          (Nat.mul_le_mul (Nat.add_le_add_right hDf_le_R 1) (Nat.add_le_add_right hDf_le_R 1))
      have hq1_pow : qolRCap + 1 ≤ 2 ^ (C_Lq * L + 1) := by
        have h1 : qolRCap ≤ 2 ^ Nat.clog 2 qolRCap := Nat.le_pow_clog (by decide) _
        have hLq_le' : Nat.clog 2 qolRCap + 1 ≤ C_Lq * L := hLq_le
        have h2 : Nat.clog 2 qolRCap ≤ C_Lq * L := by omega
        have h3 : qolRCap ≤ 2 ^ (C_Lq * L) := h1.trans (Nat.pow_le_pow_right (by decide) h2)
        have h4 : 1 ≤ 2 ^ (C_Lq * L) := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ]; omega
      have hpow2 : arg + 1 ≤ 2 ^ (2 * C_Lq * L + 2) := by
        calc arg + 1 ≤ (qolRCap + 1) ^ 2 := harg_le
          _ ≤ (2 ^ (C_Lq * L + 1)) ^ 2 := Nat.pow_le_pow_left hq1_pow 2
          _ = 2 ^ (2 * C_Lq * L + 2) := by rw [← pow_mul]; congr 1; ring
      exact Nat.clog_le_of_le_pow hpow2)
  have hE35 : E ^ 3 ≤ E ^ 5 := Nat.pow_le_pow_right hE1 (by decide)
  have hE25 : E ^ 2 ≤ E ^ 5 := Nat.pow_le_pow_right hE1 (by decide)
  have hpos5 : 1 ≤ (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hE1)) (Nat.one_le_pow _ _ hL1)
  have hdc_ge1 : 1 ≤ d_cost - 2 := by dsimp only [d_cost]; unfold envDcost envDtape; omega
  have hdc_sk : d_cSk + K.d_tSk + 2 ≤ d_cost - 2 := by dsimp only [d_cost]; unfold envDcost envDtape; omega
  have hdc_q : d_cQ + K.d_tQ + 1 ≤ d_cost - 2 := by dsimp only [d_cost]; unfold envDcost envDtape; omega
  have hdc_sk2 : K.d_tSk + 2 ≤ d_cost - 2 := by dsimp only [d_cost]; unfold envDcost envDtape; omega
  have hdc_q1 : K.d_tQ + 1 ≤ d_cost - 2 := by dsimp only [d_cost]; unfold envDcost envDtape; omega
  have hL1p : L ≤ L ^ (d_cost - 2) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hL1 hdc_ge1
  have hterm1 : C_skC * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cSk + K.d_tSk + 2) ≤
      C_skC * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 hdc_sk)
  have hterm2 : C_qolC * (d.n + d.m + 1) * E ^ 3 * L ^ (d_cQ + K.d_tQ + 1) ≤
      C_qolC * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) := by
    calc _ ≤ C_qolC * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cQ + K.d_tQ + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hE35)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 hdc_q)
  have hterm3 : 15 * (d.n * kCap) + 12 * kCap ≤
      60 * C_k * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) := by
    have hk_le : kCap ≤ C_k * E ^ 2 * L := hkC_le.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_k]; unfold envCk; omega)))
    have h1 : d.n * kCap + kCap ≤ C_k * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) := by
      calc d.n * kCap + kCap = (d.n + 1) * kCap := by ring
        _ ≤ (d.n + d.m + 1) * (C_k * E ^ 2 * L) := Nat.mul_le_mul (by omega) hk_le
        _ = C_k * (d.n + d.m + 1) * E ^ 2 * L := by ring
        _ ≤ C_k * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hE25) hL1p
    have h15 : 15 * (d.n * kCap) + 12 * kCap ≤ 60 * (d.n * kCap + kCap) := by omega
    calc 15 * (d.n * kCap) + 12 * kCap ≤ 60 * (d.n * kCap + kCap) := h15
      _ ≤ 60 * (C_k * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2)) := Nat.mul_le_mul_left 60 h1
      _ = 60 * C_k * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) := by ring
  have hterm4 : 120 * ((st.1.2.1 + 1) * (d.n + d.m + 1)) ≤
      4500000 * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) := by
    have ht1 : st.1.2.1 + 1 ≤ 35000 * E ^ 2 * L := by
      have hEL : 1 ≤ E ^ 2 * L := Nat.mul_pos (Nat.pow_pos hE1) hL1
      have h1 : st.1.2.1 ≤ 34848 * E ^ 2 * L := ht_le.trans hT_le
      have hdist : 35000 * E ^ 2 * L = 34848 * E ^ 2 * L + 152 * (E ^ 2 * L) := by ring
      omega
    calc 120 * ((st.1.2.1 + 1) * (d.n + d.m + 1))
        ≤ 120 * ((35000 * E ^ 2 * L) * (d.n + d.m + 1)) :=
          Nat.mul_le_mul_left 120 (Nat.mul_le_mul_right _ ht1)
      _ = 4200000 * (d.n + d.m + 1) * E ^ 2 * L := by ring
      _ ≤ 4500000 * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) hE25) hL1p
  have hterm5 : 6 * skSl + 6 * qolSl ≤
      (6 * C_skP + 6 * C_qSl) * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) := by
    have ha : skSl ≤ C_skP * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) :=
      hskSl_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 hdc_sk2))
    have hb : qolSl ≤ C_qSl * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) := by
      calc qolSl ≤ C_qSl * (d.n + d.m + 1) * E ^ 3 * L ^ (K.d_tQ + 1) := hqolSl_le
        _ ≤ C_qSl * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hE35) (Nat.pow_le_pow_right hL1 hdc_q1)
    have hdist : (6 * C_skP + 6 * C_qSl) * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) =
        6 * (C_skP * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2)) +
        6 * (C_qSl * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2)) := by ring
    omega
  have hterm6 : 7 * (d.m + d.m + d.n + d.n + d.m) + 3 * (d.n + d.m) + 12 * (2 * C_Lq * L + 2) + 1200 ≤
      (30 * C_Lq + 5000) * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) := by
    have hnm_le : d.n + d.m ≤ (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) := by
      calc d.n + d.m ≤ d.n + d.m + 1 := by omega
        _ ≤ (d.n + d.m + 1) * E ^ 5 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hE1)
        _ ≤ (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hL1)
    have hL_le : L ≤ (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) :=
      hL1p.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hE1)))
    have hCL : 24 * C_Lq * L ≤ 30 * C_Lq * ((d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2)) := by
      calc 24 * C_Lq * L ≤ 30 * C_Lq * L := Nat.mul_le_mul_right L (by omega)
        _ ≤ 30 * C_Lq * ((d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2)) := Nat.mul_le_mul_left _ hL_le
    have hdist6 : (30 * C_Lq + 5000) * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) =
        30 * C_Lq * ((d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2)) +
        5000 * ((d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2)) := by ring
    have h12_2 : 12 * (2 * C_Lq * L + 2) = 24 * C_Lq * L + 24 := by ring
    omega
  have hdist : C_step * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) =
      C_skC * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) +
      C_qolC * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) +
      400000 * C_k * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) +
      (6 * C_skP + 6 * C_qSl) * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) +
      30 * C_Lq * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) +
      5000000 * ((d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2)) := by
    dsimp only [C_step, envCstep, C_skC, C_qolC, C_k, C_skP, C_qSl, C_Lq, C_cSk, C_cQ]; ring
  have hterm3' : 60 * C_k * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) ≤
      400000 * C_k * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
  have hdist6' : (30 * C_Lq + 5000) * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) =
      30 * C_Lq * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) +
      5000 * ((d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2)) := by ring
  have hdist4' : 4500000 * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) =
      4500000 * ((d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2)) := by ring
  dsimp only at hst_bound
  rw [hpar_st] at hst_bound
  dsimp only [par, outerToMMWUScalars, gr] at hst_bound
  simp only [List.length_ofFn] at hst_bound
  rw [show op.1.1 = d.n from congrArg Prod.fst hop1,
    show op.1.2.1 = d.m from congrArg (fun z => z.2.1) hop1] at hst_bound
  change _ ≤ 120 * ((st.1.2.1 + 1) * (d.n + d.m + 1)) + 15 * (d.n * kCap) + 12 * kCap +
    7 * (d.m + d.m + d.n + d.n + d.m) + 6 * skSl + 6 * qolSl + 3 * (d.n + d.m) +
    12 * (2 * C_Lq * L + 2) + _ + _ + 1200 at hst_bound
  omega

private theorem bsStep_cost_bound
    (K : SolveConsts)
    (hCK : 1 ≤ K.C_tSk ∧ 1 ≤ K.C_mSk ∧ 1 ≤ K.C_kSk ∧ 1 ≤ K.C_tQ ∧ 1 ≤ K.C_mQ)
    {skRun : List ℕ × List ℕ → Output} (skReg : VerifiedRegion skRun)
    {qolRun : QOLFlat × List ℕ → QOLOut} (qolReg : VerifiedRegion qolRun)
    (C_cSk0 d_cSk C_mSk0 C_cQ0 d_cQ : ℕ)
    (hCmSk : C_mSk0 ≤ K.C_mSk)
    (hSk_cost_all : ∀ (S : SketchInput) (xs : List ℕ),
      skReg.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode S), xs) ≤
        C_cSk0 * (PublicInput.size S + xs.length + 1) * (logScale S) ^ d_cSk)
    (hSk_met_all : ∀ (S : SketchInput) (xs : List ℕ),
      inputMetric (skRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode S), xs)) ≤
        C_mSk0 * (inputMetric (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode S)) +
          inputMetric xs + PublicInput.R S + 2) ^ K.d_mSk)
    (hQol_cost_all : ∀ (I : QOLQuery) (hI : I.Valid) (xs : List ℕ),
      qolReg.plan.cost (I.toFlat, xs) ≤
        C_cQ0 * ((I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) + xs.length + 1) *
          (Nat.clog 2 I.R + 1) ^ d_cQ)
    (x : SpectralSolveInput) (xs : List ℕ) (op : OuterParams)
    (hop_eq : computeOuterParams K (DirectedSpectralData.toFlat x.1) x.1.piTotal = op) :
    let d := x.1
    let L := logScale x
    let C_cSk := max 1 C_cSk0
    let C_cQ := max 1 C_cQ0
    let C_step := envCstep K C_cSk d_cSk C_cQ d_cQ
    let d_cost := envDcost K d_cSk d_cQ
    let gr : MMWUGraph :=
      ((List.ofFn fun e => (d.tail e).val, List.ofFn fun e => (d.head e).val),
       (List.ofFn d.piNum, List.ofFn d.cVNum, List.ofFn d.cENum))
    ∀ (s : BSState), BSStateInv op gr xs s →
      (bsStepRegion skReg qolReg).plan.cost s ≤
        (34848 * (C_step + 20) + 300) * (PublicInput.size x + xs.length + 1) * L ^ (d_cost - 1) := by
  intro d L C_cSk C_cQ C_step d_cost gr s hsInv
  have h : d.Valid := x.2
  set E := d.U / d.eps + 1
  have hL_def : L = Nat.clog 2 d.R + 1 := rfl
  have hL1 : 1 ≤ L := by omega
  have hE1 : 1 ≤ E := Nat.succ_pos _
  have hSzX : PublicInput.size x + xs.length + 1 ≥ (d.n + d.m + 1) * E ^ 7 := by
    change (d.n + d.m + 1) * E ^ 7 ≤ (d.n + d.m + 1) * E ^ 7 + xs.length + 1; omega
  have hob := outerParams_bounds K hCK h
  dsimp only at hob; rw [hop_eq] at hob
  obtain ⟨hop1, hop2, _, _, _, _, hT_le, _, _, _⟩ := hob
  set T := op.2.2.2.2.1
  have hdel_eq : op.1.2.2.2.2.1 = d.delta := congrArg (fun z => z.2.2.2.2.1) hop1
  have hB_eq : op.2.1.1 = sigmaGridB d := congrArg Prod.fst hop2
  have hJm_eq : op.2.1.2.1 = sigmaGridJMax d := congrArg (fun z => z.2.1) hop2
  have hpc_eq : op.2.1.2.2.2 = (4 * d.R) ^ 10 := congrArg (fun z => z.2.2.2) hop2
  have hrest := hsInv.1
  have hop_s : s.2.2.1 = op := congrArg Prod.fst hrest
  have hgr_s : s.2.2.2.1 = gr := congrArg (fun z => z.2.1) hrest
  have hxs_s : s.2.2.2.2 = xs := congrArg (fun z => z.2.2) hrest
  dsimp only [bsStepRegion, VerifiedRegion.congr_cost, VerifiedRegion.branch_cost,
    VerifiedRegion.action_cost]
  by_cases hgo : bsRunTest s
  · rw [if_pos hgo]
    have hgo' : s.1.2.2.2.1 = 0 ∧ s.1.2.1 + 1 < s.1.2.2.1 := hgo
    set mid := (s.1.2.1 + s.1.2.2.1) / 2
    have hmid_le : mid ≤ sigmaGridJMax d := by
      have := hsInv.2.2.1; rw [hJm_eq] at this; omega
    have hσ_eq : sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 mid =
        sigmaGridNum d mid := by
      rw [hdel_eq, hB_eq, hpc_eq]; exact sigmaGridNumCapped_eq h hmid_le
    set par : MMWUParams := (outerToMMWUScalars op (sigmaGridNum d mid), gr)
    have hmm_step := mmwuStep_cost_bound K hCK skReg qolReg C_cSk0 d_cSk C_mSk0 C_cQ0 d_cQ
      hCmSk hSk_cost_all hSk_met_all hQol_cost_all x xs op hop_eq mid s.1.2.2.2.2 hmid_le
    have hmm_c := mmwuCheckKeepRegion_cost_le skReg qolReg par s.1.2.2.2.2 xs
      (C_step * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2)) hmm_step
    dsimp only [bsStepBodyReg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    rw [hop_s, hgr_s, hxs_s, hσ_eq]
    have hsig_c := sigmaGridNumCappedRegion_cost (op.1.2.2.2.2.1, op.2.1.1, op.2.1.2.2.2, mid)
    have hpc_log : ((4 * d.R) ^ 10).log2 ≤ 40 * L := by
      have h1 : (4 * d.R) ^ 10 ≤ 4 ^ 10 * d.R ^ 10 := by rw [Nat.mul_pow]
      have h2 := log2_le_of_mul_pow (C := 4 ^ 10) (d := 10) (R := d.R) _ h1
      have h4l : (4 ^ 10 : ℕ).log2 = 20 := by decide
      rw [h4l] at h2; rw [hL_def]; omega
    have hTM_le : T * (C_step * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) + 2) +
        6 * (T * d.m) + 6 * (T * d.n) ≤
        34848 * (C_step + 20) * (PublicInput.size x + xs.length + 1) * L ^ (d_cost - 1) := by
      have h1 : C_step * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) + 2 + 6 * d.m + 6 * d.n ≤
          (C_step + 20) * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) := by
        have hnm_le : d.n + d.m ≤ (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) := by
          calc d.n + d.m ≤ d.n + d.m + 1 := by omega
            _ ≤ (d.n + d.m + 1) * E ^ 5 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hE1)
            _ ≤ (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hL1)
        have hpos5 : 1 ≤ (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) :=
          Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hE1)) (Nat.one_le_pow _ _ hL1)
        have hdist : (C_step + 20) * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) =
            C_step * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) +
            20 * ((d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2)) := by ring
        omega
      have h2 : T * (C_step * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) + 2) +
          6 * (T * d.m) + 6 * (T * d.n) =
          T * (C_step * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) + 2 + 6 * d.m + 6 * d.n) := by ring
      have hdc_sub : L ^ (d_cost - 2) * L = L ^ (d_cost - 1) := by
        rw [← pow_succ]; congr 1; dsimp only [d_cost]; unfold envDcost envDtape; omega
      have h3 : T * ((C_step + 20) * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2)) ≤
          34848 * (C_step + 20) * (PublicInput.size x + xs.length + 1) * L ^ (d_cost - 1) := by
        calc _ ≤ (34848 * E ^ 2 * L) * ((C_step + 20) * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2)) :=
              Nat.mul_le_mul_right _ hT_le
          _ = 34848 * (C_step + 20) * ((d.n + d.m + 1) * E ^ 7) * (L ^ (d_cost - 2) * L) := by ring
          _ ≤ 34848 * (C_step + 20) * (PublicInput.size x + xs.length + 1) * L ^ (d_cost - 1) := by
              rw [hdc_sub]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSzX)
      have h4 := Nat.mul_le_mul_left T h1
      omega
    have hpos_sz : 1 ≤ (PublicInput.size x + xs.length + 1) * L ^ (d_cost - 1) :=
      Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hL1)
    have hL_le_dc : L ≤ (PublicInput.size x + xs.length + 1) * L ^ (d_cost - 1) := by
      have hdc1 : 1 ≤ d_cost - 1 := by dsimp only [d_cost]; unfold envDcost envDtape; omega
      have : L ≤ L ^ (d_cost - 1) := by
        simpa only [pow_one] using Nat.pow_le_pow_right hL1 hdc1
      exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
    have hdist : (34848 * (C_step + 20) + 300) * (PublicInput.size x + xs.length + 1) * L ^ (d_cost - 1) =
        34848 * (C_step + 20) * (PublicInput.size x + xs.length + 1) * L ^ (d_cost - 1) +
        300 * ((PublicInput.size x + xs.length + 1) * L ^ (d_cost - 1)) := by ring
    have hsig_c' : sigmaGridNumCappedRegion.plan.cost (op.1.2.2.2.2.1, op.2.1.1, op.2.1.2.2.2, mid) ≤
        2 * ((4 * d.R) ^ 10).log2 + 7 := by
      refine hsig_c.trans (le_of_eq ?_); dsimp only; rw [hpc_eq]
    have hmm_c' : (mmwuCheckKeepRegion skReg qolReg).plan.cost (s.1.2.2.2.2, par, xs) ≤
        T * (C_step * (d.n + d.m + 1) * E ^ 5 * L ^ (d_cost - 2) + 2) +
        6 * (T * d.m) + 6 * (T * d.n) + 40 := by
      refine hmm_c.trans (le_of_eq ?_)
      dsimp only [par, outerToMMWUScalars, T]
      rw [show op.1.1 = d.n from congrArg Prod.fst hop1,
        show op.1.2.1 = d.m from congrArg (fun z => z.2.1) hop1]
      ring
    change 1 + ((((1 + sigmaGridNumCappedRegion.plan.cost (op.1.2.2.2.2.1, op.2.1.1, op.2.1.2.2.2, mid)) + 1) +
      (mmwuCheckKeepRegion skReg qolReg).plan.cost (s.1.2.2.2.2, par, xs)) + 1) ≤ _
    omega
  · rw [if_neg hgo]
    have hpos : 1 ≤ (PublicInput.size x + xs.length + 1) * L ^ (d_cost - 1) :=
      Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hL1)
    change 1 + 1 ≤ _
    calc 1 + 1 ≤ 300 * 1 := by decide
      _ ≤ (34848 * (C_step + 20) + 300) * ((PublicInput.size x + xs.length + 1) * L ^ (d_cost - 1)) :=
          Nat.mul_le_mul (by omega) hpos
      _ = (34848 * (C_step + 20) + 300) * (PublicInput.size x + xs.length + 1) * L ^ (d_cost - 1) := by ring

private theorem spectralSolveCore_cost
    (K : SolveConsts)
    (hCK : 1 ≤ K.C_tSk ∧ 1 ≤ K.C_mSk ∧ 1 ≤ K.C_kSk ∧ 1 ≤ K.C_tQ ∧ 1 ≤ K.C_mQ)
    {skRun : List ℕ × List ℕ → Output} (skReg : VerifiedRegion skRun)
    {qolRun : QOLFlat × List ℕ → QOLOut} (qolReg : VerifiedRegion qolRun)
    (C_cSk0 d_cSk C_mSk0 C_cQ0 d_cQ : ℕ)
    (hCmSk : C_mSk0 ≤ K.C_mSk)
    (hSk_cost_all : ∀ (S : SketchInput) (xs : List ℕ),
      skReg.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode S), xs) ≤
        C_cSk0 * (PublicInput.size S + xs.length + 1) * (logScale S) ^ d_cSk)
    (hSk_met_all : ∀ (S : SketchInput) (xs : List ℕ),
      inputMetric (skRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode S), xs)) ≤
        C_mSk0 * (inputMetric (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode S)) +
          inputMetric xs + PublicInput.R S + 2) ^ K.d_mSk)
    (hQol_cost_all : ∀ (I : QOLQuery) (hI : I.Valid) (xs : List ℕ),
      qolReg.plan.cost (I.toFlat, xs) ≤
        C_cQ0 * ((I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) + xs.length + 1) *
          (Nat.clog 2 I.R + 1) ^ d_cQ)
    (x : SpectralSolveInput) (xs : List ℕ) :
    (spectralSolveCoreRegionImpl K skReg qolReg).plan.cost (DirectedSpectralData.toFlat x.1, xs) ≤
      envCcost K (max 1 C_cSk0) d_cSk (max 1 C_cQ0) d_cQ *
        (PublicInput.size x + xs.length + 1) * (logScale x) ^ envDcost K d_cSk d_cQ := by
  set d := x.1; have h : d.Valid := x.2
  set L := logScale x
  set E := d.U / d.eps + 1
  set C_cSk := max 1 C_cSk0
  set C_cQ := max 1 C_cQ0
  set C_Lq := envCLq K
  set C_k := envCk K
  set C_step := envCstep K C_cSk d_cSk C_cQ d_cQ
  set d_cost := envDcost K d_cSk d_cQ
  set C_cost := envCcost K C_cSk d_cSk C_cQ d_cQ
  have hL_def : L = Nat.clog 2 d.R + 1 := rfl
  have hL1 : 1 ≤ L := by omega
  have hE1 : 1 ≤ E := Nat.succ_pos _
  have hE7_pos : 1 ≤ E ^ 7 := Nat.pow_pos hE1
  have hLdc1 : 1 ≤ L ^ d_cost := Nat.one_le_pow _ _ hL1
  have hSzX : PublicInput.size x + xs.length + 1 ≥ (d.n + d.m + 1) * E ^ 7 := by
    change (d.n + d.m + 1) * E ^ 7 ≤ (d.n + d.m + 1) * E ^ 7 + xs.length + 1; omega
  have hpiSum : sumListFn d.n (List.ofFn d.piNum) = d.piTotal := sumListFn_eq_fin_sum d.piNum
  obtain ⟨op, hop_eq⟩ : ∃ o : OuterParams,
      computeOuterParams K (DirectedSpectralData.toFlat d) d.piTotal = o := ⟨_, rfl⟩
  set gr : MMWUGraph :=
    ((List.ofFn fun e => (d.tail e).val, List.ofFn fun e => (d.head e).val),
     (List.ofFn d.piNum, List.ofFn d.cVNum, List.ofFn d.cENum))
  set trivPairs := trivialEmbedPairs d.n d.piTotal (List.ofFn d.piNum)
  set gF : FlatGraph := ((d.n, d.m), (List.ofFn fun e => (d.tail e).val,
    List.ofFn fun e => (d.head e).val))
  set topo := sccTopo gF
  have hob := outerParams_bounds K hCK h
  dsimp only at hob; rw [hop_eq] at hob
  obtain ⟨hop1, hop2, _, _, _, hBst_le, _, hkC_le, _, _⟩ := hob
  have henv := outerParams_envelopes K hCK h
  dsimp only at henv; rw [hop_eq] at henv
  obtain ⟨_, hLq_le, _, _, _, _, hbs_init_inv, _, _, _, _⟩ := henv
  set kCap := op.2.2.2.2.2.1
  set skSl := op.2.2.2.2.2.2.1
  set T := op.2.2.2.2.1
  set Bst := op.2.1.2.2.1
  set skArg := 200 * (T + 1) * (d.n + d.m + 1) + skSl + 3 * ((d.R + 2) ^ 26) + 100
  set yCap := K.C_mSk * (skArg ^ K.d_mSk)
  set qolRCap := 100000000 * ((d.R + kCap + yCap + 2) ^ 14)
  have hBS_step_cost := bsStep_cost_bound K hCK skReg qolReg C_cSk0 d_cSk C_mSk0 C_cQ0 d_cQ
    hCmSk hSk_cost_all hSk_met_all hQol_cost_all x xs op hop_eq
  dsimp only at hBS_step_cost
  rw [spectralSolveCoreRegionImpl_cost_eq]
  dsimp only
  have hps1 : solvePrepS1Reg.plan.cost (DirectedSpectralData.toFlat d, xs) ≤ 300 * (d.n + d.m + 1) := by
    dsimp only [solvePrepS1Reg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    have hs1 := sumListKeepRegion_cost (d.n, List.ofFn d.piNum)
    have hc1 := cloneNatListKeepReg_cost (List.ofFn fun e => (d.tail e).val)
    have hc2 := cloneNatListKeepReg_cost (List.ofFn fun e => (d.head e).val)
    simp only [List.length_ofFn] at hc1 hc2
    have hsc : sccTopoRegion.plan.cost gF ≤ 120 * d.n + 80 * d.m + 200 := by
      have h0 := sccTopoRegion_cost gF
      refine h0.trans (le_of_eq ?_)
      dsimp only [gF]; simp only [List.length_ofFn]; ring
    change ((((((((1 + sumListKeepRegion.plan.cost (d.n, List.ofFn d.piNum)) + 1) +
      cloneNatListKeepReg.plan.cost (List.ofFn fun e => (d.tail e).val)) + 1) +
      cloneNatListKeepReg.plan.cost (List.ofFn fun e => (d.head e).val)) + 1) +
      sccTopoRegion.plan.cost gF) + 1) ≤ _
    omega
  have hps2 : solvePrepS2Reg.plan.cost ((d.piTotal, topo), (DirectedSpectralData.toFlat d, xs)) ≤
      30 * (d.n + d.m + 1) := by
    dsimp only [solvePrepS2Reg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    have hs2 := sumListKeepRegion_cost (d.m, topo.2.2)
    have htr := trivialEmbedPairsKeepRegion_cost ((d.n, d.piTotal), List.ofFn d.piNum)
    dsimp only at htr
    change ((((1 + sumListKeepRegion.plan.cost (d.m, topo.2.2)) + 1) +
      trivialEmbedPairsKeepRegion.plan.cost ((d.n, d.piTotal), List.ofFn d.piNum)) + 1) ≤ _
    omega
  have hnm_sz : d.n + d.m + 1 ≤ (PublicInput.size x + xs.length + 1) * L ^ d_cost :=
    le_trans (le_trans (Nat.le_mul_of_pos_right _ hE7_pos) hSzX) (Nat.le_mul_of_pos_right _ hLdc1)
  have h1_sz : 1 ≤ (PublicInput.size x + xs.length + 1) * L ^ d_cost :=
    Nat.mul_pos (by omega) hLdc1
  have hprep_eq :
      (((sumListFn (DirectedSpectralData.toFlat d).1.1 (DirectedSpectralData.toFlat d).2.2.2.2.1,
        sccTopo (((DirectedSpectralData.toFlat d).1.1, (DirectedSpectralData.toFlat d).1.2.1),
          ((DirectedSpectralData.toFlat d).2.1, (DirectedSpectralData.toFlat d).2.2.1))),
        (DirectedSpectralData.toFlat d, xs)) : (ℕ × SccTopoOut) × (DirectedSpectralFlat × List ℕ)) =
      ((d.piTotal, topo), (DirectedSpectralData.toFlat d, xs)) := by
    dsimp only [DirectedSpectralData.toFlat, topo, gF]; rw [hpiSum]
  have hprep2_eq :
      (((sumListFn (DirectedSpectralData.toFlat d).1.2.1
          (sccTopo (((DirectedSpectralData.toFlat d).1.1, (DirectedSpectralData.toFlat d).1.2.1),
            ((DirectedSpectralData.toFlat d).2.1, (DirectedSpectralData.toFlat d).2.2.1))).2.2,
          sumListFn (DirectedSpectralData.toFlat d).1.1 (DirectedSpectralData.toFlat d).2.2.2.2.1,
          trivialEmbedPairs (DirectedSpectralData.toFlat d).1.1
            (sumListFn (DirectedSpectralData.toFlat d).1.1 (DirectedSpectralData.toFlat d).2.2.2.2.1)
            (DirectedSpectralData.toFlat d).2.2.2.2.1),
        (DirectedSpectralData.toFlat d, xs)) : SolvePrepOut) =
      (((sumListFn d.m topo.2.2, d.piTotal, trivPairs), (DirectedSpectralData.toFlat d, xs)) : SolvePrepOut) := by
    dsimp only [DirectedSpectralData.toFlat, topo, gF, trivPairs]; rw [hpiSum]
  rw [hprep_eq, hprep2_eq]
  split_ifs with hdag
  · dsimp only [solveDagOutReg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    rw [pair2Region_cost]
    have hdist : C_cost * (PublicInput.size x + xs.length + 1) * L ^ d_cost =
        (C_cost - 10000) * ((PublicInput.size x + xs.length + 1) * L ^ d_cost) +
        10000 * ((PublicInput.size x + xs.length + 1) * L ^ d_cost) := by
      have hC10 : 10000 ≤ C_cost := by dsimp only [C_cost, envCcost]; omega
      rw [Nat.mul_assoc, ← Nat.add_mul, Nat.sub_add_cancel hC10]
    change (solvePrepS1Reg.plan.cost (DirectedSpectralData.toFlat d, xs) +
      solvePrepS2Reg.plan.cost ((d.piTotal, topo), (DirectedSpectralData.toFlat d, xs))) +
      (1 + ((1 + 17) + 1)) ≤ _
    omega
  · have hop_hdr : computeOuterParams K ((DirectedSpectralData.toFlat d).1, ([], [], [], [], [])) d.piTotal = op :=
      (computeOuterParams_hdr_eq K (DirectedSpectralData.toFlat d) d.piTotal).trans hop_eq
    rw [solveNonDagReg_cost_eq K skReg qolReg _ op hop_hdr]
    dsimp only
    have hgr_flat : (((DirectedSpectralData.toFlat d).2.1, (DirectedSpectralData.toFlat d).2.2.1),
        ((DirectedSpectralData.toFlat d).2.2.2.2.1, (DirectedSpectralData.toFlat d).2.2.2.2.2,
          (DirectedSpectralData.toFlat d).2.2.2.1)) = gr := rfl
    rw [hgr_flat]
    have hop_c := computeOuterParamsRegion_cost K (DirectedSpectralData.toFlat d) d.piTotal
    dsimp only at hop_c; rw [hop_eq] at hop_c
    have hlog_R : d.R.log2 ≤ L := by
      rw [Nat.log2_eq_log_two, hL_def]; exact (Nat.log_le_clog 2 d.R).trans (Nat.le_succ _)
    have hlog_n : d.n.log2 ≤ L := by
      rw [Nat.log2_eq_log_two, hL_def]
      exact ((Nat.log_le_clog 2 d.n).trans (Nat.clog_mono_right 2 (by unfold DirectedSpectralData.R; omega))).trans (Nat.le_succ _)
    have hlog_J : (sigmaGridJMax d + 1).log2 ≤ 30 * L := by
      rw [Nat.log2_eq_log_two]
      have hBst_eq : Bst = binarySearchSteps d := congrArg (fun z => z.2.2.1) hop2
      exact (Nat.log_le_clog 2 _).trans (by
        have := hBst_le; rw [hBst_eq] at this; unfold binarySearchSteps at this; omega)
    have hlog_qR : qolRCap.log2 ≤ C_Lq * L := by
      rw [Nat.log2_eq_log_two]
      exact (Nat.log_le_clog 2 qolRCap).trans (by dsimp only [C_Lq]; rw [hL_def]; omega)
    have hlog_e0 : (4 * solveEps0Den d.U d.eps + 1).log2 ≤ 10 * L := by
      have hR1 : 1 ≤ d.R := by unfold DirectedSpectralData.R; omega
      have h1 : 4 * solveEps0Den d.U d.eps + 1 ≤ 200 * d.R ^ 1 := by
        have := solveEps0Den_le_32R h; rw [pow_one]; omega
      have h2 := log2_le_of_mul_pow (C := 200) (d := 1) (R := d.R) _ h1
      have h200 : (200 : ℕ).log2 = 7 := by decide
      rw [h200] at h2; rw [hL_def]; omega
    have hpc_log : ((4 * d.R) ^ 10).log2 ≤ 40 * L := by
      have h1 : (4 * d.R) ^ 10 ≤ 4 ^ 10 * d.R ^ 10 := by rw [Nat.mul_pow]
      have h2 := log2_le_of_mul_pow (C := 4 ^ 10) (d := 10) (R := d.R) _ h1
      have h4l : (4 ^ 10 : ℕ).log2 = 20 := by decide
      rw [h4l] at h2; rw [hL_def]; omega
    have hbs_ch : (bsLoopRegion skReg qolReg).plan.cost
        ((Bst, 0, op.2.1.2.1, 0, 0), ((1, 1), trivPairs), (op, gr, xs)) ≤
        30 * (34848 * (C_step + 20) + 300) * (PublicInput.size x + xs.length + 1) * L ^ d_cost + 60 * L + 1 := by
      set B_bs := (34848 * (C_step + 20) + 300) * (PublicInput.size x + xs.length + 1) * L ^ (d_cost - 1)
      have haux : ∀ (q : ℕ) (s : BSState), BSStateInv op gr xs s →
          Countdown.charge bsDone (bsStepFn skRun qolRun)
            (bsStepRegion skReg qolReg).plan.cost q s ≤ q * (B_bs + 2) + 1 := by
        intro q; induction q with
        | zero => intro s _; simp [Countdown.charge]
        | succ q ih =>
          intro s hi; simp only [Countdown.charge]; split_ifs
          · have hp := hBS_step_cost s hi
            have hr := ih _ (bsStep_preserves_inv skRun qolRun op gr xs s hi)
            rw [Nat.succ_mul]; omega
          · omega
      have h1 := haux Bst _ (hbs_init_inv xs)
      have hdc_sub : L ^ (d_cost - 1) * L = L ^ d_cost := by
        rw [← pow_succ]; congr 1; dsimp only [d_cost]; unfold envDcost envDtape; omega
      have h2 : Bst * (B_bs + 2) ≤
          30 * (34848 * (C_step + 20) + 300) * (PublicInput.size x + xs.length + 1) * L ^ d_cost + 60 * L := by
        calc Bst * (B_bs + 2) ≤ (30 * L) * (B_bs + 2) := Nat.mul_le_mul_right _ hBst_le
          _ = 30 * (34848 * (C_step + 20) + 300) * (PublicInput.size x + xs.length + 1) *
                (L ^ (d_cost - 1) * L) + 60 * L := by dsimp [B_bs]; ring
          _ = _ := by rw [hdc_sub]
      dsimp only [bsLoopRegion, VerifiedRegion.countdown, Countdown.metered, bsRem, trivPairs, gr]
      omega
    set initSt : BSState := ((Bst, 0, op.2.1.2.1, 0, 0), ((1, 1), trivPairs), (op, gr, xs))
    set finSt := Countdown.output bsRem bsDone (bsStepFn skRun qolRun) initSt
    have hfinInv : BSStateInv op gr xs finSt :=
      bsOutput_preserves_inv skRun qolRun op gr xs initSt (hbs_init_inv xs)
    have hdc1 : 1 ≤ d_cost := by dsimp only [d_cost]; unfold envDcost envDtape; omega
    have hL_sz : L ≤ (PublicInput.size x + xs.length + 1) * L ^ d_cost :=
      le_trans (by simpa only [pow_one] using Nat.pow_le_pow_right hL1 hdc1)
        (Nat.le_mul_of_pos_left _ (by omega))
    have hpack_c : (VerifiedRegion.branch bsOkTest bsOkProbe solvePackOkReg solvePackFailReg).plan.cost finSt ≤
        (3 * C_k + 200) * (PublicInput.size x + xs.length + 1) * L ^ d_cost := by
      dsimp only [VerifiedRegion.branch_cost]
      split_ifs
      · dsimp only [solvePackOkReg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
          VerifiedRegion.first_cost, VerifiedRegion.action_cost]
        have hop_f : finSt.2.2.1 = op := congrArg Prod.fst hfinInv.1
        have hpc_eq' : op.2.1.2.2.2 = (4 * d.R) ^ 10 := congrArg (fun z => z.2.2.2) hop2
        have hsc' : sigmaGridNumCappedRegion.plan.cost
            (finSt.2.2.1.1.2.2.2.2.1, finSt.2.2.1.2.1.1, finSt.2.2.1.2.1.2.2.2, finSt.1.2.2.1) ≤
            2 * ((4 * d.R) ^ 10).log2 + 7 := by
          refine (sigmaGridNumCappedRegion_cost _).trans (le_of_eq ?_)
          dsimp only; rw [hop_f, hpc_eq']
        have hsw' : scaleWitPairsRegion.plan.cost
            ((finSt.2.1.2.length, finSt.2.2.1.2.2.1.2.1 * finSt.2.2.1.2.2.1.1), finSt.2.1.2) ≤
            3 * finSt.2.1.2.length + 5 :=
          scaleWitPairsRegion_cost
            ((finSt.2.1.2.length, finSt.2.2.1.2.2.1.2.1 * finSt.2.2.1.2.2.1.1), finSt.2.1.2)
        have hlen_f : finSt.2.1.2.length ≤ C_k * (d.n + d.m + 1) * E ^ 2 * L := by
          have h1 := hfinInv.2.2.2.2.2.2.2.2.1
          have h2 := hfinInv.2.2.2.2.2.1
          have hk_le : max 1 kCap ≤ C_k * E ^ 2 * L := by
            have h3 : kCap ≤ C_k * E ^ 2 * L := hkC_le.trans
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_k]; unfold envCk; omega)))
            have h4 : 1 ≤ C_k * E ^ 2 * L :=
              Nat.mul_pos (Nat.mul_pos (by dsimp only [C_k]; unfold envCk; omega) (Nat.pow_pos hE1)) hL1
            omega
          rw [h1, show op.1.1 = d.n from congrArg Prod.fst hop1]
          calc d.n * finSt.2.1.1.1 ≤ (d.n + d.m + 1) * (C_k * E ^ 2 * L) :=
                Nat.mul_le_mul (by omega) (h2.trans hk_le)
            _ = C_k * (d.n + d.m + 1) * E ^ 2 * L := by ring
        have hlen_sz : finSt.2.1.2.length ≤ C_k * (PublicInput.size x + xs.length + 1) * L ^ d_cost := by
          have hE27 : E ^ 2 ≤ E ^ 7 := Nat.pow_le_pow_right hE1 (by decide)
          have hL1d : L ≤ L ^ d_cost := by
            simpa only [pow_one] using Nat.pow_le_pow_right hL1 hdc1
          calc finSt.2.1.2.length ≤ C_k * ((d.n + d.m + 1) * E ^ 2) * L := by
                simpa [Nat.mul_assoc] using hlen_f
            _ ≤ C_k * ((d.n + d.m + 1) * E ^ 7) * L ^ d_cost :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE27)) hL1d
            _ ≤ C_k * (PublicInput.size x + xs.length + 1) * L ^ d_cost :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSzX)
        have hdist : (3 * C_k + 200) * (PublicInput.size x + xs.length + 1) * L ^ d_cost =
            3 * (C_k * (PublicInput.size x + xs.length + 1) * L ^ d_cost) +
            200 * ((PublicInput.size x + xs.length + 1) * L ^ d_cost) := by ring
        change 1 + ((((((1 + sigmaGridNumCappedRegion.plan.cost
            (finSt.2.2.1.1.2.2.2.2.1, finSt.2.2.1.2.1.1, finSt.2.2.1.2.1.2.2.2, finSt.1.2.2.1)) + 1) +
          scaleWitPairsRegion.plan.cost
            ((finSt.2.1.2.length, finSt.2.2.1.2.2.1.2.1 * finSt.2.2.1.2.2.1.1), finSt.2.1.2)) + 1) +
          pair2Region.plan.cost _) + 1) ≤ _
        rw [pair2Region_cost]
        omega
      · dsimp only [solvePackFailReg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
          VerifiedRegion.first_cost, VerifiedRegion.action_cost]
        calc 1 + (1 + 5 + 1 + 5 + 1) ≤ 200 * 1 := by decide
          _ ≤ (3 * C_k + 200) * ((PublicInput.size x + xs.length + 1) * L ^ d_cost) :=
              Nat.mul_le_mul (by omega) h1_sz
          _ = (3 * C_k + 200) * (PublicInput.size x + xs.length + 1) * L ^ d_cost := by ring
    have hdist_all : C_cost * (PublicInput.size x + xs.length + 1) * L ^ d_cost =
        30 * (34848 * (C_step + 20) + 300) * (PublicInput.size x + xs.length + 1) * L ^ d_cost +
        4 * C_k * (PublicInput.size x + xs.length + 1) * L ^ d_cost +
        20 * (K.d_tSk + K.d_mSk + K.d_tQ + K.d_mQ) * ((PublicInput.size x + xs.length + 1) * L ^ d_cost) +
        40 * C_Lq * ((PublicInput.size x + xs.length + 1) * L ^ d_cost) +
        10000 * ((PublicInput.size x + xs.length + 1) * L ^ d_cost) := by
      dsimp only [C_cost, envCcost, C_step, C_k, C_Lq]; ring
    have hlog_qR_sz : 2 * qolRCap.log2 ≤ 40 * C_Lq * ((PublicInput.size x + xs.length + 1) * L ^ d_cost) := by
      calc 2 * qolRCap.log2 ≤ 2 * (C_Lq * L) := Nat.mul_le_mul_left 2 hlog_qR
        _ = 2 * C_Lq * L := by ring
        _ ≤ 40 * C_Lq * L := Nat.mul_le_mul_right L (by omega)
        _ ≤ 40 * C_Lq * ((PublicInput.size x + xs.length + 1) * L ^ d_cost) := Nat.mul_le_mul_left _ hL_sz
    have hconst_sz : 2 * (K.d_tSk + K.d_mSk + K.d_tQ + K.d_mQ) ≤
        20 * (K.d_tSk + K.d_mSk + K.d_tQ + K.d_mQ) *
          ((PublicInput.size x + xs.length + 1) * L ^ d_cost) :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ h1_sz)
    have hpack_split : (3 * C_k + 200) * (PublicInput.size x + xs.length + 1) * L ^ d_cost =
        3 * C_k * (PublicInput.size x + xs.length + 1) * L ^ d_cost +
        200 * ((PublicInput.size x + xs.length + 1) * L ^ d_cost) := by ring
    have h34_Ck : 3 * C_k * (PublicInput.size x + xs.length + 1) * L ^ d_cost ≤
        4 * C_k * (PublicInput.size x + xs.length + 1) * L ^ d_cost :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hop_c' : (computeOuterParamsRegion K).plan.cost ((DirectedSpectralData.toFlat d).1, d.piTotal) ≤
        2 * d.R.log2 + 2 * d.n.log2 + 2 * (sigmaGridJMax d + 1).log2 + 2 * qolRCap.log2 +
        5 * (4 * solveEps0Den d.U d.eps + 1).log2 + 2 * (K.d_tSk + K.d_mSk + K.d_tQ + K.d_mQ) + 250 :=
      hop_c
    change (solvePrepS1Reg.plan.cost (DirectedSpectralData.toFlat d, xs) +
      solvePrepS2Reg.plan.cost ((d.piTotal, topo), (DirectedSpectralData.toFlat d, xs))) +
      (1 + ((((1 + (computeOuterParamsRegion K).plan.cost ((DirectedSpectralData.toFlat d).1, d.piTotal)) + 1) +
        (bsLoopRegion skReg qolReg).plan.cost initSt) +
       (VerifiedRegion.branch bsOkTest bsOkProbe solvePackOkReg solvePackFailReg).plan.cost finSt)) ≤ _
    omega

private theorem spectralSolveCore_metric
    (K : SolveConsts)
    (hCK : 1 ≤ K.C_tSk ∧ 1 ≤ K.C_mSk ∧ 1 ≤ K.C_kSk ∧ 1 ≤ K.C_tQ ∧ 1 ≤ K.C_mQ)
    (skRun : List ℕ × List ℕ → Output) (qolRun : QOLFlat × List ℕ → QOLOut)
    (x : SpectralSolveInput) (xs : List ℕ) :
    inputMetric (spectralSolveCoreFn K skRun qolRun (DirectedSpectralData.toFlat x.1, xs)) ≤
      envCmet K * (inputMetric (DirectedSpectralData.toFlat x.1) + inputMetric xs +
        PublicInput.R x + 2) ^ envDmet K := by
  set d := x.1; have h : d.Valid := x.2
  set L := logScale x
  set E := d.U / d.eps + 1
  set C_k := envCk K
  set C_w := envCw K
  set d_w := envDw K
  set C_met := envCmet K
  set d_met := envDmet K
  have hL_def : L = Nat.clog 2 d.R + 1 := rfl
  set B_m := inputMetric (DirectedSpectralData.toFlat d) + inputMetric xs + PublicInput.R x + 2
  have hR_Bm : d.R + 2 ≤ B_m := by change d.R + 2 ≤ _ + _ + d.R + 2; omega
  have hBm1 : 1 ≤ B_m := by omega
  have hR1 : 1 ≤ d.R + 2 := by omega
  have hpi_le : d.piTotal ≤ (d.R + 2) ^ 3 := by
    unfold DirectedSpectralData.piTotal
    calc ∑ v : Fin d.n, d.piNum v ≤ ∑ _v : Fin d.n, d.U ^ 2 := Finset.sum_le_sum fun v _ => h.pi_le v
      _ = d.n * d.U ^ 2 := by simp [Finset.sum_const]
      _ ≤ (d.R + 2) * (d.R + 2) ^ 2 := Nat.mul_le_mul (by unfold DirectedSpectralData.R; omega)
          (Nat.pow_le_pow_left (by unfold DirectedSpectralData.R; omega) 2)
      _ = (d.R + 2) ^ 3 := by ring
  obtain ⟨op, hop_eq⟩ : ∃ o : OuterParams,
      computeOuterParams K (DirectedSpectralData.toFlat d) d.piTotal = o := ⟨_, rfl⟩
  set gr : MMWUGraph :=
    ((List.ofFn fun e => (d.tail e).val, List.ofFn fun e => (d.head e).val),
     (List.ofFn d.piNum, List.ofFn d.cVNum, List.ofFn d.cENum))
  set trivPairs := trivialEmbedPairs d.n d.piTotal (List.ofFn d.piNum)
  have hob := outerParams_bounds K hCK h
  dsimp only at hob; rw [hop_eq] at hob
  obtain ⟨hop1, hop2, hop3, _, _, _, _, hkC_le, _, _⟩ := hob
  have henv := outerParams_envelopes K hCK h
  dsimp only at henv; rw [hop_eq] at henv
  obtain ⟨_, _, _, _, hwitCap_le, htriv_b, hbs_init_inv, _, _, _, _⟩ := henv
  set kCap := op.2.2.2.2.2.1
  set witCap := op.2.2.2.2.2.2.2.2
  set Bst := op.2.1.2.2.1
  have hCmet_ge : 10000 ≤ C_met := by dsimp only [C_met]; unfold envCmet; omega
  have hBmPow1 : 1 ≤ B_m ^ d_met := Nat.one_le_pow _ _ hBm1
  rw [spectralSolveCoreFn_toFlat K skRun qolRun d xs op hop_eq]
  dsimp only
  split_ifs with hdag hok
  · refine inputMetric_output_le _ (C_met * B_m ^ d_met) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change 1 ≤ _; nlinarith only [hCmet_ge, hBmPow1]
    · change 1 ≤ _; nlinarith only [hCmet_ge, hBmPow1]
    · change ([(0, 0), (1, 0)] : List (ℕ × ℕ)).length ≤ _; simp only [List.length_cons, List.length_nil]
      nlinarith only [hCmet_ge, hBmPow1]
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by nlinarith only [hCmet_ge, hBmPow1], by nlinarith only [hCmet_ge, hBmPow1]⟩
    · change trivPairs.length ≤ _
      rw [htriv_b.1]
      have hdn_R : d.n ≤ d.R + 2 := by unfold DirectedSpectralData.R; omega
      have hdn : d.n ≤ B_m ^ d_met := le_trans (hdn_R.trans hR_Bm)
        (le_self_pow₀ hBm1 (by dsimp only [d_met]; unfold envDmet; omega))
      exact hdn.trans (Nat.le_mul_of_pos_left _ (by omega))
    · intro p hp
      have h1 := htriv_b.2 p hp
      have h2 : d.piTotal ≤ B_m ^ d_met :=
        hpi_le.trans ((Nat.pow_le_pow_left hR_Bm 3).trans
          (Nat.pow_le_pow_right hBm1 (by dsimp only [d_met]; unfold envDmet; omega)))
      exact ⟨h1.1.trans (h2.trans (Nat.le_mul_of_pos_left _ (by omega))),
             h1.2.trans (h2.trans (Nat.le_mul_of_pos_left _ (by omega)))⟩
    · change 4 + 2 * ([(0, 0), (1, 0)] : List (ℕ × ℕ)).length + 2 * trivPairs.length ≤ _
      rw [htriv_b.1]; simp only [List.length_cons, List.length_nil]
      have hdn_R : d.n ≤ d.R + 2 := by unfold DirectedSpectralData.R; omega
      have hdn : d.n ≤ B_m ^ d_met := le_trans (hdn_R.trans hR_Bm)
        (le_self_pow₀ hBm1 (by dsimp only [d_met]; unfold envDmet; omega))
      nlinarith only [hCmet_ge, hBmPow1, hdn]
  · set initSt : BSState := ((Bst, 0, op.2.1.2.1, 0, 0), ((1, 1), trivPairs), (op, gr, xs))
    set finSt := Countdown.output bsRem bsDone (bsStepFn skRun qolRun) initSt
    have hfinInv : BSStateInv op gr xs finSt :=
      bsOutput_preserves_inv skRun qolRun op gr xs initSt (hbs_init_inv xs)
    have hdel_eq : op.1.2.2.2.2.1 = d.delta := congrArg (fun z => z.2.2.2.2.1) hop1
    have hB_eq : op.2.1.1 = sigmaGridB d := congrArg Prod.fst hop2
    have hpc_eq : op.2.1.2.2.2 = (4 * d.R) ^ 10 := congrArg (fun z => z.2.2.2) hop2
    have hsD_eq : op.2.2.1.1 = sigmaGridDen d := congrArg Prod.fst hop3
    have heD_eq : op.2.2.1.2.1 = solveEps0Den d.U d.eps := congrArg (fun z => z.2.1) hop3
    have hsig_le : sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 finSt.1.2.2.1 ≤
        34 * 4 ^ 10 * (d.R + 2) ^ 12 := by
      rw [hdel_eq, hB_eq, hpc_eq]
      have h1 := sigmaGridNumCapped_le d.delta (sigmaGridB d) ((4 * d.R) ^ 10) finSt.1.2.2.1
        (sigmaGridB_pos d)
      have hB := (sigmaGrid_poly_bounds h (le_refl _)).1
      have hdel : d.delta ≤ d.R + 2 := le_trans h.delta_le (by unfold DirectedSpectralData.R; omega)
      have hpow : (4 * d.R) ^ 10 ≤ 4 ^ 10 * (d.R + 2) ^ 10 := by
        rw [Nat.mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 10)
      calc sigmaGridNumCapped _ _ _ _ ≤ d.delta * (4 * d.R) ^ 10 * (2 * sigmaGridB d) := h1
        _ ≤ (d.R + 2) * (4 ^ 10 * (d.R + 2) ^ 10) * (34 * (d.R + 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hdel hpow) (by omega)
        _ = 34 * 4 ^ 10 * (d.R + 2) ^ 12 := by ring
    have hgDen_le : op.2.2.1.2.1 * op.2.2.1.1 ≤ 2176 * (d.R + 2) ^ 3 := by
      rw [heD_eq, hsD_eq]
      have h1 := solveEps0Den_le_32R h
      have h2 := (sigmaGrid_poly_bounds h (le_refl _)).2.1
      calc solveEps0Den d.U d.eps * sigmaGridDen d
          ≤ (32 * (d.R + 2)) * (68 * (d.R + 2) ^ 2) :=
            Nat.mul_le_mul (by omega) (h2.trans (Nat.mul_le_mul_left 68 (Nat.pow_le_pow_left (by omega) 2)))
        _ = 2176 * (d.R + 2) ^ 3 := by ring
    have hgNum_le : (op.2.2.1.2.1 + 11) *
          sigmaGridNumCapped op.1.2.2.2.2.1 op.2.1.1 op.2.1.2.2.2 finSt.1.2.2.1 ≤
        1500 * 4 ^ 10 * (d.R + 2) ^ 13 := by
      have h1 : op.2.2.1.2.1 + 11 ≤ 43 * (d.R + 2) := by
        rw [heD_eq]; have := solveEps0Den_le_32R h; omega
      calc _ ≤ (43 * (d.R + 2)) * (34 * 4 ^ 10 * (d.R + 2) ^ 12) := Nat.mul_le_mul h1 hsig_le
        _ = 1462 * 4 ^ 10 * (d.R + 2) ^ 13 := by ring
        _ ≤ 1500 * 4 ^ 10 * (d.R + 2) ^ 13 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    have hwDen_le : finSt.2.1.1.2 ≤ (C_w + 1) * (d.R + 2) ^ d_w := by
      have h1 : finSt.2.1.1.2 ≤ max 1 witCap := hfinInv.2.2.2.2.2.2.2.1
      have hwit : witCap ≤ C_w * (d.R + 2) ^ d_w := hwitCap_le
      have hpos : 1 ≤ (d.R + 2) ^ d_w := Nat.one_le_pow _ _ hR1
      have hdist : (C_w + 1) * (d.R + 2) ^ d_w = C_w * (d.R + 2) ^ d_w + (d.R + 2) ^ d_w := by ring
      omega
    have hwK_le : finSt.2.1.1.1 ≤ C_k * (d.R + 2) ^ 3 := by
      have h1 := hfinInv.2.2.2.2.2.1
      have hE' : E ≤ d.R + 2 := by
        have : d.U / d.eps ≤ d.U := Nat.div_le_self _ _
        dsimp [E]; unfold DirectedSpectralData.R; omega
      have hL' : L ≤ d.R + 2 := by
        have : Nat.clog 2 d.R ≤ d.R := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
        rw [hL_def]; omega
      have hk3 : kCap ≤ C_k * (d.R + 2) ^ 3 := by
        calc kCap ≤ C_k * E ^ 2 * L := hkC_le.trans
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_k]; unfold envCk; omega)))
          _ ≤ C_k * (d.R + 2) ^ 2 * (d.R + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE' 2)) hL'
          _ = C_k * (d.R + 2) ^ 3 := by ring
      have hpos : 1 ≤ C_k * (d.R + 2) ^ 3 :=
        Nat.mul_pos (by dsimp only [C_k]; unfold envCk; omega) (Nat.one_le_pow _ _ hR1)
      omega
    have hlen_le : finSt.2.1.2.length ≤ C_k * (d.R + 2) ^ 4 := by
      rw [hfinInv.2.2.2.2.2.2.2.2.1, show op.1.1 = d.n from congrArg Prod.fst hop1]
      calc d.n * finSt.2.1.1.1 ≤ (d.R + 2) * (C_k * (d.R + 2) ^ 3) :=
            Nat.mul_le_mul (by unfold DirectedSpectralData.R; omega) hwK_le
        _ = C_k * (d.R + 2) ^ 4 := by ring
    have hent_le : ∀ p ∈ finSt.2.1.2,
        p.1 ≤ (C_w + 1) * (d.R + 2) ^ (d_w + 3) ∧ p.2 ≤ (C_w + 1) * (d.R + 2) ^ (d_w + 3) := by
      intro p hp
      have h1 := hfinInv.2.2.2.2.2.2.2.2.2 p hp
      rw [show op.1.2.2.2.2.2.1 = d.piTotal from congrArg (fun z => z.2.2.2.2.2.1) hop1] at h1
      have hpi' : d.piTotal ≤ (C_w + 1) * (d.R + 2) ^ (d_w + 3) := by
        have : (d.R + 2) ^ 3 ≤ (d.R + 2) ^ (d_w + 3) := Nat.pow_le_pow_right hR1 (by omega)
        exact hpi_le.trans (this.trans (Nat.le_mul_of_pos_left _ (by omega)))
      have hw' : witCap ≤ (C_w + 1) * (d.R + 2) ^ (d_w + 3) :=
        hwitCap_le.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hR1 (by omega)))
      exact ⟨h1.1.trans (max_le hpi' hw'), h1.2.trans (max_le hpi' hw')⟩
    have hpow_bm : ∀ r ≤ d_met, (d.R + 2) ^ r ≤ B_m ^ d_met := fun r hr =>
      (Nat.pow_le_pow_left hR_Bm r).trans (Nat.pow_le_pow_right hBm1 hr)
    have hCmet_w : 2176 * (C_w + 1) ≤ C_met := by dsimp only [C_met, C_w]; unfold envCmet; omega
    have hCmet_g : 1500 * 4 ^ 10 * (C_w + 1) ≤ C_met := by dsimp only [C_met, C_w]; unfold envCmet; omega
    have hCmet_k : C_k ≤ C_met := by dsimp only [C_met, C_k]; unfold envCmet; omega
    refine inputMetric_output_le _ (C_met * B_m ^ d_met) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change 1 ≤ _; nlinarith only [hCmet_ge, hBmPow1]
    · calc (op.2.2.1.2.1 * op.2.2.1.1) * finSt.2.1.1.2
          ≤ (2176 * (d.R + 2) ^ 3) * ((C_w + 1) * (d.R + 2) ^ d_w) := Nat.mul_le_mul hgDen_le hwDen_le
        _ = 2176 * (C_w + 1) * (d.R + 2) ^ (d_w + 3) := by rw [pow_add]; ring
        _ ≤ C_met * B_m ^ d_met :=
            Nat.mul_le_mul hCmet_w (hpow_bm _ (by dsimp only [d_met, d_w]; unfold envDmet; omega))
    · simp only [List.length_cons, List.length_nil]
      nlinarith only [hCmet_ge, hBmPow1]
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨?_, Nat.zero_le _⟩
        calc _ ≤ (1500 * 4 ^ 10 * (d.R + 2) ^ 13) * ((C_w + 1) * (d.R + 2) ^ d_w) :=
              Nat.mul_le_mul hgNum_le hwDen_le
          _ = 1500 * 4 ^ 10 * (C_w + 1) * (d.R + 2) ^ (d_w + 13) := by rw [pow_add]; ring
          _ ≤ C_met * B_m ^ d_met :=
              Nat.mul_le_mul hCmet_g (hpow_bm _ (by dsimp only [d_met, d_w]; unfold envDmet; omega))
      · refine ⟨hwK_le.trans (Nat.mul_le_mul hCmet_k
            (hpow_bm 3 (by dsimp only [d_met]; unfold envDmet; omega))), Nat.zero_le _⟩
    · simp only [List.length_map, List.length_range]
      exact hlen_le.trans (Nat.mul_le_mul hCmet_k
        (hpow_bm 4 (by dsimp only [d_met]; unfold envDmet; omega)))
    · intro p hp; simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      rw [List.getD_eq_getElem _ _ hi]
      have he := hent_le _ (List.getElem_mem hi)
      refine ⟨?_, ?_⟩
      · calc _ ≤ (2176 * (d.R + 2) ^ 3) * ((C_w + 1) * (d.R + 2) ^ (d_w + 3)) :=
            Nat.mul_le_mul hgDen_le he.1
          _ = 2176 * (C_w + 1) * (d.R + 2) ^ (d_w + 6) := by rw [pow_add]; ring
          _ ≤ C_met * B_m ^ d_met :=
              Nat.mul_le_mul hCmet_w (hpow_bm _ (by dsimp only [d_met, d_w]; unfold envDmet; omega))
      · calc _ ≤ (2176 * (d.R + 2) ^ 3) * ((C_w + 1) * (d.R + 2) ^ (d_w + 3)) :=
            Nat.mul_le_mul hgDen_le he.2
          _ = 2176 * (C_w + 1) * (d.R + 2) ^ (d_w + 6) := by rw [pow_add]; ring
          _ ≤ C_met * B_m ^ d_met :=
              Nat.mul_le_mul hCmet_w (hpow_bm _ (by dsimp only [d_met, d_w]; unfold envDmet; omega))
    · simp only [List.length_cons, List.length_nil, List.length_map, List.length_range]
      have h1 : 2 * finSt.2.1.2.length ≤ 2 * C_k * B_m ^ d_met :=
        (Nat.mul_le_mul_left 2 hlen_le).trans
          (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hpow_bm 4 (by dsimp only [d_met]; unfold envDmet; omega)))
      have hdist : C_met * B_m ^ d_met = (C_met - 2 * C_k - 10) * B_m ^ d_met +
          2 * C_k * B_m ^ d_met + 10 * B_m ^ d_met := by
        have : 2 * C_k + 10 ≤ C_met := by dsimp only [C_met, C_k]; unfold envCmet; omega
        have hsum : (C_met - 2 * C_k - 10) + 2 * C_k + 10 = C_met := by omega
        calc C_met * B_m ^ d_met = ((C_met - 2 * C_k - 10) + 2 * C_k + 10) * B_m ^ d_met := by rw [hsum]
          _ = _ := by ring
      omega
  · refine inputMetric_output_le _ (C_met * B_m ^ d_met) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change 0 ≤ _; exact Nat.zero_le _
    · change 1 ≤ _; nlinarith only [hCmet_ge, hBmPow1]
    · simp
    · intro _ hc; simp at hc
    · simp
    · intro _ hc; simp at hc
    · simp; nlinarith only [hCmet_ge, hBmPow1]

private theorem spectralSolveCore_embedDim
    (K : SolveConsts)
    (hCK : 1 ≤ K.C_tSk ∧ 1 ≤ K.C_mSk ∧ 1 ≤ K.C_kSk ∧ 1 ≤ K.C_tQ ∧ 1 ≤ K.C_mQ)
    (skRun : List ℕ × List ℕ → Output) (qolRun : QOLFlat × List ℕ → QOLOut)
    (x : SpectralSolveInput) (xs : List ℕ) :
    Output.embedDim (spectralSolveCoreFn K skRun qolRun (DirectedSpectralData.toFlat x.1, xs)) ≤
      envCk K * (x.1.U / x.1.eps + 1) ^ 2 * (logScale x) ^ 2 := by
  set d := x.1; have h : d.Valid := x.2
  set L := logScale x
  set E := d.U / d.eps + 1
  set C_k := envCk K
  have hL1 : 1 ≤ L := by unfold L logScale; omega
  have hE1 : 1 ≤ E := Nat.succ_pos _
  have hL12 : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right L hL1
  have hpos : 1 ≤ C_k * E ^ 2 * L ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (by dsimp only [C_k]; unfold envCk; omega) (Nat.pow_pos hE1)) (Nat.pow_pos hL1)
  obtain ⟨op, hop_eq⟩ : ∃ o : OuterParams,
      computeOuterParams K (DirectedSpectralData.toFlat d) d.piTotal = o := ⟨_, rfl⟩
  set gr : MMWUGraph :=
    ((List.ofFn fun e => (d.tail e).val, List.ofFn fun e => (d.head e).val),
     (List.ofFn d.piNum, List.ofFn d.cVNum, List.ofFn d.cENum))
  set trivPairs := trivialEmbedPairs d.n d.piTotal (List.ofFn d.piNum)
  have hob := outerParams_bounds K hCK h
  dsimp only at hob; rw [hop_eq] at hob
  obtain ⟨_, _, _, _, _, _, _, hkC_le, _, _⟩ := hob
  have henv := outerParams_envelopes K hCK h
  dsimp only at henv; rw [hop_eq] at henv
  obtain ⟨_, _, _, _, _, _, hbs_init_inv, _, _, _, _⟩ := henv
  unfold Output.embedDim
  rw [spectralSolveCoreFn_toFlat K skRun qolRun d xs op hop_eq]
  dsimp only
  split_ifs with hdag hok
  · simp only [List.getD_cons_succ, List.getD_cons_zero]; exact hpos
  · have hfinInv := bsOutput_preserves_inv skRun qolRun op gr xs _ (hbs_init_inv xs)
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    have hk1 := hfinInv.2.2.2.2.2.1
    have hk_le : op.2.2.2.2.2.1 ≤ C_k * E ^ 2 * L ^ 2 := by
      calc op.2.2.2.2.2.1 ≤ (905969664 * K.C_kSk) * E ^ 2 * L := hkC_le
        _ ≤ C_k * E ^ 2 * L ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by dsimp only [C_k]; unfold envCk; omega)) hL12
    exact hk1.trans (max_le hpos hk_le)
  · simp

private theorem spectralSolveCore_risk
    (a : ℕ) (K : SolveConsts)
    (hCK : 1 ≤ K.C_tSk ∧ 1 ≤ K.C_mSk ∧ 1 ≤ K.C_kSk ∧ 1 ≤ K.C_tQ ∧ 1 ≤ K.C_mQ)
    (skRun : List ℕ × List ℕ → Output) (qolRun : QOLFlat × List ℕ → QOLOut)
    (C_tSk0 C_mSk0 C_kSk0 C_tQ0 C_mQ0 : ℕ)
    (hC_le : C_tSk0 ≤ K.C_tSk ∧ C_mSk0 ≤ K.C_mSk ∧ C_kSk0 ≤ K.C_kSk ∧
      C_tQ0 ≤ K.C_tQ ∧ C_mQ0 ≤ K.C_mQ)
    (hSk_met_all : ∀ (S : SketchInput) (xs : List ℕ),
      inputMetric (skRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode S), xs)) ≤
        C_mSk0 * (inputMetric (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode S)) +
          inputMetric xs + PublicInput.R S + 2) ^ K.d_mSk)
    (hSk_k_all : ∀ (S : SketchInput) (xs : List ℕ),
      ((skRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode S), xs)).2.2.1.getD 0 (0, 0)).1 ≤
        C_kSk0 * S.1.D_ζ ^ 2 * logScale S)
    (hSk_risk_all : ∀ (S : SketchInput) (N : ℕ),
      C_tSk0 * PublicInput.size S * (logScale S) ^ K.d_tSk ≤ N →
      ∃ bad : List Bool → Prop,
        (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R S : ℝ) ^ (a + 16) ∧
        ∀ bs : List Bool, bs.length = N → ¬ bad bs →
          let y := skRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode S),
            bs.map fun b => if b then 1 else 0)
          y.1 = 1 ∧ SketchInput.accepts S y)
    (hQol_sound_all : ∀ (I : QOLQuery) (hI : I.Valid) (xs : List ℕ),
      (qolRun (I.toFlat, xs)).1.1 = 1 → I.Accepts hI (qolRun (I.toFlat, xs)))
    (hQol_met_all : ∀ (I : QOLQuery) (hI : I.Valid) (xs : List ℕ),
      inputMetric (qolRun (I.toFlat, xs)) ≤ C_mQ0 * (I.R + 2) ^ K.d_mQ)
    (hQol_risk_all : ∀ (I : QOLQuery) (hI : I.Valid) (N : ℕ),
      C_tQ0 * (I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) *
        (Nat.clog 2 I.R + 1) ^ K.d_tQ ≤ N →
      ∃ bad : List Bool → Prop,
        (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ (a + 16) ∧
        ∀ bs : List Bool, bs.length = N → ¬ bad bs →
          (qolRun (I.toFlat, bs.map fun b => if b then 1 else 0)).1.1 = 1)
    (x : SpectralSolveInput) (N : ℕ)
    (hN : envCtape K * PublicInput.size x * (logScale x) ^ envDtape K ≤ N) :
    ∃ bad : List Bool → Prop,
      (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N bad : ℝ) ≤
        1 / (PublicInput.R x : ℝ) ^ a ∧
      ∀ bs : List Bool, bs.length = N → ¬ bad bs →
        let y := spectralSolveCoreFn K skRun qolRun
          (DirectedSpectralData.toFlat x.1, bs.map fun b => if b then 1 else 0)
        y.1 = 1 ∧ SpectralSolveInput.accepts x y := by
  set d := x.1; have h : d.Valid := x.2
  set L := logScale x
  set E := d.U / d.eps + 1
  set C_skP := envCskP K
  set C_qSl := envCqSl K
  set d_tape := envDtape K
  set C_tape := envCtape K
  have hL_def : L = Nat.clog 2 d.R + 1 := rfl
  have hR4 : 4 ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hL1 : 1 ≤ L := by omega
  have hE1 : 1 ≤ E := Nat.succ_pos _
  obtain ⟨op, hop_eq⟩ : ∃ o : OuterParams,
      computeOuterParams K (DirectedSpectralData.toFlat d) d.piTotal = o := ⟨_, rfl⟩
  set gr : MMWUGraph :=
    ((List.ofFn fun e => (d.tail e).val, List.ofFn fun e => (d.head e).val),
     (List.ofFn d.piNum, List.ofFn d.cVNum, List.ofFn d.cENum))
  set gF : FlatGraph := ((d.n, d.m), (List.ofFn fun e => (d.tail e).val,
    List.ofFn fun e => (d.head e).val))
  set topo := sccTopo gF
  set intraSum := sumListFn d.m topo.2.2
  have hob := outerParams_bounds K hCK h
  dsimp only at hob; rw [hop_eq] at hob
  obtain ⟨hop1, hop2, hop3, hop4, hT_eq, hBst_le, hT_le, _, hskSl_le, _⟩ := hob
  have henv := outerParams_envelopes K hCK h
  dsimp only at henv; rw [hop_eq] at henv
  obtain ⟨_, _, _, hqolSl_le, _, _, _, hkCap_eq, hskSl_eq, hqolSl_eq, hwitCap_eq⟩ := henv
  set kCap := op.2.2.2.2.2.1
  set skSl := op.2.2.2.2.2.2.1
  set qolSl := op.2.2.2.2.2.2.2.1
  set witCap := op.2.2.2.2.2.2.2.2
  set T := op.2.2.2.2.1
  set Bst := op.2.1.2.2.1
  set skArg := 200 * (T + 1) * (d.n + d.m + 1) + skSl + 3 * ((d.R + 2) ^ 26) + 100
  set yCap := K.C_mSk * (skArg ^ K.d_mSk)
  set qolRCap := 100000000 * ((d.R + kCap + yCap + 2) ^ 14)
  by_cases hdag : intraSum = 0
  · refine ⟨fun _ => False, ?_, fun bs _ _ => ?_⟩
    · have h0 : tapeFraction N (fun _ => False) = 0 := by unfold tapeFraction; simp
      rw [h0]; simp only [Rat.cast_zero]; positivity
    · dsimp only
      rw [spectralSolveCoreFn_toFlat K skRun qolRun d _ op hop_eq]
      dsimp only
      rw [if_pos hdag]
      refine ⟨rfl, ?_⟩
      let G : BlockFlow.Digraph d.n d.m := { tail := d.tail, head := d.head }
      have ht := sccTopo_spec G gF (FlatGraph.ofDigraph_spec G)
      have hno_intra : ∀ e : Fin d.m, topo.2.2.getD e.val 0 = 0 := fun e =>
        (sumListFn_eq_zero_iff d.m topo.2.2).mp hdag e.val e.isLt
      have hstrict : ∀ e : Fin d.m,
          topo.2.1.getD (d.tail e).val 0 < topo.2.1.getD (d.head e).val 0 := by
        intro e
        have hle : topo.2.1.getD (d.tail e).val 0 ≤ topo.2.1.getD (d.head e).val 0 := ht.topo e
        have hne : topo.2.1.getD (d.tail e).val 0 ≠ topo.2.1.getD (d.head e).val 0 := by
          intro heq
          have h1 : topo.2.2.getD e.val 0 = 1 := (ht.intra_iff e).mpr heq
          have h0 := hno_intra e
          omega
        exact lt_of_le_of_ne hle hne
      exact dag_trivialSolve_accepts x (fun v => topo.2.1.getD v.val 0) hstrict
  · have hblk_need : Bst * (T * (skSl + qolSl)) ≤ N := by
      have hE35 : E ^ 3 ≤ E ^ 5 := Nat.pow_le_pow_right hE1 (by decide)
      have hsk1 : skSl ≤ C_skP * (d.n + d.m + 1) * E ^ 5 * L ^ (d_tape - 2) :=
        hskSl_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by dsimp only [d_tape]; unfold envDtape; omega)))
      have hq1 : qolSl ≤ C_qSl * (d.n + d.m + 1) * E ^ 5 * L ^ (d_tape - 2) := by
        calc qolSl ≤ C_qSl * (d.n + d.m + 1) * E ^ 3 * L ^ (K.d_tQ + 1) := hqolSl_le
          _ ≤ C_qSl * (d.n + d.m + 1) * E ^ 5 * L ^ (d_tape - 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hE35)
                (Nat.pow_le_pow_right hL1 (by dsimp only [d_tape]; unfold envDtape; omega))
      have hsum_sl : skSl + qolSl ≤ (C_skP + C_qSl + 2) * (d.n + d.m + 1) * E ^ 5 * L ^ (d_tape - 2) := by
        have hdist : (C_skP + C_qSl + 2) * (d.n + d.m + 1) * E ^ 5 * L ^ (d_tape - 2) =
            C_skP * (d.n + d.m + 1) * E ^ 5 * L ^ (d_tape - 2) +
            C_qSl * (d.n + d.m + 1) * E ^ 5 * L ^ (d_tape - 2) +
            2 * ((d.n + d.m + 1) * E ^ 5 * L ^ (d_tape - 2)) := by ring
        omega
      have hdt_eq : L ^ (d_tape - 2) * L * L = L ^ d_tape := by
        rw [← pow_succ, ← pow_succ]; congr 1; dsimp only [d_tape]; unfold envDtape; omega
      calc Bst * (T * (skSl + qolSl))
          ≤ (30 * L) * ((34848 * E ^ 2 * L) *
              ((C_skP + C_qSl + 2) * (d.n + d.m + 1) * E ^ 5 * L ^ (d_tape - 2))) :=
            Nat.mul_le_mul hBst_le (Nat.mul_le_mul hT_le hsum_sl)
        _ = C_tape * ((d.n + d.m + 1) * E ^ 7) * (L ^ (d_tape - 2) * L * L) := by
            dsimp only [C_tape, envCtape, C_skP, C_qSl]; ring
        _ = C_tape * PublicInput.size x * L ^ d_tape := by rw [hdt_eq]; rfl
        _ ≤ N := hN
    have hMMWU : ∀ (j off0 N' : ℕ), j ≤ sigmaGridJMax d →
        off0 + op.2.2.2.2.1 * (op.2.2.2.2.2.2.1 + op.2.2.2.2.2.2.2.1) ≤ N' →
        let par : MMWUParams := (outerToMMWUScalars op (sigmaGridNum d j), gr)
        ∃ bad : List Bool → Prop,
          (tapeFraction N' bad : ℝ) ≤ 2 * (mmwuRoundCount d.n d.U d.eps : ℝ) / (d.R : ℝ) ^ (a + 16) ∧
          ∀ bs : List Bool, bs.length = N' → ¬ bad bs →
            let out := (mmwuCheckKeepFn skRun qolRun (off0, par, bs.map fun b => if b then 1 else 0)).2
            out.1.1 = 1 ∧ (out.1.2 = 1 ∨ out.1.2 = 2) ∧
            (out.1.2 = 1 →
              let witK := out.2.1.1; let witDen := out.2.1.2; let witPairs := out.2.2
              1 ≤ witK ∧ witK ≤ par.1.2.2.1 ∧ 0 < witDen ∧ witPairs.length = d.n * witK ∧
              let fTilde : Fin d.n → Fin witK → ℝ := fun v c =>
                readNumber witDen (witPairs.getD (v.val * witK + c.val) (0, 0))
              IsCentred (d.toMeasure h) fTilde ∧ 0 < normSq (d.toMeasure h) fTilde ∧
              IsBalanced (d.toMeasure h) (8 * d.effKappa / solveEps0Real d.U d.eps)
                (normalizeEmbed (d.toMeasure h) fTilde) ∧
              embedCost d.toDigraph (d.toCapacities h) (normalizeEmbed (d.toMeasure h) fTilde) ≤
                (1 + 11 * solveEps0Real d.U d.eps) * sigmaGrid d j) ∧
            (out.1.2 = 2 → sigmaGrid d j ≤ d.targetGamma h) := by
      intro j off0 N' hj hN' par
      have hσN_pos : 1 ≤ sigmaGridNum d j := by
        unfold sigmaGridNum
        exact Nat.mul_pos (Nat.mul_pos h.delta_pos (Nat.one_le_pow _ 2 (by decide)))
          (by have := sigmaGridB_pos d; omega)
      have hpar_eq :
          let sc := par.1; let g := par.2
          sc.1.1.1 = d.n ∧ sc.1.1.2.1 = d.m ∧ sc.1.1.2.2.1 = d.U ∧ sc.1.1.2.2.2 = d.piTotal ∧
          sc.1.2.1 = sigmaGridNum d j ∧ sc.1.2.2.1 = sigmaGridDen d ∧
          sc.1.2.2.2.1 = solveEps0Den d.U d.eps ∧ sc.1.2.2.2.2 = solveDZeta d.U d.eps ∧
          sc.2.1.1 = solveEffKappaNum d ∧ sc.2.1.2.1 = solveEffKappaDen d ∧
          sc.2.1.2.2.1 = solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps) ∧
          sc.2.1.2.2.2 = mmwuRoundCount d.n d.U d.eps ∧
          g = gr :=
        ⟨congrArg Prod.fst hop1, congrArg (fun z => z.2.1) hop1,
         congrArg (fun z => z.2.2.1) hop1, congrArg (fun z => z.2.2.2.2.2.1) hop1,
         rfl, congrArg Prod.fst hop3, congrArg (fun z => z.2.1) hop3,
         congrArg (fun z => z.2.2.1) hop3, congrArg (fun z => z.2.2.2.1) hop3,
         congrArg (fun z => z.2.2.2.2) hop3, hop4, hT_eq, rfl⟩
      refine mmwuCheck_risk_and_soundness (a + 16) yCap h hj par hpar_eq hN' ?_
        hQol_sound_all ?_ ?_
      · intro t xH dH ht hxC hdC D_h S hS
        have hneed_sk : C_tSk0 * PublicInput.size (⟨S, hS⟩ : SketchInput) *
            (logScale (⟨S, hS⟩ : SketchInput)) ^ K.d_tSk ≤ skSl := by
          have hsz := mmwuSketchSize_le h hσN_pos (sigmaGridDen_pos h) (solveDHist_pos h) ht xH dH
          have hlg := mmwuSketchLog_le h hj ht hxC hdC
          rw [hskSl_eq]
          have hsz' : PublicInput.size (⟨S, hS⟩ : SketchInput) ≤
              200000000000000 * (d.n + d.m + 1) * E ^ 5 * (L * L) := by
            dsimp only [S, D_h, E]; rw [hL_def]; simpa only [sq] using hsz
          exact Nat.mul_le_mul (Nat.mul_le_mul hC_le.1 hsz') (Nat.pow_le_pow_left hlg _)
        obtain ⟨bad, hfr, hok⟩ := hSk_risk_all ⟨S, hS⟩ skSl hneed_sk
        have hRge : (d.R : ℝ) ≤ (PublicInput.R (⟨S, hS⟩ : SketchInput) : ℝ) := by
          exact_mod_cast (mmwuSketchR_le_poly h hj ht hxC hdC).1
        have hRpos : (0 : ℝ) < (d.R : ℝ) ^ (a + 16) := pow_pos (by exact_mod_cast (by omega : 0 < d.R)) _
        refine ⟨bad, hfr.trans (one_div_le_one_div_of_le hRpos (pow_le_pow_left₀ (by positivity) hRge _)),
          fun bs hbs hnb => ?_⟩
        have hres := hok bs hbs hnb
        have hk_bd := hSk_k_all ⟨S, hS⟩ (bs.map fun b => if b then 1 else 0)
        have hlg := mmwuSketchLog_le h hj ht hxC hdC
        have hk_le : C_kSk0 * S.D_ζ ^ 2 * logScale (⟨S, hS⟩ : SketchInput) ≤ kCap := by
          rw [hkCap_eq]; change C_kSk0 * (solveDZeta d.U d.eps) ^ 2 * _ ≤ _
          rw [sq]
          exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hC_le.2.2.1) hlg
        exact ⟨hres.1, hres.2, hk_bd.trans hk_le⟩
      · intro k yP hk1 hkLe hyB I hI
        have hkLe' : k ≤ kCap := hkLe
        have hIR_b := recenterNormQolQuery_R_le h hj hk1 yP hyB
        have hIR_cap : I.R ≤ qolRCap :=
          hIR_b.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 14))
        have hneed_q : C_tQ0 * (I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) *
            (Nat.clog 2 I.R + 1) ^ K.d_tQ ≤ qolSl := by
          rw [hqolSl_eq]
          have h1 : I.k * (I.n + I.m) + 1 ≤ kCap * (d.n + d.m) + 1 := by
            change k * (d.n + d.m) + 1 ≤ _; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hkLe') 1
          have h2 : Nat.clog 2 I.R + 1 ≤ Nat.clog 2 qolRCap + 1 :=
            Nat.add_le_add_right (Nat.clog_mono_right 2 hIR_cap) 1
          exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hC_le.2.2.2.1 h1))
            (Nat.pow_le_pow_left h2 _)
        obtain ⟨bad, hfr, hok⟩ := hQol_risk_all I hI qolSl hneed_q
        have hRge : (d.R : ℝ) ≤ (I.R : ℝ) := by exact_mod_cast hIR_b.1
        have hRpos : (0 : ℝ) < (d.R : ℝ) ^ (a + 16) := pow_pos (by exact_mod_cast (by omega : 0 < d.R)) _
        refine ⟨bad, hfr.trans (one_div_le_one_div_of_le hRpos (pow_le_pow_left₀ (by positivity) hRge _)),
          fun bs hbs hnb => ?_⟩
        have h1 := hok bs hbs hnb
        have hmet := hQol_met_all I hI (bs.map fun b => if b then 1 else 0)
        have hmet_cap : inputMetric (qolRun (I.toFlat, bs.map fun b => if b then 1 else 0)) ≤ witCap := by
          rw [hwitCap_eq]
          exact hmet.trans (Nat.mul_le_mul hC_le.2.2.2.2 (Nat.pow_le_pow_left (by omega) _))
        have hent := qolOut_entries_le_inputMetric (qolRun (I.toFlat, bs.map fun b => if b then 1 else 0))
        exact ⟨h1, hent.1.trans hmet_cap, fun p hp =>
          ⟨(hent.2 p hp).1.trans hmet_cap, (hent.2 p hp).2.trans hmet_cap⟩⟩
      · intro t xH dH sl ht hxC hdC hsl_len hsl_01 D_h S y
        have hS : S.Valid := mkMMWUSketchInstance_valid h hσN_pos (sigmaGridDen_pos h)
          (solveDHist_pos h) xH dH
        have hmet := hSk_met_all ⟨S, hS⟩ sl
        have hSR : S.R ≤ (d.R + 2) ^ 26 := (mmwuSketchR_le_poly h hj ht hxC hdC).2
        have hraw_met : inputMetric (Formalgo.Code.encode (Value := ℕ) S.sections) ≤
            100 * (mmwuRoundCount d.n d.U d.eps + 1) * (d.n + d.m + 1) + (d.R + 2) ^ 26 + 50 :=
          emitSketchStream_inputMetric_le h hj ht xH dH hxC hdC
        have hsl_len' : sl.length = skSl := hsl_len
        have hsl_met : inputMetric sl ≤ skSl + 2 := by
          refine inputMetric_listNat_le _ _ (by omega) fun w hm => ?_
          have := hsl_01 w hm; omega
        have harg_s : inputMetric (Formalgo.Code.encode (Value := ℕ) S.sections) +
            inputMetric sl + PublicInput.R (⟨S, hS⟩ : SketchInput) + 2 ≤ skArg := by
          dsimp only [skArg]; change _ + _ + S.R + 2 ≤ _; rw [hT_eq]
          have h200 : 100 * (mmwuRoundCount d.n d.U d.eps + 1) * (d.n + d.m + 1) ≤
              200 * (mmwuRoundCount d.n d.U d.eps + 1) * (d.n + d.m + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          omega
        have hy_le : inputMetric y ≤ yCap :=
          hmet.trans (Nat.mul_le_mul hC_le.2.1 (Nat.pow_le_pow_left harg_s _))
        intro idx
        exact ⟨(output_entries_le_inputMetric y idx).1.trans hy_le,
               (output_entries_le_inputMetric y idx).2.trans hy_le⟩
    obtain ⟨bad, hfr, hok⟩ := bs_risk_and_soundness (a + 16) x op gr
      (congrArg (fun z => z.2.2.2.2.1) hop1)
      (congrArg Prod.fst hop2)
      (congrArg (fun z => z.2.1) hop2)
      (congrArg (fun z => z.2.2.1) hop2)
      (congrArg (fun z => z.2.2.2) hop2)
      (congrArg Prod.fst hop3)
      (congrArg (fun z => z.2.1) hop3)
      hblk_need hMMWU
    refine ⟨bad, ?_, fun bs hbs hnb => ?_⟩
    · have hBst_eq : Bst = binarySearchSteps d := congrArg (fun z => z.2.2.1) hop2
      have hBst_R : Bst ≤ 30 * d.R := hBst_le.trans (Nat.mul_le_mul_left 30 (by
        have : Nat.clog 2 d.R ≤ d.R - 1 :=
          Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := d.R - 1); omega)
        omega))
      have hT_R : T ≤ 34848 * d.R ^ 3 := by
        have hE_R : E ≤ d.R := by
          have : d.U / d.eps ≤ d.U := Nat.div_le_self _ _
          dsimp [E]; unfold DirectedSpectralData.R; omega
        have hL_R : L ≤ d.R := by
          have : Nat.clog 2 d.R ≤ d.R - 1 :=
            Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := d.R - 1); omega)
          rw [hL_def]; omega
        calc T ≤ 34848 * E ^ 2 * L := hT_le
          _ ≤ 34848 * d.R ^ 2 * d.R := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE_R 2)) hL_R
          _ = 34848 * d.R ^ 3 := by ring
      have hprod_le : Bst * (2 * T) ≤ d.R ^ 16 := by
        have h12 : 2100000 ≤ d.R ^ 12 := by
          have : 4 ^ 12 ≤ d.R ^ 12 := Nat.pow_le_pow_left hR4 12
          have : 2100000 ≤ 4 ^ 12 := by decide
          omega
        calc Bst * (2 * T) ≤ (30 * d.R) * (2 * (34848 * d.R ^ 3)) :=
              Nat.mul_le_mul hBst_R (Nat.mul_le_mul_left 2 hT_R)
          _ = 2090880 * d.R ^ 4 := by ring
          _ ≤ 2100000 * d.R ^ 4 := Nat.mul_le_mul_right _ (by decide)
          _ ≤ d.R ^ 12 * d.R ^ 4 := Nat.mul_le_mul_right _ h12
          _ = d.R ^ 16 := by ring
      have hR_pos : (0 : ℝ) < (d.R : ℝ) := by exact_mod_cast (by omega : 0 < d.R)
      have hprod_r : (binarySearchSteps d : ℝ) * (2 * (mmwuRoundCount d.n d.U d.eps : ℝ)) ≤
          (d.R : ℝ) ^ 16 := by
        rw [← hBst_eq, ← hT_eq]; exact_mod_cast hprod_le
      change (tapeFraction N bad : ℝ) ≤ 1 / (d.R : ℝ) ^ a
      refine hfr.trans ?_
      have hrew : (binarySearchSteps d : ℝ) *
            (2 * (mmwuRoundCount d.n d.U d.eps : ℝ) / (d.R : ℝ) ^ (a + 16)) =
          ((binarySearchSteps d : ℝ) * (2 * (mmwuRoundCount d.n d.U d.eps : ℝ))) /
            ((d.R : ℝ) ^ a * (d.R : ℝ) ^ 16) := by
        rw [pow_add]; ring
      rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hprod_r, pow_pos hR_pos a]
    · obtain ⟨hfl0, hacc⟩ := hok bs hbs hnb
      dsimp only
      rw [spectralSolveCoreFn_toFlat K skRun qolRun d _ op hop_eq]
      dsimp only
      rw [if_neg hdag, if_pos hfl0]
      exact ⟨rfl, hacc⟩

/-! ## 7. Master Theorems: `spectralSolveCoreRegion` & `tSpectralSolve` -/

/-- **Master Reusable Compiled Solver Core (`spectralSolveCoreRegion`)**:
takes flat in-memory `DirectedSpectralFlat × List ℕ → Output` and returns a balanced
`(1 + ε, δ)`-optimal spectral embedding (with `Output.embedDim = O((U/eps)^2 · (log R)^2)`)
in `Õ((n + m + 1) · (U / eps + 1)^7)` word-RAM time with Monte Carlo risk `≤ 1 / R^a`. -/
theorem spectralSolveCoreRegion (a : ℕ) :
    ∃ (run : DirectedSpectralFlat × List ℕ → Output)
      (R_reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost C_met d_met C_k d_k : ℕ),
      ∀ (x : SpectralSolveInput),
        let tapeNeed := C_tape * PublicInput.size x * (logScale x) ^ d_tape
        (∀ xs : List ℕ, (run (DirectedSpectralData.toFlat x.1, xs)).1 = 0 ∨
          (run (DirectedSpectralData.toFlat x.1, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          R_reg.plan.cost (DirectedSpectralData.toFlat x.1, xs) ≤
            C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) ∧
        (∀ xs : List ℕ,
          inputMetric (run (DirectedSpectralData.toFlat x.1, xs)) ≤
            C_met * (inputMetric (DirectedSpectralData.toFlat x.1) + inputMetric xs +
              PublicInput.R x + 2) ^ d_met) ∧
        (∀ xs : List ℕ,
          Output.embedDim (run (DirectedSpectralData.toFlat x.1, xs)) ≤
            C_k * (x.1.U / x.1.eps + 1) ^ d_k * (logScale x) ^ d_k) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N bad : ℝ) ≤
              1 / (PublicInput.R x : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              let y := run (DirectedSpectralData.toFlat x.1, bs.map fun b => if b then 1 else 0)
              y.1 = 1 ∧ SpectralSolveInput.accepts x y) := by
  obtain ⟨skRun, skReg, C_tSk0, d_tSk, C_cSk0, d_cSk, C_mSk0, d_mSk, C_kSk0, hSk⟩ :=
    sketchRegion (a + 16)
  obtain ⟨qolRun, qolReg, C_tQ0, d_tQ, C_cQ0, d_cQ, C_mQ0, d_mQ, hQol⟩ :=
    qolOracleRegion (a + 16)
  let K : SolveConsts :=
    { C_tSk := max 1 C_tSk0
      d_tSk := d_tSk
      C_mSk := max 1 C_mSk0
      d_mSk := d_mSk
      C_kSk := max 1 C_kSk0
      C_tQ := max 1 C_tQ0
      d_tQ := d_tQ
      C_mQ := max 1 C_mQ0
      d_mQ := d_mQ }
  have hCK : 1 ≤ K.C_tSk ∧ 1 ≤ K.C_mSk ∧ 1 ≤ K.C_kSk ∧ 1 ≤ K.C_tQ ∧ 1 ≤ K.C_mQ :=
    ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
  have hCle : C_tSk0 ≤ K.C_tSk ∧ C_mSk0 ≤ K.C_mSk ∧ C_kSk0 ≤ K.C_kSk ∧
      C_tQ0 ≤ K.C_tQ ∧ C_mQ0 ≤ K.C_mQ :=
    ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
  refine ⟨spectralSolveCoreFn K skRun qolRun, spectralSolveCoreRegionImpl K skReg qolReg,
    envCtape K, envDtape K, envCcost K (max 1 C_cSk0) d_cSk (max 1 C_cQ0) d_cQ,
    envDcost K d_cSk d_cQ, envCmet K, envDmet K, envCk K, 2, ?_⟩
  intro x
  refine ⟨fun xs => by unfold spectralSolveCoreFn spectralSolveCoreBody; dsimp only; split_ifs <;> simp,
    fun xs => spectralSolveCore_cost K hCK skReg qolReg C_cSk0 d_cSk C_mSk0 C_cQ0 d_cQ
      hCle.2.1 (fun S xs' => (hSk S).2.1 xs') (fun S xs' => (hSk S).2.2.1 xs')
      (fun I hI xs' => (hQol I hI).2.2.1 xs') x xs,
    fun xs => spectralSolveCore_metric K hCK skRun qolRun x xs,
    fun xs => spectralSolveCore_embedDim K hCK skRun qolRun x xs,
    fun N hN => spectralSolveCore_risk a K hCK skRun qolRun C_tSk0 C_mSk0 C_kSk0 C_tQ0 C_mQ0
      hCle (fun S xs' => (hSk S).2.2.1 xs') (fun S xs' => (hSk S).2.2.2.1 xs')
      (fun S N' hN' => (hSk S).2.2.2.2 N' hN') (fun I hI xs' h1 => (hQol I hI).1 xs' h1)
      (fun I hI xs' => (hQol I hI).2.2.2.1 xs') (fun I hI N' hN' => (hQol I hI).2.2.2.2 N' hN')
      x N hN⟩

/-- **Theorem 5.1 (`tSpectralSolve`)**: Balanced reweighted spectral solver in
`Õ((n + m + 1) · (U / eps + 1)^7)` Monte Carlo word-RAM time with failure probability `≤ R⁻ᵃ`. -/
theorem tSpectralSolve (a : ℕ) : TSpectralSolve a := by
  obtain ⟨coreRun, coreReg, C_tape, d_tape, C_c0, d_cost, _, _, _, _, hCore⟩ :=
    spectralSolveCoreRegion a
  let fullRun : List ℕ × List ℕ → Output := fun p => coreRun (parseDirectedSpectral p.1, p.2)
  let fullReg : VerifiedRegion fullRun :=
    ((parseDirectedSpectralRegion.first (List ℕ)).thenDo coreReg).congr (fun _ => rfl)
  let C_cost := 30 + C_c0
  refine solvesNearLinearMC_of_region fullReg C_tape d_tape C_cost d_cost 20 2 9
    (fun x => by
      change 1 ≤ (x.1.n + x.1.m + 1) * (x.1.U / x.1.eps + 1) ^ 7
      exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _)))
    (fun x => by change 2 ≤ 2 * (2 + x.1.n + x.1.m + x.1.U); omega)
    (fun x => by
      change (x.1.n + x.1.m + 1) * (x.1.U / x.1.eps + 1) ^ 7 ≤ (2 * (2 + x.1.n + x.1.m + x.1.U) + 2) ^ 9
      set R2 := 2 * (2 + x.1.n + x.1.m + x.1.U) + 2
      have h1 : x.1.n + x.1.m + 1 ≤ R2 := by dsimp [R2]; omega
      have h2 : x.1.U / x.1.eps + 1 ≤ R2 := by
        have : x.1.U / x.1.eps ≤ x.1.U := Nat.div_le_self _ _
        dsimp [R2]; omega
      have h3 : 1 ≤ R2 := by dsimp [R2]; omega
      calc (x.1.n + x.1.m + 1) * (x.1.U / x.1.eps + 1) ^ 7
          ≤ R2 * R2 ^ 7 := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 7)
        _ ≤ R2 * R2 ^ 7 * R2 := Nat.le_mul_of_pos_right _ h3
        _ = R2 ^ 9 := by ring)
    (fun x => by
      have h1 := spectralSolve_encode_len_le x
      have hlog1 : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ (by unfold logScale; omega)
      have hsz : x.1.n + x.1.m + 1 ≤ PublicInput.size x := by
        change x.1.n + x.1.m + 1 ≤ (x.1.n + x.1.m + 1) * (x.1.U / x.1.eps + 1) ^ 7
        exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
      calc (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length
          ≤ 16 * (x.1.n + x.1.m + 1) := h1
        _ ≤ 20 * (PublicInput.size x + 1) * 1 := by omega
        _ ≤ 20 * (PublicInput.size x + 1) * (logScale x) ^ 2 := Nat.mul_le_mul_left _ hlog1)
    (fun x => by
      refine (spectralSolve_encode_metric_le x).trans ?_
      exact Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (by omega) 2))
    (fun x xs => by
      have henc : PublicInput.encode x = x.1.sections := rfl
      have hparse := parseDirectedSpectral_eq x.1
      have hpc := parseDirectedSpectralRegion_cost (Formalgo.Code.encode (Value := ℕ) x.1.sections)
      have hhdr : (Formalgo.Code.encode (Value := ℕ) x.1.sections).getD 3 0 = x.1.n ∧
          (Formalgo.Code.encode (Value := ℕ) x.1.sections).getD 4 0 = x.1.m := by
        have h1 := congrArg (fun f : DirectedSpectralFlat => (f.1.1, f.1.2.1)) hparse
        simpa only [parseDirectedSpectral, DirectedSpectralData.toFlat, Prod.mk.injEq] using h1
      have hcc := (hCore x).2.1 xs
      have hlog1 : 1 ≤ (logScale x) ^ d_cost := Nat.one_le_pow _ _ (by unfold logScale; omega)
      have hnm : x.1.n + x.1.m + 1 ≤ PublicInput.size x := by
        change x.1.n + x.1.m + 1 ≤ (x.1.n + x.1.m + 1) * (x.1.U / x.1.eps + 1) ^ 7
        exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
      dsimp only [fullReg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
        VerifiedRegion.first_cost]
      rw [henc, hparse]
      dsimp only at hpc; rw [hhdr.1, hhdr.2] at hpc
      have hparse_le : parseDirectedSpectralRegion.plan.cost
          (Formalgo.Code.encode (Value := ℕ) x.1.sections) ≤
          30 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
        le_trans (by omega : _ ≤ 30 * (PublicInput.size x + xs.length + 1))
          (Nat.le_mul_of_pos_right _ hlog1)
      have hdist : 30 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
          C_c0 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost =
          C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
        dsimp [C_cost]; ring
      omega)
    (fun x N hN => by
      obtain ⟨bad, hfr, hok⟩ := (hCore x).2.2.2.2 N hN
      refine ⟨bad, hfr, fun bs hbs hnb => ?_⟩
      dsimp only [fullRun]
      have henc : PublicInput.encode x = x.1.sections := rfl
      rw [henc, parseDirectedSpectral_eq x.1]
      exact hok bs hbs hnb)

end BlockFlow.Word.DirectedSpectral
