import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SpectralSolveMMWU
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.RoundRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SCCTopo
import BlockFlow.MaxFlow.Public.WriteConstants

set_option linter.all false

/-!
# Compiled Word-RAM Helpers for `SpectralSolveRegion` (`SpectralSolvePrep.lean`)

Provides clean, fast-compiling `VerifiedRegion` primitives composed by `SpectralSolveRegion.lean`:
1. `parseDirectedSpectralRegion`: `O(n + m + 1)` parser matching `parseDirectedSpectral`.
2. `sumListKeepRegion`: `O(len + 1)` list-prefix sum (used for `piTotal` and DAG `intraMask`).
3. `trivialEmbedPairsKeepRegion`: `O(n + 1)` 1D balanced embedding builder matching `trivialEmbedPairs`.
4. `sigmaGridNumCappedRegion`: `O(log powCap + 1)` grid numerator via `cappedDyadicRegion`.
5. `scaleWitPairsRegion`: `O(len + 1)` pair-scaling region for final witness packing.
6. `computeOuterParamsKeepRegion`: `O(n + log R + 1)` precomputation of all outer binary-search
   and MMWU parameters from `DirectedSpectralFlat` and compile-time `SolveConsts`.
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
open BlockFlow.MaxFlow.Public.Write
open BlockFlow.Word.Exit.Pass

/-! ## 1. Compiled Stream Parser (`parseDirectedSpectralRegion`) -/

private abbrev DSHdr := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev DSParseSt := DSHdr × List ℕ

private def dsExtractHdr (raw : List ℕ) : DSParseSt :=
  ((raw.getD 3 0, raw.getD 4 0, raw.getD 5 0, raw.getD 6 0,
    raw.getD 7 0, raw.getD 8 0, raw.getD 9 0), raw)

private def dsEdgeWork (s : DSParseSt) : ℕ := 3 * s.1.2.1 + 4
private instance : Growth dsEdgeWork := by unfold dsEdgeWork; infer_instance
private def dsVertWork (s : DSParseSt) : ℕ := 3 * s.1.1 + 4
private instance : Growth dsVertWork := by unfold dsVertWork; infer_instance

private def dsTailEntry (s : DSParseSt) (e : ℕ) : ℕ := s.2.getD (11 + 4 * e + 1) 0
private def dsHeadEntry (s : DSParseSt) (e : ℕ) : ℕ := s.2.getD (11 + 4 * e + 2) 0
private def dsCEEntry (s : DSParseSt) (e : ℕ) : ℕ := s.2.getD (11 + 4 * e + 3) 0
private def dsPiEntry (s : DSParseSt) (v : ℕ) : ℕ := s.2.getD ((11 + 4 * s.1.2.1) + 1 + 3 * v + 1) 0
private def dsCVEntry (s : DSParseSt) (v : ℕ) : ℕ := s.2.getD ((11 + 4 * s.1.2.1) + 1 + 3 * v + 2) 0

private noncomputable def dsTailReg :
    VerifiedRegion (fun s : DSParseSt => (s, (List.range s.1.2.1).map (dsTailEntry s))) :=
  verified_bounded(Algorithm.fillRows (fun s : DSParseSt => s.1.2.1) dsTailEntry,
    dsEdgeWork, fill_cost (fun s : DSParseSt => s.1.2.1) dsTailEntry)
private noncomputable def dsHeadReg :
    VerifiedRegion (fun s : DSParseSt => (s, (List.range s.1.2.1).map (dsHeadEntry s))) :=
  verified_bounded(Algorithm.fillRows (fun s : DSParseSt => s.1.2.1) dsHeadEntry,
    dsEdgeWork, fill_cost (fun s : DSParseSt => s.1.2.1) dsHeadEntry)
private noncomputable def dsCEReg :
    VerifiedRegion (fun s : DSParseSt => (s, (List.range s.1.2.1).map (dsCEEntry s))) :=
  verified_bounded(Algorithm.fillRows (fun s : DSParseSt => s.1.2.1) dsCEEntry,
    dsEdgeWork, fill_cost (fun s : DSParseSt => s.1.2.1) dsCEEntry)
private noncomputable def dsPiReg :
    VerifiedRegion (fun s : DSParseSt => (s, (List.range s.1.1).map (dsPiEntry s))) :=
  verified_bounded(Algorithm.fillRows (fun s : DSParseSt => s.1.1) dsPiEntry,
    dsVertWork, fill_cost (fun s : DSParseSt => s.1.1) dsPiEntry)
private noncomputable def dsCVReg :
    VerifiedRegion (fun s : DSParseSt => (s, (List.range s.1.1).map (dsCVEntry s))) :=
  verified_bounded(Algorithm.fillRows (fun s : DSParseSt => s.1.1) dsCVEntry,
    dsVertWork, fill_cost (fun s : DSParseSt => s.1.1) dsCVEntry)

private noncomputable def parseDSS1Reg :
    VerifiedRegion (fun raw : List ℕ =>
      let st := dsExtractHdr raw
      (st, (List.range st.1.2.1).map (dsTailEntry st),
           (List.range st.1.2.1).map (dsHeadEntry st),
           (List.range st.1.2.1).map (dsCEEntry st))) :=
  (verified_moving_action(dsExtractHdr)
    |>.thenDo dsTailReg
    |>.thenDo (dsHeadReg.first (List ℕ))
    |>.thenDo (verified_moving_action(fun z : (DSParseSt × List ℕ) × List ℕ =>
      (z.1.1, (z.2, z.1.2))))
    |>.thenDo (dsCEReg.first (List ℕ × List ℕ))
    |>.thenDo (verified_moving_action(fun z : (DSParseSt × List ℕ) × (List ℕ × List ℕ) =>
      (z.1.1, z.2.1, z.2.2, z.1.2)))).congr (fun _ => rfl)

private noncomputable def parseDSS2Reg :
    VerifiedRegion (fun z : DSParseSt × List ℕ × List ℕ × List ℕ =>
      ((z.1.1, (z.2.1, z.2.2.1, z.2.2.2,
        (List.range z.1.1.1).map (dsPiEntry z.1),
        (List.range z.1.1.1).map (dsCVEntry z.1))) : DirectedSpectralFlat)) :=
  ((dsPiReg.first (List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action(fun z : (DSParseSt × List ℕ) × (List ℕ × List ℕ × List ℕ) =>
      (z.1.1, (z.2.1, z.2.2.1, z.2.2.2, z.1.2))))
    |>.thenDo (dsCVReg.first (List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action(fun z :
        (DSParseSt × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ) =>
      ((z.1.1.1, (z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2, z.1.2)) : DirectedSpectralFlat)))).congr
    (fun _ => rfl)

/-- Compiled `O(n + m + 1)` parser from flat `Code.encode d.sections` to `DirectedSpectralFlat`. -/
noncomputable def parseDirectedSpectralRegion : VerifiedRegion parseDirectedSpectral :=
  (parseDSS1Reg.thenDo parseDSS2Reg).congr (fun _ => rfl)

theorem parseDirectedSpectralRegion_cost (raw : List ℕ) :
    let n := raw.getD 3 0
    let m := raw.getD 4 0
    parseDirectedSpectralRegion.plan.cost raw ≤ 6 * n + 9 * m + 30 := by
  dsimp only [parseDirectedSpectralRegion, parseDSS1Reg, parseDSS2Reg,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((1 + (3 * raw.getD 4 0 + 4)) + (3 * raw.getD 4 0 + 4)) + 1) +
    (3 * raw.getD 4 0 + 4) + 1) +
    (((3 * raw.getD 3 0 + 4) + 1) + (3 * raw.getD 3 0 + 4) + 1) ≤ _
  omega

/-! ## 2. Prefix Sum Keep Region (`sumListKeepRegion`) -/

def sumListFn (len : ℕ) (L : List ℕ) : ℕ :=
  (List.range len).foldl (fun acc i => acc + L.getD i 0) 0

private def sumListStep (z : ℕ × List ℕ) (acc i : ℕ) : ℕ := acc + z.2.getD i 0
private def sumListWork (z : (ℕ × List ℕ) × ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth sumListWork := by unfold sumListWork; infer_instance

private noncomputable def sumListFoldReg :
    VerifiedRegion (fun z : (ℕ × List ℕ) × ℕ =>
      (z.1, (List.range z.1.1).foldl (sumListStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : ℕ × List ℕ => u.1) sumListStep,
    sumListWork, foldPlan_cost (fun u : ℕ × List ℕ => u.1) sumListStep)

/-- Compiled `O(len + 1)` prefix sum keeping its input `(len, L)`. -/
noncomputable def sumListKeepRegion :
    VerifiedRegion (fun z : ℕ × List ℕ => (z, sumListFn z.1 z.2)) :=
  ((verified_moving_action(fun z : ℕ × List ℕ => (z, (0 : ℕ))))
    |>.thenDo sumListFoldReg).congr (fun _ => rfl)

theorem sumListKeepRegion_cost (z : ℕ × List ℕ) :
    sumListKeepRegion.plan.cost z ≤ 4 * z.1 + 5 := by
  dsimp only [sumListKeepRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost]
  change 1 + (4 * z.1 + 3) ≤ _
  omega

theorem sumListFn_eq_fin_sum {n : ℕ} (f : Fin n → ℕ) :
    sumListFn n (List.ofFn f) = ∑ v : Fin n, f v := by
  unfold sumListFn
  have haux : ∀ k : ℕ, k ≤ n →
      (List.range k).foldl (fun acc i => acc + (List.ofFn f).getD i 0) 0 =
        ∑ i ∈ Finset.range k, (List.ofFn f).getD i 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ih (by omega)]
  rw [haux n le_rfl]
  have hsum : ∀ k : ℕ, k ≤ n →
      ∑ i ∈ Finset.range k, (List.ofFn f).getD i 0 =
        ∑ v ∈ Finset.univ.filter (fun v : Fin n => v.val < k), f v := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega)]
      have hins : Finset.univ.filter (fun v : Fin n => v.val < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun v : Fin n => v.val < k)) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hins, Finset.sum_insert (by simp), add_comm]
      congr 1
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
  rw [hsum n le_rfl]
  have hall : Finset.univ.filter (fun v : Fin n => v.val < n) = Finset.univ := by
    ext v; simp [v.isLt]
  rw [hall]

theorem sumListFn_eq_zero_iff (len : ℕ) (L : List ℕ) :
    sumListFn len L = 0 ↔ ∀ i < len, L.getD i 0 = 0 := by
  unfold sumListFn
  induction len with
  | zero => simp
  | succ len ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.add_eq_zero_iff,
      ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h1 i hlt
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h len (Nat.lt_succ_self len)⟩

/-! ## 3. Compiled 1D Balanced Trivial Embedding (`trivialEmbedPairsKeepRegion`) -/

private def hvStep (z : (ℕ × ℕ) × List ℕ) (st : ℕ × ℕ) (v : ℕ) : ℕ × ℕ :=
  if st.1 = 1 then st
  else if z.1.2 ≤ 4 * z.2.getD v 0 then (1, v) else st

private def hvWork (z : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) : ℕ := 4 * z.1.1.1 + 3
private instance : Growth hvWork := by unfold hvWork; infer_instance

private noncomputable def hvFoldReg :
    VerifiedRegion (fun z : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) =>
      (z.1, (List.range z.1.1.1).foldl (hvStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : (ℕ × ℕ) × List ℕ => u.1.1) hvStep,
    hvWork, foldPlan_cost (fun u : (ℕ × ℕ) × List ℕ => u.1.1) hvStep)

private def pfStep (z : (ℕ × ℕ) × List ℕ) (st : ℕ × ℕ) (v : ℕ) : ℕ × ℕ :=
  if z.1.2 ≤ 4 * st.2 then st
  else (v + 1, st.2 + z.2.getD v 0)

private def pfWork (z : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) : ℕ := 4 * z.1.1.1 + 3
private instance : Growth pfWork := by unfold pfWork; infer_instance

private noncomputable def pfFoldReg :
    VerifiedRegion (fun z : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) =>
      (z.1, (List.range z.1.1.1).foldl (pfStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : (ℕ × ℕ) × List ℕ => u.1.1) pfStep,
    pfWork, foldPlan_cost (fun u : (ℕ × ℕ) × List ℕ => u.1.1) pfStep)

private abbrev TrivTabIn := ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) × List ℕ
-- `(((n, piTotal), (hvFlag, hvIdx), (pfK, pfP)), piNum)`

private def trivPairEntry (z : TrivTabIn) (v : ℕ) : ℕ × ℕ :=
  let piTot := z.1.1.2
  let hvF := z.1.2.1.1; let hvV := z.1.2.1.2
  let pfK := z.1.2.2.1; let pfP := z.1.2.2.2
  if hvF = 1 then
    let pNum := z.2.getD hvV 0
    if v = hvV then (piTot - pNum, 0) else (0, pNum)
  else
    if v < pfK then (piTot - pfP, 0) else (0, pfP)

private def trivPairWork (z : TrivTabIn) : ℕ := 3 * z.1.1.1 + 4
private instance : Growth trivPairWork := by unfold trivPairWork; infer_instance

private noncomputable def trivPairTabReg :
    VerifiedRegion (fun z : TrivTabIn => (z, (List.range z.1.1.1).map (trivPairEntry z))) :=
  verified_bounded(Algorithm.fillRows (fun z : TrivTabIn => z.1.1.1) trivPairEntry,
    trivPairWork, fill_cost (fun z : TrivTabIn => z.1.1.1) trivPairEntry)

private theorem trivPairTab_eq_trivialEmbedPairs (n piTotal : ℕ) (piNum : List ℕ) :
    let hv := findHeavyVertex n piTotal piNum
    let pf := findPrefixCut n piTotal piNum
    (List.range n).map (trivPairEntry (((n, piTotal), hv, pf), piNum)) =
      trivialEmbedPairs n piTotal piNum := by
  intro hv pf
  dsimp only [trivialEmbedPairs, trivialEmbedCut]
  split_ifs with h1
  · simp only [List.map_map]
    apply List.ext_getElem (by simp)
    intro i hi1 _
    simp only [List.getElem_map, List.getElem_range, Function.comp]
    dsimp only [trivPairEntry, hv, pf]
    rw [if_pos h1]
    by_cases hi : i = (findHeavyVertex n piTotal piNum).2 <;> simp [hi]
  · simp only [List.map_map]
    apply List.ext_getElem (by simp)
    intro i hi1 _
    simp only [List.getElem_map, List.getElem_range, Function.comp]
    dsimp only [trivPairEntry, hv, pf]
    rw [if_neg h1]
    by_cases hi : i < (findPrefixCut n piTotal piNum).1 <;> simp [hi]

/-- Compiled `O(n + 1)` region computing `trivialEmbedPairs n piTotal piNum`, keeping its input. -/
noncomputable def trivialEmbedPairsKeepRegion :
    VerifiedRegion (fun z : (ℕ × ℕ) × List ℕ =>
      (z, trivialEmbedPairs z.1.1 z.1.2 z.2)) :=
  ((verified_moving_action(fun z : (ℕ × ℕ) × List ℕ => (z, ((0 : ℕ), (0 : ℕ)))))
    |>.thenDo hvFoldReg
    |>.thenDo (verified_moving_action(fun z : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) =>
      ((z.1, ((0 : ℕ), (0 : ℕ))), z.2)))
    |>.thenDo (pfFoldReg.first (ℕ × ℕ))
    |>.thenDo (verified_moving_action(fun z : (((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      ((((z.1.1.1, z.2, z.1.2), z.1.1.2) : TrivTabIn))))
    |>.thenDo trivPairTabReg
    |>.thenDo (verified_moving_action(fun z : TrivTabIn × List (ℕ × ℕ) =>
      ((z.1.1.1, z.1.2), z.2)))).congr (fun z => by
        dsimp only
        exact Prod.ext rfl (trivPairTab_eq_trivialEmbedPairs z.1.1 z.1.2 z.2))

theorem trivialEmbedPairsKeepRegion_cost (z : (ℕ × ℕ) × List ℕ) :
    trivialEmbedPairsKeepRegion.plan.cost z ≤ 11 * z.1.1 + 20 := by
  dsimp only [trivialEmbedPairsKeepRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  change (((((1 + (4 * z.1.1 + 3)) + 1) + (4 * z.1.1 + 3)) + 1) + (3 * z.1.1 + 4)) + 1 ≤ _
  omega

theorem trivialEmbedPairs_len_and_entries (n piTotal : ℕ) (piNum : List ℕ)
    (hle : ∀ v < n, piNum.getD v 0 ≤ piTotal)
    (hsum : ∀ k ≤ n, (List.range k).foldl (fun acc v => acc + piNum.getD v 0) 0 ≤ piTotal) :
    (trivialEmbedPairs n piTotal piNum).length = n ∧
    ∀ p ∈ trivialEmbedPairs n piTotal piNum, p.1 ≤ piTotal ∧ p.2 ≤ piTotal := by
  rw [← trivPairTab_eq_trivialEmbedPairs n piTotal piNum]
  unfold trivPairEntry
  refine ⟨by simp, fun p hp => ?_⟩
  rw [List.mem_map] at hp
  obtain ⟨v, _, rfl⟩ := hp
  dsimp only
  split_ifs with h1 h2 h3
  · exact ⟨Nat.sub_le _ _, Nat.zero_le _⟩
  · -- `hv.1 = 1` implies `hv.2 < n`!
    have hlt : (findHeavyVertex n piTotal piNum).2 < n := by
      have haux : ∀ m : ℕ,
          let st := (List.range m).foldl (fun st w =>
            if st.1 = 1 then st else if piTotal ≤ 4 * piNum.getD w 0 then (1, w) else st) (0, 0)
          st.1 = 1 → st.2 < m := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only; split_ifs with ha hb
          · intro _; exact Nat.lt_succ_of_lt (ih ha)
          · intro _; exact Nat.lt_succ_self m
          · intro hc; exact absurd hc ha
      exact haux n h1
    exact ⟨Nat.zero_le _, hle _ hlt⟩
  · exact ⟨Nat.sub_le _ _, Nat.zero_le _⟩
  · -- `pf.2 ≤ piTotal` (since prefix sum stopped before exceeding `piTotal` or reached `n`)!
    have hpf : (findPrefixCut n piTotal piNum).2 ≤ piTotal := by
      have haux : ∀ m : ℕ, m ≤ n →
          let st := (List.range m).foldl (fun st w =>
            if piTotal ≤ 4 * st.2 then st else (w + 1, st.2 + piNum.getD w 0)) (0, 0)
          st.2 ≤ (List.range m).foldl (fun acc w => acc + piNum.getD w 0) 0 := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hih := ih (by omega)
          split_ifs <;> omega
      exact (haux n le_rfl).trans (hsum n le_rfl)
    exact ⟨Nat.zero_le _, hpf⟩

/-! ## 4. Capped Dyadic Grid Numerator (`sigmaGridNumCappedRegion`) -/

/-- Capped grid numerator matching `sigmaGridNum d j` whenever `2 ^ (j / B) ≤ powCap`. -/
def sigmaGridNumCapped (delta B powCap j : ℕ) : ℕ :=
  delta * cappedPower (j / B) powCap * (B + j % B)

/-- Compiled `O(log powCap + 1)` region computing `sigmaGridNumCapped`. -/
noncomputable def sigmaGridNumCappedRegion :
    VerifiedRegion (fun z : ℕ × ℕ × ℕ × ℕ => sigmaGridNumCapped z.1 z.2.1 z.2.2.1 z.2.2.2) :=
  ((verified_moving_action(fun z : ℕ × ℕ × ℕ × ℕ =>
      ((z.2.2.2 / z.2.1, z.2.2.1), (z.1, z.2.1, z.2.2.2))))
    |>.thenDo (cappedDyadicRegion.first (ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action(fun z : ℕ × (ℕ × ℕ × ℕ) =>
      z.2.1 * z.1 * (z.2.2.1 + z.2.2.2 % z.2.2.1)))).congr (fun _ => rfl)

theorem sigmaGridNumCappedRegion_cost (z : ℕ × ℕ × ℕ × ℕ) :
    sigmaGridNumCappedRegion.plan.cost z ≤ 2 * z.2.2.1.log2 + 7 := by
  dsimp only [sigmaGridNumCappedRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  change (1 + (2 * (z.2.2.1.log2 + 1) + 3)) + 1 ≤ _
  omega

theorem sigmaGridNumCapped_eq {d : DirectedSpectralData} (h : d.Valid)
    {j : ℕ} (hj : j ≤ sigmaGridJMax d) :
    sigmaGridNumCapped d.delta (sigmaGridB d) ((4 * d.R) ^ 10) j = sigmaGridNum d j := by
  unfold sigmaGridNumCapped sigmaGridNum cappedPower
  have hB : 0 < sigmaGridB d := sigmaGridB_pos d
  have hdiv : j / sigmaGridB d ≤ sigmaGridPMax d := by
    have h1 := Nat.div_le_div_right (c := sigmaGridB d) hj
    simpa [sigmaGridJMax, Nat.mul_div_cancel _ hB] using h1
  have hR1 : 1 ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hpow : 2 ^ (j / sigmaGridB d) ≤ (4 * d.R) ^ 10 := by
    have h1 : 2 ^ (Nat.clog 2 d.R + 1) ≤ 4 * d.R := by
      have hclog : 2 ^ Nat.clog 2 d.R ≤ 2 * d.R := by
        cases hc : Nat.clog 2 d.R with
        | zero => simp; omega
        | succ k =>
          have hlt : 2 ^ k < d.R := by
            by_contra hle; push Not at hle
            have := Nat.clog_le_of_le_pow hle; omega
          rw [pow_succ]; omega
      rw [pow_succ]; omega
    calc 2 ^ (j / sigmaGridB d)
        ≤ 2 ^ sigmaGridPMax d := Nat.pow_le_pow_right (by decide) hdiv
      _ = (2 ^ (Nat.clog 2 d.R + 1)) ^ 10 := by
          unfold sigmaGridPMax; rw [← pow_mul, mul_comm]
      _ ≤ (4 * d.R) ^ 10 := Nat.pow_le_pow_left h1 10
  rw [min_eq_right hpow]

theorem sigmaGridNumCapped_le (delta B powCap j : ℕ) (hB : 0 < B) :
    sigmaGridNumCapped delta B powCap j ≤ delta * powCap * (2 * B) := by
  unfold sigmaGridNumCapped cappedPower
  have h1 : min powCap (2 ^ (j / B)) ≤ powCap := min_le_left _ _
  have h2 : B + j % B ≤ 2 * B := by have := Nat.mod_lt j hB; omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left delta h1) h2

/-! ## 5. Pair-Scaling Region (`scaleWitPairsRegion`) -/

private abbrev ScalePairIn := (ℕ × ℕ) × List (ℕ × ℕ)

private def scalePairEntry (z : ScalePairIn) (i : ℕ) : ℕ × ℕ :=
  let pr := z.2.getD i (0, 0)
  (z.1.2 * pr.1, z.1.2 * pr.2)

private def scalePairWork (z : ScalePairIn) : ℕ := 3 * z.1.1 + 4
private instance : Growth scalePairWork := by unfold scalePairWork; infer_instance

private noncomputable def scalePairTabReg :
    VerifiedRegion (fun z : ScalePairIn => (z, (List.range z.1.1).map (scalePairEntry z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ScalePairIn => z.1.1) scalePairEntry,
    scalePairWork, fill_cost (fun z : ScalePairIn => z.1.1) scalePairEntry)

/-- Compiled `O(len + 1)` region scaling the first `len` pairs of a witness by `gDen`. -/
noncomputable def scaleWitPairsRegion :
    VerifiedRegion (fun z : ScalePairIn =>
      (List.range z.1.1).map fun i =>
        let pr := z.2.getD i (0, 0)
        (z.1.2 * pr.1, z.1.2 * pr.2)) :=
  (scalePairTabReg.thenDo (verified_moving_action(fun z : ScalePairIn × List (ℕ × ℕ) => z.2))).congr
    (fun _ => rfl)

theorem scaleWitPairsRegion_cost (z : ScalePairIn) :
    scaleWitPairsRegion.plan.cost z ≤ 3 * z.1.1 + 5 := by
  dsimp only [scaleWitPairsRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost]
  change (3 * z.1.1 + 4) + 1 ≤ _
  omega

theorem scaleWitPairs_eq_map {gDen : ℕ} (L : List (ℕ × ℕ)) :
    ((List.range L.length).map fun i =>
      let pr := L.getD i (0, 0)
      (gDen * pr.1, gDen * pr.2)) =
    L.map fun p => (gDen * p.1, gDen * p.2) := by
  apply List.ext_getElem (by simp)
  intro i h1 _
  have hilt : i < L.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ hilt]

/-! ## 6. Outer Parameter Precomputation (`computeOuterParamsKeepRegion`) -/

/-- Compile-time algorithm constants instantiated from `sketchRegion` and `qolOracleRegion`. -/
structure SolveConsts where
  C_tSk : ℕ
  d_tSk : ℕ
  C_mSk : ℕ
  d_mSk : ℕ
  C_kSk : ℕ
  C_tQ : ℕ
  d_tQ : ℕ
  C_mQ : ℕ
  d_mQ : ℕ

/-- Precomputed outer scalar bundle for binary search + MMWU:
`((n, m, U, eps, delta, piTotal, R_d), (B, J_max, B_steps, powCap),
  (sigDen, eps0Den, D_ζ, effKapN, effKapD), (D_hist, T_mmwu, kCap, skSlLen, qolSlLen, witCap))`. -/
abbrev OuterParams :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) ×
  (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)

/-- Pure outer-parameter computation from `SolveConsts`, `DirectedSpectralFlat`, and `piTotal`. -/
def computeOuterParams (K : SolveConsts) (dFlat : DirectedSpectralFlat) (piTotal : ℕ) :
    OuterParams :=
  let n := dFlat.1.1; let m := dFlat.1.2.1; let U := dFlat.1.2.2.1
  let eps := dFlat.1.2.2.2.1; let delta := dFlat.1.2.2.2.2.1
  let kapN := dFlat.1.2.2.2.2.2.1; let kapD := dFlat.1.2.2.2.2.2.2
  let R_d := 2 * (2 + n + m + U)
  let L := Nat.clog 2 R_d + 1
  let E := U / eps + 1
  let eps0Den := 32 * U / eps
  let D_ζ := 128 * eps0Den
  let effKapN := if kapN = 0 then piTotal else kapN
  let effKapD := if kapN = 0 then 1 else kapD
  let B := 16 * U / eps + 1
  let P_max := 10 * L
  let J_max := P_max * B
  let sigDen := 4 * U * B
  let D_hist := 64 * eps0Den * piTotal * (4 * m * sigDen + n)
  let T_mmwu := 32 * (Nat.clog 2 n + 1) * (32 * U / eps + 1) ^ 2
  let B_steps := Nat.clog 2 (J_max + 1) + 1
  let powCap := (4 * R_d) ^ 10
  let L_sk := 54 * L
  let kCap := K.C_kSk * (D_ζ * D_ζ) * L_sk
  let skSizeMax := 200000000000000 * (n + m + 1) * (E ^ 5) * (L * L)
  let skSlLen := K.C_tSk * skSizeMax * (L_sk ^ K.d_tSk)
  let skArgCap := 200 * (T_mmwu + 1) * (n + m + 1) + skSlLen + 3 * ((R_d + 2) ^ 26) + 100
  let yCap := K.C_mSk * (skArgCap ^ K.d_mSk)
  let qolRCap := 100000000 * ((R_d + kCap + yCap + 2) ^ 14)
  let L_qol := Nat.clog 2 qolRCap + 1
  let qolSlLen := K.C_tQ * (kCap * (n + m) + 1) * (Nat.sqrt (4 * eps0Den) + 1) * (L_qol ^ K.d_tQ)
  let witCap := K.C_mQ * ((qolRCap + 2) ^ K.d_mQ)
  ((n, m, U, eps, delta, piTotal, R_d), (B, J_max, B_steps, powCap),
   (sigDen, eps0Den, D_ζ, effKapN, effKapD), (D_hist, T_mmwu, kCap, skSlLen, qolSlLen, witCap))

-- Split `computeOuterParams` into 5 tiny stages (each ≤ 4 `.thenDo`s, zero `whnf` blowup!).
private abbrev OpS1Out :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)
-- `((n, m, U, eps, delta, piTot, R_d), (B, J_max, B_steps, powCap),
--   (sigDen, eps0Den, D_ζ, effKapN, effKapD), (L, E, D_hist, T_mmwu))`

private noncomputable def opS1aReg :
    VerifiedRegion (fun z : DSHdr × ℕ =>
      let n := z.1.1; let m := z.1.2.1; let U := z.1.2.2.1
      let R_d := 2 * (2 + n + m + U)
      ((Nat.clog 2 R_d + 1, Nat.clog 2 n + 1, (4 * R_d) ^ 10), z)) :=
  ((verified_moving_action(fun z : DSHdr × ℕ =>
      let R_d := 2 * (2 + z.1.1 + z.1.2.1 + z.1.2.2.1)
      (R_d, (z.1.1, 4 * R_d, z))))
    |>.thenDo (ceilLogRegion.first (ℕ × ℕ × (DSHdr × ℕ)))
    |>.thenDo (verified_moving_action(fun z : ℕ × (ℕ × ℕ × (DSHdr × ℕ)) =>
      (z.2.1, (z.1 + 1, z.2.2.1, z.2.2.2))))
    |>.thenDo (ceilLogRegion.first (ℕ × ℕ × (DSHdr × ℕ)))
    |>.thenDo (verified_moving_action(fun z : ℕ × (ℕ × ℕ × (DSHdr × ℕ)) =>
      (z.2.2.1, (z.2.1, z.1 + 1, z.2.2.2))))
    |>.thenDo ((powNatRegion 10).first (ℕ × ℕ × (DSHdr × ℕ)))
    |>.thenDo (verified_moving_action(fun z : ℕ × (ℕ × ℕ × (DSHdr × ℕ)) =>
      ((z.2.1, z.2.2.1, z.1), z.2.2.2)))).congr (fun _ => rfl)

private noncomputable def opS1Reg :
    VerifiedRegion (fun z : DSHdr × ℕ =>
      let n := z.1.1; let m := z.1.2.1; let U := z.1.2.2.1
      let eps := z.1.2.2.2.1; let delta := z.1.2.2.2.2.1
      let kapN := z.1.2.2.2.2.2.1; let kapD := z.1.2.2.2.2.2.2; let piTot := z.2
      let R_d := 2 * (2 + n + m + U); let L := Nat.clog 2 R_d + 1; let E := U / eps + 1
      let eps0Den := 32 * U / eps; let D_ζ := 128 * eps0Den
      let effKapN := if kapN = 0 then piTot else kapN
      let effKapD := if kapN = 0 then 1 else kapD
      let B := 16 * U / eps + 1; let J_max := (10 * L) * B
      let sigDen := 4 * U * B
      let D_hist := 64 * eps0Den * piTot * (4 * m * sigDen + n)
      let T_mmwu := 32 * (Nat.clog 2 n + 1) * (32 * U / eps + 1) ^ 2
      let B_steps := Nat.clog 2 (J_max + 1) + 1
      let powCap := (4 * R_d) ^ 10
      (((n, m, U, eps, delta, piTot, R_d), (B, J_max, B_steps, powCap),
        (sigDen, eps0Den, D_ζ, effKapN, effKapD), (L, E, D_hist, T_mmwu)) : OpS1Out)) :=
  (opS1aReg
    |>.thenDo (verified_moving_action(fun z : (ℕ × ℕ × ℕ) × (DSHdr × ℕ) =>
      let L := z.1.1; let clN := z.1.2.1; let powCap := z.1.2.2
      let h := z.2.1; let piTot := z.2.2
      let n := h.1; let m := h.2.1; let U := h.2.2.1; let eps := h.2.2.2.1
      let delta := h.2.2.2.2.1; let kapN := h.2.2.2.2.2.1; let kapD := h.2.2.2.2.2.2
      let R_d := 2 * (2 + n + m + U); let E := U / eps + 1
      let eps0Den := 32 * U / eps; let D_ζ := 128 * eps0Den
      let effKapN := if kapN = 0 then piTot else kapN
      let effKapD := if kapN = 0 then 1 else kapD
      let B := 16 * U / eps + 1; let J_max := (10 * L) * B
      let sigDen := 4 * U * B
      let D_hist := 64 * eps0Den * piTot * (4 * m * sigDen + n)
      let tbase := 32 * U / eps + 1
      let T_mmwu := 32 * clN * (tbase * tbase)
      (J_max + 1, ((n, m, U, eps, delta, piTot, R_d), (B, J_max, powCap),
        (sigDen, eps0Den, D_ζ, effKapN, effKapD), (L, E, D_hist, T_mmwu)))))
    |>.thenDo (ceilLogRegion.first
      ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)))
    |>.thenDo (verified_moving_action(fun z :
        ℕ × ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) =>
      ((z.2.1, (z.2.2.1.1, z.2.2.1.2.1, z.1 + 1, z.2.2.1.2.2), z.2.2.2.1, z.2.2.2.2) : OpS1Out)))).congr
    (fun _ => by dsimp only; congr 1; congr 1; congr 1; ring)

private noncomputable def opS2Reg (K : SolveConsts) :
    VerifiedRegion (fun s : OpS1Out =>
      let n := s.1.1; let m := s.1.2.1; let R_d := s.1.2.2.2.2.2.2
      let D_ζ := s.2.2.1.2.2.1; let L := s.2.2.2.1; let E := s.2.2.2.2.1; let T := s.2.2.2.2.2.2
      let L_sk := 54 * L
      let kCap := K.C_kSk * (D_ζ * D_ζ) * L_sk
      let skSizeMax := 200000000000000 * (n + m + 1) * (E ^ 5) * (L * L)
      let skSlLen := K.C_tSk * skSizeMax * (L_sk ^ K.d_tSk)
      let skArgCap := 200 * (T + 1) * (n + m + 1) + skSlLen + 3 * ((R_d + 2) ^ 26) + 100
      ((kCap, skSlLen, skArgCap), s)) :=
  ((verified_moving_action(fun s : OpS1Out => (54 * s.2.2.2.1, s)))
    |>.thenDo ((powNatRegion K.d_tSk).first OpS1Out)
    |>.thenDo (verified_moving_action(fun z : ℕ × OpS1Out => (z.2.1.2.2.2.2.2.2 + 2, z)))
    |>.thenDo ((powNatRegion 26).first (ℕ × OpS1Out))
    |>.thenDo (verified_moving_action(fun z : ℕ × (ℕ × OpS1Out) => ((0 : ℕ), z)))
    |>.thenDo ((scalarRegion K.C_kSk).first (ℕ × (ℕ × OpS1Out)))
    |>.thenDo (verified_moving_action(fun z : ℕ × (ℕ × (ℕ × OpS1Out)) => ((0 : ℕ), z)))
    |>.thenDo ((scalarRegion K.C_tSk).first (ℕ × (ℕ × (ℕ × OpS1Out))))
    |>.thenDo (verified_moving_action(fun z : ℕ × (ℕ × (ℕ × (ℕ × OpS1Out))) =>
      let cT := z.1; let cK := z.2.1; let r26 := z.2.2.1; let lPow := z.2.2.2.1; let s := z.2.2.2.2
      let n := s.1.1; let m := s.1.2.1
      let D_ζ := s.2.2.1.2.2.1; let L := s.2.2.2.1; let E := s.2.2.2.2.1; let T := s.2.2.2.2.2.2
      let L_sk := 54 * L
      let kCap := cK * (D_ζ * D_ζ) * L_sk
      let e2 := E * E; let e5 := e2 * e2 * E
      let skSizeMax := 200000000000000 * (n + m + 1) * e5 * (L * L)
      let skSlLen := cT * skSizeMax * lPow
      let skArgCap := 200 * (T + 1) * (n + m + 1) + skSlLen + 3 * r26 + 100
      ((kCap, skSlLen, skArgCap), s)))).congr (fun s => by
        dsimp only
        have he5 : s.2.2.2.2.1 * s.2.2.2.2.1 * (s.2.2.2.2.1 * s.2.2.2.2.1) * s.2.2.2.2.1 =
            s.2.2.2.2.1 ^ 5 := by ring
        rw [he5])

private noncomputable def opS3Reg (K : SolveConsts) :
    VerifiedRegion (fun z : (ℕ × ℕ × ℕ) × OpS1Out =>
      let kCap := z.1.1; let skSlLen := z.1.2.1; let skArgCap := z.1.2.2; let s := z.2
      let R_d := s.1.2.2.2.2.2.2
      let yCap := K.C_mSk * (skArgCap ^ K.d_mSk)
      let qolRCap := 100000000 * ((R_d + kCap + yCap + 2) ^ 14)
      ((kCap, skSlLen, qolRCap), s)) :=
  ((verified_moving_action(fun z : (ℕ × ℕ × ℕ) × OpS1Out => (z.1.2.2, z)))
    |>.thenDo ((powNatRegion K.d_mSk).first ((ℕ × ℕ × ℕ) × OpS1Out))
    |>.thenDo (verified_moving_action(fun z : ℕ × ((ℕ × ℕ × ℕ) × OpS1Out) => ((0 : ℕ), z)))
    |>.thenDo ((scalarRegion K.C_mSk).first (ℕ × ((ℕ × ℕ × ℕ) × OpS1Out)))
    |>.thenDo (verified_moving_action(fun z : ℕ × (ℕ × ((ℕ × ℕ × ℕ) × OpS1Out)) =>
      let yCap := z.1 * z.2.1; let kCap := z.2.2.1.1; let skSl := z.2.2.1.2.1; let s := z.2.2.2
      (s.1.2.2.2.2.2.2 + kCap + yCap + 2, (kCap, skSl, s))))
    |>.thenDo ((powNatRegion 14).first (ℕ × ℕ × OpS1Out))
    |>.thenDo (verified_moving_action(fun z : ℕ × (ℕ × ℕ × OpS1Out) =>
      ((z.2.1, z.2.2.1, 100000000 * z.1), z.2.2.2)))).congr (fun _ => rfl)

private noncomputable def opS4aReg (K : SolveConsts) :
    VerifiedRegion (fun z : (ℕ × ℕ × ℕ) × OpS1Out =>
      let qolRCap := z.1.2.2; let eps0Den := z.2.2.2.1.2.1
      ((Nat.sqrt (4 * eps0Den), (Nat.clog 2 qolRCap + 1) ^ K.d_tQ), z)) :=
  ((verified_moving_action(fun z : (ℕ × ℕ × ℕ) × OpS1Out => (z.1.2.2, z)))
    |>.thenDo (ceilLogRegion.first ((ℕ × ℕ × ℕ) × OpS1Out))
    |>.thenDo (verified_moving_action(fun z : ℕ × ((ℕ × ℕ × ℕ) × OpS1Out) => (z.1 + 1, z.2)))
    |>.thenDo ((powNatRegion K.d_tQ).first ((ℕ × ℕ × ℕ) × OpS1Out))
    |>.thenDo (verified_moving_action(fun z : ℕ × ((ℕ × ℕ × ℕ) × OpS1Out) =>
      (4 * z.2.2.2.2.1.2.1, z)))
    |>.thenDo (natIntSqrtRegion.first (ℕ × ((ℕ × ℕ × ℕ) × OpS1Out)))
    |>.thenDo (verified_moving_action(fun z : ℕ × (ℕ × ((ℕ × ℕ × ℕ) × OpS1Out)) =>
      ((z.1, z.2.1), z.2.2)))).congr (fun _ => rfl)

private noncomputable def opS4bReg (K : SolveConsts) :
    VerifiedRegion (fun z : (ℕ × ℕ) × ((ℕ × ℕ × ℕ) × OpS1Out) =>
      let sqE := z.1.1; let lPow := z.1.2
      let kCap := z.2.1.1; let skSlLen := z.2.1.2.1; let qolRCap := z.2.1.2.2; let s := z.2.2
      let n := s.1.1; let m := s.1.2.1
      let qolSlLen := K.C_tQ * (kCap * (n + m) + 1) * (sqE + 1) * lPow
      let witCap := K.C_mQ * ((qolRCap + 2) ^ K.d_mQ)
      ((s.1, s.2.1, s.2.2.1, (s.2.2.2.2.2.1, s.2.2.2.2.2.2, kCap, skSlLen, qolSlLen, witCap)) :
        OuterParams)) :=
  ((verified_moving_action(fun z : (ℕ × ℕ) × ((ℕ × ℕ × ℕ) × OpS1Out) => (z.2.1.2.2 + 2, z)))
    |>.thenDo ((powNatRegion K.d_mQ).first ((ℕ × ℕ) × ((ℕ × ℕ × ℕ) × OpS1Out)))
    |>.thenDo (verified_moving_action(fun z : ℕ × ((ℕ × ℕ) × ((ℕ × ℕ × ℕ) × OpS1Out)) => ((0 : ℕ), z)))
    |>.thenDo ((scalarRegion K.C_tQ).first (ℕ × ((ℕ × ℕ) × ((ℕ × ℕ × ℕ) × OpS1Out))))
    |>.thenDo (verified_moving_action(fun z :
        ℕ × (ℕ × ((ℕ × ℕ) × ((ℕ × ℕ × ℕ) × OpS1Out))) => ((0 : ℕ), z)))
    |>.thenDo ((scalarRegion K.C_mQ).first (ℕ × (ℕ × ((ℕ × ℕ) × ((ℕ × ℕ × ℕ) × OpS1Out)))))
    |>.thenDo (verified_moving_action(fun z :
        ℕ × (ℕ × (ℕ × ((ℕ × ℕ) × ((ℕ × ℕ × ℕ) × OpS1Out)))) =>
      let cMQ := z.1; let cTQ := z.2.1; let rPow := z.2.2.1
      let sqE := z.2.2.2.1.1; let lPow := z.2.2.2.1.2
      let kCap := z.2.2.2.2.1.1; let skSl := z.2.2.2.2.1.2.1; let s := z.2.2.2.2.2
      let n := s.1.1; let m := s.1.2.1
      let qolSl := cTQ * (kCap * (n + m) + 1) * (sqE + 1) * lPow
      let witCap := cMQ * rPow
      ((s.1, s.2.1, s.2.2.1, (s.2.2.2.2.2.1, s.2.2.2.2.2.2, kCap, skSl, qolSl, witCap)) :
        OuterParams)))).congr (fun _ => rfl)

private noncomputable def opS4Reg (K : SolveConsts) :
    VerifiedRegion (fun z : (ℕ × ℕ × ℕ) × OpS1Out =>
      let kCap := z.1.1; let skSlLen := z.1.2.1; let qolRCap := z.1.2.2; let s := z.2
      let n := s.1.1; let m := s.1.2.1; let eps0Den := s.2.2.1.2.1
      let L_qol := Nat.clog 2 qolRCap + 1
      let qolSlLen := K.C_tQ * (kCap * (n + m) + 1) * (Nat.sqrt (4 * eps0Den) + 1) * (L_qol ^ K.d_tQ)
      let witCap := K.C_mQ * ((qolRCap + 2) ^ K.d_mQ)
      ((s.1, s.2.1, s.2.2.1, (s.2.2.2.2.2.1, s.2.2.2.2.2.2, kCap, skSlLen, qolSlLen, witCap)) :
        OuterParams)) :=
  ((opS4aReg K).thenDo (opS4bReg K)).congr (fun _ => rfl)

/-- Compiled `O(log R + 1)` region computing `computeOuterParams K dFlat piTot` from `(dFlat.1, piTot)`. -/
noncomputable def computeOuterParamsRegion (K : SolveConsts) :
    VerifiedRegion (fun z : DSHdr × ℕ =>
      computeOuterParams K (z.1, ([], [], [], [], [])) z.2) :=
  (opS1Reg.thenDo (opS2Reg K) |>.thenDo (opS3Reg K) |>.thenDo (opS4Reg K)).congr (fun _ => rfl)

theorem computeOuterParamsRegion_cost (K : SolveConsts) (dFlat : DirectedSpectralFlat) (piTot : ℕ) :
    let n := dFlat.1.1; let m := dFlat.1.2.1; let U := dFlat.1.2.2.1; let eps := dFlat.1.2.2.2.1
    let R_d := 2 * (2 + n + m + U); let L := Nat.clog 2 R_d + 1
    let B := 16 * U / eps + 1; let J_max := (10 * L) * B
    let eps0Den := 32 * U / eps
    let op := computeOuterParams K dFlat piTot
    let kCap := op.2.2.2.2.2.1
    let skSl := op.2.2.2.2.2.2.1
    let T := op.2.2.2.2.1
    let skArg := 200 * (T + 1) * (n + m + 1) + skSl + 3 * ((R_d + 2) ^ 26) + 100
    let yCap := K.C_mSk * (skArg ^ K.d_mSk)
    let qolRCap := 100000000 * ((R_d + kCap + yCap + 2) ^ 14)
    (computeOuterParamsRegion K).plan.cost (dFlat.1, piTot) ≤
      2 * R_d.log2 + 2 * n.log2 + 2 * (J_max + 1).log2 + 2 * qolRCap.log2 +
      5 * (4 * eps0Den + 1).log2 + 2 * (K.d_tSk + K.d_mSk + K.d_tQ + K.d_mQ) + 250 := by
  intro n m U eps R_d L B J_max eps0Den op kCap skSl T skArg yCap qolRCap
  have h1a : opS1aReg.plan.cost (dFlat.1, piTot) ≤ 2 * R_d.log2 + 2 * n.log2 + 45 := by
    dsimp only [opS1aReg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    have hp := powNatRegion_cost_le 10 (4 * R_d)
    change (((((1 + (2 * R_d.log2 + 6)) + 1) + (2 * n.log2 + 6)) + 1) +
      (powNatRegion 10).plan.cost (4 * R_d)) + 1 ≤ _
    omega
  have h1 : opS1Reg.plan.cost (dFlat.1, piTot) ≤
      2 * R_d.log2 + 2 * n.log2 + 2 * (J_max + 1).log2 + 55 := by
    dsimp only [opS1Reg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    have hcl : ceilLogRegion.plan.cost (J_max + 1) = 2 * (J_max + 1).log2 + 6 := rfl
    change ((opS1aReg.plan.cost (dFlat.1, piTot) + 1) +
      ceilLogRegion.plan.cost (J_max + 1)) + 1 ≤ _
    rw [hcl]; omega
  set s1 : OpS1Out :=
    ((n, m, U, eps, dFlat.1.2.2.2.2.1, piTot, R_d), (B, J_max, Nat.clog 2 (J_max + 1) + 1, (4 * R_d) ^ 10),
     (4 * U * B, eps0Den, 128 * eps0Den,
      if dFlat.1.2.2.2.2.2.1 = 0 then piTot else dFlat.1.2.2.2.2.2.1,
      if dFlat.1.2.2.2.2.2.1 = 0 then 1 else dFlat.1.2.2.2.2.2.2),
     (L, U / eps + 1, 64 * eps0Den * piTot * (4 * m * (4 * U * B) + n), T))
  have h2 : (opS2Reg K).plan.cost s1 ≤ 2 * K.d_tSk + 70 := by
    dsimp only [opS2Reg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    have hp1 := powNatRegion_cost_le K.d_tSk (54 * L)
    have hp2 := powNatRegion_cost_le 26 (R_d + 2)
    have hs1 : (scalarRegion K.C_kSk).plan.cost 0 = 1 := rfl
    have hs2 : (scalarRegion K.C_tSk).plan.cost 0 = 1 := rfl
    change (((((((1 + (powNatRegion K.d_tSk).plan.cost (54 * L)) + 1) +
      (powNatRegion 26).plan.cost (R_d + 2)) + 1) + (scalarRegion K.C_kSk).plan.cost 0) + 1) +
      (scalarRegion K.C_tSk).plan.cost 0) + 1 ≤ _
    rw [hs1, hs2]; omega
  have h3 : (opS3Reg K).plan.cost ((kCap, skSl, skArg), s1) ≤ 2 * K.d_mSk + 45 := by
    dsimp only [opS3Reg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    have hp1 := powNatRegion_cost_le K.d_mSk skArg
    have hp2 := powNatRegion_cost_le 14 (R_d + kCap + yCap + 2)
    have hs1 : (scalarRegion K.C_mSk).plan.cost 0 = 1 := rfl
    change (((((1 + (powNatRegion K.d_mSk).plan.cost skArg) + 1) +
      (scalarRegion K.C_mSk).plan.cost 0) + 1) +
      (powNatRegion 14).plan.cost (R_d + kCap + yCap + 2)) + 1 ≤ _
    rw [hs1]; omega
  have h4a : (opS4aReg K).plan.cost ((kCap, skSl, qolRCap), s1) ≤
      2 * qolRCap.log2 + 5 * (4 * eps0Den + 1).log2 + 2 * K.d_tQ + 42 := by
    dsimp only [opS4aReg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    have hcl : ceilLogRegion.plan.cost qolRCap = 2 * qolRCap.log2 + 6 := rfl
    have hp1 := powNatRegion_cost_le K.d_tQ (Nat.clog 2 qolRCap + 1)
    have hsq := natIntSqrtRegion_cost (4 * eps0Den)
    change (((((1 + ceilLogRegion.plan.cost qolRCap) + 1) +
      (powNatRegion K.d_tQ).plan.cost (Nat.clog 2 qolRCap + 1)) + 1) +
      natIntSqrtRegion.plan.cost (4 * eps0Den)) + 1 ≤ _
    rw [hcl]; omega
  have h4b : (opS4bReg K).plan.cost
      ((Nat.sqrt (4 * eps0Den), (Nat.clog 2 qolRCap + 1) ^ K.d_tQ), ((kCap, skSl, qolRCap), s1)) ≤
      2 * K.d_mQ + 18 := by
    dsimp only [opS4bReg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    have hp2 := powNatRegion_cost_le K.d_mQ (qolRCap + 2)
    have hs1 : (scalarRegion K.C_tQ).plan.cost 0 = 1 := rfl
    have hs2 : (scalarRegion K.C_mQ).plan.cost 0 = 1 := rfl
    change (((((1 + (powNatRegion K.d_mQ).plan.cost (qolRCap + 2)) + 1) +
      (scalarRegion K.C_tQ).plan.cost 0) + 1) + (scalarRegion K.C_mQ).plan.cost 0) + 1 ≤ _
    rw [hs1, hs2]; omega
  have h4 : (opS4Reg K).plan.cost ((kCap, skSl, qolRCap), s1) ≤
      2 * qolRCap.log2 + 5 * (4 * eps0Den + 1).log2 + 2 * K.d_tQ + 2 * K.d_mQ + 60 := by
    dsimp only [opS4Reg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
    change (opS4aReg K).plan.cost ((kCap, skSl, qolRCap), s1) +
      (opS4bReg K).plan.cost
        ((Nat.sqrt (4 * eps0Den), (Nat.clog 2 qolRCap + 1) ^ K.d_tQ),
          ((kCap, skSl, qolRCap), s1)) ≤ _
    omega
  dsimp only [computeOuterParamsRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
  change ((opS1Reg.plan.cost (dFlat.1, piTot) + (opS2Reg K).plan.cost s1) +
    (opS3Reg K).plan.cost ((kCap, skSl, skArg), s1)) +
    (opS4Reg K).plan.cost ((kCap, skSl, qolRCap), s1) ≤ _
  omega

end BlockFlow.Word.DirectedSpectral
