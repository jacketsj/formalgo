import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.QOLOraclePrepRegion
import BlockFlow.Word.Program.SolverRegion

set_option linter.all false

/-!
# Compiled Word-RAM Two-Outcome QOL Oracle (`QOLOracleRegion.lean`)

Compiles the full Two-Outcome QOL Oracle (`THEORY.md` §4.2, Lemma 6.1) into a standalone
small-word `VerifiedRegion` solver `qolOracleRegion (a : ℕ)` taking `(I.toFlat, xs)` (pure flat
digraph + capacities + query embedding `F`, with zero precomputed SCC/circulation input!) and
returning `QOLOut` with:
- unconditional soundness: `flag = 1` always guarantees `I.Accepts hI out`,
- binary flag (`0` or `1`),
- near-linear word-RAM cost
  `O(((k * (n + m) + 1) * (Nat.sqrt (4 * ε₀Den) + 1) + xs.length + 1) * (log R)^d)`,
- polynomial output `inputMetric ≤ C_met * (I.R + 2)^d_met`, and
- failure probability `≤ 1 / I.R ^ a` on uniform bit tapes of length
  `N ≥ C_tape * (k * (n + m) + 1) * (Nat.sqrt (4 * ε₀Den) + 1) * (log R)^d_tape`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine Engine.Coordinates MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open BlockFlow.Word.Exit.Pass BlockFlow.Word.Setup BlockFlow.Word.Setup.Arith
open BlockFlow.Word.Applications.Direct BlockFlow.Word.Applications.Multi
open BlockFlow.Word.Program
open BlockFlow.Word.Program.RefineRegion.StageBounds

/-! ## 1. Compiled Postprocessor (`qolPostprocessRegion`) -/

private abbrev QOLPostIn := (QOLFlat × QOLPrep) × Output

private def qolEnergyStep (u : QOLPostIn) (acc b : ℕ) : ℕ :=
  let x := u.1.1; let p := u.1.2; let y := u.2
  let n := x.1.1.1; let k := x.1.1.2.2; let εD := x.1.2.2.1.2.2.2
  let mIn := p.1.1.1; let Dw := p.1.2.2.1.1
  let qK := 2 * k * (2 * n + mIn)
  let DE := 128 * qK * εD
  let S := y.2.1; let fl := y.2.2.1
  let fP := fl.getD b (0, 0)
  let gP := fl.getD (qK + b) (0, 0)
  let fN := fP.1 - fP.2
  let gN := gP.1 - gP.2
  acc + (DE * 2 * Dw * (fN * fN) / (S * qolFlatTwoWDw x mIn b * gN) + 1)

private def qolEnergyLen (u : QOLPostIn) : ℕ :=
  2 * u.1.1.1.1.2.2 * (2 * u.1.1.1.1.1 + u.1.2.1.1.1)

private def qolEnergyWork (z : QOLPostIn × ℕ) : ℕ := 4 * qolEnergyLen z.1 + 3
private instance : Growth qolEnergyWork := by unfold qolEnergyWork qolEnergyLen; infer_instance

private noncomputable def qolEnergyFoldReg :
    VerifiedRegion (fun z : QOLPostIn × ℕ =>
      (z.1, (List.range (qolEnergyLen z.1)).foldl (qolEnergyStep z.1) z.2)) :=
  verified_bounded(foldPlan qolEnergyLen qolEnergyStep,
    qolEnergyWork, foldPlan_cost qolEnergyLen qolEnergyStep)

private theorem qolEnergyFold_eq (u : QOLPostIn) :
    (List.range (qolEnergyLen u)).foldl (qolEnergyStep u) 0 =
      qolFlatEnergyNum u.1.1 u.1.2 u.2 := rfl

-- Outcome 1: `xNum` via `xActVals` + `scatterArrRegion`, `dNum` via `Algorithm.fillRows`.

private abbrev Out1In := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List (ℕ × ℕ))
-- `((n, m, mIn, qK, nPi, εD, denom), (actE, fl))`

private def xActWord (c : Out1In) (idx : ℕ) : ℕ :=
  let qK := c.1.2.2.2.1; let nPi := c.1.2.2.2.2.1; let εD := c.1.2.2.2.2.2.1
  let fl := c.2.2
  let p := fl.getD (qK + nPi + 2 * idx) (0, 0)
  8 * εD * (p.1 - p.2)

private def xActWork (c : Out1In) : ℕ := 3 * c.1.2.2.1 + 4
private instance : Growth xActWork := by unfold xActWork; infer_instance

private noncomputable def xActKeepReg :
    VerifiedRegion (fun c : Out1In => (c, (List.range c.1.2.2.1).map (xActWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : Out1In => c.1.2.2.1) xActWord,
    xActWork, fill_cost (fun c : Out1In => c.1.2.2.1) xActWord)

private def dNumWord (c : Out1In) (v : ℕ) : ℕ :=
  let qK := c.1.2.2.2.1; let nPi := c.1.2.2.2.2.1
  let εD := c.1.2.2.2.2.2.1; let fl := c.2.2
  let nEd := qK - 2 * nPi
  let p := fl.getD (qK + nPi + nEd + 2 * v) (0, 0)
  8 * εD * (p.1 - p.2)

private def dNumWork (c : Out1In) : ℕ := 3 * c.1.1 + 4
private instance : Growth dNumWork := by unfold dNumWork; infer_instance

private noncomputable def dNumKeepReg :
    VerifiedRegion (fun c : Out1In => (c, (List.range c.1.1).map (dNumWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : Out1In => c.1.1) dNumWord,
    dNumWork, fill_cost (fun c : Out1In => c.1.1) dNumWord)

private theorem scatterArr_xAct_eq (m mIn qK nPi εD : ℕ) (actE : List ℕ) (fl : List (ℕ × ℕ)) :
    scatterArr m mIn actE
      ((List.range mIn).map fun idx =>
        let p := fl.getD (qK + nPi + 2 * idx) (0, 0); 8 * εD * (p.1 - p.2)) =
      qolFlatXNum m mIn qK nPi εD actE fl := by
  unfold scatterArr qolFlatXNum
  have hgen : ∀ (t : ℕ) (ht : t ≤ mIn) (arr : List ℕ),
      (List.range t).foldl (fun a i => a.set (actE.getD i 0)
        (((List.range mIn).map fun idx =>
          let p := fl.getD (qK + nPi + 2 * idx) (0, 0); 8 * εD * (p.1 - p.2)).getD i 0)) arr =
      (List.range t).foldl (fun a i =>
        let e := actE.getD i 0
        let p := fl.getD (qK + nPi + 2 * i) (0, 0)
        a.set e (8 * εD * (p.1 - p.2))) arr := by
    intro t; induction t with
    | zero => intro _ _; rfl
    | succ t ih =>
      intro ht arr
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hlt : t < mIn := by omega
      let L := (List.range mIn).map fun idx =>
        let p := fl.getD (qK + nPi + 2 * idx) (0, 0); 8 * εD * (p.1 - p.2)
      have hlen : L.length = mIn := by simp [L]
      change (List.foldl _ arr (List.range t)).set (actE.getD t 0) (L.getD t 0) = _
      rw [List.getD_eq_getElem L 0 (by rw [hlen]; exact hlt)]
      simp only [L, List.getElem_map, List.getElem_range]
  exact hgen mIn le_rfl (List.replicate m 0)

private noncomputable def qolOutcome1Reg :
    VerifiedRegion (fun u : QOLPostIn =>
      let x := u.1.1; let p := u.1.2; let y := u.2
      let n := x.1.1.1; let m := x.1.1.2.1; let k := x.1.1.2.2
      let εN := x.1.2.2.1.2.2.1; let εD := x.1.2.2.1.2.2.2
      let mIn := p.1.1.1; let actE := p.2.1.1
      let nPi := 2 * k * n; let nEd := 2 * k * mIn; let qK := 2 * k * (2 * n + mIn)
      (((1, 1, y.2.1 * (8 * εD + εN)),
        (qolFlatXNum m mIn qK nPi εD actE y.2.2.1,
         qolFlatDNum n qK nPi nEd εD y.2.2.1, [])) : QOLOut)) :=
  ((verified_moving_action
      (fun u : QOLPostIn =>
        let x := u.1.1; let p := u.1.2; let y := u.2
        let n := x.1.1.1; let m := x.1.1.2.1; let k := x.1.1.2.2
        let εN := x.1.2.2.1.2.2.1; let εD := x.1.2.2.1.2.2.2
        let mIn := p.1.1.1; let actE := p.2.1.1
        let nPi := 2 * k * n; let qK := 2 * k * (2 * n + mIn)
        (((n, m, mIn, qK, nPi, εD, y.2.1 * (8 * εD + εN)), (actE, y.2.2.1)) : Out1In)))
    |>.thenDo xActKeepReg
    |>.thenDo (dNumKeepReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (Out1In × List ℕ) × List ℕ =>
        let c := z.1.1; let dNum := z.1.2; let xAct := z.2
        (((c.1.2.1, c.1.2.2.1), (c.2.1, xAct)), (c.1.2.2.2.2.2.2, dNum))))
    |>.thenDo (scatterArrRegion.first (ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (ℕ × List ℕ) => ((0 : ℕ), (z.2.1, z.1, z.2.2))))
    |>.thenDo (emptyPairListRegion.first (ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : List (ℕ × ℕ) × (ℕ × List ℕ × List ℕ) =>
        (((1, 1, z.2.1), (z.2.2.1, z.2.2.2, z.1)) : QOLOut)))).congr (fun u => by
      dsimp only
      set x := u.1.1; set p := u.1.2; set y := u.2
      set n := x.1.1.1; set m := x.1.1.2.1; set k := x.1.1.2.2
      set mIn := p.1.1.1; set nPi := 2 * k * n; set nEd := 2 * k * mIn
      set qK := 2 * k * (2 * n + mIn)
      have hsub : qK - 2 * nPi = nEd := by
        dsimp only [qK, nPi, nEd]
        have : 2 * k * (2 * n + mIn) = 2 * (2 * k * n) + 2 * k * mIn := by ring
        omega
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
      · exact scatterArr_xAct_eq m mIn qK nPi x.1.2.2.1.2.2.2 p.2.1.1 y.2.2.1
      · unfold qolFlatDNum dNumWord; dsimp only; simp only [hsub])

private theorem qolOutcome1Reg_cost (u : QOLPostIn) :
    let n := u.1.1.1.1.1; let m := u.1.1.1.1.2.1; let mIn := u.1.2.1.1.1
    qolOutcome1Reg.plan.cost u ≤ 3 * n + 6 * m + 6 * mIn + 35 := by
  intro n m mIn
  dsimp only [qolOutcome1Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hsc := scatterArrRegion_cost ((m, mIn), (u.1.2.2.1.1,
    (List.range mIn).map (xActWord ((n, m, mIn, 2 * u.1.1.1.1.2.2 * (2 * n + mIn),
      2 * u.1.1.1.1.2.2 * n, u.1.1.1.2.2.1.2.2.2,
      u.2.2.1 * (8 * u.1.1.1.2.2.1.2.2.2 + u.1.1.1.2.2.1.2.2.1)), (u.1.2.2.1.1, u.2.2.2.1)))))
  have hep := emptyPairListRegion_cost 0
  dsimp only [n, m, mIn] at hsc ⊢
  change ((((((1 + (3 * u.1.2.1.1.1 + 4)) + (3 * u.1.1.1.1.1 + 4)) + 1) +
    scatterArrRegion.plan.cost _) + 1) + emptyPairListRegion.plan.cost 0) + 1 ≤ _
  omega

-- Outcome 2: `zbP`, `zbN` via `Algorithm.fillRows` + `bucketDivSumRegion`, then `fTildePairs`.

private abbrev Out2In := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List (ℕ × ℕ))
-- `((n, k, Dπ, denom), (piNum, pr))`

private def zbPWord (c : Out2In) (idx : ℕ) : ℕ :=
  let n := c.1.1; let piNum := c.2.1; let pr := c.2.2
  let j := idx / n; let u := idx % n
  let pu := pr.getD (j * (n + 1) + u) (0, 0)
  let r := pr.getD (j * (n + 1) + n) (0, 0)
  piNum.getD u 0 * (pu.2 + r.1)

private def zbNWord (c : Out2In) (idx : ℕ) : ℕ :=
  let n := c.1.1; let piNum := c.2.1; let pr := c.2.2
  let j := idx / n; let u := idx % n
  let pu := pr.getD (j * (n + 1) + u) (0, 0)
  let r := pr.getD (j * (n + 1) + n) (0, 0)
  piNum.getD u 0 * (pu.1 + r.2)

private def zbWork (c : Out2In) : ℕ := 3 * (c.1.2.1 * c.1.1) + 4
private instance : Growth zbWork := by unfold zbWork; infer_instance

private noncomputable def zbPKeepReg :
    VerifiedRegion (fun c : Out2In => (c, (List.range (c.1.2.1 * c.1.1)).map (zbPWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : Out2In => c.1.2.1 * c.1.1) zbPWord,
    zbWork, fill_cost (fun c : Out2In => c.1.2.1 * c.1.1) zbPWord)

private noncomputable def zbNKeepReg :
    VerifiedRegion (fun c : Out2In => (c, (List.range (c.1.2.1 * c.1.1)).map (zbNWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : Out2In => c.1.2.1 * c.1.1) zbNWord,
    zbWork, fill_cost (fun c : Out2In => c.1.2.1 * c.1.1) zbNWord)

private abbrev FTildeIn := (ℕ × ℕ × ℕ × ℕ) × (List (ℕ × ℕ) × List ℕ × List ℕ)
-- `((n, k, Dπ, denom), (pr, zbP, zbN))`

private def fTildeWord (c : FTildeIn) (idx : ℕ) : ℕ × ℕ :=
  let n := c.1.1; let k := c.1.2.1; let Dπ := c.1.2.2.1
  let pr := c.2.1; let zbP := c.2.2.1; let zbN := c.2.2.2
  let v := idx / k; let j := idx % k
  let pv := pr.getD (j * (n + 1) + v) (0, 0)
  let r := pr.getD (j * (n + 1) + n) (0, 0)
  (Dπ * (pv.2 + r.1) + zbN.getD j 0, Dπ * (pv.1 + r.2) + zbP.getD j 0)

private def fTildeWork (c : FTildeIn) : ℕ := 3 * (c.1.1 * c.1.2.1) + 4
private instance : Growth fTildeWork := by unfold fTildeWork; infer_instance

private noncomputable def fTildeKeepReg :
    VerifiedRegion (fun c : FTildeIn => (c, (List.range (c.1.1 * c.1.2.1)).map (fTildeWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : FTildeIn => c.1.1 * c.1.2.1) fTildeWord,
    fTildeWork, fill_cost (fun c : FTildeIn => c.1.1 * c.1.2.1) fTildeWord)

private theorem bucketDivSum_zbP_eq (c : Out2In) :
    bucketDivSum c.1.2.1 c.1.1 ((List.range (c.1.2.1 * c.1.1)).map (zbPWord c)) =
      (List.range c.1.2.1).map (qolFlatZBarPos c.1.1 c.2.1 c.2.2) := by
  set n := c.1.1; set k := c.1.2.1
  unfold bucketDivSum
  refine List.map_congr_left fun j hj => ?_
  have hjlt : j < k := List.mem_range.mp hj
  unfold qolFlatZBarPos
  have hgen : ∀ t ≤ n,
      (List.range t).foldl (fun acc u =>
        acc + ((List.range (k * n)).map (zbPWord c)).getD (j * n + u) 0) 0 =
      (List.range t).foldl (fun acc u =>
        let pu := c.2.2.getD (j * (n + 1) + u) (0, 0)
        let r := c.2.2.getD (j * (n + 1) + n) (0, 0)
        acc + c.2.1.getD u 0 * (pu.2 + r.1)) 0 := by
    intro t; induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hn : 0 < n := by omega
      have hlt : j * n + t < k * n := by
        have h1 : (j + 1) * n ≤ k * n := Nat.mul_le_mul_right n hjlt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hdiv : (j * n + t) / n = j := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (j * n + t) % n = t := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      let L := (List.range (k * n)).map (zbPWord c)
      have hlen : L.length = k * n := by simp [L]
      change _ + L.getD (j * n + t) 0 = _
      rw [List.getD_eq_getElem L 0 (by rw [hlen]; exact hlt)]
      simp only [L, List.getElem_map, List.getElem_range]
      unfold zbPWord; dsimp only; rw [hdiv, hmod]
  exact hgen n le_rfl

private theorem bucketDivSum_zbN_eq (c : Out2In) :
    bucketDivSum c.1.2.1 c.1.1 ((List.range (c.1.2.1 * c.1.1)).map (zbNWord c)) =
      (List.range c.1.2.1).map (qolFlatZBarNeg c.1.1 c.2.1 c.2.2) := by
  set n := c.1.1; set k := c.1.2.1
  unfold bucketDivSum
  refine List.map_congr_left fun j hj => ?_
  have hjlt : j < k := List.mem_range.mp hj
  unfold qolFlatZBarNeg
  have hgen : ∀ t ≤ n,
      (List.range t).foldl (fun acc u =>
        acc + ((List.range (k * n)).map (zbNWord c)).getD (j * n + u) 0) 0 =
      (List.range t).foldl (fun acc u =>
        let pu := c.2.2.getD (j * (n + 1) + u) (0, 0)
        let r := c.2.2.getD (j * (n + 1) + n) (0, 0)
        acc + c.2.1.getD u 0 * (pu.1 + r.2)) 0 := by
    intro t; induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hn : 0 < n := by omega
      have hlt : j * n + t < k * n := by
        have h1 : (j + 1) * n ≤ k * n := Nat.mul_le_mul_right n hjlt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hdiv : (j * n + t) / n = j := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (j * n + t) % n = t := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      let L := (List.range (k * n)).map (zbNWord c)
      have hlen : L.length = k * n := by simp [L]
      change _ + L.getD (j * n + t) 0 = _
      rw [List.getD_eq_getElem L 0 (by rw [hlen]; exact hlt)]
      simp only [L, List.getElem_map, List.getElem_range]
      unfold zbNWord; dsimp only; rw [hdiv, hmod]
  exact hgen n le_rfl

private noncomputable def qolOutcome2Reg :
    VerifiedRegion (fun u : QOLPostIn =>
      let x := u.1.1; let y := u.2
      let n := x.1.1.1; let k := x.1.1.2.2; let Dπ := x.1.2.1.2
      (((1, 2, Dπ * y.2.1),
        ([], [], qolFlatFTildePairs n k Dπ x.2.2.1.1 y.2.2.2)) : QOLOut)) :=
  ((verified_moving_action
      (fun u : QOLPostIn =>
        let x := u.1.1; let y := u.2
        (((x.1.1.1, x.1.1.2.2, x.1.2.1.2, x.1.2.1.2 * y.2.1),
          (x.2.2.1.1, y.2.2.2)) : Out2In)))
    |>.thenDo zbPKeepReg
    |>.thenDo (zbNKeepReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (Out2In × List ℕ) × List ℕ =>
        let c := z.1.1; let zbNT := z.1.2; let zbPT := z.2
        (((c.1.2.1, c.1.1), zbPT), (c.1, c.2.2, zbNT))))
    |>.thenDo (bucketDivSumRegion.first ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ) × List ℕ) =>
        let zbP := z.1; let m := z.2.1; let pr := z.2.2.1; let zbNT := z.2.2.2
        (((m.2.1, m.1), zbNT), (m, pr, zbP))))
    |>.thenDo (bucketDivSumRegion.first ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ) × List ℕ) =>
        (((z.2.1, (z.2.2.1, z.2.2.2, z.1)) : FTildeIn))))
    |>.thenDo fTildeKeepReg
    |>.thenDo (verified_moving_action
      (fun z : FTildeIn × List (ℕ × ℕ) => ((0 : ℕ), (z.1.1.2.2.2, z.2))))
    |>.thenDo (zerosRegion.first (ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (ℕ × List (ℕ × ℕ)) => ((0 : ℕ), (z.2.1, z.1, z.2.2))))
    |>.thenDo (zerosRegion.first (ℕ × List ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (ℕ × List ℕ × List (ℕ × ℕ)) =>
        (((1, 2, z.2.1), (z.1, z.2.2.1, z.2.2.2)) : QOLOut)))).congr (fun u => by
      dsimp only
      set c : Out2In := ((u.1.1.1.1.1, u.1.1.1.1.2.2, u.1.1.1.2.1.2,
        u.1.1.1.2.1.2 * u.2.2.1), (u.1.1.2.2.1.1, u.2.2.2.2))
      rw [bucketDivSum_zbP_eq c, bucketDivSum_zbN_eq c]
      rfl)

private theorem qolOutcome2Reg_cost (u : QOLPostIn) :
    let n := u.1.1.1.1.1; let k := u.1.1.1.1.2.2
    qolOutcome2Reg.plan.cost u ≤ 15 * (k * n) + 12 * k + 60 := by
  intro n k
  dsimp only [qolOutcome2Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  set c : Out2In := ((u.1.1.1.1.1, u.1.1.1.1.2.2, u.1.1.1.2.1.2,
    u.1.1.1.2.1.2 * u.2.2.1), (u.1.1.2.2.1.1, u.2.2.2.2))
  have hb1 := bucketDivSumRegion_cost ((k, n), (List.range (k * n)).map (zbPWord c))
  have hb2 := bucketDivSumRegion_cost ((k, n), (List.range (k * n)).map (zbNWord c))
  have hcomm : n * k = k * n := Nat.mul_comm n k
  dsimp only [n, k] at hb1 hb2 hcomm ⊢
  change ((((((((((((1 + (3 * (u.1.1.1.1.2.2 * u.1.1.1.1.1) + 4)) +
    (3 * (u.1.1.1.1.2.2 * u.1.1.1.1.1) + 4)) + 1) +
    bucketDivSumRegion.plan.cost _) + 1) + bucketDivSumRegion.plan.cost _) + 1) +
    (3 * (u.1.1.1.1.1 * u.1.1.1.1.2.2) + 4)) + 1) + (6 * 0 + 5)) + 1) + (6 * 0 + 5)) + 1 ≤ _
  omega

private abbrev OutBranchIn := (ℕ × ℕ) × QOLPostIn
private def outBranchTest (z : OutBranchIn) : Prop := z.1.1 ≤ z.1.2
private instance : DecidablePred outBranchTest :=
  fun z => inferInstanceAs (Decidable (z.1.1 ≤ z.1.2))
private noncomputable def outBranchProbe : CheckedProbe outBranchTest :=
  compile_checked_probe(outBranchTest)

private noncomputable def outBranchReg :
    VerifiedRegion (fun z : OutBranchIn =>
      if z.1.1 ≤ z.1.2 then
        let u := z.2; let x := u.1.1; let p := u.1.2; let y := u.2
        let n := x.1.1.1; let m := x.1.1.2.1; let k := x.1.1.2.2
        let εN := x.1.2.2.1.2.2.1; let εD := x.1.2.2.1.2.2.2
        let mIn := p.1.1.1; let actE := p.2.1.1
        let nPi := 2 * k * n; let nEd := 2 * k * mIn; let qK := 2 * k * (2 * n + mIn)
        (((1, 1, y.2.1 * (8 * εD + εN)),
          (qolFlatXNum m mIn qK nPi εD actE y.2.2.1,
           qolFlatDNum n qK nPi nEd εD y.2.2.1, [])) : QOLOut)
      else
        let u := z.2; let x := u.1.1; let y := u.2
        let n := x.1.1.1; let k := x.1.1.2.2; let Dπ := x.1.2.1.2
        (((1, 2, Dπ * y.2.1),
          ([], [], qolFlatFTildePairs n k Dπ x.2.2.1.1 y.2.2.2)) : QOLOut)) :=
  let r1 := ((verified_moving_action (fun z : OutBranchIn => z.2)) |>.thenDo qolOutcome1Reg).congr
    (fun _ => rfl)
  let r2 := ((verified_moving_action (fun z : OutBranchIn => z.2)) |>.thenDo qolOutcome2Reg).congr
    (fun _ => rfl)
  VerifiedRegion.branch outBranchTest outBranchProbe r1 r2

private noncomputable def qolPostOkReg :
    VerifiedRegion (fun u : QOLPostIn =>
      let x := u.1.1; let p := u.1.2; let y := u.2
      let n := x.1.1.1; let m := x.1.1.2.1; let k := x.1.1.2.2
      let Dπ := x.1.2.1.2; let εN := x.1.2.2.1.2.2.1; let εD := x.1.2.2.1.2.2.2
      let mIn := p.1.1.1; let actE := p.2.1.1
      let nPi := 2 * k * n; let nEd := 2 * k * mIn; let qK := 2 * k * (2 * n + mIn)
      let DE := 128 * qK * εD
      if 2 * εD * qolFlatEnergyNum x p y ≤ (εD - 3 * εN) * DE then
        (((1, 1, y.2.1 * (8 * εD + εN)),
          (qolFlatXNum m mIn qK nPi εD actE y.2.2.1,
           qolFlatDNum n qK nPi nEd εD y.2.2.1, [])) : QOLOut)
      else
        (((1, 2, Dπ * y.2.1),
          ([], [], qolFlatFTildePairs n k Dπ x.2.2.1.1 y.2.2.2)) : QOLOut)) :=
  ((verified_action(fun u : QOLPostIn => (u, (0 : ℕ))))
    |>.thenDo qolEnergyFoldReg
    |>.thenDo (verified_moving_action
      (fun z : QOLPostIn × ℕ =>
        let u := z.1; let Enum := z.2
        let x := u.1.1; let p := u.1.2
        let n := x.1.1.1; let k := x.1.1.2.2
        let εN := x.1.2.2.1.2.2.1; let εD := x.1.2.2.1.2.2.2
        let mIn := p.1.1.1
        let qK := 2 * k * (2 * n + mIn)
        let DE := 128 * qK * εD
        (((2 * εD * Enum, (εD - 3 * εN) * DE), u) : OutBranchIn)))
    |>.thenDo outBranchReg).congr (fun u => by
      dsimp only; rw [qolEnergyFold_eq])

private def qolFlagTest (u : QOLPostIn) : Prop := u.2.1 = 1
private instance : DecidablePred qolFlagTest :=
  fun u => inferInstanceAs (Decidable (u.2.1 = 1))
private noncomputable def qolFlagProbe : CheckedProbe qolFlagTest :=
  compile_checked_probe(qolFlagTest)

private noncomputable def qolFailOutReg :
    VerifiedRegion (fun _ : QOLPostIn => (((0, 0, 1), ([], [], [])) : QOLOut)) :=
  ((verified_moving_action (fun _ : QOLPostIn => (0 : ℕ)))
    |>.thenDo zerosRegion
    |>.thenDo (verified_moving_action (fun z : List ℕ => ((0 : ℕ), z)))
    |>.thenDo (zerosRegion.first (List ℕ))
    |>.thenDo (verified_moving_action (fun z : List ℕ × List ℕ => ((0 : ℕ), z)))
    |>.thenDo (emptyPairListRegion.first (List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : List (ℕ × ℕ) × (List ℕ × List ℕ) =>
        (((0, 0, 1), (z.2.2, z.2.1, z.1)) : QOLOut)))).congr (fun _ => rfl)

private theorem qolFailOutReg_cost (u : QOLPostIn) : qolFailOutReg.plan.cost u ≤ 30 := by
  dsimp only [qolFailOutReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  have hep := emptyPairListRegion_cost 0
  change (((((1 + (6 * 0 + 5)) + 1) + (6 * 0 + 5)) + 1) + emptyPairListRegion.plan.cost 0) + 1 ≤ _
  omega

/-- Compiled `O(k * (n + m) + 1)` region for `qolPostprocess`. -/
noncomputable def qolPostprocessRegion :
    VerifiedRegion (fun u : QOLPostIn => qolPostprocess u.1.1 u.1.2 u.2) :=
  (VerifiedRegion.branch qolFlagTest qolFlagProbe qolPostOkReg qolFailOutReg).congr (fun _ => rfl)

theorem qolPostprocessRegion_cost (u : QOLPostIn) :
    let n := u.1.1.1.1.1; let m := u.1.1.1.1.2.1; let k := u.1.1.1.1.2.2; let mIn := u.1.2.1.1.1
    qolPostprocessRegion.plan.cost u ≤
      8 * k * (2 * n + mIn) + 15 * (k * n) + 12 * k + 3 * n + 6 * m + 6 * mIn + 90 := by
  intro n m k mIn
  have h1 := qolOutcome1Reg_cost u
  have h2 := qolOutcome2Reg_cost u
  have hf := qolFailOutReg_cost u
  dsimp only [qolPostprocessRegion, qolPostOkReg, outBranchReg, VerifiedRegion.congr,
    VerifiedRegion.branch, VerifiedRegion.thenDo, VerifiedRegion.action,
    Algorithm.congr, Algorithm.branchMetered, Algorithm.thenDo, Algorithm.act,
    qolFlagTest, outBranchTest, qolEnergyWork, qolEnergyLen]
  have h4 : 4 * (2 * k * (2 * n + mIn)) = 8 * k * (2 * n + mIn) := by ring
  have he : qolEnergyFoldReg.plan.cost (u, 0) = 4 * (2 * k * (2 * n + mIn)) + 3 := rfl
  dsimp only [n, m, k, mIn] at h1 h2 h4 he ⊢
  split_ifs <;> omega

/-! ## 2. Main Compiled QOL Oracle Pipeline (`qolRunFn` & `qolSolverRegionImpl`) -/

/-- Pure functional Two-Outcome QOL Oracle parameterized by the compiled `SqOverLin` dual solver
`sqRun` and tape constants `(C_tape, d_tape)`. -/
def qolRunFn (sqRun : List ℕ × List ℕ → Output) (C_tape d_tape : ℕ)
    (z : QOLFlat × List ℕ) : QOLOut :=
  let x := z.1; let xs := z.2
  let g : FlatGraph := ((x.1.1.1, x.1.1.2.1), (x.2.1.1, x.2.1.2))
  let topo := sccTopo g
  let hcirc := sccInteriorCircFromTopo (g, topo)
  let p := qolBuildPrep x (0, ([], topo.2.2)) hcirc
  let raw := qolEmitSqStream (x, p)
  let xs01 := qolSliceTape C_tape d_tape
    ((x.1.1.1, x.1.1.2.1, x.1.1.2.2, x.1.2.2.1.2.2.2, p.1.2.2.1.2.2.1), xs)
  let y := sqRun (raw, xs01)
  qolPostprocess x p y

/-- Stage A: computes SCC + strictly-interior circulation + `qolBuildPrep` from `(x, xs)`. -/
private noncomputable def qolStageAReg :
    VerifiedRegion (fun z : QOLFlat × List ℕ =>
      let x := z.1
      let g : FlatGraph := ((x.1.1.1, x.1.1.2.1), (x.2.1.1, x.2.1.2))
      let topo := sccTopo g
      let hcirc := sccInteriorCircFromTopo (g, topo)
      ((x, qolBuildPrep x (0, ([], topo.2.2)) hcirc), z.2)) :=
  ((verified_moving_action
      (fun z : QOLFlat × List ℕ => (z.1.2.1.1, (z.1.1, z.1.2.1.2, z.1.2.2, z.2))))
    |>.thenDo (copyNatListRegion.first
      (QOLMeta × List ℕ × ((List ℕ × List ℕ × List ℕ) × List (ℕ × ℕ)) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) ×
          (QOLMeta × List ℕ × ((List ℕ × List ℕ × List ℕ) × List (ℕ × ℕ)) × List ℕ) =>
        (z.1.1, (z.1.2, z.2))))
    |>.thenDo (copyNatListRegion.first
      (List ℕ × (QOLMeta × List ℕ × ((List ℕ × List ℕ × List ℕ) × List (ℕ × ℕ)) × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) ×
          (List ℕ × (QOLMeta × List ℕ × ((List ℕ × List ℕ × List ℕ) × List (ℕ × ℕ)) × List ℕ)) =>
        (z.2.2.2.1, (z.1.1, z.1.2, z.2.1, z.2.2.1, z.2.2.2.2))))
    |>.thenDo (copyNatListRegion.first
      (List ℕ × List ℕ × List ℕ × QOLMeta ×
        (((List ℕ × List ℕ × List ℕ) × List (ℕ × ℕ)) × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) ×
          (List ℕ × List ℕ × List ℕ × QOLMeta ×
            (((List ℕ × List ℕ × List ℕ) × List (ℕ × ℕ)) × List ℕ)) =>
        (z.1.1, (z.1.2, z.2))))
    |>.thenDo (copyNatListRegion.first
      (List ℕ × (List ℕ × List ℕ × List ℕ × QOLMeta ×
        (((List ℕ × List ℕ × List ℕ) × List (ℕ × ℕ)) × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) ×
          (List ℕ × (List ℕ × List ℕ × List ℕ × QOLMeta ×
            (((List ℕ × List ℕ × List ℕ) × List (ℕ × ℕ)) × List ℕ))) =>
        let h1 := z.1.1; let h2 := z.1.2; let h3 := z.2.1
        let t1 := z.2.2.1; let t2 := z.2.2.2.1; let t3 := z.2.2.2.2.1
        let xm := z.2.2.2.2.2.1; let rest := z.2.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2.2
        ((((xm.1.1, xm.1.2.1), (t1, h1)) : FlatGraph),
         ((((xm.1.1, xm.1.2.1), (t2, h2)) : FlatGraph),
          (((xm, ((t3, h3), rest)) : QOLFlat), xs)))))
    |>.thenDo (sccTopoRegion.first (FlatGraph × QOLFlat × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : SccTopoOut × (FlatGraph × QOLFlat × List ℕ) =>
        (z.1.2.2, (z.1.1, z.1.2.1, z.2))))
    |>.thenDo (copyNatListRegion.first (ℕ × List ℕ × (FlatGraph × QOLFlat × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × (ℕ × List ℕ × (FlatGraph × QOLFlat × List ℕ)) =>
        let m1 := z.1.1; let m2 := z.1.2; let nc := z.2.1; let comp := z.2.2.1
        let g := z.2.2.2.1; let x := z.2.2.2.2.1; let xs := z.2.2.2.2.2
        ((g, ((nc, (comp, m1)) : SccTopoOut)), (x, m2, xs))))
    |>.thenDo (sccInteriorCircFromTopoRegion.first (QOLFlat × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (QOLFlat × List ℕ × List ℕ) =>
        (((z.2.1, (z.2.2.1, z.1)) : QOLFlat × (List ℕ × List ℕ)), z.2.2.2)))
    |>.thenDo (qolBuildPrepRegion.first (List ℕ))).congr (fun _ => rfl)

private theorem qolStageAReg_cost (z : QOLFlat × List ℕ) :
    let x := z.1
    let g : FlatGraph := ((x.1.1.1, x.1.1.2.1), (x.2.1.1, x.2.1.2))
    let topo := sccTopo g
    qolStageAReg.plan.cost z ≤
      sccTopoRegion.plan.cost g + sccInteriorCircFromTopoRegion.plan.cost (g, topo) +
        14 * x.2.1.1.length + 14 * x.2.1.2.length + 7 * topo.2.2.length +
        32 * x.1.1.1 + 24 * x.1.1.2.1 + 4 * (x.1.1.1 * x.1.1.2.2) + 160 := by
  intro x g topo
  dsimp only [qolStageAReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have ht1 := copyNatListRegion_cost x.2.1.1
  have hh1 := copyNatListRegion_cost x.2.1.2
  have hm1 := copyNatListRegion_cost topo.2.2
  have hbp := qolBuildPrepRegion_cost (x, (topo.2.2, sccInteriorCircFromTopo (g, topo)))
  dsimp only at hbp
  change (((((((((((((((1 + copyNatListRegion.plan.cost x.2.1.1) + 1) +
    copyNatListRegion.plan.cost x.2.1.1) + 1) + copyNatListRegion.plan.cost x.2.1.2) + 1) +
    copyNatListRegion.plan.cost x.2.1.2) + 1) + sccTopoRegion.plan.cost g) + 1) +
    copyNatListRegion.plan.cost topo.2.2) + 1) +
    sccInteriorCircFromTopoRegion.plan.cost (g, topo)) + 1) +
    qolBuildPrepRegion.plan.cost (x, (topo.2.2, sccInteriorCircFromTopo (g, topo)))) ≤ _
  omega

/-- Compiled `VerifiedRegion` implementing `qolRunFn` given any compiled `sqReg`. -/
noncomputable def qolSolverRegionImpl {sqRun : List ℕ × List ℕ → Output}
    (sqReg : VerifiedRegion sqRun) (C_tape d_tape : ℕ) :
    VerifiedRegion (qolRunFn sqRun C_tape d_tape) :=
  (qolStageAReg
    |>.thenDo (qolEmitSqStreamKeepRegion.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((QOLFlat × QOLPrep) × List ℕ) × List ℕ =>
        let xp := z.1.1; let raw := z.1.2; let xs := z.2
        let x := xp.1; let p := xp.2
        ((((x.1.1.1, x.1.1.2.1, x.1.1.2.2, x.1.2.2.1.2.2.2, p.1.2.2.1.2.2.1), xs) : QOLSliceIn),
         (raw, xp))))
    |>.thenDo ((qolSliceTapeRegion C_tape d_tape).first (List ℕ × (QOLFlat × QOLPrep)))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (List ℕ × (QOLFlat × QOLPrep)) => ((z.2.1, z.1), z.2.2)))
    |>.thenDo (sqReg.first (QOLFlat × QOLPrep))
    |>.thenDo (verified_moving_action
      (fun z : Output × (QOLFlat × QOLPrep) => ((z.2, z.1) : QOLPostIn)))
    |>.thenDo qolPostprocessRegion).congr (fun _ => rfl)

/-! ## 3. Metric & Tape-Projection Helpers -/

private theorem qol_log2_le_of_mul_pow {C d R : ℕ} (x : ℕ) (hx : x ≤ C * R ^ d) :
    x.log2 ≤ (C.log2 + 1) + d * Nat.clog 2 R := by
  have h1 : C ≤ 2 ^ (C.log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    exact le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C)
  have h2 : R ≤ 2 ^ Nat.clog 2 R := Nat.le_pow_clog (by decide) R
  have hpow : x ≤ 2 ^ ((C.log2 + 1) + d * Nat.clog 2 R) := by
    calc x ≤ C * R ^ d := hx
      _ ≤ 2 ^ (C.log2 + 1) * (2 ^ Nat.clog 2 R) ^ d :=
          Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 d)
      _ = 2 ^ ((C.log2 + 1) + d * Nat.clog 2 R) := by
          rw [← pow_mul, Nat.mul_comm (Nat.clog 2 R) d, ← pow_add]
  rw [Nat.log2_eq_log_two]
  calc Nat.log 2 x ≤ Nat.log 2 (2 ^ ((C.log2 + 1) + d * Nat.clog 2 R)) :=
        Nat.log_mono_right hpow
    _ = (C.log2 + 1) + d * Nat.clog 2 R := Nat.log_pow (by decide : 1 < 2) _

private theorem qol_tapeFraction_take_le (L N : ℕ) (hL : L ≤ N) (bad : List Bool → Prop) :
    (tapeFraction N (fun bs => bad (bs.take L)) : ℝ) ≤ (tapeFraction L bad : ℝ) := by
  classical
  unfold tapeFraction
  have h2N : (2 : ℕ) ^ N = 2 ^ L * 2 ^ (N - L) := by rw [← pow_add, Nat.add_sub_of_le hL]
  have hcard :
      (Finset.univ.filter fun bs : Fin N → Fin 2 =>
        bad ((List.map finTwoEquiv (List.ofFn bs)).take L)).card =
      (Finset.univ.filter fun a : Fin L → Fin 2 =>
        bad (List.map finTwoEquiv (List.ofFn a))).card * 2 ^ (N - L) := by
    let split : (Fin N → Fin 2) ≃ (Fin L → Fin 2) × (Fin (N - L) → Fin 2) :=
      { toFun := fun f => (fun i => f ⟨i.val, by omega⟩, fun j => f ⟨L + j.val, by omega⟩)
        invFun := fun p k => if h : k.val < L then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - L, by omega⟩
        left_inv := fun f => by
          funext k; dsimp only; split_ifs with h
          · rfl
          · exact congrArg f (Fin.ext (by dsimp only; omega))
        right_inv := fun p => by
          apply Prod.ext <;> funext i
          · dsimp only; rw [dif_pos i.isLt]
          · dsimp only; rw [dif_neg (by omega : ¬ L + i.val < L)]
            exact congrArg p.2 (Fin.ext (by dsimp only; omega)) }
    have htake : ∀ f : Fin N → Fin 2,
        (List.map finTwoEquiv (List.ofFn f)).take L = List.map finTwoEquiv (List.ofFn (split f).1) := by
      intro f
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2; simp [split]
    have hcard_eq :
        (Finset.univ.filter fun bs : Fin N → Fin 2 =>
          bad ((List.map finTwoEquiv (List.ofFn bs)).take L)).card =
        ((Finset.univ.filter fun a : Fin L → Fin 2 =>
          bad (List.map finTwoEquiv (List.ofFn a))) ×ˢ
          (Finset.univ : Finset (Fin (N - L) → Fin 2))).card := by
      refine Finset.card_bij (fun f _ => split f) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, htake f] at hf
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact hf
      · intro f1 _ f2 _ h; exact split.injective h
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
        refine ⟨split.symm p, ?_, split.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, htake, split.apply_symm_apply]
        exact hp
    rw [hcard_eq, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  dsimp only
  have h2N_q : (2 : ℚ) ^ N = (2 : ℚ) ^ L * (2 : ℚ) ^ (N - L) := by exact_mod_cast h2N
  rw [hcard, h2N_q]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (N - L) := by positivity
  push_cast
  rw [mul_div_mul_right _ _ (ne_of_gt hpos)]

private theorem qolPostprocess_metric_le {I : QOLQuery} (hI : I.Valid)
    (topo : SccTopoOut) (hcirc : List ℕ) (y : Output) :
    inputMetric (qolPostprocess I.toFlat (qolBuildPrep I.toFlat topo hcirc) y) ≤
      100 * (I.R + inputMetric y + 2) ^ 3 := by
  set M := I.R + inputMetric y + 2
  have hM2 : 2 ≤ M := by dsimp only [M]; omega
  have hM1 : 1 ≤ M := by omega
  have hbase : 2 + I.n + I.m + I.k + I.U_c + I.D_π + I.σNum + I.σDen +
      I.ε₀Num + I.ε₀Den + I.κNum + I.κDen + I.D_f + I.cMax + I.fMaxNum ≤ I.R := by
    have h1 : _ ≤ max (2 + I.n + I.m + I.k + I.U_c + I.D_π + I.σNum + I.σDen +
        I.ε₀Num + I.ε₀Den + I.κNum + I.κDen + I.D_f + I.cMax + I.fMaxNum) 3 := le_max_left _ _
    unfold QOLQuery.R; omega
  have hS_le : y.2.1 ≤ inputMetric y := by
    have h1 : inputMetric y.2.1 ≤ inputMetric y :=
      (inputMetric_fst_le _ _).trans (inputMetric_snd_le _ _)
    rw [inputMetric_nat] at h1; omega
  have hfl_met : inputMetric y.2.2.1 ≤ inputMetric y :=
    (inputMetric_fst_le _ _).trans ((inputMetric_snd_le _ _).trans (inputMetric_snd_le _ _))
  have hpr_met : inputMetric y.2.2.2 ≤ inputMetric y :=
    (inputMetric_snd_le _ _).trans ((inputMetric_snd_le _ _).trans (inputMetric_snd_le _ _))
  have hfl_get : ∀ idx, (y.2.2.1.getD idx (0, 0)).1 ≤ inputMetric y ∧
      (y.2.2.1.getD idx (0, 0)).2 ≤ inputMetric y := fun idx => by
    by_cases hi : idx < y.2.2.1.length
    · rw [List.getD_eq_getElem _ _ hi]
      have hmem := BlockFlow.Word.Program.RefineRegion.ReplayHelpers.list_mem_pair_le_inputMetric
        (List.getElem_mem hi)
      omega
    · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hpr_get : ∀ idx, (y.2.2.2.getD idx (0, 0)).1 ≤ inputMetric y ∧
      (y.2.2.2.getD idx (0, 0)).2 ≤ inputMetric y := fun idx => by
    by_cases hi : idx < y.2.2.2.length
    · rw [List.getD_eq_getElem _ _ hi]
      have hmem := BlockFlow.Word.Program.RefineRegion.ReplayHelpers.list_mem_pair_le_inputMetric
        (List.getElem_mem hi)
      omega
    · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hnilN : inputMetric ([] : List ℕ) ≤ 1 := by
    simpa using inputMetric_list_nat_le ([] : List ℕ) 0 (by simp)
  have hnilP : inputMetric ([] : List (ℕ × ℕ)) ≤ 1 := by
    simpa using inputMetric_list_pair_le ([] : List (ℕ × ℕ)) 0 (by simp)
  have hM_le2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hM1
  have hM2_le3 : M ^ 2 ≤ M ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hM1
  have hM_le3 : M ≤ M ^ 3 := hM_le2.trans hM2_le3
  have h1_le3 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hM1
  unfold qolPostprocess; dsimp only
  split_ifs with hy1 hcond
  · -- Outcome 1: `((1, 1, y.2.1 * (8 * εD + εN)), (xNum, dNum, []))`
    set p := qolBuildPrep I.toFlat topo hcirc
    set qK := 2 * I.k * (2 * I.n + p.1.1.1)
    set nPi := 2 * I.k * I.n
    set nEd := 2 * I.k * p.1.1.1
    set xL := qolFlatXNum I.m p.1.1.1 qK nPi I.ε₀Den p.2.1.1 y.2.2.1
    set dL := qolFlatDNum I.n qK nPi nEd I.ε₀Den y.2.2.1
    have hden : y.2.1 * (8 * I.ε₀Den + I.ε₀Num) ≤ 9 * M ^ 2 := by
      have h1 : y.2.1 ≤ M := by dsimp only [M]; omega
      have h2 : 8 * I.ε₀Den + I.ε₀Num ≤ 9 * M := by dsimp only [M]; omega
      calc y.2.1 * (8 * I.ε₀Den + I.ε₀Num) ≤ M * (9 * M) := Nat.mul_le_mul h1 h2
        _ = 9 * M ^ 2 := by ring
    have hx_len : xL.length = I.m := by
      unfold xL qolFlatXNum
      have hgen : ∀ (t : ℕ) (arr : List ℕ), arr.length = I.m →
          ((List.range t).foldl (fun a idx =>
            a.set (p.2.1.1.getD idx 0) (8 * I.ε₀Den *
              ((y.2.2.1.getD (qK + nPi + 2 * idx) (0, 0)).1 -
               (y.2.2.1.getD (qK + nPi + 2 * idx) (0, 0)).2))) arr).length = I.m := by
        intro t; induction t with
        | zero => intro arr h; exact h
        | succ t ih =>
          intro arr h
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.length_set, ih arr h]
      exact hgen p.1.1.1 (List.replicate I.m 0) List.length_replicate
    have hx_mem : ∀ a ∈ xL, a ≤ 8 * M ^ 2 := by
      unfold xL qolFlatXNum
      have hgen : ∀ (t : ℕ) (arr : List ℕ), (∀ a ∈ arr, a ≤ 8 * M ^ 2) →
          ∀ a ∈ (List.range t).foldl (fun arr idx =>
            arr.set (p.2.1.1.getD idx 0) (8 * I.ε₀Den *
              ((y.2.2.1.getD (qK + nPi + 2 * idx) (0, 0)).1 -
               (y.2.2.1.getD (qK + nPi + 2 * idx) (0, 0)).2))) arr, a ≤ 8 * M ^ 2 := by
        intro t; induction t with
        | zero => intro arr h; exact h
        | succ t ih =>
          intro arr h a ha
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ha
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
          by_cases heq : i = p.2.1.1.getD t 0
          · subst heq
            rw [List.getElem_set_self]
            have h1 : I.ε₀Den ≤ M := by dsimp only [M]; omega
            have h2 : (y.2.2.1.getD (qK + nPi + 2 * t) (0, 0)).1 -
                (y.2.2.1.getD (qK + nPi + 2 * t) (0, 0)).2 ≤ M := by
              have := (hfl_get (qK + nPi + 2 * t)).1; dsimp only [M]; omega
            calc 8 * I.ε₀Den * _ ≤ (8 * M) * M := Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
              _ = 8 * M ^ 2 := by ring
          · rw [List.getElem_set_ne (Ne.symm heq)]
            exact ih arr h _ (List.getElem_mem (by rw [List.length_set] at hi; exact hi))
      exact hgen p.1.1.1 (List.replicate I.m 0) (fun a ha => by
        rw [List.mem_replicate] at ha; omega)
    have hd_mem : ∀ a ∈ dL, a ≤ 8 * M ^ 2 := by
      intro a ha
      simp only [dL, qolFlatDNum, List.mem_map, List.mem_range] at ha
      obtain ⟨v, _, rfl⟩ := ha
      have h1 : I.ε₀Den ≤ M := by dsimp only [M]; omega
      have h2 : (y.2.2.1.getD (qK + nPi + nEd + 2 * v) (0, 0)).1 -
          (y.2.2.1.getD (qK + nPi + nEd + 2 * v) (0, 0)).2 ≤ M := by
        have := (hfl_get (qK + nPi + nEd + 2 * v)).1; dsimp only [M]; omega
      calc 8 * I.ε₀Den * _ ≤ (8 * M) * M := Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
        _ = 8 * M ^ 2 := by ring
    have hx_met : inputMetric xL ≤ I.m + 8 * M ^ 2 + 1 := by
      have := inputMetric_list_nat_le xL (8 * M ^ 2) hx_mem; rw [hx_len] at this; exact this
    have hd_met : inputMetric dL ≤ I.n + 8 * M ^ 2 + 1 := by
      have := inputMetric_list_nat_le dL (8 * M ^ 2) hd_mem
      have hlen : dL.length = I.n := by simp [dL, qolFlatDNum]
      rw [hlen] at this; exact this
    have hprod := inputMetric_prod_le ((1 : ℕ), (1 : ℕ), y.2.1 * (8 * I.ε₀Den + I.ε₀Num))
      (xL, dL, ([] : List (ℕ × ℕ)))
    have hp1 := inputMetric_prod_le (1 : ℕ) ((1 : ℕ), y.2.1 * (8 * I.ε₀Den + I.ε₀Num))
    have hp12 := inputMetric_prod_le (1 : ℕ) (y.2.1 * (8 * I.ε₀Den + I.ε₀Num))
    have hp2 := inputMetric_prod_le xL (dL, ([] : List (ℕ × ℕ)))
    have hp22 := inputMetric_prod_le dL ([] : List (ℕ × ℕ))
    have hn1 : inputMetric (1 : ℕ) = 1 := by rw [inputMetric_nat]; rfl
    have hnden : inputMetric (y.2.1 * (8 * I.ε₀Den + I.ε₀Num)) ≤ 9 * M ^ 2 + 1 := by
      rw [inputMetric_nat]; omega
    change inputMetric ((1, 1, y.2.1 * (8 * I.ε₀Den + I.ε₀Num)), (xL, dL, [])) ≤ 100 * M ^ 3
    omega
  · -- Outcome 2: `((1, 2, Dπ * y.2.1), ([], [], fTildePairs))`
    set fL := qolFlatFTildePairs I.n I.k I.D_π I.toFlat.2.2.1.1 y.2.2.2
    have hden : I.D_π * y.2.1 ≤ M ^ 2 := by
      have h1 : I.D_π ≤ M := by dsimp only [M]; omega
      have h2 : y.2.1 ≤ M := by dsimp only [M]; omega
      calc I.D_π * y.2.1 ≤ M * M := Nat.mul_le_mul h1 h2
        _ = M ^ 2 := (sq M).symm
    have hzb_le : ∀ j, qolFlatZBarPos I.n I.toFlat.2.2.1.1 y.2.2.2 j ≤ 2 * M ^ 2 ∧
        qolFlatZBarNeg I.n I.toFlat.2.2.1.1 y.2.2.2 j ≤ 2 * M ^ 2 := fun j => by
      have hsumP : qolFlatZBarPos I.n I.toFlat.2.2.1.1 y.2.2.2 j ≤
          (∑ u : Fin I.n, I.piNum u) * (2 * inputMetric y) := by
        unfold qolFlatZBarPos
        change rangeSum I.n _ ≤ _
        rw [rangeSum_eq_fin_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun u _ => ?_
        have hpi : I.toFlat.2.2.1.1.getD u.val 0 = I.piNum u := by simp [QOLQuery.toFlat]
        rw [hpi]
        have h1 := (hpr_get (j * (I.n + 1) + u.val)).2
        have h2 := (hpr_get (j * (I.n + 1) + I.n)).1
        exact Nat.mul_le_mul_left _ (by omega)
      have hsumN : qolFlatZBarNeg I.n I.toFlat.2.2.1.1 y.2.2.2 j ≤
          (∑ u : Fin I.n, I.piNum u) * (2 * inputMetric y) := by
        unfold qolFlatZBarNeg
        change rangeSum I.n _ ≤ _
        rw [rangeSum_eq_fin_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun u _ => ?_
        have hpi : I.toFlat.2.2.1.1.getD u.val 0 = I.piNum u := by simp [QOLQuery.toFlat]
        rw [hpi]
        have h1 := (hpr_get (j * (I.n + 1) + u.val)).1
        have h2 := (hpr_get (j * (I.n + 1) + I.n)).2
        exact Nat.mul_le_mul_left _ (by omega)
      rw [hI.piNum_sum] at hsumP hsumN
      have hprod : I.D_π * (2 * inputMetric y) ≤ 2 * M ^ 2 := by
        have h1 : I.D_π ≤ M := by dsimp only [M]; omega
        have h2 : inputMetric y ≤ M := by dsimp only [M]; omega
        calc I.D_π * (2 * inputMetric y) ≤ M * (2 * M) := Nat.mul_le_mul h1 (by omega)
          _ = 2 * M ^ 2 := by ring
      exact ⟨hsumP.trans hprod, hsumN.trans hprod⟩
    have hf_mem : ∀ q ∈ fL, q.1 ≤ 4 * M ^ 2 ∧ q.2 ≤ 4 * M ^ 2 := by
      intro q hq
      simp only [fL, qolFlatFTildePairs, List.mem_map, List.mem_range] at hq
      obtain ⟨idx, _, rfl⟩ := hq
      set v := idx / I.k; set j := idx % I.k
      have hpv := hpr_get (j * (I.n + 1) + v)
      have hr := hpr_get (j * (I.n + 1) + I.n)
      have hdm : I.D_π * (2 * inputMetric y) ≤ 2 * M ^ 2 := by
        have h1 : I.D_π ≤ M := by dsimp only [M]; omega
        have h2 : inputMetric y ≤ M := by dsimp only [M]; omega
        calc I.D_π * (2 * inputMetric y) ≤ M * (2 * M) := Nat.mul_le_mul h1 (by omega)
          _ = 2 * M ^ 2 := by ring
      have hzbN : ((List.range I.k).map (qolFlatZBarNeg I.n I.toFlat.2.2.1.1 y.2.2.2)).getD j 0 ≤
          2 * M ^ 2 := by
        by_cases hj : j < I.k
        · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
          exact (hzb_le j).2
        · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
      have hzbP : ((List.range I.k).map (qolFlatZBarPos I.n I.toFlat.2.2.1.1 y.2.2.2)).getD j 0 ≤
          2 * M ^ 2 := by
        by_cases hj : j < I.k
        · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
          exact (hzb_le j).1
        · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
      have h1 : I.D_π * ((y.2.2.2.getD (j * (I.n + 1) + v) (0, 0)).2 +
          (y.2.2.2.getD (j * (I.n + 1) + I.n) (0, 0)).1) ≤ 2 * M ^ 2 :=
        (Nat.mul_le_mul_left _ (by omega)).trans hdm
      have h2 : I.D_π * ((y.2.2.2.getD (j * (I.n + 1) + v) (0, 0)).1 +
          (y.2.2.2.getD (j * (I.n + 1) + I.n) (0, 0)).2) ≤ 2 * M ^ 2 :=
        (Nat.mul_le_mul_left _ (by omega)).trans hdm
      exact ⟨by omega, by omega⟩
    have hf_met : inputMetric fL ≤ 2 * (I.n * I.k) + 4 * M ^ 2 + 1 := by
      have := inputMetric_list_pair_le fL (4 * M ^ 2) hf_mem
      have hlen : fL.length = I.n * I.k := by simp [fL, qolFlatFTildePairs]
      rw [hlen] at this; exact this
    have hnk : I.n * I.k ≤ M ^ 2 := by
      have h1 : I.n ≤ M := by dsimp only [M]; omega
      have h2 : I.k ≤ M := by dsimp only [M]; omega
      calc I.n * I.k ≤ M * M := Nat.mul_le_mul h1 h2
        _ = M ^ 2 := (sq M).symm
    have hprod := inputMetric_prod_le ((1 : ℕ), (2 : ℕ), I.D_π * y.2.1)
      (([] : List ℕ), ([] : List ℕ), fL)
    have hp1 := inputMetric_prod_le (1 : ℕ) ((2 : ℕ), I.D_π * y.2.1)
    have hp12 := inputMetric_prod_le (2 : ℕ) (I.D_π * y.2.1)
    have hp2 := inputMetric_prod_le ([] : List ℕ) (([] : List ℕ), fL)
    have hp22 := inputMetric_prod_le ([] : List ℕ) fL
    have hn1 : inputMetric (1 : ℕ) = 1 := by rw [inputMetric_nat]; rfl
    have hn2 : inputMetric (2 : ℕ) = 2 := by rw [inputMetric_nat]; rfl
    have hnden : inputMetric (I.D_π * y.2.1) ≤ M ^ 2 + 1 := by rw [inputMetric_nat]; omega
    change inputMetric ((1, 2, I.D_π * y.2.1), ([], [], fL)) ≤ 100 * M ^ 3
    omega
  · -- Failure output: `((0, 0, 1), ([], [], []))`
    have hprod := inputMetric_prod_le ((0 : ℕ), (0 : ℕ), (1 : ℕ))
      (([] : List ℕ), ([] : List ℕ), ([] : List (ℕ × ℕ)))
    have hp1 := inputMetric_prod_le (0 : ℕ) ((0 : ℕ), (1 : ℕ))
    have hp12 := inputMetric_prod_le (0 : ℕ) (1 : ℕ)
    have hp2 := inputMetric_prod_le ([] : List ℕ) (([] : List ℕ), ([] : List (ℕ × ℕ)))
    have hp22 := inputMetric_prod_le ([] : List ℕ) ([] : List (ℕ × ℕ))
    have hn0 : inputMetric (0 : ℕ) = 1 := by rw [inputMetric_nat]; rfl
    have hn1 : inputMetric (1 : ℕ) = 1 := by rw [inputMetric_nat]; rfl
    omega

/-! ## 4. Main Exported Theorem (`qolOracleRegion`) -/

private theorem qolOracle_clog_le_R {I : QOLQuery} : Nat.clog 2 I.R + 1 ≤ I.R := by
  have hR6 : 6 ≤ I.R := I.R_ge_six
  have h1 : Nat.clog 2 I.R ≤ I.R - 1 := by
    have aux : ∀ k : ℕ, 4 ≤ k → k ≤ 2 ^ (k - 1) := by
      intro k hk; induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk4 : 4 ≤ k
        · have hih := ih hk4
          have hpow : 2 ^ (k - 1) * 2 = 2 ^ (k + 1 - 1) := by
            rw [← pow_succ]; congr 1; omega
          omega
        · have : k = 3 := by omega
          subst this; decide
    exact Nat.clog_le_of_le_pow (aux I.R (by omega))
  omega

private theorem qolOracle_Rsq_le {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc) :
    let O := I.toOracleData topo hcirc
    PublicInput.R (O.toSqOverLinInput (I.toOracleData_valid hI ht hh)) ≤ 40 * I.R ^ 40 := by
  intro O
  have hO : O.Valid := I.toOracleData_valid hI ht hh
  have hU_poly : O.qolU ≤ I.R ^ 40 := qolU_le_poly hI ht hh
  have hR1 : 1 ≤ I.R := by have := I.R_ge_six; omega
  have h1 : PublicInput.R (O.toSqOverLinInput hO) ≤ 20 * O.qolU + 20 := by
    change 2 * max (2 + O.qolN + O.qolM + O.qolK + O.qolU) 3 ≤ 20 * O.qolU + 20
    have hU := hO.qolU_ge_Ureq
    have hK0U : O.qolK ≤ O.qolU := by
      have h1' : O.qolK ≤ O.K0Bound := by
        unfold QOLOracleData.K0Bound
        have hpos : 0 < (1 + O.fMaxNum) ^ 2 * O.Dw * O.Dℓ :=
          Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega : 0 < 1 + O.fMaxNum)) hO.Dw_pos)
            hO.Dℓ_pos
        rw [mul_assoc, mul_assoc]
        exact Nat.le_mul_of_pos_right _ (by rw [← mul_assoc]; exact hpos)
      have h2' : O.K0Bound + 1 ≤ O.Ureq :=
        le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _) (le_max_right _ _)))))
      omega
    have hm := hO.mIn_le; have hn := hO.nAct_le
    have hOn : O.n = I.n := rfl; have hOk : O.k = I.k := rfl
    have hk : 1 ≤ O.k := by rw [hOk]; exact hI.k_pos
    have hn2 : 2 ≤ O.n := by rw [hOn]; exact hI.n_ge2
    have hN : O.qolN ≤ 4 * O.qolK + 4 := by
      unfold QOLOracleData.qolN QOLOracleData.nVertsH QOLOracleData.nVertsResOrig
        QOLOracleData.nPiArcs QOLOracleData.qolK
      have h1' : O.k * (O.n + 1) ≤ 2 * (O.k * O.n) := by
        calc O.k * (O.n + 1) ≤ O.k * (2 * O.n) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (O.k * O.n) := by ring
      have h2' : 2 * O.nAct ≤ 2 * (O.k * O.n) := by
        have : O.n ≤ O.k * O.n := Nat.le_mul_of_pos_left _ hk
        omega
      have h3' : O.mIn * (2 * O.k - 1) ≤ 2 * (O.k * O.mIn) := by
        calc O.mIn * (2 * O.k - 1) ≤ O.mIn * (2 * O.k) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (O.k * O.mIn) := by ring
      have h4' : O.n * (2 * O.k - 1) ≤ 2 * (O.k * O.n) := by
        calc O.n * (2 * O.k - 1) ≤ O.n * (2 * O.k) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (O.k * O.n) := by ring
      have hd : 4 * (2 * O.k * (2 * O.n + O.mIn)) = 16 * (O.k * O.n) + 8 * (O.k * O.mIn) := by
        ring
      have h5' : 2 * O.k * O.n - 1 ≤ 2 * (O.k * O.n) := by
        have : 2 * O.k * O.n = 2 * (O.k * O.n) := by ring
        omega
      omega
    have hM : O.qolM ≤ 3 * O.qolK + 3 := by
      unfold QOLOracleData.qolM QOLOracleData.qolK
      have h1' : O.nAct ≤ 2 * O.k * (2 * O.n + O.mIn) := by
        have : O.n ≤ O.k * O.n := Nat.le_mul_of_pos_left _ hk
        have : 2 * O.k * (2 * O.n + O.mIn) = 4 * (O.k * O.n) + 2 * (O.k * O.mIn) := by ring
        omega
      omega
    omega
  have h40 : 1 ≤ I.R ^ 40 := Nat.one_le_pow 40 I.R hR1
  omega

private theorem qolOracle_logSq_le {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc) :
    let O := I.toOracleData topo hcirc
    logScale (O.toSqOverLinInput (I.toOracleData_valid hI ht hh)) ≤ 45 * (Nat.clog 2 I.R + 1) := by
  intro O
  have hR6 : 6 ≤ I.R := I.R_ge_six
  have hRsq := qolOracle_Rsq_le hI ht hh
  dsimp only at hRsq
  have h40 : 40 * I.R ^ 40 ≤ I.R ^ 45 := by
    have h5 : 40 ≤ I.R ^ 5 := by
      have : (6 : ℕ) ^ 5 ≤ I.R ^ 5 := Nat.pow_le_pow_left hR6 5
      omega
    calc 40 * I.R ^ 40 ≤ I.R ^ 5 * I.R ^ 40 := Nat.mul_le_mul_right _ h5
      _ = I.R ^ 45 := by ring
  have hpow : PublicInput.R (O.toSqOverLinInput (I.toOracleData_valid hI ht hh)) ≤
      2 ^ (45 * Nat.clog 2 I.R) := by
    have hR2 : I.R ≤ 2 ^ Nat.clog 2 I.R := Nat.le_pow_clog (by decide) I.R
    calc PublicInput.R _ ≤ I.R ^ 45 := hRsq.trans h40
      _ ≤ (2 ^ Nat.clog 2 I.R) ^ 45 := Nat.pow_le_pow_left hR2 45
      _ = 2 ^ (45 * Nat.clog 2 I.R) := by rw [← pow_mul, Nat.mul_comm]
  have hcl := Nat.clog_le_of_le_pow hpow
  unfold logScale; omega

private theorem qolOracle_raw_met_le {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc)
    (P_sq : CoreProvider SqOverLinInput Eval.CircuitStore) :
    let O := I.toOracleData topo hcirc
    let sqIn := O.toSqOverLinInput (I.toOracleData_valid hI ht hh)
    inputMetric (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode sqIn)) ≤
      3 * (P_sq.C_front + 1) * 65000 ^ P_sq.d_front * I.R ^ (40 * P_sq.d_front + 1) := by
  intro O sqIn
  have hO : O.Valid := I.toOracleData_valid hI ht hh
  have hR6 : 6 ≤ I.R := I.R_ge_six
  have hR1 : 1 ≤ I.R := by omega
  have hbase : 2 + I.n + I.m + I.k + I.U_c + I.D_π + I.σNum + I.σDen +
      I.ε₀Num + I.ε₀Den + I.κNum + I.κDen + I.D_f + I.cMax + I.fMaxNum ≤ I.R := by
    have h1 : _ ≤ max (2 + I.n + I.m + I.k + I.U_c + I.D_π + I.σNum + I.σDen +
        I.ε₀Num + I.ε₀Den + I.κNum + I.κDen + I.D_f + I.cMax + I.fMaxNum) 3 := le_max_left _ _
    unfold QOLQuery.R; omega
  have hRsq : PublicInput.R sqIn ≤ 40 * I.R ^ 40 := qolOracle_Rsq_le hI ht hh
  have hsz_poly : PublicInput.size sqIn ≤ 60000 * I.R ^ 40 := by
    have hsz := hO.toSqOverLinInput_size_le
    have hkm : I.k * (I.n + I.m) + 1 ≤ 2 * I.R ^ 2 := by
      have h1 : I.k * (I.n + I.m) ≤ I.R * I.R := Nat.mul_le_mul (by omega) (by omega)
      have h2 : 1 ≤ I.R ^ 2 := Nat.one_le_pow 2 I.R hR1
      rw [← sq] at h1; omega
    have hsq : Nat.sqrt (4 * I.ε₀Den) + 1 ≤ 5 * I.R := by
      have h2 : Nat.sqrt (4 * I.ε₀Den) ≤ 4 * I.ε₀Den := Nat.sqrt_le_self _
      omega
    have h3 : I.R ^ 3 ≤ I.R ^ 40 := Nat.pow_le_pow_right hR1 (by decide)
    calc PublicInput.size sqIn
        ≤ 6000 * (I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) := hsz
      _ ≤ 6000 * (2 * I.R ^ 2) * (5 * I.R) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hkm) hsq
      _ = 60000 * I.R ^ 3 := by ring
      _ ≤ 60000 * I.R ^ 40 := Nat.mul_le_mul_left _ h3
  have hsum : PublicInput.R sqIn + PublicInput.size sqIn + 2 ≤ 65000 * I.R ^ 40 := by
    have h40 : 1 ≤ I.R ^ 40 := Nat.one_le_pow 40 I.R hR1
    omega
  have henc_met : inputMetric (PublicInput.encode sqIn) ≤
      (P_sq.C_front + 1) * 65000 ^ P_sq.d_front * I.R ^ (40 * P_sq.d_front + 1) := by
    have hpow_le : I.R ^ (40 * P_sq.d_front) ≤ I.R ^ (40 * P_sq.d_front + 1) :=
      Nat.pow_le_pow_right hR1 (by omega)
    calc inputMetric (PublicInput.encode sqIn)
        ≤ P_sq.C_front * (PublicInput.R sqIn + PublicInput.size sqIn + 2) ^ P_sq.d_front :=
            P_sq.encode_metric sqIn
      _ ≤ (P_sq.C_front + 1) * (65000 * I.R ^ 40) ^ P_sq.d_front :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hsum _)
      _ = (P_sq.C_front + 1) * 65000 ^ P_sq.d_front * I.R ^ (40 * P_sq.d_front) := by
            rw [Nat.mul_pow, ← pow_mul]; ring
      _ ≤ (P_sq.C_front + 1) * 65000 ^ P_sq.d_front * I.R ^ (40 * P_sq.d_front + 1) :=
            Nat.mul_le_mul_left _ hpow_le
  have hraw_le : inputMetric (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode sqIn)) ≤
      2 * inputMetric (PublicInput.encode sqIn) + 1 := by
    have hlen := length_le_inputMetric (PublicInput.encode sqIn)
    have h1 := inputMetric_list_nat_le
      (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode sqIn))
      (inputMetric (PublicInput.encode sqIn)) (fun w hw => le_inputMetric _ hw)
    omega
  have h1_pos : 1 ≤ (P_sq.C_front + 1) * 65000 ^ P_sq.d_front * I.R ^ (40 * P_sq.d_front + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by omega))
  have h3 : 3 * (P_sq.C_front + 1) * 65000 ^ P_sq.d_front * I.R ^ (40 * P_sq.d_front + 1) =
      3 * ((P_sq.C_front + 1) * 65000 ^ P_sq.d_front * I.R ^ (40 * P_sq.d_front + 1)) := by ring
  omega

private theorem qolOracle_cost_bound
    {sqRun : List ℕ × List ℕ → Output} (sqReg : VerifiedRegion sqRun)
    (C_t d_t C_c0 d_c0 : ℕ) {I : QOLQuery} (hI : I.Valid) (xs : List ℕ)
    (hsq_all :
      let g : FlatGraph := ((I.toFlat.1.1.1, I.toFlat.1.1.2.1), (I.toFlat.2.1.1, I.toFlat.2.1.2))
      let topo := sccTopo g
      let hcirc := sccInteriorCircFromTopo (g, topo)
      let O := I.toOracleData topo hcirc
      let hg : FlatGraphSpec I.bfDigraph g :=
        ⟨rfl, rfl, by simp [g, QOLQuery.toFlat], by simp [g, QOLQuery.toFlat],
          fun e => by simp [g, QOLQuery.toFlat, QOLQuery.bfDigraph],
          fun e => by simp [g, QOLQuery.toFlat, QOLQuery.bfDigraph]⟩
      let ht : SccTopoSpec I.bfDigraph topo := sccTopo_spec I.bfDigraph g hg
      let hh : SccInteriorCircSpec I.bfDigraph topo hcirc :=
        sccInteriorCircFromTopo_spec I.bfDigraph g topo hg ht
      let sqIn := O.toSqOverLinInput (I.toOracleData_valid hI ht hh)
      ∀ xs' : List ℕ, sqReg.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode sqIn), xs') ≤
        C_c0 * (PublicInput.size sqIn + xs'.length + 1) * (logScale sqIn) ^ d_c0) :
    let C_c := C_c0 + 1
    let C_tape := 3 * C_t * 6000 * 45 ^ d_t
    let d_cost := max (d_c0 + d_t + 1) 2
    let C_cost := 6200 + 20 * d_t + C_c * (6000 + C_tape + 2) * 45 ^ d_c0
    (qolSolverRegionImpl sqReg C_t d_t).plan.cost (I.toFlat, xs) ≤
      C_cost * ((I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) + xs.length + 1) *
        (Nat.clog 2 I.R + 1) ^ d_cost := by
  intro C_c C_tape d_cost C_cost
  set g : FlatGraph := ((I.toFlat.1.1.1, I.toFlat.1.1.2.1), (I.toFlat.2.1.1, I.toFlat.2.1.2))
  have hg : FlatGraphSpec I.bfDigraph g :=
    ⟨rfl, rfl, by simp [g, QOLQuery.toFlat], by simp [g, QOLQuery.toFlat],
      fun e => by simp [g, QOLQuery.toFlat, QOLQuery.bfDigraph],
      fun e => by simp [g, QOLQuery.toFlat, QOLQuery.bfDigraph]⟩
  set topo := sccTopo g
  have ht : SccTopoSpec I.bfDigraph topo := sccTopo_spec I.bfDigraph g hg
  set hcirc := sccInteriorCircFromTopo (g, topo)
  have hh : SccInteriorCircSpec I.bfDigraph topo hcirc :=
    sccInteriorCircFromTopo_spec I.bfDigraph g topo hg ht
  set O := I.toOracleData topo hcirc
  have hO : O.Valid := I.toOracleData_valid hI ht hh
  set sqIn := O.toSqOverLinInput hO
  set p := qolBuildPrep I.toFlat (0, ([], topo.2.2)) hcirc
  have hp_eq : p = qolBuildPrep I.toFlat topo hcirc := rfl
  set raw := qolEmitSqStream (I.toFlat, p)
  have hraw_eq : raw = Formalgo.Code.encode (Value := ℕ) (PublicInput.encode sqIn) :=
    qolEmitSqStream_eq hI ht hh
  have hR6 : 6 ≤ I.R := I.R_ge_six
  have hR1 : 1 ≤ I.R := by omega
  have hlog1 : 1 ≤ Nat.clog 2 I.R + 1 := by omega
  have hbase : 2 + I.n + I.m + I.k + I.U_c + I.D_π + I.σNum + I.σDen +
      I.ε₀Num + I.ε₀Den + I.κNum + I.κDen + I.D_f + I.cMax + I.fMaxNum ≤ I.R := by
    have h1 : _ ≤ max (2 + I.n + I.m + I.k + I.U_c + I.D_π + I.σNum + I.σDen +
        I.ε₀Num + I.ε₀Den + I.κNum + I.κDen + I.D_f + I.cMax + I.fMaxNum) 3 := le_max_left _ _
    unfold QOLQuery.R; omega
  have hU_poly : O.qolU ≤ I.R ^ 40 := qolU_le_poly hI ht hh
  have hpU_eq : p.1.2.2.1.2.2.1 = O.qolU := by
    rw [hp_eq]; exact (qolBuildPrep_eq_oracle hI topo hcirc).2.2.2.2.2.2.2.2.1
  have hεD_pos : 1 ≤ I.ε₀Den := hO.ε₀Den_pos
  set tapeNeed := C_tape * (I.k * (I.n + I.m) + 1) *
    (Nat.sqrt (4 * I.ε₀Den) + 1) * (Nat.clog 2 I.R + 1) ^ d_t
  have hcap_le_need : qolTapeCapPow2 C_t d_t I.n I.m I.k I.ε₀Den O.qolU ≤ tapeNeed := by
    have h1 := qolTapeCapPow2_le C_t d_t I.n I.m I.k I.ε₀Den O.qolU hεD_pos
    have h2 := qolTapeCap_le_poly C_t d_t hI ht hh
    have hmul : (45 * (Nat.clog 2 I.R + 1)) ^ d_t = 45 ^ d_t * (Nat.clog 2 I.R + 1) ^ d_t :=
      Nat.mul_pow 45 (Nat.clog 2 I.R + 1) d_t
    rw [hmul] at h2
    have hrew : 3 * (C_t * 6000 * (I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) *
        (45 ^ d_t * (Nat.clog 2 I.R + 1) ^ d_t)) = tapeNeed := by
      dsimp only [tapeNeed, C_tape]; ring
    calc qolTapeCapPow2 C_t d_t I.n I.m I.k I.ε₀Den O.qolU
        ≤ 3 * qolTapeCap C_t d_t I.n I.m I.k I.ε₀Den O.qolU := h1
      _ ≤ 3 * (C_t * 6000 * (I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) *
          (45 ^ d_t * (Nat.clog 2 I.R + 1) ^ d_t)) := Nat.mul_le_mul_left 3 h2
      _ = tapeNeed := hrew
  have hlogSq_le : logScale sqIn ≤ 45 * (Nat.clog 2 I.R + 1) := qolOracle_logSq_le hI ht hh
  set xs01 := qolSliceTape C_t d_t ((I.n, I.m, I.k, I.ε₀Den, p.1.2.2.1.2.2.1), xs)
  set y := sqRun (raw, xs01)
  dsimp only [qolSolverRegionImpl]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hA := qolStageAReg_cost (I.toFlat, xs)
  have hst := sccTopoRegion_cost g
  have hint := sccInteriorCircFromTopoRegion_cost (g, topo)
  have hem := qolEmitSqStreamKeepRegion_cost (I.toFlat, p)
  have hsl := qolSliceTapeRegion_cost C_t d_t ((I.n, I.m, I.k, I.ε₀Den, p.1.2.2.1.2.2.1), xs)
  have hsq : sqReg.plan.cost (raw, xs01) ≤
      C_c0 * (PublicInput.size sqIn + xs01.length + 1) * (logScale sqIn) ^ d_c0 := by
    have h := hsq_all xs01; rwa [← hraw_eq] at h
  have hpost := qolPostprocessRegion_cost ((I.toFlat, p), y)
  have hglen : g.1.1 = I.n ∧ g.1.2 = I.m ∧ g.2.1.length = I.m ∧ g.2.2.length = I.m :=
    ⟨rfl, rfl, by simp [g, QOLQuery.toFlat], by simp [g, QOLQuery.toFlat]⟩
  have hmlen : topo.2.2.length = I.m := ht.intra_len
  have hnc : topo.1 ≤ I.n := ht.numComps_le
  have hmIn : p.1.1.1 ≤ I.m := by
    rw [hp_eq, (qolBuildPrep_eq_oracle hI topo hcirc).1]; exact hO.mIn_le
  have hnAct : p.1.1.2.1 ≤ I.n := by
    rw [hp_eq, (qolBuildPrep_eq_oracle hI topo hcirc).2.1]; exact hO.nAct_le
  have hn1 : 1 ≤ I.n := by have := hI.n_ge2; omega
  have hk1 : 1 ≤ I.k := hI.k_pos
  have hem_len : qolEmitLen (I.toFlat, p) ≤ 200 * (I.k * (I.n + I.m) + 1) :=
    qolEmitLen_le (I.toFlat, p) hmIn hnAct hn1 hk1
  have hlogU_p : (20 * p.1.2.2.1.2.2.1 + 20).log2 ≤ 45 * (Nat.clog 2 I.R + 1) := by
    rw [hpU_eq]
    have h40 : 1 ≤ I.R ^ 40 := Nat.one_le_pow 40 I.R hR1
    have hle : 20 * O.qolU + 20 ≤ 40 * I.R ^ 40 := by omega
    have h := qol_log2_le_of_mul_pow (C := 40) (d := 40) (R := I.R) _ hle
    have h40l : (40 : ℕ).log2 = 5 := by decide
    rw [h40l] at h; omega
  have hlogE : (4 * I.ε₀Den).log2 ≤ 5 * (Nat.clog 2 I.R + 1) := by
    have hle : 4 * I.ε₀Den ≤ 4 * I.R ^ 1 := by rw [pow_one]; omega
    have h := qol_log2_le_of_mul_pow (C := 4) (d := 1) (R := I.R) _ hle
    have h4l : (4 : ℕ).log2 = 2 := by decide
    rw [h4l] at h; omega
  set S := (I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1)
  have hKnm_le_S : I.k * (I.n + I.m) + 1 ≤ S :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hnm_le_S : I.n + I.m ≤ I.k * (I.n + I.m) := Nat.le_mul_of_pos_left _ hk1
  have hkn_le : I.k * I.n ≤ I.k * (I.n + I.m) := Nat.mul_le_mul_left _ (by omega)
  have hnk_le : I.n * I.k ≤ I.k * (I.n + I.m) := by rw [Nat.mul_comm]; exact hkn_le
  have hk_le : I.k ≤ I.k * (I.n + I.m) := Nat.le_mul_of_pos_right _ (by omega)
  have hqK_le : 8 * I.k * (2 * I.n + p.1.1.1) ≤ 16 * (I.k * (I.n + I.m)) := by
    have : 2 * I.n + p.1.1.1 ≤ 2 * (I.n + I.m) := by omega
    calc 8 * I.k * (2 * I.n + p.1.1.1) ≤ 8 * I.k * (2 * (I.n + I.m)) :=
          Nat.mul_le_mul_left _ this
      _ = 16 * (I.k * (I.n + I.m)) := by ring
  have hsq_bound : sqReg.plan.cost (raw, xs01) ≤
      (C_c * (6000 + C_tape + 2) * 45 ^ d_c0) * (S + xs.length + 1) *
        (Nat.clog 2 I.R + 1) ^ d_cost := by
    have hsz := hO.toSqOverLinInput_size_le
    have hxs_len : xs01.length ≤ tapeNeed := by
      have h1 := qolSliceTape_length_le_cap C_t d_t ((I.n, I.m, I.k, I.ε₀Den, p.1.2.2.1.2.2.1), xs)
      dsimp only at h1
      change xs01.length ≤ qolTapeCapPow2 C_t d_t I.n I.m I.k I.ε₀Den p.1.2.2.1.2.2.1 at h1
      rw [hpU_eq] at h1; exact h1.trans hcap_le_need
    have hpow1 : 1 ≤ (Nat.clog 2 I.R + 1) ^ d_t := Nat.one_le_pow _ _ hlog1
    have hsum_sz : PublicInput.size sqIn + xs01.length + 1 ≤
        (6000 + C_tape + 2) * S * (Nat.clog 2 I.R + 1) ^ d_t := by
      have hsz' : PublicInput.size sqIn ≤ 6000 * S := by
        dsimp only [S]; calc PublicInput.size sqIn
            ≤ 6000 * (I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) := hsz
          _ = 6000 * ((I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1)) := by ring
      have hsz_p : PublicInput.size sqIn ≤ 6000 * S * (Nat.clog 2 I.R + 1) ^ d_t :=
        hsz'.trans (Nat.le_mul_of_pos_right _ hpow1)
      have hneed' : tapeNeed = C_tape * S * (Nat.clog 2 I.R + 1) ^ d_t := by
        dsimp only [tapeNeed, S]; ring
      have h1S : 1 ≤ S * (Nat.clog 2 I.R + 1) ^ d_t :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hpow1
      have hdist : (6000 + C_tape + 2) * S * (Nat.clog 2 I.R + 1) ^ d_t =
          6000 * S * (Nat.clog 2 I.R + 1) ^ d_t + C_tape * S * (Nat.clog 2 I.R + 1) ^ d_t +
            2 * (S * (Nat.clog 2 I.R + 1) ^ d_t) := by ring
      omega
    have hlog_pow : (logScale sqIn) ^ d_c0 ≤ 45 ^ d_c0 * (Nat.clog 2 I.R + 1) ^ d_c0 := by
      calc (logScale sqIn) ^ d_c0
          ≤ (45 * (Nat.clog 2 I.R + 1)) ^ d_c0 := Nat.pow_le_pow_left hlogSq_le d_c0
        _ = 45 ^ d_c0 * (Nat.clog 2 I.R + 1) ^ d_c0 := by rw [Nat.mul_pow]
    have hpow_cd : (Nat.clog 2 I.R + 1) ^ (d_t + d_c0) ≤ (Nat.clog 2 I.R + 1) ^ d_cost :=
      Nat.pow_le_pow_right hlog1 (le_trans (by omega) (le_max_left _ _))
    calc sqReg.plan.cost (raw, xs01)
        ≤ C_c0 * (PublicInput.size sqIn + xs01.length + 1) * (logScale sqIn) ^ d_c0 := hsq
      _ ≤ C_c * ((6000 + C_tape + 2) * S * (Nat.clog 2 I.R + 1) ^ d_t) *
            (45 ^ d_c0 * (Nat.clog 2 I.R + 1) ^ d_c0) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by dsimp only [C_c]; omega) hsum_sz) hlog_pow
      _ = (C_c * (6000 + C_tape + 2) * 45 ^ d_c0) * S * (Nat.clog 2 I.R + 1) ^ (d_t + d_c0) := by
          rw [pow_add]; ring
      _ ≤ (C_c * (6000 + C_tape + 2) * 45 ^ d_c0) * (S + xs.length + 1) *
            (Nat.clog 2 I.R + 1) ^ d_cost :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hpow_cd
  have hpow_1 : Nat.clog 2 I.R + 1 ≤ (Nat.clog 2 I.R + 1) ^ d_cost := by
    calc Nat.clog 2 I.R + 1 = (Nat.clog 2 I.R + 1) ^ 1 := (pow_one _).symm
      _ ≤ (Nat.clog 2 I.R + 1) ^ d_cost :=
          Nat.pow_le_pow_right hlog1 (by dsimp only [d_cost]; omega)
  have hmin_xs : min xs.length
      (qolTapeCapPow2 C_t d_t I.n I.m I.k I.ε₀Den p.1.2.2.1.2.2.1) ≤ xs.length := min_le_left _ _
  have hpre_bound :
      qolStageAReg.plan.cost (I.toFlat, xs) +
      qolEmitSqStreamKeepRegion.plan.cost (I.toFlat, p) + 1 +
      (qolSliceTapeRegion C_t d_t).plan.cost ((I.n, I.m, I.k, I.ε₀Den, p.1.2.2.1.2.2.1), xs) +
      1 + 1 + qolPostprocessRegion.plan.cost ((I.toFlat, p), y) ≤
      (6200 + 20 * d_t) * (S + xs.length + 1) * (Nat.clog 2 I.R + 1) ^ d_cost := by
    have hlin : qolStageAReg.plan.cost (I.toFlat, xs) +
        qolEmitSqStreamKeepRegion.plan.cost (I.toFlat, p) + 1 +
        (qolSliceTapeRegion C_t d_t).plan.cost ((I.n, I.m, I.k, I.ε₀Den, p.1.2.2.1.2.2.1), xs) +
        1 + 1 + qolPostprocessRegion.plan.cost ((I.toFlat, p), y) ≤
        (6200 + 20 * d_t) * (S + xs.length + 1) * (Nat.clog 2 I.R + 1) := by
      dsimp only at hA hst hint hem hsl hpost
      change qolStageAReg.plan.cost (I.toFlat, xs) ≤
        sccTopoRegion.plan.cost g + sccInteriorCircFromTopoRegion.plan.cost (g, topo) +
          14 * g.2.1.length + 14 * g.2.2.length + 7 * topo.2.2.length +
          32 * I.n + 24 * I.m + 4 * (I.n * I.k) + 160 at hA
      change qolPostprocessRegion.plan.cost ((I.toFlat, p), y) ≤
        8 * I.k * (2 * I.n + p.1.1.1) + 15 * (I.k * I.n) + 12 * I.k +
          3 * I.n + 6 * I.m + 6 * p.1.1.1 + 90 at hpost
      have hS1 : 1 ≤ S + xs.length + 1 := by omega
      have hdt_mul : 2 * d_t ≤ 20 * d_t * (S + xs.length + 1) := by
        calc 2 * d_t ≤ 20 * d_t * 1 := by omega
          _ ≤ 20 * d_t * (S + xs.length + 1) := Nat.mul_le_mul_left _ hS1
      have hlog_mul : (2 * (20 * p.1.2.2.1.2.2.1 + 20).log2 + 6 * (4 * I.ε₀Den).log2) ≤
          120 * (Nat.clog 2 I.R + 1) := by omega
      have h120 : 120 * (Nat.clog 2 I.R + 1) ≤
          120 * (S + xs.length + 1) * (Nat.clog 2 I.R + 1) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 120 (Nat.le_mul_of_pos_left _ hS1)
      have hpre0 : qolStageAReg.plan.cost (I.toFlat, xs) +
          qolEmitSqStreamKeepRegion.plan.cost (I.toFlat, p) + 1 +
          3 * min xs.length (qolTapeCapPow2 C_t d_t I.n I.m I.k I.ε₀Den p.1.2.2.1.2.2.1) +
          60 + 1 + 1 + qolPostprocessRegion.plan.cost ((I.toFlat, p), y) ≤
          6000 * (S + xs.length + 1) := by
        omega
      have hpre1 : 6000 * (S + xs.length + 1) ≤
          6000 * (S + xs.length + 1) * (Nat.clog 2 I.R + 1) :=
        Nat.le_mul_of_pos_right _ hlog1
      have hdt1 : 20 * d_t * (S + xs.length + 1) ≤
          20 * d_t * (S + xs.length + 1) * (Nat.clog 2 I.R + 1) :=
        Nat.le_mul_of_pos_right _ hlog1
      have hdist : (6200 + 20 * d_t) * (S + xs.length + 1) * (Nat.clog 2 I.R + 1) =
          6000 * (S + xs.length + 1) * (Nat.clog 2 I.R + 1) +
          120 * (S + xs.length + 1) * (Nat.clog 2 I.R + 1) +
          80 * (S + xs.length + 1) * (Nat.clog 2 I.R + 1) +
          20 * d_t * (S + xs.length + 1) * (Nat.clog 2 I.R + 1) := by ring
      omega
    exact hlin.trans (Nat.mul_le_mul_left _ hpow_1)
  have hdist : C_cost * (S + xs.length + 1) * (Nat.clog 2 I.R + 1) ^ d_cost =
      (6200 + 20 * d_t) * (S + xs.length + 1) * (Nat.clog 2 I.R + 1) ^ d_cost +
      (C_c * (6000 + C_tape + 2) * 45 ^ d_c0) * (S + xs.length + 1) *
        (Nat.clog 2 I.R + 1) ^ d_cost := by
    dsimp only [C_cost]; ring
  change ((((((qolStageAReg.plan.cost (I.toFlat, xs) +
    qolEmitSqStreamKeepRegion.plan.cost (I.toFlat, p)) + 1) +
    (qolSliceTapeRegion C_t d_t).plan.cost ((I.n, I.m, I.k, I.ε₀Den, p.1.2.2.1.2.2.1), xs)) + 1) +
    sqReg.plan.cost (raw, xs01)) + 1) + qolPostprocessRegion.plan.cost ((I.toFlat, p), y) ≤ _
  omega

/-- **Standalone compiled small-word `VerifiedRegion` Two-Outcome QOL Oracle (`THEORY.md` §4.2,
Lemma 6.1)**:
takes any pure valid `QOLQuery` encoded as `I.toFlat` plus a random tape `xs : List ℕ`, runs in
`Õ((k(n + m) / √ε₀ + xs.length + 1) · (log R)^d)` word-RAM time, achieves unconditional soundness
(`flag = 1 → I.Accepts hI out`), polynomial output `inputMetric`, and failure probability
`≤ 1 / I.R ^ a` on uniform bit tapes of length
`N ≥ C_tape · (k(n + m) + 1) · (Nat.sqrt (4 ε₀Den) + 1) · (log R)^d_tape`. -/
theorem qolOracleRegion (a : ℕ) :
    ∃ (run : QOLFlat × List ℕ → QOLOut)
      (R_reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost C_met d_met : ℕ),
      ∀ (I : QOLQuery) (hI : I.Valid),
        let tapeNeed := C_tape * (I.k * (I.n + I.m) + 1) *
          (Nat.sqrt (4 * I.ε₀Den) + 1) * (Nat.clog 2 I.R + 1) ^ d_tape
        (∀ xs : List ℕ, (run (I.toFlat, xs)).1.1 = 1 → I.Accepts hI (run (I.toFlat, xs))) ∧
        (∀ xs : List ℕ, (run (I.toFlat, xs)).1.1 = 0 ∨ (run (I.toFlat, xs)).1.1 = 1) ∧
        (∀ xs : List ℕ,
          R_reg.plan.cost (I.toFlat, xs) ≤
            C_cost * ((I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) + xs.length + 1) *
              (Nat.clog 2 I.R + 1) ^ d_cost) ∧
        (∀ xs : List ℕ,
          inputMetric (run (I.toFlat, xs)) ≤ C_met * (I.R + 2) ^ d_met) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              (run (I.toFlat, bs.map fun b => if b then 1 else 0)).1.1 = 1) := by
  obtain ⟨sqRun, sqReg, C_t0, d_t0, C_c0, d_c0, C_m0, d_m0, hSq⟩ := sqOverLinDualSolverRegion a
  obtain ⟨_, P_sq, _⟩ := sqProvider_exists
  let C_t := C_t0 + 1
  let d_t := d_t0
  let C_c := C_c0 + 1
  let d_c := d_c0
  let C_m := C_m0 + 1
  let d_m := d_m0 + 1
  -- Outer tape constant covers `qolTapeCapPow2 ≤ 3 * qolTapeCap`:
  let C_tape := 3 * C_t * 6000 * 45 ^ d_t
  let d_tape := d_t
  -- Output-metric bound constants for `y = sqRun (raw, xs01)`:
  let C_raw := 3 * (P_sq.C_front + 1) * 65000 ^ P_sq.d_front
  let d_raw := 40 * P_sq.d_front + 1
  let d_arg := max d_raw (max 40 (d_t + 4))
  let C_arg := C_raw + 10 * C_tape + 50
  let C_y := C_m * C_arg ^ d_m
  let d_y := d_arg * d_m
  let C_met := 100 * (C_y + 3) ^ 3 + 30
  let d_met := max (3 * d_y) 3
  -- Final cost constants:
  let d_cost := max (d_c + d_t + 1) 2
  let C_cost := 6200 + 20 * d_t + C_c * (6000 + C_tape + 2) * 45 ^ d_c
  refine ⟨qolRunFn sqRun C_t d_t, qolSolverRegionImpl sqReg C_t d_t,
    C_tape, d_tape, C_cost, d_cost, C_met, d_met, ?_⟩
  intro I hI tapeNeed
  set g : FlatGraph := ((I.toFlat.1.1.1, I.toFlat.1.1.2.1), (I.toFlat.2.1.1, I.toFlat.2.1.2))
  have hg : FlatGraphSpec I.bfDigraph g := by
    refine ⟨rfl, rfl, by simp [g, QOLQuery.toFlat], by simp [g, QOLQuery.toFlat],
      fun e => by simp [g, QOLQuery.toFlat, QOLQuery.bfDigraph],
      fun e => by simp [g, QOLQuery.toFlat, QOLQuery.bfDigraph]⟩
  set topo := sccTopo g
  have ht : SccTopoSpec I.bfDigraph topo := sccTopo_spec I.bfDigraph g hg
  set hcirc := sccInteriorCircFromTopo (g, topo)
  have hh : SccInteriorCircSpec I.bfDigraph topo hcirc :=
    sccInteriorCircFromTopo_spec I.bfDigraph g topo hg ht
  set O := I.toOracleData topo hcirc
  have hO : O.Valid := I.toOracleData_valid hI ht hh
  set sqIn := O.toSqOverLinInput hO
  set p := qolBuildPrep I.toFlat (0, ([], topo.2.2)) hcirc
  have hp_eq : p = qolBuildPrep I.toFlat topo hcirc := rfl
  set raw := qolEmitSqStream (I.toFlat, p)
  have hraw_eq : raw = Formalgo.Code.encode (Value := ℕ) (PublicInput.encode sqIn) :=
    qolEmitSqStream_eq hI ht hh
  have hR6 : 6 ≤ I.R := I.R_ge_six
  have hR1 : 1 ≤ I.R := by omega
  have hlog1 : 1 ≤ Nat.clog 2 I.R + 1 := by omega
  have hbase : 2 + I.n + I.m + I.k + I.U_c + I.D_π + I.σNum + I.σDen +
      I.ε₀Num + I.ε₀Den + I.κNum + I.κDen + I.D_f + I.cMax + I.fMaxNum ≤ I.R := by
    have h1 : _ ≤ max (2 + I.n + I.m + I.k + I.U_c + I.D_π + I.σNum + I.σDen +
        I.ε₀Num + I.ε₀Den + I.κNum + I.κDen + I.D_f + I.cMax + I.fMaxNum) 3 := le_max_left _ _
    unfold QOLQuery.R; omega
  have hclog_le_R : Nat.clog 2 I.R + 1 ≤ I.R := qolOracle_clog_le_R
  have hU_poly : O.qolU ≤ I.R ^ 40 := qolU_le_poly hI ht hh
  have hpU_eq : p.1.2.2.1.2.2.1 = O.qolU := by
    rw [hp_eq]; exact (qolBuildPrep_eq_oracle hI topo hcirc).2.2.2.2.2.2.2.2.1
  have hεD_pos : 1 ≤ I.ε₀Den := hO.ε₀Den_pos
  have hcap_le_need : qolTapeCapPow2 C_t d_t I.n I.m I.k I.ε₀Den O.qolU ≤ tapeNeed := by
    have h1 := qolTapeCapPow2_le C_t d_t I.n I.m I.k I.ε₀Den O.qolU hεD_pos
    have h2 := qolTapeCap_le_poly C_t d_t hI ht hh
    have hmul : (45 * (Nat.clog 2 I.R + 1)) ^ d_t = 45 ^ d_t * (Nat.clog 2 I.R + 1) ^ d_t :=
      Nat.mul_pow 45 (Nat.clog 2 I.R + 1) d_t
    rw [hmul] at h2
    have hrew : 3 * (C_t * 6000 * (I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) *
        (45 ^ d_t * (Nat.clog 2 I.R + 1) ^ d_t)) = tapeNeed := by
      dsimp only [tapeNeed, C_tape, d_tape]; ring
    calc qolTapeCapPow2 C_t d_t I.n I.m I.k I.ε₀Den O.qolU
        ≤ 3 * qolTapeCap C_t d_t I.n I.m I.k I.ε₀Den O.qolU := h1
      _ ≤ 3 * (C_t * 6000 * (I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) *
          (45 ^ d_t * (Nat.clog 2 I.R + 1) ^ d_t)) := Nat.mul_le_mul_left 3 h2
      _ = tapeNeed := hrew
  have hRsq_le : PublicInput.R sqIn ≤ 40 * I.R ^ 40 := qolOracle_Rsq_le hI ht hh
  have hlogSq_le : logScale sqIn ≤ 45 * (Nat.clog 2 I.R + 1) := qolOracle_logSq_le hI ht hh
  have hneed_poly : tapeNeed ≤ 10 * C_tape * I.R ^ (d_t + 4) := by
    have hkm : I.k * (I.n + I.m) + 1 ≤ 2 * I.R ^ 2 := by
      have h1 : I.k * (I.n + I.m) ≤ I.R * I.R := Nat.mul_le_mul (by omega) (by omega)
      have h2 : 1 ≤ I.R ^ 2 := Nat.one_le_pow 2 I.R hR1
      rw [← sq] at h1; omega
    have hsq : Nat.sqrt (4 * I.ε₀Den) + 1 ≤ 5 * I.R := by
      have : Nat.sqrt (4 * I.ε₀Den) ≤ 4 * I.ε₀Den := Nat.sqrt_le_self _
      omega
    have hpow : (Nat.clog 2 I.R + 1) ^ d_t ≤ I.R ^ d_t := Nat.pow_le_pow_left hclog_le_R d_t
    calc tapeNeed
        = C_tape * ((I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) *
            (Nat.clog 2 I.R + 1) ^ d_t) := by dsimp only [tapeNeed, d_tape]; ring
      _ ≤ C_tape * ((2 * I.R ^ 2) * (5 * I.R) * I.R ^ d_t) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hkm hsq) hpow)
      _ = 10 * C_tape * I.R ^ (d_t + 3) := by ring
      _ ≤ 10 * C_tape * I.R ^ (d_t + 4) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR1 (by omega))
  have hy_met_bound : ∀ xs : List ℕ,
      let xs01 := qolSliceTape C_t d_t ((I.n, I.m, I.k, I.ε₀Den, O.qolU), xs)
      inputMetric (sqRun (raw, xs01)) ≤ C_y * I.R ^ d_y := by
    intro xs xs01
    have hraw_met : inputMetric raw ≤ C_raw * I.R ^ d_raw := by
      rw [hraw_eq]; exact qolOracle_raw_met_le hI ht hh P_sq
    have hxs_met : inputMetric xs01 ≤ 10 * C_tape * I.R ^ (d_t + 4) + 2 := by
      have hxm := qolSliceTape_metric_le C_t d_t ((I.n, I.m, I.k, I.ε₀Den, O.qolU), xs)
      dsimp only [xs01] at hxm ⊢; omega
    have hd1 : d_raw ≤ d_arg := le_max_left _ _
    have hd2 : 40 ≤ d_arg := le_trans (le_max_left _ _) (le_max_right _ _)
    have hd3 : d_t + 4 ≤ d_arg := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1_arg : 1 ≤ I.R ^ d_arg := Nat.one_le_pow d_arg I.R hR1
    have hsum_arg : inputMetric raw + inputMetric xs01 + PublicInput.R sqIn + 2 ≤
        C_arg * I.R ^ d_arg := by
      have h1 : C_raw * I.R ^ d_raw ≤ C_raw * I.R ^ d_arg :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR1 hd1)
      have h2 : 10 * C_tape * I.R ^ (d_t + 4) ≤ 10 * C_tape * I.R ^ d_arg :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR1 hd3)
      have h3 : 40 * I.R ^ 40 ≤ 40 * I.R ^ d_arg :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR1 hd2)
      have hdist_arg : C_arg * I.R ^ d_arg =
          C_raw * I.R ^ d_arg + 10 * C_tape * I.R ^ d_arg + 50 * I.R ^ d_arg := by
        dsimp only [C_arg]; ring
      omega
    have hc := (hSq sqIn).2.2.2.1 xs01
    rw [← hraw_eq] at hc
    have harg_pos : 1 ≤ inputMetric raw + inputMetric xs01 + PublicInput.R sqIn + 2 := by omega
    calc inputMetric (sqRun (raw, xs01))
        ≤ C_m0 * (inputMetric raw + inputMetric xs01 + PublicInput.R sqIn + 2) ^ d_m0 := hc
      _ ≤ C_m * (inputMetric raw + inputMetric xs01 + PublicInput.R sqIn + 2) ^ d_m :=
          Nat.mul_le_mul (by dsimp only [C_m]; omega)
            (Nat.pow_le_pow_right harg_pos (by dsimp only [d_m]; omega))
      _ ≤ C_m * (C_arg * I.R ^ d_arg) ^ d_m :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum_arg d_m)
      _ = C_y * I.R ^ d_y := by rw [Nat.mul_pow, ← pow_mul]; dsimp only [C_y, d_y]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Unconditional soundness.
    intro xs hflag
    unfold qolRunFn at hflag ⊢; dsimp only at hflag ⊢
    set xs01 := qolSliceTape C_t d_t ((I.n, I.m, I.k, I.ε₀Den, p.1.2.2.1.2.2.1), xs)
    set y := sqRun (raw, xs01)
    change (qolPostprocess I.toFlat p y).1.1 = 1 at hflag
    change I.Accepts hI (qolPostprocess I.toFlat p y)
    have hy1 : y.1 = 1 := by
      by_contra hne
      unfold qolPostprocess at hflag; rw [if_neg hne] at hflag; simp at hflag
    have hacc := (hSq sqIn).1 xs01 (by rwa [← hraw_eq])
    rw [← hraw_eq] at hacc
    exact qolPostprocess_spec hI ht hh hy1 hacc
  · -- (2) Binary flag `0` or `1`.
    intro xs
    unfold qolRunFn qolPostprocess; dsimp only
    split_ifs <;> simp
  · -- (3) Near-linear word-RAM cost bound.
    intro xs
    exact qolOracle_cost_bound sqReg C_t d_t C_c0 d_c0 hI xs (fun xs' => (hSq sqIn).2.2.1 xs')
  · -- (4) Polynomial output `inputMetric`.
    intro xs
    unfold qolRunFn; dsimp only
    set xs01 := qolSliceTape C_t d_t ((I.n, I.m, I.k, I.ε₀Den, p.1.2.2.1.2.2.1), xs)
    set y := sqRun (raw, xs01)
    change inputMetric (qolPostprocess I.toFlat p y) ≤ C_met * (I.R + 2) ^ d_met
    have hy_met : inputMetric y ≤ C_y * I.R ^ d_y := by
      have h := hy_met_bound xs
      dsimp only at h; rwa [← hpU_eq] at h
    have hpm := qolPostprocess_metric_le hI topo hcirc y
    have hR2_pos : 1 ≤ I.R + 2 := by omega
    have hdy1 : 1 ≤ d_y := by
      dsimp only [d_y, d_arg, d_raw, d_m]
      exact Nat.mul_pos (lt_of_lt_of_le (by omega) (le_max_left _ _)) (by omega)
    have hR_le : I.R ≤ (I.R + 2) ^ d_y := by
      calc I.R ≤ I.R + 2 := by omega
        _ = (I.R + 2) ^ 1 := (pow_one _).symm
        _ ≤ (I.R + 2) ^ d_y := Nat.pow_le_pow_right hR2_pos hdy1
    have h1_le : 1 ≤ (I.R + 2) ^ d_y := Nat.one_le_pow _ _ hR2_pos
    have hy_le : inputMetric y ≤ C_y * (I.R + 2) ^ d_y :=
      hy_met.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d_y))
    have hsum : I.R + inputMetric y + 2 ≤ (C_y + 3) * (I.R + 2) ^ d_y := by
      have hdist : (C_y + 3) * (I.R + 2) ^ d_y =
          C_y * (I.R + 2) ^ d_y + (I.R + 2) ^ d_y + 2 * (I.R + 2) ^ d_y := by ring
      omega
    have h3 : 3 * d_y ≤ d_met := le_max_left _ _
    calc inputMetric (qolPostprocess I.toFlat p y)
        ≤ 100 * (I.R + inputMetric y + 2) ^ 3 := hpm
      _ ≤ 100 * ((C_y + 3) * (I.R + 2) ^ d_y) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum 3)
      _ = 100 * (C_y + 3) ^ 3 * (I.R + 2) ^ (3 * d_y) := by
          rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm d_y 3]; ring
      _ ≤ C_met * (I.R + 2) ^ d_met :=
          Nat.mul_le_mul (by dsimp only [C_met]; omega) (Nat.pow_le_pow_right hR2_pos h3)
  · -- (5) Failure probability `≤ 1 / I.R ^ a`.
    intro N hN
    set L := qolTapeCapPow2 C_t d_t I.n I.m I.k I.ε₀Den O.qolU
    have hL_ge_need : C_t0 * PublicInput.size sqIn * (logScale sqIn) ^ d_t0 ≤ L := by
      have h1 : C_t0 * PublicInput.size sqIn * (logScale sqIn) ^ d_t0 ≤
          C_t * PublicInput.size sqIn * (logScale sqIn) ^ d_t :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_t]; omega))
      exact h1.trans ((qolTapeCap_ge_need C_t d_t hI ht hh).trans
        (qolTapeCap_le_pow2 C_t d_t I.n I.m I.k I.ε₀Den O.qolU hεD_pos))
    have hL_le_N : L ≤ N := hcap_le_need.trans hN
    obtain ⟨badL, hfracL, hokL⟩ := (hSq sqIn).2.2.2.2 L hL_ge_need
    refine ⟨fun bs => badL (bs.take L), ?_, ?_⟩
    · have hproj := qol_tapeFraction_take_le L N hL_le_N badL
      have hRge : (I.R : ℝ) ≤ (PublicInput.R sqIn : ℝ) := by
        exact_mod_cast qolSqInput_R_ge hI ht hh
      have hRpos : (0 : ℝ) < (I.R : ℝ) ^ a := pow_pos (by exact_mod_cast (by omega : 0 < I.R)) a
      have hinv : (1 : ℝ) / (PublicInput.R sqIn : ℝ) ^ a ≤ 1 / (I.R : ℝ) ^ a :=
        one_div_le_one_div_of_le hRpos (pow_le_pow_left₀ (by positivity) hRge a)
      exact hproj.trans (hfracL.trans hinv)
    · intro bs hlen hnot
      unfold qolRunFn; dsimp only
      change (qolPostprocess I.toFlat p
        (sqRun (raw, qolSliceTape C_t d_t
          ((I.n, I.m, I.k, I.ε₀Den, p.1.2.2.1.2.2.1), bs.map fun b => if b then 1 else 0)))).1.1 = 1
      have hslice : qolSliceTape C_t d_t
          ((I.n, I.m, I.k, I.ε₀Den, p.1.2.2.1.2.2.1), bs.map fun b => if b then 1 else 0) =
          (bs.take L).map fun b => if b then 1 else 0 := by
        rw [hpU_eq]; exact qolSliceTape_of_bools C_t d_t I.n I.m I.k I.ε₀Den O.qolU bs (by omega)
      rw [hslice]
      have hy1 : (sqRun (raw, (bs.take L).map fun b => if b then 1 else 0)).1 = 1 := by
        rw [hraw_eq]
        exact hokL (bs.take L) (by simp [hlen, Nat.min_eq_left hL_le_N]) hnot
      unfold qolPostprocess; rw [if_pos hy1]; dsimp only; split_ifs <;> rfl

end BlockFlow.Word.DirectedSpectral
