import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DirectedSpectralCutRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DualSignRoundRisk

set_option linter.all false

/-!
# Compiled Word-RAM Dual-Cost Spectral Cut & Parameter-Free Unified Vertex Cut

Compiles two genuine, unconditional `Õ(n + m)` Monte Carlo word-RAM algorithms on
`tdWordRAM [.less, .add, .sub, .mul, .div]`:

1. **`tDualCostSpectralCut (a : ℕ)` (`DualCostCutRegion.lean`, Sections 1–3)**:
   - Stage 1: runs `spectralSolveCoreRegion (a + 1)` on `(cutToSpectral d).toFlat` at the
     caller's arbitrary capacities `c = d.toCapacities h`.
   - Stage 2: verifies the embedding in `O(n · k)` exact integer arithmetic, projects the
     capacities to exact `vertexCapacities G π` (`U' := U · piTotal`, `cVNum' v := U · piNum v`,
     `cENum' := 0`) via `dualUniformCapReg`, and invokes `DualSignRoundRisk.roundCoreRegion_combined`
     on `(I.withUniformVertexCaps.toFlat, xs2)`.
   - Exports both the parameterized theorem `tDualCostSpectralCut_of_dualRound` and the
     unconditional theorem `tDualCostSpectralCut (a : ℕ) : SolvesNearLinearMC DirectedCutInput
     DirectedCutInput.acceptsDual a` with ZERO leftover hypotheses.

2. **`UnifiedVertexCutData` / `UnifiedVertexCutInput` / `tUnifiedVertexCut (a : ℕ)` (Section 4)**:
   - Parameter-free input taking ONLY `(n, m, U, delta, tail, head)` (NO capacities, NO graph
     parameters `g, h, d, p, k, L`).
   - Internally constructs THREE canonical vertex-capacity profiles (`p ∈ {0, 1, 2/3}`):
     (1) uniform vertex capacities (`cVNum := max 3 U`, `U_eff = n · max 3 U`, giving
     `vertexCapacities G π_unif` identically),
     (2) inverse-degree vertex costs (`cVNum(v) = max 3 U · ((n + degOut v) / (degOut v + 1))`,
     approximating `(degOut v + 1)^{-1}` within factor 2), and
     (3) two-thirds-degree vertex costs (`cVNum(v) = 2 · max 3 U · degTwoThirdsQ n (degOut v)`
     via exact `O(log n)`-step integer cube-root binary search, approximating
     `(degOut v + 1)^{-2/3}` within `[1, 2]`),
     runs the standard uniform-capacity spectral cut pipeline (`roundCoreRegion`) and both
     dual-cost pipelines (`dualCostRoundRegion` + `roundCoreRegion_combined`) on three disjoint
     tape slices, computes exact uniform balance and `min |∂⁺ S| |∂⁺ Sᶜ|` for all three cuts in
     `O(n + m)` steps, and returns the smallest balanced cut via alias-free `O(n)` copies.
   - Exports both `tUnifiedVertexCut_of_dualRound` and the unconditional theorem
     `tUnifiedVertexCut (a : ℕ) : SolvesNearLinearMC UnifiedVertexCutInput
     (UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual) a`.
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
open BlockFlow.Word.Program.RefineRegion.StageBounds
open BlockFlow.Word.Applications.Multi
open BlockFlow.Word.Applications.Direct

/-! ## Section 1: Uniform-Capacity Projection & Compiled `dualUniformCapReg` -/

/-- Replace the capacities of `d : DirectedCutData` with exact uniform vertex capacities:
`U' := d.U * d.piTotal`, `delta' := d.delta * d.piTotal`, `cVNum' v := d.U * d.piNum v`, `cENum' := 0`.
For EVERY valid `d`, `(DirectedCutData.withUniformVertexCaps d).toCapacities _` equals
`vertexCapacities d.toDigraph (d.toMeasure h)` identically! -/
def DirectedCutData.withUniformVertexCaps (d : DirectedCutData) : DirectedCutData where
  n := d.n
  m := d.m
  U := d.U * d.piTotal
  delta := d.delta * d.piTotal
  kappaNum := d.kappaNum
  kappaDen := d.kappaDen
  tail := d.tail
  head := d.head
  piNum := d.piNum
  cVNum := fun v => d.U * d.piNum v
  cENum := fun _ => 0

theorem DirectedCutData.withUniformVertexCaps_valid {d : DirectedCutData} (h : d.Valid) :
    (DirectedCutData.withUniformVertexCaps d).Valid := by
  have hT_pos : 0 < d.piTotal := h.piTotal_pos
  have hU_le_UT : d.U ≤ d.U * d.piTotal := Nat.le_mul_of_pos_right d.U hT_pos
  have hU2_le : d.U ^ 2 ≤ (d.U * d.piTotal) ^ 2 := Nat.pow_le_pow_left hU_le_UT 2
  exact
    { n_ge_two := h.n_ge_two
      U_pos := Nat.mul_pos h.U_pos hT_pos
      delta_pos := Nat.mul_pos h.delta_pos hT_pos
      delta_le := Nat.mul_le_mul_right d.piTotal h.delta_le
      kappaDen_pos := h.kappaDen_pos
      kappaDen_le := h.kappaDen_le.trans hU_le_UT
      kappaNum_le := h.kappaNum_le.trans hU2_le
      kappa_ge_one := h.kappa_ge_one
      pi_pos := h.pi_pos
      pi_le := fun v => (h.pi_le v).trans hU2_le
      cV_le := fun v => by
        change d.U * d.piNum v ≤ (d.U * d.piTotal) ^ 2
        have hv_le : d.piNum v ≤ d.piTotal :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        have h1 : d.U * d.piNum v ≤ d.U * d.piTotal := Nat.mul_le_mul_left d.U hv_le
        exact h1.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
      cE_le := fun _ => Nat.zero_le _
      arc_finite := fun e => Or.inl (by
        dsimp only [DirectedCutData.withUniformVertexCaps]
        have := Nat.mul_pos h.U_pos (h.pi_pos (d.head e)); omega)
      kappa_feasible := h.kappa_feasible }

private theorem capacities_eq_of_fields {n m : ℕ}
    {G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m}
    {c1 c2 : Capacities G} (hV : c1.cV = c2.cV) (hE : c1.cE = c2.cE) : c1 = c2 := by
  cases c1; cases c2; simp only at hV hE; subst hV; subst hE; rfl

theorem DirectedCutData.withUniformVertexCaps_R_bounds {d : DirectedCutData} (h : d.Valid) :
    d.R ≤ (DirectedCutData.withUniformVertexCaps d).R ∧
    (DirectedCutData.withUniformVertexCaps d).R ≤ 3 * d.R ^ 4 := by
  have hT_pos : 0 < d.piTotal := h.piTotal_pos
  have hU_le_UT : d.U ≤ d.U * d.piTotal := Nat.le_mul_of_pos_right d.U hT_pos
  have hlo : d.R ≤ (DirectedCutData.withUniformVertexCaps d).R := by
    unfold DirectedCutData.R DirectedCutData.withUniformVertexCaps; dsimp only; omega
  have hhi : (DirectedCutData.withUniformVertexCaps d).R ≤ 3 * d.R ^ 4 := by
    have hpiT_le : d.piTotal ≤ d.n * d.U ^ 2 := dsd_piTotal_le (h.toSpectralData_valid h.U_pos le_rfl)
    have hnR : d.n ≤ d.R := by unfold DirectedCutData.R; omega
    have hUR : d.U ≤ d.R := by unfold DirectedCutData.R; omega
    have hUT : d.U * d.piTotal ≤ d.R ^ 4 := by
      calc d.U * d.piTotal ≤ d.U * (d.n * d.U ^ 2) := Nat.mul_le_mul_left d.U hpiT_le
        _ ≤ d.R * (d.R * d.R ^ 2) :=
          Nat.mul_le_mul hUR (Nat.mul_le_mul hnR (Nat.pow_le_pow_left hUR 2))
        _ = d.R ^ 4 := by ring
    have hbase : 2 * (2 + d.n + d.m) ≤ d.R ^ 4 := by
      have h1 : 2 * (2 + d.n + d.m) ≤ d.R := by unfold DirectedCutData.R; omega
      exact h1.trans (Nat.le_self_pow (by decide : 4 ≠ 0) d.R)
    change 2 * (2 + d.n + d.m + d.U * d.piTotal) ≤ 3 * d.R ^ 4
    omega
  exact ⟨hlo, hhi⟩

theorem DirectedCutData.withUniformVertexCaps_toDigraph (d : DirectedCutData) :
    (DirectedCutData.withUniformVertexCaps d).toDigraph = d.toDigraph := rfl

theorem DirectedCutData.withUniformVertexCaps_toMeasure {d : DirectedCutData} (h : d.Valid) :
    (DirectedCutData.withUniformVertexCaps d).toMeasure
      (DirectedCutData.withUniformVertexCaps_valid h) = d.toMeasure h := rfl

theorem DirectedCutData.withUniformVertexCaps_toCapacities {d : DirectedCutData} (h : d.Valid) :
    (DirectedCutData.withUniformVertexCaps d).toCapacities
      (DirectedCutData.withUniformVertexCaps_valid h) =
    vertexCapacities d.toDigraph (d.toMeasure h) := by
  refine capacities_eq_of_fields (funext fun v => ?_) (funext fun e => ?_)
  · unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
      DirectedCutData.toSpectralData DirectedCutData.withUniformVertexCaps vertexCapacities
    dsimp only
    have hU0 : d.U ≠ 0 := Nat.ne_of_gt h.U_pos
    have hpi0 : d.piNum v ≠ 0 := Nat.ne_of_gt (h.pi_pos v)
    have hne : d.U * d.piNum v ≠ 0 := Nat.mul_ne_zero hU0 hpi0
    rw [if_neg hne]
    congr 1
    change ((d.U * d.piNum v : ℕ) : ℝ) / ((d.U * d.piTotal : ℕ) : ℝ) =
      (d.piNum v : ℝ) / (d.piTotal : ℝ)
    push_cast
    have hUR : (d.U : ℝ) ≠ 0 := by exact_mod_cast hU0
    exact mul_div_mul_left _ _ hUR
  · unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
      DirectedCutData.toSpectralData DirectedCutData.withUniformVertexCaps vertexCapacities
    simp

/-- Replace the capacities of `I : RoundCoreData` with `DirectedCutData.withUniformVertexCaps I.d`. -/
def RoundCoreData.withUniformVertexCaps (I : RoundCoreData) : RoundCoreData :=
  { I with d := DirectedCutData.withUniformVertexCaps I.d }

theorem RoundCoreData.withUniformVertexCaps_valid {I : RoundCoreData} (hI : I.Valid) :
    I.withUniformVertexCaps.Valid where
  d_valid := DirectedCutData.withUniformVertexCaps_valid hI.d_valid
  k_pos := hI.k_pos
  embedDen_pos := hI.embedDen_pos
  kapDen_pos := hI.kapDen_pos
  kapDen_le_kapNum := hI.kapDen_le_kapNum
  deltaNum_pos := hI.deltaNum_pos
  deltaDen_pos := hI.deltaDen_pos
  centred_int := hI.centred_int
  nonzero := hI.nonzero
  balanced := hI.balanced

theorem RoundCoreData.withUniformVertexCaps_R_bounds {I : RoundCoreData} (hI : I.Valid) :
    I.R ≤ I.withUniformVertexCaps.R ∧ I.withUniformVertexCaps.R ≤ 4 * I.R ^ 4 := by
  have ⟨hlo, hhi⟩ := DirectedCutData.withUniformVertexCaps_R_bounds hI.d_valid
  have hemb : I.withUniformVertexCaps.embedMax = I.embedMax := rfl
  have h1 : I.R ≤ I.withUniformVertexCaps.R := by
    change 128 + I.d.R + 2 * I.k + I.embedDen + I.kapNum + I.kapDen + I.deltaNum + I.deltaDen +
        I.embedMax ≤
      128 + (DirectedCutData.withUniformVertexCaps I.d).R + 2 * I.k + I.embedDen + I.kapNum +
        I.kapDen + I.deltaNum + I.deltaDen + I.withUniformVertexCaps.embedMax
    rw [hemb]; omega
  have h2 : I.withUniformVertexCaps.R ≤ 4 * I.R ^ 4 := by
    have hdR : I.d.R ≤ I.R := by unfold RoundCoreData.R; omega
    have hR4 : I.d.R ^ 4 ≤ I.R ^ 4 := Nat.pow_le_pow_left hdR 4
    have hRR4 : I.R ≤ I.R ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) I.R
    have hdef : I.R = 128 + I.d.R + 2 * I.k + I.embedDen + I.kapNum + I.kapDen +
        I.deltaNum + I.deltaDen + I.embedMax := rfl
    change 128 + (DirectedCutData.withUniformVertexCaps I.d).R + 2 * I.k + I.embedDen + I.kapNum +
        I.kapDen + I.deltaNum + I.deltaDen + I.withUniformVertexCaps.embedMax ≤ 4 * I.R ^ 4
    rw [hemb]; omega
  exact ⟨h1, h2⟩

theorem RoundCoreData.withUniformVertexCaps_clog_le {I : RoundCoreData} (hI : I.Valid) :
    Nat.clog 2 I.withUniformVertexCaps.R + 1 ≤ 5 * (Nat.clog 2 I.R + 1) := by
  have hR_le := (RoundCoreData.withUniformVertexCaps_R_bounds hI).2
  have h1 : 4 ≤ 2 ^ 2 := by decide
  have h2 : I.R ≤ 2 ^ Nat.clog 2 I.R := Nat.le_pow_clog (by decide) I.R
  have hpow : I.withUniformVertexCaps.R ≤ 2 ^ (2 + 4 * Nat.clog 2 I.R) := by
    calc I.withUniformVertexCaps.R ≤ 4 * I.R ^ 4 := hR_le
      _ ≤ 2 ^ 2 * (2 ^ Nat.clog 2 I.R) ^ 4 := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 4)
      _ = 2 ^ (2 + 4 * Nat.clog 2 I.R) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hc := Nat.clog_le_of_le_pow hpow
  omega

/-- Pure flat transformation replacing `(U, cVNum, cENum)` in `RoundCoreFlat` with
`(U * piTotal, U * piNum, List.replicate m 0)` so capacities equal `vertexCapacities G π`
identically! -/
def dualUniformCapFlat (p : RoundCoreFlat × List ℕ) : RoundCoreFlat × List ℕ :=
  let rf := p.1; let xs2 := p.2
  let n := rf.1.1.1; let m := rf.1.1.2.1; let U := rf.1.1.2.2.1
  let k := rf.1.1.2.2.2.1; let den := rf.1.1.2.2.2.2
  let tail := rf.2.1; let head := rf.2.2.1; let piNum := rf.2.2.2.1
  let ePos := rf.2.2.2.2.2.2.1; let eNeg := rf.2.2.2.2.2.2.2
  let piTot := (List.range n).foldl (fun acc v => acc + piNum.getD v 0) 0
  let cVUnif := (List.range n).map (fun v => U * piNum.getD v 0)
  let cEZero := List.replicate m 0
  ((((n, m, U * piTot, k, den), rf.1.2), (tail, head, piNum, cVUnif, cEZero, ePos, eNeg)), xs2)

theorem dualUniformCapFlat_eq (I : RoundCoreData) (xs2 : List ℕ) :
    dualUniformCapFlat (I.toFlat, xs2) = (I.withUniformVertexCaps.toFlat, xs2) := by
  have hpiTot : (List.range I.d.n).foldl (fun acc v => acc + (List.ofFn I.d.piNum).getD v 0) 0 =
      I.d.piTotal := by
    have gen : ∀ (r acc : ℕ),
        (List.range r).foldl (fun a v => a + (List.ofFn I.d.piNum).getD v 0) acc =
        acc + ∑ v : Fin r, (List.ofFn I.d.piNum).getD v.val 0 := by
      intro r; induction r with
      | zero => intro acc; simp
      | succ r ih =>
        intro acc
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          Fin.sum_univ_castSucc]
        dsimp only [Fin.val_castSucc, Fin.val_last]; omega
    have h0 := gen I.d.n 0
    rw [Nat.zero_add] at h0
    rw [h0]
    unfold DirectedCutData.piTotal
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]
  have hcV : (List.range I.d.n).map (fun v => I.d.U * (List.ofFn I.d.piNum).getD v 0) =
      List.ofFn (fun v => I.d.U * I.d.piNum v) := by
    apply List.ext_getElem (by simp)
    intro i hi1 _
    have hi : i < I.d.n := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  have hcE : List.replicate I.d.m 0 = List.ofFn (fun _ : Fin I.d.m => (0 : ℕ)) := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp
  unfold dualUniformCapFlat RoundCoreData.withUniformVertexCaps RoundCoreData.toFlat
    DirectedCutData.withUniformVertexCaps
  dsimp only
  rw [hpiTot, hcV, hcE]
  rfl

private def dualCopyWord (z : ℕ × List ℕ) (i : ℕ) : ℕ := z.2.getD i 0
private def dualCopyWork (z : ℕ × List ℕ) : ℕ := 3 * z.1 + 4
private instance : Growth dualCopyWork := by unfold dualCopyWork; infer_instance

private noncomputable def dualCopyArrReg :
    VerifiedRegion (fun z : ℕ × List ℕ => (z, (List.range z.1).map (dualCopyWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List ℕ => z.1) dualCopyWord,
    dualCopyWork, fill_cost (fun z : ℕ × List ℕ => z.1) dualCopyWord)

private def dualSumStep (z : ℕ × List ℕ) (acc i : ℕ) : ℕ := acc + z.2.getD i 0
private def dualSumWork (p : (ℕ × List ℕ) × ℕ) : ℕ := 4 * p.1.1 + 3
private instance : Growth dualSumWork := by unfold dualSumWork; infer_instance

private noncomputable def dualSumArrReg :
    VerifiedRegion (fun p : (ℕ × List ℕ) × ℕ =>
      (p.1, (List.range p.1.1).foldl (dualSumStep p.1) p.2)) :=
  verified_bounded(foldPlan (fun z : ℕ × List ℕ => z.1) dualSumStep,
    dualSumWork, foldPlan_cost (fun z : ℕ × List ℕ => z.1) dualSumStep)

private def dualScaleWord (z : (ℕ × ℕ) × List ℕ) (i : ℕ) : ℕ := z.1.2 * z.2.getD i 0
private def dualScaleWork (z : (ℕ × ℕ) × List ℕ) : ℕ := 3 * z.1.1 + 4
private instance : Growth dualScaleWork := by unfold dualScaleWork; infer_instance

private noncomputable def dualScaleArrReg :
    VerifiedRegion (fun z : (ℕ × ℕ) × List ℕ => (z, (List.range z.1.1).map (dualScaleWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : (ℕ × ℕ) × List ℕ => z.1.1) dualScaleWord,
    dualScaleWork, fill_cost (fun z : (ℕ × ℕ) × List ℕ => z.1.1) dualScaleWord)

private def dualZeroNatWord (_n _i : ℕ) : ℕ := 0
private def dualZeroNatWork (n : ℕ) : ℕ := 3 * n + 4
private instance : Growth dualZeroNatWork := by unfold dualZeroNatWork; infer_instance

private noncomputable def dualZeroNatReg :
    VerifiedRegion (fun n : ℕ => (n, (List.range n).map (dualZeroNatWord n))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) dualZeroNatWord,
    dualZeroNatWork, fill_cost (fun n : ℕ => n) dualZeroNatWord)

private theorem dualZeroNat_eq (n : ℕ) :
    (List.range n).map (dualZeroNatWord n) = List.replicate n 0 := by
  apply List.ext_getElem (by simp)
  intro i _ _; simp [dualZeroNatWord]

/-- Compiled `O(n + m + 1)` region implementing `dualUniformCapFlat`. -/
noncomputable def dualUniformCapReg : VerifiedRegion dualUniformCapFlat :=
  ((verified_moving_action
      (fun p : RoundCoreFlat × List ℕ =>
        let rf := p.1
        (((rf.1.1.1, rf.2.2.2.1), (0 : ℕ)),
         (rf.1, rf.2.1, rf.2.2.1, rf.2.2.2.2.2.2.1, rf.2.2.2.2.2.2.2, p.2))))
    |>.thenDo (dualSumArrReg.first
      (RoundCoreMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × ℕ) ×
          (RoundCoreMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let md := z.2.1; let piTot := z.1.2
        let md' : RoundCoreMeta :=
          ((md.1.1, md.1.2.1, md.1.2.2.1 * piTot, md.1.2.2.2.1, md.1.2.2.2.2), md.2)
        (((md.1.1, md.1.2.2.1), z.1.1.2),
         (md', z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2))))
    |>.thenDo (dualScaleArrReg.first
      (RoundCoreMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          (RoundCoreMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
        (z.2.1.1.2.1, (z.2.1, z.2.2.1, z.2.2.2.1, z.1.1.2, z.1.2,
          z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2))))
    |>.thenDo (dualZeroNatReg.first
      (RoundCoreMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) ×
          (RoundCoreMeta × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let md := z.2.1
        let tail := z.2.2.1; let head := z.2.2.2.1; let piNum := z.2.2.2.2.1
        let cVUnif := z.2.2.2.2.2.1; let ePos := z.2.2.2.2.2.2.1
        let eNeg := z.2.2.2.2.2.2.2.1; let xs2 := z.2.2.2.2.2.2.2.2
        ((md, (tail, head, piNum, cVUnif, z.1.2, ePos, eNeg)), xs2))))
    |>.congr (fun p => by
      unfold dualUniformCapFlat
      dsimp only
      have hsum : dualSumStep (p.1.1.1.1, p.1.2.2.2.1) = fun acc v => acc + p.1.2.2.2.1.getD v 0 := rfl
      have hsc : dualScaleWord ((p.1.1.1.1, p.1.1.1.2.2.1), p.1.2.2.2.1) =
          fun v => p.1.1.1.2.2.1 * p.1.2.2.2.1.getD v 0 := rfl
      rw [dualZeroNat_eq, hsum, hsc])

theorem dualUniformCapReg_cost (p : RoundCoreFlat × List ℕ) :
    dualUniformCapReg.plan.cost p ≤ 7 * p.1.1.1.1 + 3 * p.1.1.1.2.1 + 16 := by
  dsimp only [dualUniformCapReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set n := p.1.1.1.1; set m := p.1.1.1.2.1
  change (((((1 + (4 * n + 3)) + 1) + (3 * n + 4)) + 1) + (3 * m + 4)) + 1 ≤ _
  omega

/-- Pure dual-cost rounding dispatch: projects capacities to exact `vertexCapacities G π`
and invokes `roundRun`. -/
def dualCostRoundRun (roundRun : RoundCoreFlat × List ℕ → Output)
    (p : RoundCoreFlat × List ℕ) : Output :=
  roundRun (dualUniformCapFlat p)

/-- Compiled dual-cost rounding region composing `dualUniformCapReg` with `roundReg`. -/
noncomputable def dualCostRoundRegion {roundRun : RoundCoreFlat × List ℕ → Output}
    (roundReg : VerifiedRegion roundRun) :
    VerifiedRegion (dualCostRoundRun roundRun) :=
  (dualUniformCapReg |>.thenDo roundReg).congr (fun _ => rfl)

theorem dualCostRoundRegion_cost {roundRun : RoundCoreFlat × List ℕ → Output}
    (roundReg : VerifiedRegion roundRun) (I : RoundCoreData) (xs2 : List ℕ) :
    (dualCostRoundRegion roundReg).plan.cost (I.toFlat, xs2) ≤
      7 * I.d.n + 3 * I.d.m + 16 +
        roundReg.plan.cost (I.withUniformVertexCaps.toFlat, xs2) := by
  dsimp only [dualCostRoundRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
  rw [dualUniformCapFlat_eq]
  have h1 := dualUniformCapReg_cost (I.toFlat, xs2)
  change dualUniformCapReg.plan.cost (I.toFlat, xs2) ≤ 7 * I.d.n + 3 * I.d.m + 16 at h1
  omega

/-! ## Section 2: Self-Contained Flat Pipeline (`dualFlatPipelineRegion`) -/

private def dvAbsDiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b
private def dvMax (a b : ℕ) : ℕ := if a ≤ b then b else a

private theorem dvMax_eq (a b : ℕ) : dvMax a b = max a b := by
  unfold dvMax; split_ifs <;> omega

private theorem dvAbsDiff_sq_real (a b : ℕ) :
    ((dvAbsDiff a b : ℕ) : ℝ) ^ 2 = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  unfold dvAbsDiff
  split_ifs with h
  · rw [Nat.cast_sub h]; ring
  · rw [Nat.cast_sub (by omega)]

private theorem dvFoldl_range_sum_eq (f : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i.val := by
  have gen : ∀ (m acc : ℕ),
      (List.range m).foldl (fun a i => a + f i) acc = acc + ∑ i : Fin m, f i.val := by
    intro m
    induction m with
    | zero => intro acc; simp
    | succ m ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Fin.sum_univ_castSucc]
      dsimp only [Fin.val_castSucc, Fin.val_last]; omega
  simpa using gen n 0

private theorem dvFoldl_range_max_le (f : ℕ → ℕ) (n M : ℕ) :
    (List.range n).foldl (fun acc i => max acc (f i)) 0 ≤ M ↔ ∀ i < n, f i ≤ M := by
  have gen : ∀ (m acc : ℕ),
      (List.range m).foldl (fun a i => max a (f i)) acc ≤ M ↔ acc ≤ M ∧ ∀ i < m, f i ≤ M := by
    intro m
    induction m with
    | zero => intro acc; simp
    | succ m ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, max_le_iff, ih]
      constructor
      · rintro ⟨⟨ha, hall⟩, hm⟩
        refine ⟨ha, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hall i hlt
        · exact hm
      · rintro ⟨ha, hall⟩
        exact ⟨⟨ha, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩, hall m (Nat.lt_succ_self m)⟩
  simpa using gen n 0

private theorem dvClog_le_poly {C d R : ℕ} (x : ℕ) (hx : x ≤ C * R ^ d) :
    Nat.clog 2 x ≤ (C.log2 + 2) + d * Nat.clog 2 R := by
  have h1 : C ≤ 2 ^ (C.log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    exact le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C)
  have h2 : R ≤ 2 ^ Nat.clog 2 R := Nat.le_pow_clog (by decide) R
  have hpow : x ≤ 2 ^ ((C.log2 + 1) + d * Nat.clog 2 R) := by
    calc x ≤ C * R ^ d := hx
      _ ≤ 2 ^ (C.log2 + 1) * (2 ^ Nat.clog 2 R) ^ d :=
          Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 d)
      _ = 2 ^ ((C.log2 + 1) + d * Nat.clog 2 R) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  have hc := Nat.clog_le_of_le_pow hpow
  omega

private theorem dvLog2_le_clog (x : ℕ) : x.log2 ≤ Nat.clog 2 x := by
  rw [Nat.log2_eq_log_two]
  exact Nat.log_le_clog 2 x

private theorem dvInputMetric_le_of_code_le {A : Type*} [Formalgo.Code A ℕ] (x : A) (M : ℕ)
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
      simp only [List.foldr_cons, max_le_iff]
      exact ⟨hw a (List.mem_cons_self ..), ih init hi fun w h => hw w (List.mem_cons_of_mem _ h)⟩
  exact aux _ _ hlen hwords

private theorem dvCode_encode_listNat (L : List ℕ) :
    Formalgo.Code.encode (Value := ℕ) L = L.length :: L := by
  change L.length :: L.flatMap (fun w => [w]) = L.length :: L
  congr 1
  induction L with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_cons, ih]

private theorem dvInputMetric_listNat_le (L : List ℕ) (M : ℕ)
    (hlen : L.length + 1 ≤ M) (hwords : ∀ w ∈ L, w ≤ M) :
    inputMetric L ≤ M := by
  refine dvInputMetric_le_of_code_le L M ?_ ?_
  · rw [dvCode_encode_listNat]; simp; omega
  · intro w hw
    rw [dvCode_encode_listNat] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · omega
    · exact hwords w hw

private theorem dvCountdown_run_add {α : Type} (step : α → α) (a b : ℕ) (s : α) :
    Countdown.run (fun _ => (0 : ℕ)) step (a + b) s =
      Countdown.run (fun _ => (0 : ℕ)) step b (Countdown.run (fun _ => (0 : ℕ)) step a s) := by
  induction a generalizing s with
  | zero => simp [Countdown.run]
  | succ a ih =>
    rw [Nat.succ_add, Countdown.run, Countdown.run]
    simp only [↓reduceIte]
    exact ih (step s)

private theorem dvSliceBit_length (off len : ℕ) (xs : List ℕ) :
    (dcSliceBits off len xs).length = len := by simp [dcSliceBits]

private theorem dvSliceBit_metric_le (off len : ℕ) (xs : List ℕ) :
    inputMetric (dcSliceBits off len xs) ≤ len + 2 := by
  refine dvInputMetric_listNat_le _ _ (by rw [dvSliceBit_length]; omega) fun a ha => ?_
  simp only [dcSliceBits, List.mem_map, List.mem_range] at ha
  rcases ha with ⟨i, _, rfl⟩
  split_ifs <;> omega

private theorem dvSliceBit_of_bools (off len : ℕ) (bs : List Bool) (h : off + len ≤ bs.length) :
    dcSliceBits off len (bs.map fun b => if b then 1 else 0) =
      ((bs.drop off).take len).map fun b => if b then 1 else 0 := by
  apply List.ext_getElem (by simp [dcSliceBits]; omega)
  intro i hi1 _
  have hi : i < len := by simpa [dcSliceBits] using hi1
  simp only [dcSliceBits, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  cases bs[off + i] <;> simp

private def dvSliceWord (z : (ℕ × ℕ) × List ℕ) (i : ℕ) : ℕ :=
  if z.2.getD (z.1.1 + i) 0 = 0 then 0 else 1
private def dvSliceWork (z : (ℕ × ℕ) × List ℕ) : ℕ := 3 * z.1.2 + 4
private instance : Growth dvSliceWork := by unfold dvSliceWork; infer_instance

private noncomputable def dvSliceWinReg :
    VerifiedRegion (fun z : (ℕ × ℕ) × List ℕ => (z, dcSliceBits z.1.1 z.1.2 z.2)) :=
  verified_bounded(Algorithm.fillRows (fun z : (ℕ × ℕ) × List ℕ => z.1.2) dvSliceWord,
    dvSliceWork, fill_cost (fun z : (ℕ × ℕ) × List ℕ => z.1.2) dvSliceWord)

private def dvZeroPairWord (_n _i : ℕ) : ℕ × ℕ := (0, 0)
private def dvZeroPairWork (n : ℕ) : ℕ := 3 * n + 4
private instance : Growth dvZeroPairWork := by unfold dvZeroPairWork; infer_instance

private noncomputable def dvZeroPairFillReg :
    VerifiedRegion (fun n : ℕ => (n, (List.range n).map (dvZeroPairWord n))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) dvZeroPairWord,
    dvZeroPairWork, fill_cost (fun n : ℕ => n) dvZeroPairWord)

private noncomputable def dvFailOutFromZeroReg :
    VerifiedRegion (fun _ : ℕ => (((0, 1, [], []) : Output))) :=
  ((verified_moving_action (fun _ : ℕ => (0 : ℕ)))
    |>.thenDo dvZeroPairFillReg
    |>.thenDo (verified_moving_action (fun z : ℕ × List (ℕ × ℕ) => ((0 : ℕ), z.2)))
    |>.thenDo (dvZeroPairFillReg.first (List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) => (((0, 1, z.2, z.1.2) : Output)))))
    |>.congr (fun _ => rfl)

private theorem dvFailOutFromZeroReg_cost (n : ℕ) : dvFailOutFromZeroReg.plan.cost n ≤ 15 := by
  dsimp only [dvFailOutFromZeroReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((1 + (3 * 0 + 4)) + 1) + (3 * 0 + 4)) + 1) ≤ 15
  omega

/-- Input to the post-solver verification + rounding stage. -/
private abbrev DvVerifyIn := Output × (DirectedCutFlat × DcCaps × List ℕ)
private abbrev DvPreState := (ℕ × ℕ × ℕ × ℕ × ℕ) × DvVerifyIn

private def dvPreCheckPred (s : DvPreState) : Prop :=
  let flag := s.1.1; let den := s.1.2.1; let len1 := s.1.2.2.1
  let k := s.1.2.2.2.1; let len2 := s.1.2.2.2.2
  let n := s.2.2.1.1.1; let kMax := s.2.2.2.1.1.2.2; let MMax := s.2.2.2.1.2.1
  flag = 1 ∧ 1 ≤ den ∧ den ≤ MMax ∧ 2 ≤ len1 ∧ 1 ≤ k ∧ k ≤ kMax ∧ len2 = n * k

private instance : DecidablePred dvPreCheckPred := fun s =>
  inferInstanceAs (Decidable (
    s.1.1 = 1 ∧ 1 ≤ s.1.2.1 ∧ s.1.2.1 ≤ s.2.2.2.1.2.1 ∧ 2 ≤ s.1.2.2.1 ∧
    1 ≤ s.1.2.2.2.1 ∧ s.1.2.2.2.1 ≤ s.2.2.2.1.1.2.2 ∧
    s.1.2.2.2.2 = s.2.2.1.1.1 * s.1.2.2.2.1))

private noncomputable def dvPreCheckProbe : CheckedProbe dvPreCheckPred :=
  compile_checked_probe(dvPreCheckPred)

private def dvExtractEPosWord (z : ℕ × List (ℕ × ℕ)) (i : ℕ) : ℕ := (z.2.getD i (0, 0)).1
private def dvExtractENegWord (z : ℕ × List (ℕ × ℕ)) (i : ℕ) : ℕ := (z.2.getD i (0, 0)).2
private def dvExtractWork (z : ℕ × List (ℕ × ℕ)) : ℕ := 3 * z.1 + 4
private instance : Growth dvExtractWork := by unfold dvExtractWork; infer_instance

private noncomputable def dvExtractEPosReg :
    VerifiedRegion (fun z : ℕ × List (ℕ × ℕ) => (z, (List.range z.1).map (dvExtractEPosWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List (ℕ × ℕ) => z.1) dvExtractEPosWord,
    dvExtractWork, fill_cost (fun z : ℕ × List (ℕ × ℕ) => z.1) dvExtractEPosWord)

private noncomputable def dvExtractENegReg :
    VerifiedRegion (fun z : ℕ × List (ℕ × ℕ) => (z, (List.range z.1).map (dvExtractENegWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List (ℕ × ℕ) => z.1) dvExtractENegWord,
    dvExtractWork, fill_cost (fun z : ℕ × List (ℕ × ℕ) => z.1) dvExtractENegWord)

private def dvEMaxStep (z : ℕ × List ℕ × List ℕ) (acc i : ℕ) : ℕ :=
  dvMax acc (dvMax (z.2.1.getD i 0) (z.2.2.getD i 0))
private def dvEMaxWork (p : (ℕ × List ℕ × List ℕ) × ℕ) : ℕ := 4 * p.1.1 + 3
private instance : Growth dvEMaxWork := by unfold dvEMaxWork; infer_instance

private noncomputable def dvEMaxFoldReg :
    VerifiedRegion (fun p : (ℕ × List ℕ × List ℕ) × ℕ =>
      (p.1, (List.range p.1.1).foldl (dvEMaxStep p.1) p.2)) :=
  verified_bounded(foldPlan (fun z : ℕ × List ℕ × List ℕ => z.1) dvEMaxStep,
    dvEMaxWork, foldPlan_cost (fun z : ℕ × List ℕ × List ℕ => z.1) dvEMaxStep)

private theorem dvEMaxFold_eq (nk : ℕ) (eP eN : List ℕ) :
    (List.range nk).foldl (dvEMaxStep (nk, eP, eN)) 0 =
      (List.range nk).foldl (fun acc i => max acc (max (eP.getD i 0) (eN.getD i 0))) 0 := by
  have hfn : dvEMaxStep (nk, eP, eN) = fun acc i => max acc (max (eP.getD i 0) (eN.getD i 0)) := by
    funext acc i; simp [dvEMaxStep, dvMax_eq]
  rw [hfn]

private abbrev DvMidState :=
  (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (DirectedCutFlat × DcCaps × List ℕ)

private def dvExtractAndMaxFn (s : DvPreState) : DvMidState :=
  let n := s.2.2.1.1.1; let k := s.1.2.2.2.1; let den := s.1.2.1
  let ePos := (List.range (n * k)).map fun i => (s.2.1.2.2.2.getD i (0, 0)).1
  let eNeg := (List.range (n * k)).map fun i => (s.2.1.2.2.2.getD i (0, 0)).2
  let eMax := (List.range (n * k)).foldl
    (fun acc i => max acc (max (ePos.getD i 0) (eNeg.getD i 0))) 0
  ((eMax, k, den), (ePos, eNeg), s.2.2)

private noncomputable def dvExtractAndMaxReg : VerifiedRegion dvExtractAndMaxFn :=
  ((verified_moving_action
      (fun s : DvPreState =>
        ((s.2.2.1.1.1 * s.1.2.2.2.1, s.2.1.2.2.2), (s.1.2.2.2.1, s.1.2.1, s.2.2))))
    |>.thenDo (dvExtractEPosReg.first (ℕ × ℕ × DirectedCutFlat × DcCaps × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ × DirectedCutFlat × DcCaps × List ℕ) =>
        (z.1.1, (z.1.2, z.2))))
    |>.thenDo (dvExtractENegReg.first (List ℕ × ℕ × ℕ × DirectedCutFlat × DcCaps × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List (ℕ × ℕ)) × List ℕ) ×
          (List ℕ × ℕ × ℕ × DirectedCutFlat × DcCaps × List ℕ) =>
        (((z.1.1.1, z.2.1, z.1.2), (0 : ℕ)), z.2.2)))
    |>.thenDo (dvEMaxFoldReg.first (ℕ × ℕ × DirectedCutFlat × DcCaps × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ × List ℕ) × ℕ) × (ℕ × ℕ × DirectedCutFlat × DcCaps × List ℕ) =>
        (((z.1.2, z.2.1, z.2.2.1), (z.1.1.2.1, z.1.1.2.2),
          (z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2)) : DvMidState))))
    |>.congr (fun s => by
      unfold dvExtractAndMaxFn
      have hEP : ∀ z : ℕ × List (ℕ × ℕ), dvExtractEPosWord z = fun i => (z.2.getD i (0, 0)).1 :=
        fun _ => rfl
      have hEN : ∀ z : ℕ × List (ℕ × ℕ), dvExtractENegWord z = fun i => (z.2.getD i (0, 0)).2 :=
        fun _ => rfl
      dsimp only
      rw [dvEMaxFold_eq, hEP, hEN])

private theorem dvExtractAndMaxReg_cost (s : DvPreState) :
    dvExtractAndMaxReg.plan.cost s ≤ 10 * (s.2.2.1.1.1 * s.1.2.2.2.1) + 20 := by
  dsimp only [dvExtractAndMaxReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set nk := s.2.2.1.1.1 * s.1.2.2.2.1
  change ((((((1 + (3 * nk + 4)) + 1) + (3 * nk + 4)) + 1) + (4 * nk + 3)) + 1) ≤ _
  omega

private def dvEMaxPred (u : DvMidState) : Prop := u.1.1 ≤ u.2.2.2.1.2.1
private instance : DecidablePred dvEMaxPred := fun u =>
  inferInstanceAs (Decidable (u.1.1 ≤ u.2.2.2.1.2.1))
private noncomputable def dvEMaxProbe : CheckedProbe dvEMaxPred :=
  compile_checked_probe(dvEMaxPred)

/-! ### Centering & Per-Vertex Norm-Squared Countdown Loops -/

private abbrev DvCentState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
private def dvCentRem (s : DvCentState) : ℕ := s.1.1
private def dvCentFlag (_s : DvCentState) : ℕ := 0

private def dvCentStep (s : DvCentState) : DvCentState :=
  let rem := s.1.1; let j := s.1.2.1; let v := s.1.2.2.1
  let sP := s.1.2.2.2.1; let sN := s.1.2.2.2.2.1; let ok := s.1.2.2.2.2.2.1
  let n := s.1.2.2.2.2.2.2.1; let k := s.1.2.2.2.2.2.2.2.1; let cap := s.1.2.2.2.2.2.2.2.2
  let piNum := s.2.1; let eP := s.2.2.1; let eN := s.2.2.2
  let pv := piNum.getD v 0
  let sP' := sP + pv * eP.getD (v * k + j) 0
  let sN' := sN + pv * eN.getD (v * k + j) 0
  let sPc := if sP' ≤ cap then sP' else cap
  let sNc := if sN' ≤ cap then sN' else cap
  if v + 1 < n then
    ((rem - 1, j, v + 1, sPc, sNc, ok, n, k, cap), (piNum, eP, eN))
  else
    let ok' := if sPc = sNc then ok else 0
    ((rem - 1, j + 1, 0, 0, 0, ok', n, k, cap), (piNum, eP, eN))

private noncomputable def dvCentStepReg : VerifiedRegion dvCentStep :=
  verified_moving_action(dvCentStep)
private noncomputable def dvCentProbe : CheckedProbe (Countdown.more dvCentRem dvCentFlag) :=
  compile_checked_probe(Countdown.more dvCentRem dvCentFlag)
private instance : Growth dvCentRem := by unfold dvCentRem; infer_instance

private def dvCentBound : IterationBound (Kernel.call dvCentStep dvCentStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧ SizeOK (m + t) s.1.2.2.1 ∧
    SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.1 ∧ SizeOK (max 2 m) s.1.2.2.2.2.2.1 ∧
    SizeOK m s.1.2.2.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2.2.2.2 ∧
    SizeOK m s.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hrem, h1'⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨hj, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hv, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hsP, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hsN, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hok, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hn, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hk, hcap⟩ := SizeOK.pair_iff.mp h1'
    have hm : 0 < m := by have := SizeOK.nat_iff.mp hrem; omega
    exact ⟨hm, hrem.widen (by omega), hj.widen (by omega), hv.widen (by omega),
      hsP, hsN, hok.widen (le_max_right 2 m), hn, hk, hcap, h2⟩
  step := by
    intro m t s y c hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hj, hv, hsP, hsN, hok, hn, hk, hcap, h2⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hjv := SizeOK.nat_iff.mp hj
    have hvv := SizeOK.nat_iff.mp hv
    have hokv := SizeOK.nat_iff.mp hok
    have hcapv := SizeOK.nat_iff.mp hcap
    unfold dvCentStep; dsimp only
    have hsPc_ok : SizeOK m (if s.1.2.2.2.1 + s.2.1.getD s.1.2.2.1 0 *
        s.2.2.1.getD (s.1.2.2.1 * s.1.2.2.2.2.2.2.2.1 + s.1.2.1) 0 ≤ s.1.2.2.2.2.2.2.2.2
        then s.1.2.2.2.1 + s.2.1.getD s.1.2.2.1 0 *
          s.2.2.1.getD (s.1.2.2.1 * s.1.2.2.2.2.2.2.2.1 + s.1.2.1) 0
        else s.1.2.2.2.2.2.2.2.2) := by
      split_ifs with hle <;> exact SizeOK.nat_iff.mpr (by omega)
    have hsNc_ok : SizeOK m (if s.1.2.2.2.2.1 + s.2.1.getD s.1.2.2.1 0 *
        s.2.2.2.getD (s.1.2.2.1 * s.1.2.2.2.2.2.2.2.1 + s.1.2.1) 0 ≤ s.1.2.2.2.2.2.2.2.2
        then s.1.2.2.2.2.1 + s.2.1.getD s.1.2.2.1 0 *
          s.2.2.2.getD (s.1.2.2.1 * s.1.2.2.2.2.2.2.2.1 + s.1.2.1) 0
        else s.1.2.2.2.2.2.2.2.2) := by
      split_ifs with hle <;> exact SizeOK.nat_iff.mpr (by omega)
    by_cases hvn : s.1.2.2.1 + 1 < s.1.2.2.2.2.2.2.1
    · rw [if_pos hvn]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hj.widen (by omega),
        SizeOK.nat_iff.mpr (by omega), hsPc_ok, hsNc_ok, hok, hn, hk, hcap, h2⟩
    · rw [if_neg hvn]; dsimp only
      refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), ?_, hn, hk, hcap, h2⟩
      split_ifs <;> exact SizeOK.nat_iff.mpr (by omega)
  fits := by
    intro m t s hm1 hst
    obtain ⟨_, hrem, hj, hv, hsP, hsN, hok, hn, hk, hcap, h2⟩ := hst
    change SizeOK (m + 2 * t) s
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
      SizeOK.pair_iff.mpr ⟨hj.widen (by omega), SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
      SizeOK.pair_iff.mpr ⟨hsP.widen (by omega), SizeOK.pair_iff.mpr ⟨hsN.widen (by omega),
      SizeOK.pair_iff.mpr ⟨hok.widen (by omega), SizeOK.pair_iff.mpr ⟨hn.widen (by omega),
      SizeOK.pair_iff.mpr ⟨hk.widen (by omega), hcap.widen (by omega)⟩⟩⟩⟩⟩⟩⟩⟩, h2.widen (by omega)⟩

private noncomputable def dvCentLoopReg :
    VerifiedRegion (Countdown.output dvCentRem dvCentFlag dvCentStep) :=
  VerifiedRegion.countdown dvCentRem dvCentFlag dvCentStep dvCentStepReg dvCentProbe
    (fun s _ => by unfold dvCentRem dvCentStep; dsimp only; split_ifs <;> rfl) dvCentBound

private theorem dvCentLoopReg_cost (s : DvCentState) :
    dvCentLoopReg.plan.cost s ≤ 3 * s.1.1 + 5 :=
  (countdown_charge_le_const_one dvCentFlag dvCentStep s.1.1 s).trans (by omega)

private theorem dvCentLoop_eq (n k piTot MMax : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (piNum eP eN : List ℕ)
    (hpiSum : (List.range n).foldl (fun acc v => acc + piNum.getD v 0) 0 = piTot)
    (hmax : ∀ idx < n * k, eP.getD idx 0 ≤ MMax ∧ eN.getD idx 0 ≤ MMax) :
    let cap := piTot * MMax + 2
    let res := Countdown.run dvCentFlag dvCentStep (n * k)
      ((n * k, 0, 0, 0, 0, 1, n, k, cap), (piNum, eP, eN))
    res.2.1 = piNum ∧ res.2.2.1 = eP ∧ res.2.2.2 = eN ∧
    (res.1.2.2.2.2.2.1 = 1 ↔ ∀ j < k,
      (List.range n).foldl (fun acc v => acc + piNum.getD v 0 * eP.getD (v * k + j) 0) 0 =
      (List.range n).foldl (fun acc v => acc + piNum.getD v 0 * eN.getD (v * k + j) 0) 0) := by
  intro cap
  let colP (j m : ℕ) := (List.range m).foldl (fun acc v => acc + piNum.getD v 0 * eP.getD (v * k + j) 0) 0
  let colN (j m : ℕ) := (List.range m).foldl (fun acc v => acc + piNum.getD v 0 * eN.getD (v * k + j) 0) 0
  have hsum_mono : ∀ (f : ℕ → ℕ) {a b : ℕ}, a ≤ b →
      ∑ v : Fin a, f v.val ≤ ∑ v : Fin b, f v.val := by
    intro f a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => rw [Fin.sum_univ_castSucc]; exact ih.trans (Nat.le_add_right _ _)
  have hcol_le : ∀ j < k, ∀ m ≤ n, colP j m ≤ piTot * MMax ∧ colN j m ≤ piTot * MMax := by
    intro j hj m hm
    have hP : colP j m ≤ ((List.range n).foldl (fun acc v => acc + piNum.getD v 0) 0) * MMax := by
      dsimp only [colP]
      rw [dvFoldl_range_sum_eq, dvFoldl_range_sum_eq, Finset.sum_mul]
      have h1 : ∑ v : Fin m, piNum.getD v.val 0 * eP.getD (v.val * k + j) 0 ≤
          ∑ v : Fin m, piNum.getD v.val 0 * MMax := by
        refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (hmax (v.val * k + j) ?_).1
        calc v.val * k + j < v.val * k + k := by omega
          _ = (v.val + 1) * k := by ring
          _ ≤ n * k := Nat.mul_le_mul_right k (by omega)
      exact h1.trans (hsum_mono (fun v => piNum.getD v 0 * MMax) hm)
    have hN : colN j m ≤ ((List.range n).foldl (fun acc v => acc + piNum.getD v 0) 0) * MMax := by
      dsimp only [colN]
      rw [dvFoldl_range_sum_eq, dvFoldl_range_sum_eq, Finset.sum_mul]
      have h1 : ∑ v : Fin m, piNum.getD v.val 0 * eN.getD (v.val * k + j) 0 ≤
          ∑ v : Fin m, piNum.getD v.val 0 * MMax := by
        refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (hmax (v.val * k + j) ?_).2
        calc v.val * k + j < v.val * k + k := by omega
          _ = (v.val + 1) * k := by ring
          _ ≤ n * k := Nat.mul_le_mul_right k (by omega)
      exact h1.trans (hsum_mono (fun v => piNum.getD v 0 * MMax) hm)
    rw [hpiSum] at hP hN; exact ⟨hP, hN⟩
  have hcol_run : ∀ j < k, ∀ (rem0 ok0 : ℕ), n ≤ rem0 →
      Countdown.run dvCentFlag dvCentStep n ((rem0, j, 0, 0, 0, ok0, n, k, cap), (piNum, eP, eN)) =
        ((rem0 - n, j + 1, 0, 0, 0, if colP j n = colN j n then ok0 else 0, n, k, cap),
          (piNum, eP, eN)) := by
    intro j hj rem0 ok0 hrem0
    have hinner : ∀ m ≤ n - 1,
        Countdown.run dvCentFlag dvCentStep m ((rem0, j, 0, 0, 0, ok0, n, k, cap), (piNum, eP, eN)) =
          ((rem0 - m, j, m, colP j m, colN j m, ok0, n, k, cap), (piNum, eP, eN)) := by
      intro m
      induction m with
      | zero => intro _; simp [Countdown.run, colP, colN]
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        rw [show dvCentFlag = fun _ => 0 from rfl, dvCountdown_run_add,
          show (fun _ => (0 : ℕ)) = dvCentFlag from rfl, hprev]
        simp only [Countdown.run, dvCentFlag, ↓reduceIte, dvCentStep]
        have hlt : m + 1 < n := by omega
        have hP' : colP j m + piNum.getD m 0 * eP.getD (m * k + j) 0 = colP j (m + 1) := by
          dsimp only [colP]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hN' : colN j m + piNum.getD m 0 * eN.getD (m * k + j) 0 = colN j (m + 1) := by
          dsimp only [colN]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hle := hcol_le j hj (m + 1) (by omega)
        rw [if_pos hlt, hP', hN', if_pos (by omega), if_pos (by omega)]
        have hsub : rem0 - m - 1 = rem0 - (m + 1) := by omega
        rw [hsub]
    have hlast : n = (n - 1) + 1 := by omega
    rw [show Countdown.run dvCentFlag dvCentStep n
          ((rem0, j, 0, 0, 0, ok0, n, k, cap), (piNum, eP, eN)) =
        Countdown.run dvCentFlag dvCentStep ((n - 1) + 1)
          ((rem0, j, 0, 0, 0, ok0, n, k, cap), (piNum, eP, eN)) by rw [← hlast]]
    rw [show dvCentFlag = fun _ => 0 from rfl, dvCountdown_run_add,
      show (fun _ => (0 : ℕ)) = dvCentFlag from rfl, hinner (n - 1) le_rfl]
    simp only [Countdown.run, dvCentFlag, ↓reduceIte, dvCentStep]
    have hP' : colP j (n - 1) + piNum.getD (n - 1) 0 * eP.getD ((n - 1) * k + j) 0 = colP j n := by
      dsimp only [colP]
      have h1 : List.range n = List.range (n - 1) ++ [n - 1] := by
        conv_lhs => rw [hlast]; exact List.range_succ
      rw [h1, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hN' : colN j (n - 1) + piNum.getD (n - 1) 0 * eN.getD ((n - 1) * k + j) 0 = colN j n := by
      dsimp only [colN]
      have h1 : List.range n = List.range (n - 1) ++ [n - 1] := by
        conv_lhs => rw [hlast]; exact List.range_succ
      rw [h1, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hle := hcol_le j hj n le_rfl
    have hnlt : ¬ (n - 1) + 1 < n := by omega
    have hPcap : (if colP j n ≤ cap then colP j n else cap) = colP j n := if_pos (by omega)
    have hNcap : (if colN j n ≤ cap then colN j n else cap) = colN j n := if_pos (by omega)
    rw [if_neg hnlt, hP', hN', hPcap, hNcap]
    have hsub : rem0 - (n - 1) - 1 = rem0 - n := by omega
    rw [hsub]
  have houter : ∀ r ≤ k,
      ∃ ok : ℕ, (ok = 1 ↔ ∀ j < r, colP j n = colN j n) ∧
        Countdown.run dvCentFlag dvCentStep (n * r)
          ((n * k, 0, 0, 0, 0, 1, n, k, cap), (piNum, eP, eN)) =
        ((n * k - n * r, r, 0, 0, 0, ok, n, k, cap), (piNum, eP, eN)) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨1, by simp, by simp [Countdown.run]⟩
    | succ r ih =>
      intro hr
      obtain ⟨ok, hok, hrun⟩ := ih (by omega)
      have hstep := hcol_run r (by omega) (n * k - n * r) ok (by
        have : n * r + n ≤ n * k := by
          calc n * r + n = n * (r + 1) := by ring
            _ ≤ n * k := Nat.mul_le_mul_left n hr
        omega)
      refine ⟨if colP r n = colN r n then ok else 0, ?_, ?_⟩
      · constructor
        · intro h1 j hj
          split_ifs at h1 with hcr
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hok.mp h1 j hlt
          · exact hcr
        · intro hall
          rw [if_pos (hall r (Nat.lt_succ_self r))]
          exact hok.mpr fun j hj => hall j (Nat.lt_succ_of_lt hj)
      · rw [show n * (r + 1) = n * r + n by ring,
          show dvCentFlag = fun _ => 0 from rfl, dvCountdown_run_add,
          show (fun _ => (0 : ℕ)) = dvCentFlag from rfl, hrun, hstep]
        have hsub : n * k - n * r - n = n * k - (n * r + n) := by omega
        rw [hsub]
  obtain ⟨ok, hok, hrun⟩ := houter k le_rfl
  rw [hrun]
  exact ⟨rfl, rfl, rfl, hok⟩

private abbrev DvVSqState := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
private def dvVSqRem (s : DvVSqState) : ℕ := s.1.1
private def dvVSqFlag (_s : DvVSqState) : ℕ := 0

private def dvVSqStep (s : DvVSqState) : DvVSqState :=
  let rem := s.1.1; let v := s.1.2.1; let j := s.1.2.2.1
  let acc := s.1.2.2.2.1; let k := s.1.2.2.2.2.1; let cap := s.1.2.2.2.2.2
  let eP := s.2.1; let eN := s.2.2.1; let out := s.2.2.2
  let diff := dvAbsDiff (eP.getD (v * k + j) 0) (eN.getD (v * k + j) 0)
  let acc' := acc + diff * diff
  let accC := if acc' ≤ cap then acc' else cap
  if j + 1 < k then
    ((rem - 1, v, j + 1, accC, k, cap), (eP, eN, out))
  else
    let out' := out.set v accC
    ((rem - 1, v + 1, 0, 0, k, cap), (eP, eN, out'))

private noncomputable def dvVSqStepReg : VerifiedRegion dvVSqStep :=
  verified_moving_action(dvVSqStep)
private noncomputable def dvVSqProbe : CheckedProbe (Countdown.more dvVSqRem dvVSqFlag) :=
  compile_checked_probe(Countdown.more dvVSqRem dvVSqFlag)
private instance : Growth dvVSqRem := by unfold dvVSqRem; infer_instance

private def dvVSqBound : IterationBound (Kernel.call dvVSqStep dvVSqStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧ SizeOK (m + t) s.1.2.2.1 ∧
    SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2 ∧
    SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hrem, h1'⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨hv, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hj, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hacc, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hk, hcap⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨heP, h2'⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨heN, hout⟩ := SizeOK.pair_iff.mp h2'
    have hm : 0 < m := by have := SizeOK.nat_iff.mp hrem; omega
    exact ⟨hm, hrem.widen (by omega), hv.widen (by omega), hj.widen (by omega),
      hacc, hk, hcap, heP, heN, hout⟩
  step := by
    intro m t s y c hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hv, hj, hacc, hk, hcap, heP, heN, hout⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hvv := SizeOK.nat_iff.mp hv
    have hjv := SizeOK.nat_iff.mp hj
    have hcapv := SizeOK.nat_iff.mp hcap
    unfold dvVSqStep; dsimp only
    have haccC_ok : SizeOK m (if s.1.2.2.2.1 +
        dvAbsDiff (s.2.1.getD (s.1.2.1 * s.1.2.2.2.2.1 + s.1.2.2.1) 0)
          (s.2.2.1.getD (s.1.2.1 * s.1.2.2.2.2.1 + s.1.2.2.1) 0) *
        dvAbsDiff (s.2.1.getD (s.1.2.1 * s.1.2.2.2.2.1 + s.1.2.2.1) 0)
          (s.2.2.1.getD (s.1.2.1 * s.1.2.2.2.2.1 + s.1.2.2.1) 0) ≤ s.1.2.2.2.2.2
        then s.1.2.2.2.1 +
          dvAbsDiff (s.2.1.getD (s.1.2.1 * s.1.2.2.2.2.1 + s.1.2.2.1) 0)
            (s.2.2.1.getD (s.1.2.1 * s.1.2.2.2.2.1 + s.1.2.2.1) 0) *
          dvAbsDiff (s.2.1.getD (s.1.2.1 * s.1.2.2.2.2.1 + s.1.2.2.1) 0)
            (s.2.2.1.getD (s.1.2.1 * s.1.2.2.2.2.1 + s.1.2.2.1) 0)
        else s.1.2.2.2.2.2) := by
      split_ifs with hle <;> exact SizeOK.nat_iff.mpr (by omega)
    by_cases hjk : s.1.2.2.1 + 1 < s.1.2.2.2.2.1
    · rw [if_pos hjk]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hv.widen (by omega),
        SizeOK.nat_iff.mpr (by omega), haccC_ok, hk, hcap, heP, heN, hout⟩
    · rw [if_neg hjk]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hk, hcap, heP, heN,
        SizeOK.rowSet hout haccC_ok⟩
  fits := by
    intro m t s hm1 hst
    obtain ⟨_, hrem, hv, hj, hacc, hk, hcap, heP, heN, hout⟩ := hst
    change SizeOK (m + 2 * t) s
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
      SizeOK.pair_iff.mpr ⟨hv.widen (by omega), SizeOK.pair_iff.mpr ⟨hj.widen (by omega),
      SizeOK.pair_iff.mpr ⟨hacc.widen (by omega), SizeOK.pair_iff.mpr ⟨hk.widen (by omega),
        hcap.widen (by omega)⟩⟩⟩⟩⟩,
      SizeOK.pair_iff.mpr ⟨heP.widen (by omega), SizeOK.pair_iff.mpr ⟨heN.widen (by omega),
        hout.widen (by omega)⟩⟩⟩

private noncomputable def dvVSqLoopReg :
    VerifiedRegion (Countdown.output dvVSqRem dvVSqFlag dvVSqStep) :=
  VerifiedRegion.countdown dvVSqRem dvVSqFlag dvVSqStep dvVSqStepReg dvVSqProbe
    (fun s _ => by unfold dvVSqRem dvVSqStep; dsimp only; split_ifs <;> rfl) dvVSqBound

private theorem dvVSqLoopReg_cost (s : DvVSqState) :
    dvVSqLoopReg.plan.cost s ≤ 3 * s.1.1 + 5 :=
  (countdown_charge_le_const_one dvVSqFlag dvVSqStep s.1.1 s).trans (by omega)

private theorem dvVSqLoop_eq (n k MMax : ℕ) (hk : 1 ≤ k) (eP eN : List ℕ)
    (hmax : ∀ idx < n * k, eP.getD idx 0 ≤ MMax ∧ eN.getD idx 0 ≤ MMax) :
    let cap := k * MMax * MMax + 2
    let res := Countdown.run dvVSqFlag dvVSqStep (n * k)
      ((n * k, 0, 0, 0, k, cap), (eP, eN, List.replicate n 0))
    res.2.1 = eP ∧ res.2.2.1 = eN ∧
    res.2.2.2 = (List.range n).map fun v =>
      (List.range k).foldl (fun acc j =>
        let diff := dvAbsDiff (eP.getD (v * k + j) 0) (eN.getD (v * k + j) 0)
        acc + diff * diff) 0 := by
  intro cap
  let rowSum (v m : ℕ) := (List.range m).foldl (fun acc j =>
    let diff := dvAbsDiff (eP.getD (v * k + j) 0) (eN.getD (v * k + j) 0)
    acc + diff * diff) 0
  have hrow_le : ∀ v < n, ∀ m ≤ k, rowSum v m ≤ k * MMax * MMax := by
    intro v hv m hm
    dsimp only [rowSum]
    rw [dvFoldl_range_sum_eq]
    have h1 : ∑ j : Fin m, dvAbsDiff (eP.getD (v * k + j.val) 0) (eN.getD (v * k + j.val) 0) *
        dvAbsDiff (eP.getD (v * k + j.val) 0) (eN.getD (v * k + j.val) 0) ≤
        ∑ _j : Fin m, MMax * MMax := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hidx : v * k + j.val < n * k := by
        calc v * k + j.val < v * k + k := by omega
          _ = (v + 1) * k := by ring
          _ ≤ n * k := Nat.mul_le_mul_right k (by omega)
      have hb := hmax (v * k + j.val) hidx
      have hdiff : dvAbsDiff (eP.getD (v * k + j.val) 0) (eN.getD (v * k + j.val) 0) ≤ MMax := by
        unfold dvAbsDiff; split_ifs <;> omega
      exact Nat.mul_le_mul hdiff hdiff
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : m * (MMax * MMax) ≤ k * (MMax * MMax) := Nat.mul_le_mul_right _ hm
    calc _ ≤ k * (MMax * MMax) := h1.trans h2
      _ = k * MMax * MMax := by ring
  have hrow_run : ∀ v < n, ∀ (rem0 : ℕ) (out0 : List ℕ), k ≤ rem0 →
      Countdown.run dvVSqFlag dvVSqStep k ((rem0, v, 0, 0, k, cap), (eP, eN, out0)) =
        ((rem0 - k, v + 1, 0, 0, k, cap), (eP, eN, out0.set v (rowSum v k))) := by
    intro v hv rem0 out0 hrem0
    have hinner : ∀ m ≤ k - 1,
        Countdown.run dvVSqFlag dvVSqStep m ((rem0, v, 0, 0, k, cap), (eP, eN, out0)) =
          ((rem0 - m, v, m, rowSum v m, k, cap), (eP, eN, out0)) := by
      intro m
      induction m with
      | zero => intro _; simp [Countdown.run, rowSum]
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        rw [show dvVSqFlag = fun _ => 0 from rfl, dvCountdown_run_add,
          show (fun _ => (0 : ℕ)) = dvVSqFlag from rfl, hprev]
        simp only [Countdown.run, dvVSqFlag, ↓reduceIte, dvVSqStep]
        have hlt : m + 1 < k := by omega
        have hR' : rowSum v m +
            dvAbsDiff (eP.getD (v * k + m) 0) (eN.getD (v * k + m) 0) *
            dvAbsDiff (eP.getD (v * k + m) 0) (eN.getD (v * k + m) 0) = rowSum v (m + 1) := by
          dsimp only [rowSum]
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hle := hrow_le v hv (m + 1) (by omega)
        rw [if_pos hlt, hR', if_pos (by omega)]
        have hsub : rem0 - m - 1 = rem0 - (m + 1) := by omega
        rw [hsub]
    have hlast : k = (k - 1) + 1 := by omega
    rw [show Countdown.run dvVSqFlag dvVSqStep k ((rem0, v, 0, 0, k, cap), (eP, eN, out0)) =
        Countdown.run dvVSqFlag dvVSqStep ((k - 1) + 1) ((rem0, v, 0, 0, k, cap), (eP, eN, out0))
        by rw [← hlast]]
    rw [show dvVSqFlag = fun _ => 0 from rfl, dvCountdown_run_add,
      show (fun _ => (0 : ℕ)) = dvVSqFlag from rfl, hinner (k - 1) le_rfl]
    simp only [Countdown.run, dvVSqFlag, ↓reduceIte, dvVSqStep]
    have hR' : rowSum v (k - 1) +
        dvAbsDiff (eP.getD (v * k + (k - 1)) 0) (eN.getD (v * k + (k - 1)) 0) *
        dvAbsDiff (eP.getD (v * k + (k - 1)) 0) (eN.getD (v * k + (k - 1)) 0) = rowSum v k := by
      dsimp only [rowSum]
      have h1 : List.range k = List.range (k - 1) ++ [k - 1] := by
        conv_lhs => rw [hlast]; exact List.range_succ
      rw [h1, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hle := hrow_le v hv k le_rfl
    have hnlt : ¬ (k - 1) + 1 < k := by omega
    rw [if_neg hnlt, hR', if_pos (by omega)]
    have hsub : rem0 - (k - 1) - 1 = rem0 - k := by omega
    rw [hsub]
  have houter : ∀ r ≤ n,
      Countdown.run dvVSqFlag dvVSqStep (r * k)
        ((n * k, 0, 0, 0, k, cap), (eP, eN, List.replicate n 0)) =
      ((n * k - r * k, r, 0, 0, k, cap), (eP, eN,
        (List.range n).map fun v => if v < r then rowSum v k else 0)) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [Nat.zero_mul, Nat.sub_zero, Countdown.run, Nat.not_lt_zero, ↓reduceIte]
      congr 3
      apply List.ext_getElem (by simp)
      intro i _ _; simp
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hstep := hrow_run r (by omega) (n * k - r * k)
        ((List.range n).map fun v => if v < r then rowSum v k else 0) (by
          have : r * k + k ≤ n * k := by
            calc r * k + k = (r + 1) * k := by ring
              _ ≤ n * k := Nat.mul_le_mul_right k hr
          omega)
      rw [show (r + 1) * k = r * k + k by ring,
        show dvVSqFlag = fun _ => 0 from rfl, dvCountdown_run_add,
        show (fun _ => (0 : ℕ)) = dvVSqFlag from rfl, hprev, hstep]
      have hsub : n * k - r * k - k = n * k - (r * k + k) := by omega
      rw [hsub]
      congr 3
      apply List.ext_getElem (by simp)
      intro i hi1 _
      have hi : i < n := by simpa using hi1
      simp only [List.getElem_set, List.getElem_map, List.getElem_range]
      by_cases hri : r = i
      · subst hri; simp
      · rw [if_neg hri]
        by_cases hir : i < r
        · rw [if_pos hir, if_pos (by omega)]
        · rw [if_neg hir, if_neg (by omega)]
  have hfin := houter n le_rfl
  rw [hfin]
  refine ⟨rfl, rfl, ?_⟩
  apply List.ext_getElem (by simp)
  intro i hi1 _
  have hi : i < n := by simpa using hi1
  simp [hi, rowSum]

private def dvTotSqStep (z : ℕ × List ℕ × List ℕ) (acc v : ℕ) : ℕ :=
  acc + z.2.1.getD v 0 * z.2.2.getD v 0
private def dvTotSqWork (p : (ℕ × List ℕ × List ℕ) × ℕ) : ℕ := 4 * p.1.1 + 3
private instance : Growth dvTotSqWork := by unfold dvTotSqWork; infer_instance

private noncomputable def dvTotSqFoldReg :
    VerifiedRegion (fun p : (ℕ × List ℕ × List ℕ) × ℕ =>
      (p.1, (List.range p.1.1).foldl (dvTotSqStep p.1) p.2)) :=
  verified_bounded(foldPlan (fun u : ℕ × List ℕ × List ℕ => u.1) dvTotSqStep,
    dvTotSqWork, foldPlan_cost (fun u : ℕ × List ℕ × List ℕ => u.1) dvTotSqStep)

private abbrev DvBalCtx := (ℕ × ℕ × ℕ) × List ℕ

private def dvBalCheckStep (c : DvBalCtx) (ok v : ℕ) : ℕ :=
  if ok = 1 ∧ c.1.2.1 * c.2.getD v 0 ≤ c.1.2.2 then 1 else 0
private def dvBalCheckWork (p : DvBalCtx × ℕ) : ℕ := 4 * p.1.1.1 + 3
private instance : Growth dvBalCheckWork := by unfold dvBalCheckWork; infer_instance

private noncomputable def dvBalCheckFoldReg :
    VerifiedRegion (fun p : DvBalCtx × ℕ =>
      (p.1, (List.range p.1.1.1).foldl (dvBalCheckStep p.1) p.2)) :=
  verified_bounded(foldPlan (fun c : DvBalCtx => c.1.1) dvBalCheckStep,
    dvBalCheckWork, foldPlan_cost (fun c : DvBalCtx => c.1.1) dvBalCheckStep)

private theorem dvBalCheckFold_eq (n lhsCoef rhsVal : ℕ) (vSq : List ℕ) (init : ℕ)
    (hinit : init = 0 ∨ init = 1) :
    (List.range n).foldl (dvBalCheckStep ((n, lhsCoef, rhsVal), vSq)) init = 1 ↔
      init = 1 ∧ ∀ v < n, lhsCoef * vSq.getD v 0 ≤ rhsVal := by
  have aux : ∀ m0,
      (List.range m0).foldl (dvBalCheckStep ((n, lhsCoef, rhsVal), vSq)) init = 1 ↔
        init = 1 ∧ ∀ v < m0, lhsCoef * vSq.getD v 0 ≤ rhsVal := by
    intro m0
    induction m0 with
    | zero => simp
    | succ m0 ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold dvBalCheckStep
      split_ifs with h
      · simp only [true_iff]
        have ⟨h1, hall⟩ := ih.mp h.1
        refine ⟨h1, fun v hv => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
        · exact hall v hlt
        · exact h.2
      · simp only [zero_ne_one, false_iff]
        intro ⟨h1, hall⟩
        exact h ⟨ih.mpr ⟨h1, fun v hv => hall v (Nat.lt_succ_of_lt hv)⟩,
          hall m0 (Nat.lt_succ_self m0)⟩
  exact aux n

/-- Pure specification of centering + balance check and `RoundCoreFlat` assembly. -/
private def dvCheckAndAssembleFn (u : DvMidState) : (ℕ × ℕ) × (RoundCoreFlat × List ℕ) :=
  let k := u.1.2.1; let den := u.1.2.2
  let ePos := u.2.1.1; let eNeg := u.2.1.2
  let x := u.2.2.1; let caps := u.2.2.2.1; let xs2 := u.2.2.2.2
  let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
  let delta := x.1.2.2.2.1; let kapN := x.1.2.2.2.2.1; let kapD := x.1.2.2.2.2.2
  let tail := x.2.1; let head := x.2.2.1; let cENum := x.2.2.2.1
  let piNum := x.2.2.2.2.1; let cVNum := x.2.2.2.2.2
  let piTot := caps.1.1; let MMax := caps.2.1
  let centCap := piTot * MMax + 2
  let centRes := Countdown.run dvCentFlag dvCentStep (n * k)
    ((n * k, 0, 0, 0, 0, 1, n, k, centCap), (piNum, ePos, eNeg))
  let centOk := centRes.1.2.2.2.2.2.1
  let piNum1 := centRes.2.1; let ePos1 := centRes.2.2.1; let eNeg1 := centRes.2.2.2
  let vSqCap := k * MMax * MMax + 2
  let vSqRes := Countdown.run dvVSqFlag dvVSqStep (n * k)
    ((n * k, 0, 0, 0, k, vSqCap), (ePos1, eNeg1, List.replicate n 0))
  let ePos2 := vSqRes.2.1; let eNeg2 := vSqRes.2.2.1; let vSq := vSqRes.2.2.2
  let totSq := (List.range n).foldl (dvTotSqStep (n, piNum1, vSq)) 0
  let kapNumEff := if kapN = 0 then 512 * piTot else 512 * kapN
  let kapDenEff := if kapN = 0 then 1 else kapD
  let balInit := if 1 ≤ totSq then 1 else 0
  let balOk := (List.range n).foldl
    (dvBalCheckStep ((n, kapDenEff * piTot, kapNumEff * totSq), vSq)) balInit
  let roundFlat : RoundCoreFlat :=
    (((n, m, U, k, den), (kapNumEff, kapDenEff, delta, U)),
     (tail, head, piNum1, cVNum, cENum, ePos2, eNeg2))
  ((centOk, balOk), (roundFlat, xs2))

private theorem dvCheckAndAssembleFn_snd_snd (u : DvMidState) :
    (dvCheckAndAssembleFn u).2.2 = u.2.2.2.2 := rfl

private theorem dvExtractAndMaxFn_snd_snd (s : DvPreState) :
    (dvExtractAndMaxFn s).2.2.2.2 = s.2.2.2.2 := rfl

private abbrev DvCheckRest :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
  (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

private abbrev DvCheckStage1Out :=
  (ℕ × DvCheckRest) × (List ℕ × List ℕ × List ℕ)

private def dvCheckStage1Fn (u : DvMidState) : DvCheckStage1Out :=
  let k := u.1.2.1; let den := u.1.2.2
  let ePos := u.2.1.1; let eNeg := u.2.1.2
  let x := u.2.2.1; let caps := u.2.2.2.1; let xs2 := u.2.2.2.2
  let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
  let delta := x.1.2.2.2.1; let kapN := x.1.2.2.2.2.1; let kapD := x.1.2.2.2.2.2
  let piTot := caps.1.1; let MMax := caps.2.1
  let centRes := Countdown.run dvCentFlag dvCentStep (n * k)
    ((n * k, 0, 0, 0, 0, 1, n, k, piTot * MMax + 2), (x.2.2.2.2.1, ePos, eNeg))
  let rest : DvCheckRest :=
    ((n, m, U, k, den, delta, kapN, kapD, piTot, MMax),
     (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.2, xs2))
  ((centRes.1.2.2.2.2.2.1, rest), centRes.2)

private noncomputable def dvCheckStage1Reg : VerifiedRegion dvCheckStage1Fn :=
  ((verified_moving_action (fun u : DvMidState =>
      let k := u.1.2.1; let den := u.1.2.2
      let x := u.2.2.1; let caps := u.2.2.2.1; let xs2 := u.2.2.2.2
      let n := x.1.1; let piTot := caps.1.1; let MMax := caps.2.1
      let centInit : DvCentState :=
        ((n * k, 0, 0, 0, 0, 1, n, k, piTot * MMax + 2), (x.2.2.2.2.1, u.2.1.1, u.2.1.2))
      let rest : DvCheckRest :=
        ((n, x.1.2.1, x.1.2.2.1, k, den, x.1.2.2.2.1, x.1.2.2.2.2.1, x.1.2.2.2.2.2, piTot, MMax),
         (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.2, xs2))
      (centInit, rest)))
    |>.thenDo (dvCentLoopReg.first DvCheckRest)
    |>.thenDo (verified_moving_action (fun z : DvCentState × DvCheckRest =>
      (((z.1.1.2.2.2.2.2.1, z.2), z.1.2) : DvCheckStage1Out))))
    |>.congr (fun u => by
      unfold dvCheckStage1Fn Countdown.output dvCentRem
      rfl)

private theorem dvCheckStage1Reg_cost (u : DvMidState) :
    dvCheckStage1Reg.plan.cost u ≤ 3 * (u.2.2.1.1.1 * u.1.2.1) + 7 := by
  dsimp only [dvCheckStage1Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set s0 : DvCentState :=
    ((u.2.2.1.1.1 * u.1.2.1, 0, 0, 0, 0, 1, u.2.2.1.1.1, u.1.2.1,
      u.2.2.2.1.1.1 * u.2.2.2.1.2.1 + 2), (u.2.2.1.2.2.2.2.1, u.2.1.1, u.2.1.2))
  have hc := dvCentLoopReg_cost s0
  have hs0 : s0.1.1 = u.2.2.1.1.1 * u.1.2.1 := rfl
  rw [hs0] at hc
  change (1 + dvCentLoopReg.plan.cost s0) + 1 ≤ _
  omega

private noncomputable def dvCheckStage2Reg :
    VerifiedRegion (fun s : DvCheckStage1Out =>
      let centOk := s.1.1; let rest := s.1.2
      let n := rest.1.1; let m := rest.1.2.1; let U := rest.1.2.2.1
      let k := rest.1.2.2.2.1; let den := rest.1.2.2.2.2.1
      let delta := rest.1.2.2.2.2.2.1; let kapN := rest.1.2.2.2.2.2.2.1
      let kapD := rest.1.2.2.2.2.2.2.2.1; let piTot := rest.1.2.2.2.2.2.2.2.2.1
      let MMax := rest.1.2.2.2.2.2.2.2.2.2
      let piNum1 := s.2.1; let ePos1 := s.2.2.1; let eNeg1 := s.2.2.2
      let vSqRes := Countdown.run dvVSqFlag dvVSqStep (n * k)
        ((n * k, 0, 0, 0, k, k * MMax * MMax + 2), (ePos1, eNeg1, List.replicate n 0))
      let ePos2 := vSqRes.2.1; let eNeg2 := vSqRes.2.2.1; let vSq := vSqRes.2.2.2
      let totSq := (List.range n).foldl (dvTotSqStep (n, piNum1, vSq)) 0
      let kapNumEff := if kapN = 0 then 512 * piTot else 512 * kapN
      let kapDenEff := if kapN = 0 then 1 else kapD
      let balInit := if 1 ≤ totSq then 1 else 0
      let balOk := (List.range n).foldl
        (dvBalCheckStep ((n, kapDenEff * piTot, kapNumEff * totSq), vSq)) balInit
      let roundFlat : RoundCoreFlat :=
        (((n, m, U, k, den), (kapNumEff, kapDenEff, delta, U)),
         (rest.2.1, rest.2.2.1, piNum1, rest.2.2.2.2.1, rest.2.2.2.1, ePos2, eNeg2))
      ((centOk, balOk), (roundFlat, rest.2.2.2.2.2))) :=
  ((verified_moving_action (fun s : DvCheckStage1Out => (s.1.2.1.1, s)))
    |>.thenDo ((BlockFlow.Word.Applications.Multi.zerosRegion).first DvCheckStage1Out)
    |>.thenDo (verified_moving_action (fun z : List ℕ × DvCheckStage1Out =>
      let s := z.2; let rest := s.1.2
      let n := rest.1.1; let k := rest.1.2.2.2.1; let MMax := rest.1.2.2.2.2.2.2.2.2.2
      let vSqInit : DvVSqState :=
        ((n * k, 0, 0, 0, k, k * MMax * MMax + 2), (s.2.2.1, s.2.2.2, z.1))
      (vSqInit, (s.1.1, rest, s.2.1))))
    |>.thenDo (dvVSqLoopReg.first (ℕ × DvCheckRest × List ℕ))
    |>.thenDo (verified_moving_action (fun z : DvVSqState × (ℕ × DvCheckRest × List ℕ) =>
      let n := z.2.2.1.1.1
      (((n, z.2.2.2, z.1.2.2.2), (0 : ℕ)),
       (z.2.1, z.2.2.1, z.1.2.1, z.1.2.2.1))))
    |>.thenDo (dvTotSqFoldReg.first (ℕ × DvCheckRest × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ × List ℕ) × ℕ) × (ℕ × DvCheckRest × List ℕ × List ℕ) =>
        let totSq := z.1.2; let rest := z.2.2.1
        let n := rest.1.1; let kapN := rest.1.2.2.2.2.2.2.1
        let kapD := rest.1.2.2.2.2.2.2.2.1; let piTot := rest.1.2.2.2.2.2.2.2.2.1
        let kapNumEff := if kapN = 0 then 512 * piTot else 512 * kapN
        let kapDenEff := if kapN = 0 then 1 else kapD
        let balInit := if 1 ≤ totSq then 1 else 0
        ((((n, kapDenEff * piTot, kapNumEff * totSq), z.1.1.2.2), balInit),
         (z.2.1, kapNumEff, kapDenEff, rest, z.1.1.2.1, z.2.2.2.1, z.2.2.2.2))))
    |>.thenDo (dvBalCheckFoldReg.first
      (ℕ × ℕ × ℕ × DvCheckRest × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DvBalCtx × ℕ) × (ℕ × ℕ × ℕ × DvCheckRest × List ℕ × List ℕ × List ℕ) =>
        let balOk := z.1.2
        let centOk := z.2.1; let kapNumEff := z.2.2.1; let kapDenEff := z.2.2.2.1
        let rest := z.2.2.2.2.1; let piNum1 := z.2.2.2.2.2.1
        let ePos2 := z.2.2.2.2.2.2.1; let eNeg2 := z.2.2.2.2.2.2.2
        let n := rest.1.1; let m := rest.1.2.1; let U := rest.1.2.2.1
        let k := rest.1.2.2.2.1; let den := rest.1.2.2.2.2.1
        let delta := rest.1.2.2.2.2.2.1
        let roundFlat : RoundCoreFlat :=
          (((n, m, U, k, den), (kapNumEff, kapDenEff, delta, U)),
           (rest.2.1, rest.2.2.1, piNum1, rest.2.2.2.2.1, rest.2.2.2.1, ePos2, eNeg2))
        ((centOk, balOk), (roundFlat, rest.2.2.2.2.2)))))
    |>.congr (fun _ => by unfold Countdown.output dvVSqRem; rfl)

private noncomputable def dvCheckAndAssembleReg : VerifiedRegion dvCheckAndAssembleFn :=
  (dvCheckStage1Reg |>.thenDo dvCheckStage2Reg).congr (fun _ => rfl)

private theorem dvCheckAndAssembleReg_cost (u : DvMidState) :
    dvCheckAndAssembleReg.plan.cost u ≤
      6 * (u.2.2.1.1.1 * u.1.2.1) + 14 * u.2.2.1.1.1 + 35 := by
  have h1 := dvCheckStage1Reg_cost u
  have hz := BlockFlow.Word.Applications.Multi.zerosRegion_cost u.2.2.1.1.1
  dsimp only [dvCheckAndAssembleReg, dvCheckStage2Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set s1 := dvCheckStage1Fn u
  set v0 : DvVSqState :=
    ((u.2.2.1.1.1 * u.1.2.1, 0, 0, 0, u.1.2.1,
      u.1.2.1 * u.2.2.2.1.2.1 * u.2.2.2.1.2.1 + 2),
     (s1.2.2.1, s1.2.2.2, List.replicate u.2.2.1.1.1 0))
  have hv := dvVSqLoopReg_cost v0
  have hv0 : v0.1.1 = u.2.2.1.1.1 * u.1.2.1 := rfl
  rw [hv0] at hv
  change dvCheckStage1Reg.plan.cost u +
    ((((((((1 + BlockFlow.Word.Applications.Multi.zerosRegion.plan.cost u.2.2.1.1.1) + 1) +
      dvVSqLoopReg.plan.cost v0) + 1) + (4 * u.2.2.1.1.1 + 3)) + 1) +
      (4 * u.2.2.1.1.1 + 3)) + 1) ≤ _
  omega

private abbrev DvCheckOut := (ℕ × ℕ) × (RoundCoreFlat × List ℕ)
private def dvFinalCheckPred (w : DvCheckOut) : Prop := w.1.1 = 1 ∧ w.1.2 = 1
private instance : DecidablePred dvFinalCheckPred := fun w =>
  inferInstanceAs (Decidable (w.1.1 = 1 ∧ w.1.2 = 1))
private noncomputable def dvFinalCheckProbe : CheckedProbe dvFinalCheckPred :=
  compile_checked_probe(dvFinalCheckPred)

private noncomputable def dvFinalBranchReg {roundRun : RoundCoreFlat × List ℕ → Output}
    (roundReg : VerifiedRegion roundRun) :
    VerifiedRegion (fun w : DvCheckOut =>
      if w.1.1 = 1 ∧ w.1.2 = 1 then roundRun w.2 else (0, 1, [], [])) :=
  let rOk : VerifiedRegion (fun w : DvCheckOut => roundRun w.2) :=
    ((verified_moving_action (fun w : DvCheckOut => w.2)) |>.thenDo roundReg).congr (fun _ => rfl)
  let rFail : VerifiedRegion (fun _ : DvCheckOut => ((0, 1, [], []) : Output)) :=
    ((verified_moving_action (fun _ : DvCheckOut => (0 : ℕ)))
      |>.thenDo dvFailOutFromZeroReg).congr (fun _ => rfl)
  (VerifiedRegion.branch dvFinalCheckPred dvFinalCheckProbe rOk rFail).congr (fun _ => rfl)

private noncomputable def dvEMaxBranchReg {roundRun : RoundCoreFlat × List ℕ → Output}
    (roundReg : VerifiedRegion roundRun) :
    VerifiedRegion (fun u : DvMidState =>
      if u.1.1 ≤ u.2.2.2.1.2.1 then
        let w := dvCheckAndAssembleFn u
        if w.1.1 = 1 ∧ w.1.2 = 1 then roundRun w.2 else (0, 1, [], [])
      else (0, 1, [], [])) :=
  let rOk := (dvCheckAndAssembleReg |>.thenDo (dvFinalBranchReg roundReg)).congr (fun _ => rfl)
  let rFail : VerifiedRegion (fun _ : DvMidState => ((0, 1, [], []) : Output)) :=
    ((verified_moving_action (fun _ : DvMidState => (0 : ℕ)))
      |>.thenDo dvFailOutFromZeroReg).congr (fun _ => rfl)
  (VerifiedRegion.branch dvEMaxPred dvEMaxProbe rOk rFail).congr (fun _ => rfl)

/-- Pure functional verifier + rounding dispatch on `DvVerifyIn`. -/
def dvVerifyAndRoundFn (roundRun : RoundCoreFlat × List ℕ → Output) (z : DvVerifyIn) : Output :=
  let y := z.1; let caps := z.2.2.1
  let k := (y.2.2.1.getD 1 (0, 0)).1
  let s : DvPreState := ((y.1, y.2.1, y.2.2.1.length, k, y.2.2.2.length), z)
  if dvPreCheckPred s then
    let u := dvExtractAndMaxFn s
    if u.1.1 ≤ caps.2.1 then
      let w := dvCheckAndAssembleFn u
      if w.1.1 = 1 ∧ w.1.2 = 1 then roundRun w.2 else (0, 1, [], [])
    else (0, 1, [], [])
  else (0, 1, [], [])

/-- Compiled `VerifiedRegion` for `dvVerifyAndRoundFn`. -/
noncomputable def dvVerifyAndRoundRegion {roundRun : RoundCoreFlat × List ℕ → Output}
    (roundReg : VerifiedRegion roundRun) :
    VerifiedRegion (dvVerifyAndRoundFn roundRun) :=
  let rUnpack : VerifiedRegion (fun z : DvVerifyIn =>
      (((z.1.1, z.1.2.1, z.1.2.2.1.length, (z.1.2.2.1.getD 1 (0, 0)).1, z.1.2.2.2.length), z) :
        DvPreState)) :=
    verified_moving_action (fun z : DvVerifyIn =>
      (((z.1.1, z.1.2.1, z.1.2.2.1.length, (z.1.2.2.1.getD 1 (0, 0)).1, z.1.2.2.2.length), z) :
        DvPreState))
  let rOk := (dvExtractAndMaxReg |>.thenDo (dvEMaxBranchReg roundReg)).congr (fun _ => rfl)
  let rFail : VerifiedRegion (fun _ : DvPreState => ((0, 1, [], []) : Output)) :=
    ((verified_moving_action (fun _ : DvPreState => (0 : ℕ)))
      |>.thenDo dvFailOutFromZeroReg).congr (fun _ => rfl)
  (rUnpack |>.thenDo (VerifiedRegion.branch dvPreCheckPred dvPreCheckProbe rOk rFail)).congr
    (fun _ => rfl)

private theorem dvVerifyAndRoundRegion_cost {roundRun : RoundCoreFlat × List ℕ → Output}
    (roundReg : VerifiedRegion roundRun) (z : DvVerifyIn) :
    let k := (z.1.2.2.1.getD 1 (0, 0)).1
    let s : DvPreState := ((z.1.1, z.1.2.1, z.1.2.2.1.length, k, z.1.2.2.2.length), z)
    (dvVerifyAndRoundRegion roundReg).plan.cost z ≤
      2 + (if dvPreCheckPred s then
        let u := dvExtractAndMaxFn s
        10 * (z.2.1.1.1 * k) + 21 +
          (if u.1.1 ≤ z.2.2.1.2.1 then
            let w := dvCheckAndAssembleFn u
            6 * (z.2.1.1.1 * k) + 14 * z.2.1.1.1 + 36 +
              (if w.1.1 = 1 ∧ w.1.2 = 1 then 1 + roundReg.plan.cost w.2 else 16)
          else 16)
      else 16) := by
  dsimp only [dvVerifyAndRoundRegion, dvEMaxBranchReg, dvFinalBranchReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.branch_cost,
    VerifiedRegion.action_cost]
  set k := (z.1.2.2.1.getD 1 (0, 0)).1
  set s : DvPreState := ((z.1.1, z.1.2.1, z.1.2.2.1.length, k, z.1.2.2.2.length), z)
  have hf := dvFailOutFromZeroReg_cost 0
  have hex := dvExtractAndMaxReg_cost s
  change dvExtractAndMaxReg.plan.cost s ≤ 10 * (z.2.1.1.1 * k) + 20 at hex
  have hca := dvCheckAndAssembleReg_cost (dvExtractAndMaxFn s)
  have h1 : (dvExtractAndMaxFn s).2.2.1.1.1 = z.2.1.1.1 := rfl
  have h2 : (dvExtractAndMaxFn s).1.2.1 = k := rfl
  rw [h1, h2] at hca
  by_cases hpre : dvPreCheckPred s
  · rw [if_pos hpre, if_pos hpre]
    by_cases hmax : (dvExtractAndMaxFn s).1.1 ≤ z.2.2.1.2.1
    · have hmax' : dvEMaxPred (dvExtractAndMaxFn s) := hmax
      rw [if_pos hmax', if_pos hmax]
      by_cases hfin : (dvCheckAndAssembleFn (dvExtractAndMaxFn s)).1.1 = 1 ∧
          (dvCheckAndAssembleFn (dvExtractAndMaxFn s)).1.2 = 1
      · have hfin' : dvFinalCheckPred (dvCheckAndAssembleFn (dvExtractAndMaxFn s)) := hfin
        rw [if_pos hfin', if_pos hfin]; omega
      · have hfin' : ¬ dvFinalCheckPred (dvCheckAndAssembleFn (dvExtractAndMaxFn s)) := hfin
        rw [if_neg hfin', if_neg hfin]; omega
    · have hmax' : ¬ dvEMaxPred (dvExtractAndMaxFn s) := hmax
      rw [if_neg hmax', if_neg hmax]; omega
  · rw [if_neg hpre, if_neg hpre]; omega

/-! ### Reusable Flat Pipeline on `DirectedCutFlat × List ℕ → Output` -/

private def dualFlatPrepFn (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (p : DirectedCutFlat × List ℕ) :
    (DirectedSpectralFlat × List ℕ) × (DirectedCutFlat × DcCaps × List ℕ) :=
  let x := p.1
  let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
  let specFlat := cutToSpectralFlat x
  let xs1 := dcSliceBits 0 caps.1.2.1 p.2
  let xs2 := dcSliceBits caps.1.2.1 caps.2.2.2 p.2
  ((specFlat, xs1), (x, caps, xs2))

private noncomputable def dualFlatPrepRegion (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ) :
    VerifiedRegion (dualFlatPrepFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr) :=
  (((dcComputeCapsKeepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr).first (List ℕ))
    |>.thenDo (verified_moving_action (fun z : (DirectedCutFlat × DcCaps) × List ℕ =>
      (z.1.1, (z.1.2, z.2))))
    |>.thenDo (cutToSpectralFlatKeepRegion.first (DcCaps × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DirectedCutFlat × DirectedSpectralFlat) × (DcCaps × List ℕ) =>
        ((((0 : ℕ), z.2.1.1.2.1), z.2.2), (z.1.1, z.1.2, z.2.1))))
    |>.thenDo (dvSliceWinReg.first (DirectedCutFlat × DirectedSpectralFlat × DcCaps))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) × (DirectedCutFlat × DirectedSpectralFlat × DcCaps) =>
        let xs := z.1.1.2; let xs1 := z.1.2
        let x := z.2.1; let specFlat := z.2.2.1; let caps := z.2.2.2
        (((caps.1.2.1, caps.2.2.2), xs), (x, specFlat, caps, xs1))))
    |>.thenDo (dvSliceWinReg.first
      (DirectedCutFlat × DirectedSpectralFlat × DcCaps × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          (DirectedCutFlat × DirectedSpectralFlat × DcCaps × List ℕ) =>
        let xs2 := z.1.2
        let x := z.2.1; let specFlat := z.2.2.1; let caps := z.2.2.2.1; let xs1 := z.2.2.2.2
        ((specFlat, xs1), (x, caps, xs2)))))
    |>.congr (fun _ => rfl)

private theorem dualFlatPrepRegion_cost (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (p : DirectedCutFlat × List ℕ) :
    let x := p.1
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
    let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
    let R_S := 2 * (2 + n + m + U * (2 * ((m + 1) * n * (n + 2) * U * U * U * U)))
    (dualFlatPrepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr).plan.cost p ≤
      10 * n + 9 * m + 2 * R_S.log2 + 2 * caps.2.2.1.log2 +
        3 * caps.1.2.1 + 3 * caps.2.2.2 +
        2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 115 := by
  have hc := dcComputeCapsKeepRegion_cost C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr p.1
  have hl := cutToSpectralFlatKeepRegion_cost p.1
  dsimp only [dualFlatPrepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set x := p.1
  set caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
  change (((((((dcComputeCapsKeepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr).plan.cost x + 1) +
    cutToSpectralFlatKeepRegion.plan.cost x) + 1) +
    (3 * caps.1.2.1 + 4)) + 1) + (3 * caps.2.2.2 + 4)) + 1 ≤ _
  omega

/-- Reusable pure flat spectral-cut pipeline on `DirectedCutFlat × List ℕ → Output`. -/
def dualFlatRunFn (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (solveRun : DirectedSpectralFlat × List ℕ → Output)
    (roundRun : RoundCoreFlat × List ℕ → Output)
    (p : DirectedCutFlat × List ℕ) : Output :=
  let prep := dualFlatPrepFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr p
  let ySolve := solveRun prep.1
  dvVerifyAndRoundFn roundRun (ySolve, prep.2)

/-- Compiled `VerifiedRegion` for `dualFlatRunFn`. -/
noncomputable def dualFlatPipelineRegion (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    {solveRun : DirectedSpectralFlat × List ℕ → Output} (solveReg : VerifiedRegion solveRun)
    {roundRun : RoundCoreFlat × List ℕ → Output} (roundReg : VerifiedRegion roundRun) :
    VerifiedRegion (dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveRun roundRun) :=
  ((dualFlatPrepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr)
    |>.thenDo (solveReg.first (DirectedCutFlat × DcCaps × List ℕ))
    |>.thenDo (dvVerifyAndRoundRegion roundReg))
    |>.congr (fun _ => rfl)

private theorem dualFlatPipelineRegion_cost_eq (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    {solveRun : DirectedSpectralFlat × List ℕ → Output} (solveReg : VerifiedRegion solveRun)
    {roundRun : RoundCoreFlat × List ℕ → Output} (roundReg : VerifiedRegion roundRun)
    (p : DirectedCutFlat × List ℕ) :
    let prep := dualFlatPrepFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr p
    let ySolve := solveRun prep.1
    (dualFlatPipelineRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveReg roundReg).plan.cost p =
      (dualFlatPrepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr).plan.cost p +
      solveReg.plan.cost prep.1 +
      (dvVerifyAndRoundRegion roundReg).plan.cost (ySolve, prep.2) := by
  dsimp only [dualFlatPipelineRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost]

/-! ## Section 3: Verifier Soundness/Completeness, Cost & Risk Bounds, and `tDualCostSpectralCut_of_dualRound` -/

/-- Build the `RoundCoreData` assembled by `dvVerifyAndRoundFn` from `(d, ySolve)`. -/
def dvBuildRoundCore (d : DirectedCutData) (ySolve : Output) : RoundCoreData :=
  let k := Output.embedDim ySolve
  { d := d
    k := k
    embedDen := ySolve.2.1
    kapNum := if d.kappaNum = 0 then 512 * d.piTotal else 512 * d.kappaNum
    kapDen := if d.kappaNum = 0 then 1 else d.kappaDen
    deltaNum := d.delta
    deltaDen := d.U
    embedPos := fun v j => (ySolve.2.2.2.getD (v.val * k + j.val) (0, 0)).1
    embedNeg := fun v j => (ySolve.2.2.2.getD (v.val * k + j.val) (0, 0)).2 }

theorem dvBuildRoundCore_kappaReal (d : DirectedCutData) (ySolve : Output) :
    (dvBuildRoundCore d ySolve).kappaReal = 512 * d.effKappa := by
  unfold RoundCoreData.kappaReal dvBuildRoundCore DirectedCutData.effKappa DirectedCutData.κ
  dsimp only
  split_ifs with h0
  · push_cast; ring
  · push_cast; ring

theorem dvBuildRoundCore_deltaReal (d : DirectedCutData) (ySolve : Output) :
    (dvBuildRoundCore d ySolve).deltaReal = d.δ := rfl

theorem dvBuildRoundCore_toEmbedding (d : DirectedCutData) (ySolve : Output) :
    (dvBuildRoundCore d ySolve).toEmbedding =
      Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve := by
  funext v j; rfl

private theorem dvPiTot_eq (d : DirectedCutData) :
    (List.range d.n).foldl (fun acc v => acc + (List.ofFn d.piNum).getD v 0) 0 = d.piTotal := by
  rw [dvFoldl_range_sum_eq]
  unfold DirectedCutData.piTotal
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]

private theorem dv_extract_ePos_eq (d : DirectedCutData) (ySolve : Output)
    (hk : 1 ≤ Output.embedDim ySolve) :
    (List.range (d.n * Output.embedDim ySolve)).map (fun i => (ySolve.2.2.2.getD i (0, 0)).1) =
      (dvBuildRoundCore d ySolve).embedPosFlat := by
  set k := Output.embedDim ySolve
  apply List.ext_getElem (by simp [RoundCoreData.embedPosFlat, dvBuildRoundCore, k])
  intro idx hi1 _
  have hi : idx < d.n * k := by simpa using hi1
  simp only [List.getElem_map, List.getElem_range, RoundCoreData.embedPosFlat,
    List.getElem_ofFn, dvBuildRoundCore]
  have hdiv_lt : idx / k < d.n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hmod_lt : idx % k < k := Nat.mod_lt _ hk
  rw [dif_pos ⟨hdiv_lt, hmod_lt⟩]
  have hdiv : idx / k * k + idx % k = idx := by
    have := Nat.div_add_mod idx k; rw [mul_comm]; exact this
  change (ySolve.2.2.2.getD idx (0, 0)).1 = (ySolve.2.2.2.getD (idx / k * k + idx % k) (0, 0)).1
  rw [hdiv]

private theorem dv_extract_eNeg_eq (d : DirectedCutData) (ySolve : Output)
    (hk : 1 ≤ Output.embedDim ySolve) :
    (List.range (d.n * Output.embedDim ySolve)).map (fun i => (ySolve.2.2.2.getD i (0, 0)).2) =
      (dvBuildRoundCore d ySolve).embedNegFlat := by
  set k := Output.embedDim ySolve
  apply List.ext_getElem (by simp [RoundCoreData.embedNegFlat, dvBuildRoundCore, k])
  intro idx hi1 _
  have hi : idx < d.n * k := by simpa using hi1
  simp only [List.getElem_map, List.getElem_range, RoundCoreData.embedNegFlat,
    List.getElem_ofFn, dvBuildRoundCore]
  have hdiv_lt : idx / k < d.n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hmod_lt : idx % k < k := Nat.mod_lt _ hk
  rw [dif_pos ⟨hdiv_lt, hmod_lt⟩]
  have hdiv : idx / k * k + idx % k = idx := by
    have := Nat.div_add_mod idx k; rw [mul_comm]; exact this
  change (ySolve.2.2.2.getD idx (0, 0)).2 = (ySolve.2.2.2.getD (idx / k * k + idx % k) (0, 0)).2
  rw [hdiv]

private theorem dvList_mem_le_inputMetric_pair {xs : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ xs) :
    p.1 ≤ inputMetric xs ∧ p.2 ≤ inputMetric xs := by
  rw [inputMetric_le_of_measure]
  change p.1 ≤ max (RawMetricPlan.listStats xs).1 (RawMetricPlan.listStats xs).2 ∧
    p.2 ≤ max (RawMetricPlan.listStats xs).1 (RawMetricPlan.listStats xs).2
  have haux : ∀ (ys : List (ℕ × ℕ)) (z : ℕ × ℕ),
      z.2 ≤ (ys.foldl (fun z (q : ℕ × ℕ) => RawMetricPlan.merge z (2, max q.1 q.2)) z).2 ∧
      ∀ q ∈ ys, max q.1 q.2 ≤
        (ys.foldl (fun z (q : ℕ × ℕ) => RawMetricPlan.merge z (2, max q.1 q.2)) z).2 := by
    intro ys
    induction ys with
    | nil => intro z; simp
    | cons a rest ih =>
      intro z
      simp only [List.foldl_cons]
      have hrec := ih (RawMetricPlan.merge z (2, max a.1 a.2))
      have hz : z.2 ≤ (RawMetricPlan.merge z (2, max a.1 a.2)).2 := by
        simp only [RawMetricPlan.merge]; exact le_max_left _ _
      have ha : max a.1 a.2 ≤ (RawMetricPlan.merge z (2, max a.1 a.2)).2 := by
        simp only [RawMetricPlan.merge]; exact le_max_right _ _
      refine ⟨hz.trans hrec.1, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hrest
      · exact ha.trans hrec.1
      · exact hrec.2 q hrest
  have hm := (haux xs (1, xs.length)).2 p hp
  have hle : max p.1 p.2 ≤
      max (RawMetricPlan.listStats xs).1 (RawMetricPlan.listStats xs).2 := by
    unfold RawMetricPlan.listStats RawMetricPlan.rowStats
    exact hm.trans (le_max_right _ _)
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

private theorem dvOutput_mem_le_inputMetric (y : Output) :
    y.2.1 ≤ inputMetric y ∧
    ∀ p ∈ y.2.2.2, p.1 ≤ inputMetric y ∧ p.2 ≤ inputMetric y := by
  rcases y with ⟨flag, den, l1, l2⟩
  refine ⟨?_, ?_⟩
  · have h1 := inputMetric_snd_le flag (den, l1, l2)
    have h2 := inputMetric_fst_le den (l1, l2)
    rw [inputMetric_nat] at h2
    exact (le_max_right 1 den).trans (h2.trans h1)
  · intro p hp
    have h1 := dvList_mem_le_inputMetric_pair hp
    have h2 := inputMetric_snd_le l1 l2
    have h3 := inputMetric_snd_le den (l1, l2)
    have h4 := inputMetric_snd_le flag (den, l1, l2)
    have hle := (h2.trans h3).trans h4
    exact ⟨h1.1.trans hle, h1.2.trans hle⟩

private theorem dvInputMetric_cutToSpectral_toFlat_le (d : DirectedCutData) (h : d.Valid) :
    inputMetric (DirectedSpectralData.toFlat (cutToSpectral d)) ≤ 25 * (cutToSpectral d).R ^ 2 := by
  set dS := cutToSpectral d
  have hS : dS.Valid := cutToSpectral_valid h
  have hR4 : 4 ≤ dS.R := by unfold DirectedSpectralData.R; omega
  have h1sq : 1 ≤ dS.R ^ 2 := Nat.one_le_pow 2 dS.R (by omega)
  have hnR : dS.n ≤ dS.R := by unfold DirectedSpectralData.R; omega
  have hmR : dS.m ≤ dS.R := by unfold DirectedSpectralData.R; omega
  have hUR : dS.U ≤ dS.R := by unfold DirectedSpectralData.R; omega
  have hR_le_sq : dS.R ≤ dS.R ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) dS.R
  have hU2_le : dS.U ^ 2 ≤ dS.R ^ 2 := Nat.pow_le_pow_left hUR 2
  have hmeta : inputMetric (DirectedSpectralData.toFlat dS).1 ≤ 10 * dS.R ^ 2 := by
    have hnat : ∀ a : ℕ, a ≤ dS.R ^ 2 → inputMetric a ≤ dS.R ^ 2 := fun a ha => by
      rw [inputMetric_nat]; exact max_le h1sq ha
    have h1 := hnat dS.n (hnR.trans hR_le_sq)
    have h2 := hnat dS.m (hmR.trans hR_le_sq)
    have h3 := hnat dS.U (hUR.trans hR_le_sq)
    have h4 := hnat dS.eps ((hS.eps_le.trans hUR).trans hR_le_sq)
    have h5 := hnat dS.delta ((hS.delta_le.trans hUR).trans hR_le_sq)
    have h6 := hnat dS.kappaNum (hS.kappaNum_le.trans hU2_le)
    have h7 := hnat dS.kappaDen ((hS.kappaDen_le.trans hUR).trans hR_le_sq)
    dsimp only [DirectedSpectralData.toFlat]
    have p1 := inputMetric_prod_le dS.n (dS.m, dS.U, dS.eps, dS.delta, dS.kappaNum, dS.kappaDen)
    have p2 := inputMetric_prod_le dS.m (dS.U, dS.eps, dS.delta, dS.kappaNum, dS.kappaDen)
    have p3 := inputMetric_prod_le dS.U (dS.eps, dS.delta, dS.kappaNum, dS.kappaDen)
    have p4 := inputMetric_prod_le dS.eps (dS.delta, dS.kappaNum, dS.kappaDen)
    have p5 := inputMetric_prod_le dS.delta (dS.kappaNum, dS.kappaDen)
    have p6 := inputMetric_prod_le dS.kappaNum dS.kappaDen
    omega
  have harr : inputMetric (DirectedSpectralData.toFlat dS).2 ≤ 15 * dS.R ^ 2 := by
    have hlen_m : dS.m + 1 ≤ 3 * dS.R ^ 2 := by omega
    have hlen_n : dS.n + 1 ≤ 3 * dS.R ^ 2 := by omega
    have htail : inputMetric (List.ofFn fun e : Fin dS.m => (dS.tail e).val) ≤ 3 * dS.R ^ 2 := by
      refine dvInputMetric_listNat_le _ _ (by simp; omega) fun a ha => ?_
      rw [List.mem_ofFn] at ha; rcases ha with ⟨e, rfl⟩
      have := (le_of_lt (dS.tail e).isLt).trans (hnR.trans hR_le_sq); omega
    have hhead : inputMetric (List.ofFn fun e : Fin dS.m => (dS.head e).val) ≤ 3 * dS.R ^ 2 := by
      refine dvInputMetric_listNat_le _ _ (by simp; omega) fun a ha => ?_
      rw [List.mem_ofFn] at ha; rcases ha with ⟨e, rfl⟩
      have := (le_of_lt (dS.head e).isLt).trans (hnR.trans hR_le_sq); omega
    have hcE : inputMetric (List.ofFn dS.cENum) ≤ 3 * dS.R ^ 2 := by
      refine dvInputMetric_listNat_le _ _ (by simp; omega) fun a ha => ?_
      rw [List.mem_ofFn] at ha; rcases ha with ⟨e, rfl⟩
      have := (hS.cE_le e).trans hU2_le; omega
    have hpi : inputMetric (List.ofFn dS.piNum) ≤ 3 * dS.R ^ 2 := by
      refine dvInputMetric_listNat_le _ _ (by simp; omega) fun a ha => ?_
      rw [List.mem_ofFn] at ha; rcases ha with ⟨v, rfl⟩
      have := (hS.pi_le v).trans hU2_le; omega
    have hcV : inputMetric (List.ofFn dS.cVNum) ≤ 3 * dS.R ^ 2 := by
      refine dvInputMetric_listNat_le _ _ (by simp; omega) fun a ha => ?_
      rw [List.mem_ofFn] at ha; rcases ha with ⟨v, rfl⟩
      have := (hS.cV_le v).trans hU2_le; omega
    dsimp only [DirectedSpectralData.toFlat]
    have p1 := inputMetric_prod_le (List.ofFn fun e : Fin dS.m => (dS.tail e).val)
      (List.ofFn fun e : Fin dS.m => (dS.head e).val, List.ofFn dS.cENum,
        List.ofFn dS.piNum, List.ofFn dS.cVNum)
    have p2 := inputMetric_prod_le (List.ofFn fun e : Fin dS.m => (dS.head e).val)
      (List.ofFn dS.cENum, List.ofFn dS.piNum, List.ofFn dS.cVNum)
    have p3 := inputMetric_prod_le (List.ofFn dS.cENum) (List.ofFn dS.piNum, List.ofFn dS.cVNum)
    have p4 := inputMetric_prod_le (List.ofFn dS.piNum) (List.ofFn dS.cVNum)
    omega
  have hp := inputMetric_prod_le (DirectedSpectralData.toFlat dS).1 (DirectedSpectralData.toFlat dS).2
  change inputMetric ((DirectedSpectralData.toFlat dS).1, (DirectedSpectralData.toFlat dS).2) ≤ _
  omega

private theorem dv_vSq_totSq_real (d : DirectedCutData) (h : d.Valid) (ySolve : Output)
    (hden_pos : 1 ≤ ySolve.2.1) :
    let k := Output.embedDim ySolve
    let I := dvBuildRoundCore d ySolve
    let ePos := (List.range (d.n * k)).map fun i => (ySolve.2.2.2.getD i (0, 0)).1
    let eNeg := (List.range (d.n * k)).map fun i => (ySolve.2.2.2.getD i (0, 0)).2
    let vSqList := (List.range d.n).map fun v =>
      (List.range k).foldl (fun acc j =>
        let diff := dvAbsDiff (ePos.getD (v * k + j) 0) (eNeg.getD (v * k + j) 0)
        acc + diff * diff) 0
    let totSq := (List.range d.n).foldl (dvTotSqStep (d.n, List.ofFn d.piNum, vSqList)) 0
    (∀ v : Fin d.n, (vSqList.getD v.val 0 : ℝ) = (I.embedDen : ℝ) ^ 2 * vecNormSq (I.toEmbedding v)) ∧
    (totSq : ℝ) = (d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 * normSq (d.toMeasure h) I.toEmbedding := by
  intro k I ePos eNeg vSqList totSq
  have hePos_get : ∀ v : Fin d.n, ∀ j : Fin k,
      ePos.getD (v.val * k + j.val) 0 = I.embedPos v j := by
    intro v j
    have hidx : v.val * k + j.val < d.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ d.n * k := Nat.mul_le_mul_right k v.isLt
    dsimp only [ePos, I, dvBuildRoundCore]
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
  have heNeg_get : ∀ v : Fin d.n, ∀ j : Fin k,
      eNeg.getD (v.val * k + j.val) 0 = I.embedNeg v j := by
    intro v j
    have hidx : v.val * k + j.val < d.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ d.n * k := Nat.mul_le_mul_right k v.isLt
    dsimp only [eNeg, I, dvBuildRoundCore]
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
  have hpi_get : ∀ v : Fin d.n, (List.ofFn d.piNum).getD v.val 0 = d.piNum v := fun v => by
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]
  have hvSq_get : ∀ v : Fin d.n,
      vSqList.getD v.val 0 = ∑ j : Fin k, (dvAbsDiff (I.embedPos v j) (I.embedNeg v j)) ^ 2 := by
    intro v
    dsimp only [vSqList]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    rw [dvFoldl_range_sum_eq]
    refine Finset.sum_congr rfl fun j _ => by rw [hePos_get v j, heNeg_get v j]; ring
  have hden_ne : (I.embedDen : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hden_pos
  have hvSq_real : ∀ v : Fin d.n,
      (vSqList.getD v.val 0 : ℝ) = (I.embedDen : ℝ) ^ 2 * vecNormSq (I.toEmbedding v) := by
    intro v
    rw [hvSq_get v]
    unfold vecNormSq RoundCoreData.toEmbedding
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dvAbsDiff_sq_real, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hden_ne)]
  have htotSq_eq : totSq = ∑ v : Fin d.n, d.piNum v * vSqList.getD v.val 0 := by
    have hstep : dvTotSqStep (d.n, List.ofFn d.piNum, vSqList) =
        fun acc v => acc + (List.ofFn d.piNum).getD v 0 * vSqList.getD v 0 := rfl
    dsimp only [totSq]
    rw [hstep, dvFoldl_range_sum_eq]
    exact Finset.sum_congr rfl fun v _ => by rw [hpi_get v]
  have hpiT_ne : (d.piTotal : ℝ) ≠ 0 := by
    have := (h.toSpectralData_valid h.U_pos le_rfl).piTotal_pos
    exact_mod_cast Nat.ne_of_gt this
  have htotSq_real : (totSq : ℝ) =
      (d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 * normSq (d.toMeasure h) I.toEmbedding := by
    rw [htotSq_eq]
    unfold normSq
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    change (d.piNum v : ℝ) * (vSqList.getD v.val 0 : ℝ) =
      (d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 *
        (((d.piNum v : ℝ) / (d.piTotal : ℝ)) * vecNormSq (I.toEmbedding v))
    rw [hvSq_real v]
    have hmul : (d.piTotal : ℝ) * ((d.piNum v : ℝ) / (d.piTotal : ℝ)) = (d.piNum v : ℝ) :=
      mul_div_cancel₀ _ hpiT_ne
    calc (d.piNum v : ℝ) * ((I.embedDen : ℝ) ^ 2 * vecNormSq (I.toEmbedding v))
        = ((d.piTotal : ℝ) * ((d.piNum v : ℝ) / (d.piTotal : ℝ))) *
            ((I.embedDen : ℝ) ^ 2 * vecNormSq (I.toEmbedding v)) := by rw [hmul]
      _ = (d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 *
            (((d.piNum v : ℝ) / (d.piTotal : ℝ)) * vecNormSq (I.toEmbedding v)) := by ring
  exact ⟨hvSq_real, htotSq_real⟩

private theorem dv_verifier_sound (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (d : DirectedCutData) (h : d.Valid) (ySolve : Output) (xs2 : List ℕ) :
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
    let z : DvVerifyIn := (ySolve, (DirectedCutData.toFlat d, caps, xs2))
    let k := (ySolve.2.2.1.getD 1 (0, 0)).1
    let s : DvPreState := ((ySolve.1, ySolve.2.1, ySolve.2.2.1.length, k, ySolve.2.2.2.length), z)
    let u := dvExtractAndMaxFn s
    let w := dvCheckAndAssembleFn u
    dvPreCheckPred s → u.1.1 ≤ caps.2.1 → w.1.1 = 1 → w.1.2 = 1 →
      let I := dvBuildRoundCore d ySolve
      I.Valid ∧ I.toFlat = w.2.1 ∧ I.k ≤ caps.1.2.2 ∧ I.R ≤ caps.2.2.1 := by
  intro caps z k s u w hpre hemax hcent hbal
  set I := dvBuildRoundCore d ySolve
  have hn1 : 1 ≤ d.n := by have := h.n_ge_two; omega
  have hden_pos : 1 ≤ ySolve.2.1 := hpre.2.1
  have hden_le : ySolve.2.1 ≤ caps.2.1 := hpre.2.2.1
  have hk_pos : 1 ≤ k := hpre.2.2.2.2.1
  have hk_le : k ≤ caps.1.2.2 := hpre.2.2.2.2.2.1
  have hpiTot_eq : caps.1.1 = d.piTotal := dvPiTot_eq d
  set ePos := (List.range (d.n * k)).map fun i => (ySolve.2.2.2.getD i (0, 0)).1
  set eNeg := (List.range (d.n * k)).map fun i => (ySolve.2.2.2.getD i (0, 0)).2
  have heMax_all : ∀ idx < d.n * k, ePos.getD idx 0 ≤ caps.2.1 ∧ eNeg.getD idx 0 ≤ caps.2.1 := by
    have hfold : (List.range (d.n * k)).foldl
        (fun acc i => max acc (max (ePos.getD i 0) (eNeg.getD i 0))) 0 ≤ caps.2.1 := hemax
    rw [dvFoldl_range_max_le] at hfold
    intro idx hidx
    exact max_le_iff.mp (hfold idx hidx)
  have hePos_get : ∀ v : Fin d.n, ∀ j : Fin k,
      ePos.getD (v.val * k + j.val) 0 = I.embedPos v j := by
    intro v j
    have hidx : v.val * k + j.val < d.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ d.n * k := Nat.mul_le_mul_right k v.isLt
    dsimp only [ePos, I, dvBuildRoundCore]
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]; rfl
  have heNeg_get : ∀ v : Fin d.n, ∀ j : Fin k,
      eNeg.getD (v.val * k + j.val) 0 = I.embedNeg v j := by
    intro v j
    have hidx : v.val * k + j.val < d.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ d.n * k := Nat.mul_le_mul_right k v.isLt
    dsimp only [eNeg, I, dvBuildRoundCore]
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]; rfl
  have hpi_get : ∀ v : Fin d.n, (List.ofFn d.piNum).getD v.val 0 = d.piNum v := fun v => by
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]
  have hcent_loop := dvCentLoop_eq d.n k caps.1.1 caps.2.1 hn1 hk_pos
    (List.ofFn d.piNum) ePos eNeg (by rw [hpiTot_eq]; exact dvPiTot_eq d) heMax_all
  have hvsq_loop := dvVSqLoop_eq d.n k caps.2.1 hk_pos ePos eNeg heMax_all
  have hcent_nat : ∀ j : Fin k,
      ∑ v : Fin d.n, d.piNum v * I.embedPos v j = ∑ v : Fin d.n, d.piNum v * I.embedNeg v j := by
    have hall := hcent_loop.2.2.2.mp hcent
    intro j
    have hj := hall j.val j.isLt
    rw [dvFoldl_range_sum_eq, dvFoldl_range_sum_eq] at hj
    refine (Finset.sum_congr rfl fun v _ => ?_).symm.trans (hj.trans (Finset.sum_congr rfl fun v _ => ?_))
    · rw [hpi_get v, hePos_get v j]
    · rw [hpi_get v, heNeg_get v j]
  have hcent_int : ∀ j : Fin I.k,
      ∑ v : Fin d.n, (d.piNum v : ℤ) * ((I.embedPos v j : ℤ) - (I.embedNeg v j : ℤ)) = 0 := by
    intro j
    have heqZ : (∑ v : Fin d.n, (d.piNum v : ℤ) * (I.embedPos v j : ℤ)) =
        ∑ v : Fin d.n, (d.piNum v : ℤ) * (I.embedNeg v j : ℤ) := by exact_mod_cast hcent_nat j
    calc ∑ v : Fin d.n, (d.piNum v : ℤ) * ((I.embedPos v j : ℤ) - (I.embedNeg v j : ℤ))
        = (∑ v : Fin d.n, (d.piNum v : ℤ) * (I.embedPos v j : ℤ)) -
          (∑ v : Fin d.n, (d.piNum v : ℤ) * (I.embedNeg v j : ℤ)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun v _ => by ring
      _ = 0 := sub_eq_zero.mpr heqZ
  set vSqList := (List.range d.n).map fun v =>
    (List.range k).foldl (fun acc j =>
      let diff := dvAbsDiff (ePos.getD (v * k + j) 0) (eNeg.getD (v * k + j) 0)
      acc + diff * diff) 0
  set totSq := (List.range d.n).foldl (dvTotSqStep (d.n, List.ofFn d.piNum, vSqList)) 0
  have hvSq_real : ∀ v : Fin d.n,
      (vSqList.getD v.val 0 : ℝ) = (I.embedDen : ℝ) ^ 2 * vecNormSq (I.toEmbedding v) :=
    (dv_vSq_totSq_real d h ySolve hden_pos).1
  have htotSq_real : (totSq : ℝ) =
      (d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 * normSq (d.toMeasure h) I.toEmbedding :=
    (dv_vSq_totSq_real d h ySolve hden_pos).2
  have hbal_eq : (List.range d.n).foldl
      (dvBalCheckStep ((d.n, I.kapDen * d.piTotal, I.kapNum * totSq), vSqList))
      (if 1 ≤ totSq then 1 else 0) = 1 := by
    have hres_eq : w.1.2 = (List.range d.n).foldl
        (dvBalCheckStep ((d.n, I.kapDen * d.piTotal, I.kapNum * totSq), vSqList))
        (if 1 ≤ totSq then 1 else 0) := by
      dsimp only [w, dvCheckAndAssembleFn, u, dvExtractAndMaxFn, s, z, DirectedCutData.toFlat]
      rw [hcent_loop.1, hcent_loop.2.1, hcent_loop.2.2.1, hvsq_loop.2.2, hpiTot_eq]; rfl
    rwa [← hres_eq]
  have hbal_iff := (dvBalCheckFold_eq d.n (I.kapDen * d.piTotal) (I.kapNum * totSq) vSqList
    (if 1 ≤ totSq then 1 else 0) (by split_ifs <;> simp)).mp hbal_eq
  have htot_pos : 1 ≤ totSq := by
    by_contra h0
    have : (if 1 ≤ totSq then (1 : ℕ) else 0) = 0 := if_neg h0
    rw [this] at hbal_iff; omega
  have hpiT_pos : (0 : ℝ) < (d.piTotal : ℝ) := by exact_mod_cast h.piTotal_pos
  have hden_rpos : (0 : ℝ) < (I.embedDen : ℝ) := by exact_mod_cast hden_pos
  have hnorm_pos : 0 < normSq (d.toMeasure h) I.toEmbedding := by
    have h1 : (0 : ℝ) < (totSq : ℝ) := by exact_mod_cast htot_pos
    rw [htotSq_real] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  have hkapDen_pos : 1 ≤ I.kapDen := by
    dsimp only [I, dvBuildRoundCore]; split_ifs; exact le_rfl; exact h.kappaDen_pos
  have hkapDen_le : I.kapDen ≤ I.kapNum := by
    dsimp only [I, dvBuildRoundCore]
    split_ifs with h0
    · have := h.piTotal_pos; omega
    · have := h.kappa_ge_one h0; omega
  have hbal_real : ∀ v : Fin d.n,
      vecNormSq (I.toEmbedding v) / normSq (d.toMeasure h) I.toEmbedding ≤ I.kappaReal := by
    intro v
    have hR : ((I.kapDen * d.piTotal * vSqList.getD v.val 0 : ℕ) : ℝ) ≤
        ((I.kapNum * totSq : ℕ) : ℝ) := by exact_mod_cast hbal_iff.2 v.val v.isLt
    push_cast at hR
    rw [hvSq_real v, htotSq_real] at hR
    unfold RoundCoreData.kappaReal
    have hkd_pos : (0 : ℝ) < (I.kapDen : ℝ) := by exact_mod_cast hkapDen_pos
    rw [div_le_div_iff₀ hnorm_pos hkd_pos]
    have hfac : (0 : ℝ) < (d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 := by positivity
    have hR' : ((d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2) *
        (vecNormSq (I.toEmbedding v) * (I.kapDen : ℝ)) ≤
        ((d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2) *
        ((I.kapNum : ℝ) * normSq (d.toMeasure h) I.toEmbedding) := by
      have hL : ((d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2) *
          (vecNormSq (I.toEmbedding v) * (I.kapDen : ℝ)) =
          (I.kapDen : ℝ) * (d.piTotal : ℝ) * ((I.embedDen : ℝ) ^ 2 * vecNormSq (I.toEmbedding v)) := by
        ring
      have hRr : ((d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2) *
          ((I.kapNum : ℝ) * normSq (d.toMeasure h) I.toEmbedding) =
          (I.kapNum : ℝ) * ((d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 *
            normSq (d.toMeasure h) I.toEmbedding) := by ring
      rw [hL, hRr]; exact hR
    exact le_of_mul_le_mul_left hR' hfac
  have hValid : I.Valid :=
    { d_valid := h, k_pos := hk_pos, embedDen_pos := hden_pos, kapDen_pos := hkapDen_pos,
      kapDen_le_kapNum := hkapDen_le, deltaNum_pos := h.delta_pos, deltaDen_pos := h.U_pos,
      centred_int := hcent_int, nonzero := hnorm_pos, balanced := hbal_real }
  have htoFlat : I.toFlat = w.2.1 := by
    have heP : ePos = I.embedPosFlat := dv_extract_ePos_eq d ySolve hk_pos
    have heN : eNeg = I.embedNegFlat := dv_extract_eNeg_eq d ySolve hk_pos
    dsimp only [w, dvCheckAndAssembleFn, u, dvExtractAndMaxFn, s, z, DirectedCutData.toFlat]
    rw [hcent_loop.1, hcent_loop.2.1, hcent_loop.2.2.1, hvsq_loop.1, hvsq_loop.2.1, hpiTot_eq,
      heP, heN]; rfl
  have hembMax_le : I.embedMax ≤ caps.2.1 := by
    unfold RoundCoreData.embedMax
    refine Finset.sup_le fun v _ => Finset.sup_le fun j _ => ?_
    have hjlt : j.val < k := j.isLt
    have hidx : v.val * k + j.val < d.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ d.n * k := Nat.mul_le_mul_right k v.isLt
    have h1 := heMax_all (v.val * k + j.val) hidx
    rw [hePos_get v ⟨j.val, hjlt⟩, heNeg_get v ⟨j.val, hjlt⟩] at h1
    exact max_le h1.1 h1.2
  have hR_le : I.R ≤ caps.2.2.1 := by
    unfold RoundCoreData.R
    have hkn : I.kapNum ≤ 512 * d.piTotal + 512 * d.kappaNum := by
      dsimp only [I, dvBuildRoundCore]; split_ifs <;> omega
    have hkd : I.kapDen ≤ d.kappaDen + 1 := by
      dsimp only [I, dvBuildRoundCore]; split_ifs <;> omega
    change 128 + d.R + 2 * k + ySolve.2.1 + I.kapNum + I.kapDen + d.delta + d.U + I.embedMax ≤
      128 + d.R + 2 * caps.1.2.2 + 2 * caps.2.1 + 512 * caps.1.1 +
        512 * d.kappaNum + d.kappaDen + d.delta + d.U + 1
    rw [hpiTot_eq]; omega
  exact ⟨hValid, htoFlat, hk_le, hR_le⟩

private theorem dv_verifier_complete (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (d : DirectedCutData) (h : d.Valid) (ySolve : Output) (xs2 : List ℕ)
    (hflag : ySolve.1 = 1)
    (hacc : SpectralSolveInput.accepts ⟨cutToSpectral d, cutToSpectral_valid h⟩ ySolve)
    (hmet : inputMetric ySolve ≤
      (dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)).2.1)
    (hdim : Output.embedDim ySolve ≤
      (dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)).1.2.2) :
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
    let z : DvVerifyIn := (ySolve, (DirectedCutData.toFlat d, caps, xs2))
    let k := (ySolve.2.2.1.getD 1 (0, 0)).1
    let s : DvPreState := ((ySolve.1, ySolve.2.1, ySolve.2.2.1.length, k, ySolve.2.2.2.length), z)
    let u := dvExtractAndMaxFn s
    let w := dvCheckAndAssembleFn u
    dvPreCheckPred s ∧ u.1.1 ≤ caps.2.1 ∧ w.1.1 = 1 ∧ w.1.2 = 1 := by
  intro caps z k s u w
  obtain ⟨hden_pos, hlen1, hk_pos, hlen2, hcent, hnorm_pos, hbal, _, _⟩ := hacc
  have hom := dvOutput_mem_le_inputMetric ySolve
  have hpre : dvPreCheckPred s :=
    ⟨hflag, hden_pos, hom.1.trans hmet, hlen1, hk_pos, hdim, hlen2⟩
  set ePos := (List.range (d.n * k)).map fun i => (ySolve.2.2.2.getD i (0, 0)).1
  set eNeg := (List.range (d.n * k)).map fun i => (ySolve.2.2.2.getD i (0, 0)).2
  have heMax_all : ∀ idx < d.n * k, ePos.getD idx 0 ≤ caps.2.1 ∧ eNeg.getD idx 0 ≤ caps.2.1 := by
    intro idx hidx
    have hlt2 : idx < ySolve.2.2.2.length := by rw [hlen2]; exact hidx
    have hm := hom.2 _ (List.getElem_mem hlt2)
    have hp : ePos.getD idx 0 = (ySolve.2.2.2[idx]).1 := by
      dsimp only [ePos]
      rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ hlt2]
    have hq : eNeg.getD idx 0 = (ySolve.2.2.2[idx]).2 := by
      dsimp only [eNeg]
      rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ hlt2]
    rw [hp, hq]; exact ⟨hm.1.trans hmet, hm.2.trans hmet⟩
  have hemax : u.1.1 ≤ caps.2.1 := by
    dsimp only [u, dvExtractAndMaxFn, s, z, DirectedCutData.toFlat]
    rw [dvFoldl_range_max_le]
    intro idx hidx
    have h1 := heMax_all idx hidx
    exact max_le h1.1 h1.2
  have hn1 : 1 ≤ d.n := by have := h.n_ge_two; omega
  have hpiTot_eq : caps.1.1 = d.piTotal := dvPiTot_eq d
  have hpi_get : ∀ v : Fin d.n, (List.ofFn d.piNum).getD v.val 0 = d.piNum v := fun v => by
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]
  set I := dvBuildRoundCore d ySolve
  have hePos_get : ∀ v : Fin d.n, ∀ j : Fin k,
      ePos.getD (v.val * k + j.val) 0 = I.embedPos v j := by
    intro v j
    have hidx : v.val * k + j.val < d.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ d.n * k := Nat.mul_le_mul_right k v.isLt
    dsimp only [ePos, I, dvBuildRoundCore]
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]; rfl
  have heNeg_get : ∀ v : Fin d.n, ∀ j : Fin k,
      eNeg.getD (v.val * k + j.val) 0 = I.embedNeg v j := by
    intro v j
    have hidx : v.val * k + j.val < d.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ d.n * k := Nat.mul_le_mul_right k v.isLt
    dsimp only [eNeg, I, dvBuildRoundCore]
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]; rfl
  have hcent_loop := dvCentLoop_eq d.n k caps.1.1 caps.2.1 hn1 hk_pos
    (List.ofFn d.piNum) ePos eNeg (by rw [hpiTot_eq]; exact dvPiTot_eq d) heMax_all
  have hvsq_loop := dvVSqLoop_eq d.n k caps.2.1 hk_pos ePos eNeg heMax_all
  have hpiT_pos : (0 : ℝ) < (d.piTotal : ℝ) := by exact_mod_cast h.piTotal_pos
  have hden_rpos : (0 : ℝ) < (ySolve.2.1 : ℝ) := by exact_mod_cast hden_pos
  have hcent_ok : w.1.1 = 1 := by
    change (Countdown.run dvCentFlag dvCentStep (d.n * k)
      ((d.n * k, 0, 0, 0, 0, 1, d.n, k, caps.1.1 * caps.2.1 + 2),
        (List.ofFn d.piNum, ePos, eNeg))).1.2.2.2.2.2.1 = 1
    rw [hcent_loop.2.2.2]
    intro j hj
    rw [dvFoldl_range_sum_eq, dvFoldl_range_sum_eq]
    have hcj : ∑ v : Fin d.n, (d.toMeasure h) v * I.toEmbedding v ⟨j, hj⟩ = 0 := by
      have h0 : ∑ v : Fin d.n, (d.toMeasure h) v *
          Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve v ⟨j, hj⟩ = 0 :=
        hcent ⟨j, hj⟩
      dsimp only [I]; rw [dvBuildRoundCore_toEmbedding]; exact h0
    have hsub : (∑ v : Fin d.n, (d.piNum v : ℝ) * (I.embedPos v ⟨j, hj⟩ : ℝ)) -
        (∑ v : Fin d.n, (d.piNum v : ℝ) * (I.embedNeg v ⟨j, hj⟩ : ℝ)) = 0 := by
      have hmul : ((d.piTotal : ℝ) * (ySolve.2.1 : ℝ)) *
          (∑ v : Fin d.n, (d.toMeasure h) v * I.toEmbedding v ⟨j, hj⟩) = 0 := by
        rw [hcj, mul_zero]
      rw [Finset.mul_sum] at hmul
      have hrew : ∑ v : Fin d.n, ((d.piTotal : ℝ) * (ySolve.2.1 : ℝ)) *
            ((d.toMeasure h) v * I.toEmbedding v ⟨j, hj⟩) =
          (∑ v : Fin d.n, (d.piNum v : ℝ) * (I.embedPos v ⟨j, hj⟩ : ℝ)) -
          (∑ v : Fin d.n, (d.piNum v : ℝ) * (I.embedNeg v ⟨j, hj⟩ : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        change ((d.piTotal : ℝ) * (ySolve.2.1 : ℝ)) *
          (((d.piNum v : ℝ) / (d.piTotal : ℝ)) *
            (((I.embedPos v ⟨j, hj⟩ : ℝ) - (I.embedNeg v ⟨j, hj⟩ : ℝ)) / (ySolve.2.1 : ℝ))) = _
        have h1 : (d.piTotal : ℝ) * ((d.piNum v : ℝ) / (d.piTotal : ℝ)) = (d.piNum v : ℝ) :=
          mul_div_cancel₀ _ (ne_of_gt hpiT_pos)
        have h2 : (ySolve.2.1 : ℝ) *
            (((I.embedPos v ⟨j, hj⟩ : ℝ) - (I.embedNeg v ⟨j, hj⟩ : ℝ)) / (ySolve.2.1 : ℝ)) =
            (I.embedPos v ⟨j, hj⟩ : ℝ) - (I.embedNeg v ⟨j, hj⟩ : ℝ) :=
          mul_div_cancel₀ _ (ne_of_gt hden_rpos)
        calc ((d.piTotal : ℝ) * (ySolve.2.1 : ℝ)) *
              (((d.piNum v : ℝ) / (d.piTotal : ℝ)) *
                (((I.embedPos v ⟨j, hj⟩ : ℝ) - (I.embedNeg v ⟨j, hj⟩ : ℝ)) / (ySolve.2.1 : ℝ)))
            = ((d.piTotal : ℝ) * ((d.piNum v : ℝ) / (d.piTotal : ℝ))) *
              ((ySolve.2.1 : ℝ) *
                (((I.embedPos v ⟨j, hj⟩ : ℝ) - (I.embedNeg v ⟨j, hj⟩ : ℝ)) / (ySolve.2.1 : ℝ))) := by
              ring
          _ = (d.piNum v : ℝ) * ((I.embedPos v ⟨j, hj⟩ : ℝ) - (I.embedNeg v ⟨j, hj⟩ : ℝ)) := by
              rw [h1, h2]
          _ = (d.piNum v : ℝ) * (I.embedPos v ⟨j, hj⟩ : ℝ) -
              (d.piNum v : ℝ) * (I.embedNeg v ⟨j, hj⟩ : ℝ) := by ring
      rwa [hrew] at hmul
    have heqR : ((∑ v : Fin d.n, d.piNum v * I.embedPos v ⟨j, hj⟩ : ℕ) : ℝ) =
        ((∑ v : Fin d.n, d.piNum v * I.embedNeg v ⟨j, hj⟩ : ℕ) : ℝ) := by
      push_cast; exact sub_eq_zero.mp hsub
    have heqN : ∑ v : Fin d.n, d.piNum v * I.embedPos v ⟨j, hj⟩ =
        ∑ v : Fin d.n, d.piNum v * I.embedNeg v ⟨j, hj⟩ := Nat.cast_injective heqR
    refine (Finset.sum_congr rfl fun v _ => ?_).trans
      (heqN.trans (Finset.sum_congr rfl fun v _ => ?_))
    · rw [hpi_get v]; exact congrArg (d.piNum v * ·) (hePos_get v ⟨j, hj⟩)
    · rw [hpi_get v]; exact congrArg (d.piNum v * ·) (heNeg_get v ⟨j, hj⟩).symm
  set vSqList := (List.range d.n).map fun v =>
    (List.range k).foldl (fun acc j =>
      let diff := dvAbsDiff (ePos.getD (v * k + j) 0) (eNeg.getD (v * k + j) 0)
      acc + diff * diff) 0
  set totSq := (List.range d.n).foldl (dvTotSqStep (d.n, List.ofFn d.piNum, vSqList)) 0
  have hvSq_real : ∀ v : Fin d.n,
      (vSqList.getD v.val 0 : ℝ) = (I.embedDen : ℝ) ^ 2 * vecNormSq (I.toEmbedding v) :=
    (dv_vSq_totSq_real d h ySolve hden_pos).1
  have htotSq_real : (totSq : ℝ) =
      (d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 * normSq (d.toMeasure h) I.toEmbedding :=
    (dv_vSq_totSq_real d h ySolve hden_pos).2
  have hnorm_pos' : 0 < normSq (d.toMeasure h) I.toEmbedding := by
    have h0 : 0 < normSq (d.toMeasure h)
        (Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve) := hnorm_pos
    dsimp only [I]; rwa [dvBuildRoundCore_toEmbedding]
  have htot_pos : 1 ≤ totSq := by
    have hR : (0 : ℝ) < (totSq : ℝ) := by rw [htotSq_real]; positivity
    have hN : 0 < totSq := by exact_mod_cast hR
    omega
  have hbal_ok : w.1.2 = 1 := by
    have hres_eq : w.1.2 = (List.range d.n).foldl
        (dvBalCheckStep ((d.n, I.kapDen * d.piTotal, I.kapNum * totSq), vSqList))
        (if 1 ≤ totSq then 1 else 0) := by
      dsimp only [w, dvCheckAndAssembleFn, u, dvExtractAndMaxFn, s, z, DirectedCutData.toFlat]
      rw [hcent_loop.1, hcent_loop.2.1, hcent_loop.2.2.1, hvsq_loop.2.2, hpiTot_eq]; rfl
    rw [hres_eq, dvBalCheckFold_eq d.n (I.kapDen * d.piTotal) (I.kapNum * totSq) vSqList
      (if 1 ≤ totSq then 1 else 0) (by split_ifs <;> simp)]
    refine ⟨if_pos htot_pos, fun v hv => ?_⟩
    have hv_bal := hbal.2 ⟨v, hv⟩
    rw [cutToSpectral_measure_eq h, cutToSpectral_eps_eq h, cutToSpectral_effKappa_eq] at hv_bal
    have hkap_eq : 8 * d.effKappa / ((1 / 2 : ℝ) / 32) = I.kappaReal := by
      rw [dvBuildRoundCore_kappaReal]; ring
    rw [hkap_eq] at hv_bal
    have hv_bal' : vecNormSq (normalizeEmbed (d.toMeasure h) I.toEmbedding ⟨v, hv⟩) ≤ I.kappaReal := by
      have h0 : vecNormSq (normalizeEmbed (d.toMeasure h)
          (Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve) ⟨v, hv⟩) ≤ I.kappaReal :=
        hv_bal
      dsimp only [I]; rwa [dvBuildRoundCore_toEmbedding]
    rw [vecNormSq_normalizeEmbed (d.toMeasure h) hnorm_pos' ⟨v, hv⟩] at hv_bal'
    have hkd_pos : (0 : ℝ) < (I.kapDen : ℝ) := by
      dsimp only [I, dvBuildRoundCore]; split_ifs
      · norm_num
      · exact_mod_cast h.kappaDen_pos
    unfold RoundCoreData.kappaReal at hv_bal'
    rw [div_le_div_iff₀ hnorm_pos' hkd_pos] at hv_bal'
    have hfac : (0 : ℝ) ≤ (d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 := by positivity
    have hR := mul_le_mul_of_nonneg_left hv_bal' hfac
    have hR' : ((I.kapDen * d.piTotal * vSqList.getD v 0 : ℕ) : ℝ) ≤
        ((I.kapNum * totSq : ℕ) : ℝ) := by
      push_cast
      rw [hvSq_real ⟨v, hv⟩, htotSq_real]
      calc (I.kapDen : ℝ) * (d.piTotal : ℝ) *
            ((I.embedDen : ℝ) ^ 2 * vecNormSq (I.toEmbedding ⟨v, hv⟩))
          = ((d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2) *
            (vecNormSq (I.toEmbedding ⟨v, hv⟩) * (I.kapDen : ℝ)) := by ring
        _ ≤ ((d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2) *
            ((I.kapNum : ℝ) * normSq (d.toMeasure h) I.toEmbedding) := hR
        _ = (I.kapNum : ℝ) * ((d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 *
            normSq (d.toMeasure h) I.toEmbedding) := by ring
    exact_mod_cast hR'
  exact ⟨hpre, hemax, hcent_ok, hbal_ok⟩

private theorem dv_caps_poly_bounds (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (x : DirectedCutInput) :
    let d := x.1
    let xS : SpectralSolveInput := ⟨cutToSpectral d, cutToSpectral_valid x.2⟩
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
    let C_M0 := 1100 + C_ts * 2187 * 16 ^ d_ts
    let d_M0 := 16 + d_ts
    let C_RM := 1500 + 2 * C_ks * 24 ^ d_ks + 2 * C_ms * C_M0 ^ d_ms
    let d_RM := max (max 3 d_ks) (d_M0 * d_ms)
    let C_logRM := C_RM.log2 + d_RM + 3
    d.R ≤ xS.1.R ∧
      Nat.clog 2 xS.1.R + 1 ≤ 8 * logScale x ∧
      caps.1.2.1 = C_ts * PublicInput.size xS * (logScale xS) ^ d_ts ∧
      caps.1.2.1 ≤ C_ts * 2187 * 8 ^ d_ts * (d.n + d.m + 1) * (logScale x) ^ d_ts ∧
      caps.1.2.2 = C_ks * (xS.1.U / xS.1.eps + 1) ^ d_ks * (logScale xS) ^ d_ks ∧
      caps.1.2.2 ≤ C_ks * 24 ^ d_ks * (logScale x) ^ d_ks ∧
      caps.2.2.1 ≤ C_RM * d.R ^ d_RM ∧
      Nat.clog 2 caps.2.2.1 + 1 ≤ C_logRM * logScale x ∧
      caps.2.2.2 ≤ C_tr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_tr *
        (d.n + d.m + 1) * (logScale x) ^ (d_ks + d_tr) := by
  intro d xS caps C_M0 d_M0 C_RM d_RM C_logRM
  have h := x.2
  have hR4 : 4 ≤ d.R := by unfold DirectedCutData.R; omega
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hs2 : 2 ≤ cutToSpectralScale d := cutToSpectralScale_ge_two h
  have hR_le_RS : d.R ≤ xS.1.R := by
    dsimp only [xS]; unfold DirectedCutData.R DirectedSpectralData.R cutToSpectral; dsimp only
    have hU_le : d.U ≤ d.U * cutToSpectralScale d := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hRS_le : xS.1.R ≤ 6 * d.R ^ 8 := cutToSpectral_R_le h
  have hlogRS : Nat.clog 2 xS.1.R + 1 ≤ 8 * logScale x := by
    have h6 : (6 : ℕ).log2 = 2 := by decide
    have hc := dvClog_le_poly xS.1.R hRS_le
    rw [h6] at hc
    have hcl2 : 2 ≤ Nat.clog 2 d.R := by
      by_contra hlt
      have h1 : Nat.clog 2 d.R ≤ 1 := by omega
      have h2 := (Nat.le_pow_clog (by decide) d.R).trans (Nat.pow_le_pow_right (by decide) h1)
      omega
    unfold logScale
    change Nat.clog 2 xS.1.R + 1 ≤ 8 * (Nat.clog 2 d.R + 1)
    omega
  have hRS_eq : 2 * (2 + d.n + d.m + d.U * (2 * ((d.m + 1) * d.n * (d.n + 2) *
      d.U * d.U * d.U * d.U))) = xS.1.R := by
    dsimp only [xS]; unfold DirectedSpectralData.R cutToSpectral cutToSpectralScale
      cutToSpectralHalfScale; ring
  have hdiv2 : xS.1.U / xS.1.eps = 2 := by
    dsimp only [xS]; unfold cutToSpectral cutToSpectralScale
    have hpos : 0 < d.U * cutToSpectralHalfScale d :=
      Nat.mul_pos h.U_pos (by unfold cutToSpectralScale at hs2; omega)
    rw [show d.U * (2 * cutToSpectralHalfScale d) = 2 * (d.U * cutToSpectralHalfScale d) by ring,
      Nat.mul_div_cancel _ hpos]
  have hL1_eq : caps.1.2.1 = C_ts * PublicInput.size xS * (logScale xS) ^ d_ts := by
    dsimp only [caps, dcComputeCaps, DirectedCutData.toFlat]
    rw [hRS_eq, cutToSpectral_size_eq h]
    change C_ts * 2187 * (d.n + d.m + 1) * (Nat.clog 2 xS.1.R + 1) ^ d_ts =
      C_ts * (2187 * (d.n + d.m + 1)) * (Nat.clog 2 xS.1.R + 1) ^ d_ts
    ring
  have hL1_le : caps.1.2.1 ≤ C_ts * 2187 * 8 ^ d_ts * (d.n + d.m + 1) * (logScale x) ^ d_ts := by
    rw [hL1_eq, cutToSpectral_size_eq h]
    have hpow : (logScale xS) ^ d_ts ≤ 8 ^ d_ts * (logScale x) ^ d_ts := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlogRS d_ts
    calc C_ts * (2187 * (d.n + d.m + 1)) * (logScale xS) ^ d_ts
        ≤ C_ts * (2187 * (d.n + d.m + 1)) * (8 ^ d_ts * (logScale x) ^ d_ts) :=
            Nat.mul_le_mul_left _ hpow
      _ = C_ts * 2187 * 8 ^ d_ts * (d.n + d.m + 1) * (logScale x) ^ d_ts := by ring
  have hkM_eq : caps.1.2.2 = C_ks * (xS.1.U / xS.1.eps + 1) ^ d_ks * (logScale xS) ^ d_ks := by
    dsimp only [caps, dcComputeCaps, DirectedCutData.toFlat]
    rw [hRS_eq, hdiv2]; rfl
  have hkM_le : caps.1.2.2 ≤ C_ks * 24 ^ d_ks * (logScale x) ^ d_ks := by
    rw [hkM_eq, hdiv2]
    have hpow : (logScale xS) ^ d_ks ≤ 8 ^ d_ks * (logScale x) ^ d_ks := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlogRS d_ks
    calc C_ks * 3 ^ d_ks * (logScale xS) ^ d_ks
        ≤ C_ks * 3 ^ d_ks * (8 ^ d_ks * (logScale x) ^ d_ks) := Nat.mul_le_mul_left _ hpow
      _ = C_ks * (3 * 8) ^ d_ks * (logScale x) ^ d_ks := by rw [Nat.mul_pow]; ring
      _ = C_ks * 24 ^ d_ks * (logScale x) ^ d_ks := by norm_num
  have hlogR : logScale x ≤ d.R := by
    unfold logScale
    have h1 : d.R ≤ 2 ^ (d.R - 1) := by
      have : ∀ t ≥ 4, t ≤ 2 ^ (t - 1) := by
        intro t ht; induction t, ht using Nat.le_induction with
        | base => decide
        | succ m hm ih =>
          have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
            ring
          rw [Nat.add_sub_cancel]
          omega
      exact this d.R hR4
    have hcl := Nat.clog_le_of_le_pow h1
    change Nat.clog 2 d.R + 1 ≤ d.R; omega
  have hlog_le_R : logScale x ≤ 2 * d.R := hlogR.trans (by omega)
  have hM0_le : 30 * xS.1.R * xS.1.R + caps.1.2.1 + 4 ≤ C_M0 * d.R ^ d_M0 := by
    have hRS2 : 30 * xS.1.R * xS.1.R ≤ 1080 * d.R ^ 16 := by
      calc 30 * xS.1.R * xS.1.R
          ≤ 30 * (6 * d.R ^ 8) * (6 * d.R ^ 8) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 30 hRS_le) hRS_le
        _ = 1080 * d.R ^ 16 := by ring
    have hnm1 : d.n + d.m + 1 ≤ d.R := by unfold DirectedCutData.R; omega
    have hL1_R : caps.1.2.1 ≤ C_ts * 2187 * 16 ^ d_ts * d.R ^ (1 + d_ts) := by
      have hpow : (logScale x) ^ d_ts ≤ 2 ^ d_ts * d.R ^ d_ts := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlog_le_R d_ts
      calc caps.1.2.1
          ≤ C_ts * 2187 * 8 ^ d_ts * (d.n + d.m + 1) * (logScale x) ^ d_ts := hL1_le
        _ ≤ C_ts * 2187 * 8 ^ d_ts * d.R * (2 ^ d_ts * d.R ^ d_ts) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hnm1) hpow
        _ = C_ts * 2187 * (8 * 2) ^ d_ts * d.R ^ (1 + d_ts) := by
            rw [Nat.mul_pow, pow_add, pow_one]; ring
        _ = C_ts * 2187 * 16 ^ d_ts * d.R ^ (1 + d_ts) := by norm_num
    have hp1 : d.R ^ 16 ≤ d.R ^ d_M0 := Nat.pow_le_pow_right (by omega) (by dsimp only [d_M0]; omega)
    have hp2 : d.R ^ (1 + d_ts) ≤ d.R ^ d_M0 :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [d_M0]; omega)
    have hp0 : 4 ≤ 20 * d.R ^ d_M0 := by
      have : 1 ≤ d.R ^ d_M0 := Nat.one_le_pow _ _ (by omega); omega
    calc 30 * xS.1.R * xS.1.R + caps.1.2.1 + 4
        ≤ 1080 * d.R ^ d_M0 + C_ts * 2187 * 16 ^ d_ts * d.R ^ d_M0 + 20 * d.R ^ d_M0 := by
          have ha := Nat.mul_le_mul_left 1080 hp1
          have hb := Nat.mul_le_mul_left (C_ts * 2187 * 16 ^ d_ts) hp2
          omega
      _ = C_M0 * d.R ^ d_M0 := by dsimp only [C_M0]; ring
  have hMMax_le : caps.2.1 ≤ C_ms * C_M0 ^ d_ms * d.R ^ (d_M0 * d_ms) := by
    have hdef : caps.2.1 = C_ms * (30 * xS.1.R * xS.1.R + caps.1.2.1 + 4) ^ d_ms := by
      dsimp only [caps, dcComputeCaps, DirectedCutData.toFlat]; rw [hRS_eq]
    rw [hdef]
    calc C_ms * (30 * xS.1.R * xS.1.R + caps.1.2.1 + 4) ^ d_ms
        ≤ C_ms * (C_M0 * d.R ^ d_M0) ^ d_ms := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM0_le _)
      _ = C_ms * C_M0 ^ d_ms * d.R ^ (d_M0 * d_ms) := by rw [Nat.mul_pow, ← pow_mul]; ring
  have hRMax_le : caps.2.2.1 ≤ C_RM * d.R ^ d_RM := by
    have hpiT_eq : caps.1.1 = d.piTotal := dvPiTot_eq d
    have hpiT_le : d.piTotal ≤ d.R ^ 3 := by
      have h1 : d.piTotal ≤ d.n * d.U ^ 2 := dsd_piTotal_le (h.toSpectralData_valid h.U_pos le_rfl)
      have hnR : d.n ≤ d.R := by unfold DirectedCutData.R; omega
      have hUR : d.U ≤ d.R := by unfold DirectedCutData.R; omega
      calc d.piTotal ≤ d.n * d.U ^ 2 := h1
        _ ≤ d.R * d.R ^ 2 := Nat.mul_le_mul hnR (Nat.pow_le_pow_left hUR 2)
        _ = d.R ^ 3 := by ring
    have hUR : d.U ≤ d.R := by unfold DirectedCutData.R; omega
    have hkn_le : d.kappaNum ≤ d.R ^ 2 :=
      (show d.kappaNum ≤ d.U ^ 2 from h.kappaNum_le).trans (Nat.pow_le_pow_left hUR 2)
    have hkd_le : d.kappaDen ≤ d.R := (show d.kappaDen ≤ d.U from h.kappaDen_le).trans hUR
    have hdel_le : d.delta ≤ d.R := (show d.delta ≤ d.U from h.delta_le).trans hUR
    have hR1 : d.R ≤ d.R ^ d_RM := Nat.le_self_pow (by dsimp only [d_RM]; omega) d.R
    have hR2 : d.R ^ 2 ≤ d.R ^ d_RM :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [d_RM]; omega)
    have hR3 : d.R ^ 3 ≤ d.R ^ d_RM :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [d_RM]; omega)
    have hRk : d.R ^ d_ks ≤ d.R ^ d_RM :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [d_RM]; omega)
    have hRm : d.R ^ (d_M0 * d_ms) ≤ d.R ^ d_RM :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [d_RM]; omega)
    have hkM_R : caps.1.2.2 ≤ C_ks * 24 ^ d_ks * d.R ^ d_ks :=
      hkM_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlogR d_ks))
    have h1R : 1 ≤ d.R ^ d_RM := Nat.one_le_pow _ _ (by omega)
    have hdef : caps.2.2.1 = 128 + d.R + 2 * caps.1.2.2 + 2 * caps.2.1 + 512 * caps.1.1 +
        512 * d.kappaNum + d.kappaDen + d.delta + d.U + 1 := rfl
    rw [hdef, hpiT_eq]
    have hA : 2 * caps.1.2.2 ≤ 2 * C_ks * 24 ^ d_ks * d.R ^ d_RM := by
      calc 2 * caps.1.2.2 ≤ 2 * (C_ks * 24 ^ d_ks * d.R ^ d_ks) := Nat.mul_le_mul_left 2 hkM_R
        _ = 2 * C_ks * 24 ^ d_ks * d.R ^ d_ks := by ring
        _ ≤ 2 * C_ks * 24 ^ d_ks * d.R ^ d_RM := Nat.mul_le_mul_left _ hRk
    have hB : 2 * caps.2.1 ≤ 2 * C_ms * C_M0 ^ d_ms * d.R ^ d_RM := by
      calc 2 * caps.2.1 ≤ 2 * (C_ms * C_M0 ^ d_ms * d.R ^ (d_M0 * d_ms)) :=
            Nat.mul_le_mul_left 2 hMMax_le
        _ = 2 * C_ms * C_M0 ^ d_ms * d.R ^ (d_M0 * d_ms) := by ring
        _ ≤ 2 * C_ms * C_M0 ^ d_ms * d.R ^ d_RM := Nat.mul_le_mul_left _ hRm
    have hC : C_RM * d.R ^ d_RM = 1500 * d.R ^ d_RM + 2 * C_ks * 24 ^ d_ks * d.R ^ d_RM +
        2 * C_ms * C_M0 ^ d_ms * d.R ^ d_RM := by dsimp only [C_RM]; ring
    omega
  have hlogRM : Nat.clog 2 caps.2.2.1 + 1 ≤ C_logRM * logScale x := by
    have hc := dvClog_le_poly caps.2.2.1 hRMax_le
    unfold logScale
    have h1 : (C_RM.log2 + 2) + d_RM * Nat.clog 2 d.R + 1 ≤ C_logRM * (Nat.clog 2 d.R + 1) := by
      have hd : C_logRM * (Nat.clog 2 d.R + 1) =
          (C_RM.log2 + d_RM + 3) * Nat.clog 2 d.R + (C_RM.log2 + d_RM + 3) := by
        dsimp only [C_logRM]; ring
      have hmul : d_RM * Nat.clog 2 d.R ≤ (C_RM.log2 + d_RM + 3) * Nat.clog 2 d.R :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    exact (Nat.add_le_add_right hc 1).trans h1
  have hL2_le : caps.2.2.2 ≤ C_tr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_tr *
      (d.n + d.m + 1) * (logScale x) ^ (d_ks + d_tr) := by
    have hdef : caps.2.2.2 =
        C_tr * (d.n + d.m + 1) * (caps.1.2.2 + 1) * (Nat.clog 2 caps.2.2.1 + 1) ^ d_tr := rfl
    rw [hdef]
    have hk1 : caps.1.2.2 + 1 ≤ (C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks := by
      have hp1 : 1 ≤ (logScale x) ^ d_ks := Nat.one_le_pow _ _ hlog1
      have hd : (C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks =
          C_ks * 24 ^ d_ks * (logScale x) ^ d_ks + (logScale x) ^ d_ks := by ring
      omega
    have hpow : (Nat.clog 2 caps.2.2.1 + 1) ^ d_tr ≤ C_logRM ^ d_tr * (logScale x) ^ d_tr := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlogRM d_tr
    calc C_tr * (d.n + d.m + 1) * (caps.1.2.2 + 1) * (Nat.clog 2 caps.2.2.1 + 1) ^ d_tr
        ≤ C_tr * (d.n + d.m + 1) * ((C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks) *
            (C_logRM ^ d_tr * (logScale x) ^ d_tr) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hk1) hpow
      _ = C_tr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_tr *
            (d.n + d.m + 1) * (logScale x) ^ (d_ks + d_tr) := by rw [pow_add]; ring
  exact ⟨hR_le_RS, hlogRS, hL1_eq, hL1_le, hkM_eq, hkM_le, hRMax_le, hlogRM, hL2_le⟩

/-! ### Modular Cost Bounds for `dualFlatPipelineRegion` -/

private theorem dv_prep_cost_bound
    (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr d_cost : ℕ)
    (x : DirectedCutInput) (xs : List ℕ)
    (hd1 : 1 ≤ d_cost) (hd_ts : d_ts ≤ d_cost) (hd_ktr : d_ks + d_tr ≤ d_cost) :
    let C_M0 := 1100 + C_ts * 2187 * 16 ^ d_ts
    let d_M0 := 16 + d_ts
    let C_RM := 1500 + 2 * C_ks * 24 ^ d_ks + 2 * C_ms * C_M0 ^ d_ms
    let d_RM := max (max 3 d_ks) (d_M0 * d_ms)
    let C_logRM := C_RM.log2 + d_RM + 3
    let C_st := C_ts * 2187 * 8 ^ d_ts
    let C_rt := C_tr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_tr
    (dualFlatPrepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr).plan.cost
        (DirectedCutData.toFlat x.1, xs) ≤
      (200 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 2 * C_logRM +
        3 * C_st + 3 * C_rt) *
        (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
  intro C_M0 d_M0 C_RM d_RM C_logRM C_st C_rt
  set d := x.1
  set xS : SpectralSolveInput := ⟨cutToSpectral d, cutToSpectral_valid x.2⟩
  set caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hsz_le : d.n + d.m + 1 ≤ PublicInput.size x + xs.length + 1 := by
    change d.n + d.m + 1 ≤ (d.n + d.m + 1) + xs.length + 1; omega
  have h1_le : 1 ≤ PublicInput.size x + xs.length + 1 := by omega
  have hpow1 : 1 ≤ (logScale x) ^ d_cost := Nat.one_le_pow _ _ hlog1
  have hlog_pow : logScale x ≤ (logScale x) ^ d_cost := Nat.le_self_pow (by omega) _
  obtain ⟨_, hlogRS, _, hL1_le, _, _, _, hlogRMax, hL2_le⟩ :=
    dv_caps_poly_bounds C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
  have hRS_eq : 2 * (2 + d.n + d.m + d.U * (2 * ((d.m + 1) * d.n * (d.n + 2) *
      d.U * d.U * d.U * d.U))) = xS.1.R := by
    dsimp only [xS]; unfold DirectedSpectralData.R cutToSpectral cutToSpectralScale
      cutToSpectralHalfScale; ring
  have hpc := dualFlatPrepRegion_cost C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr
    (DirectedCutData.toFlat d, xs)
  have hpc' : (dualFlatPrepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr).plan.cost
      (DirectedCutData.toFlat d, xs) ≤
      10 * d.n + 9 * d.m + 2 * xS.1.R.log2 + 2 * caps.2.2.1.log2 +
        3 * caps.1.2.1 + 3 * caps.2.2.2 +
        2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 115 := by
    rw [← hRS_eq]; exact hpc
  have hlogRS' : Nat.clog 2 xS.1.R + 1 ≤ 8 * logScale x := hlogRS
  have hlogRMax' : Nat.clog 2 caps.2.2.1 + 1 ≤ C_logRM * logScale x := hlogRMax
  have hRS_log : xS.1.R.log2 ≤ 8 * logScale x := (dvLog2_le_clog _).trans (by omega)
  have hRM_log : caps.2.2.1.log2 ≤ C_logRM * logScale x := (dvLog2_le_clog _).trans (by omega)
  have hL1_d : caps.1.2.1 ≤ C_st * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
    calc caps.1.2.1 ≤ C_st * (d.n + d.m + 1) * (logScale x) ^ d_ts := hL1_le
      _ ≤ C_st * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
        Nat.mul_le_mul (Nat.mul_le_mul_left C_st hsz_le) (Nat.pow_le_pow_right hlog1 hd_ts)
  have hL2_d : caps.2.2.2 ≤ C_rt * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
    calc caps.2.2.2 ≤ C_rt * (d.n + d.m + 1) * (logScale x) ^ (d_ks + d_tr) := hL2_le
      _ ≤ C_rt * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
        Nat.mul_le_mul (Nat.mul_le_mul_left C_rt hsz_le) (Nat.pow_le_pow_right hlog1 hd_ktr)
  set S := PublicInput.size x + xs.length + 1
  set L := (logScale x) ^ d_cost
  have hSL : 1 ≤ S * L := Nat.mul_pos h1_le hpow1
  have hnm_SL : 10 * d.n + 9 * d.m ≤ 10 * (S * L) := by
    have h1 : d.n + d.m ≤ S := by omega
    have h2 : S ≤ S * L := Nat.le_mul_of_pos_right S hpow1
    omega
  have hRSl_SL : 2 * xS.1.R.log2 ≤ 16 * (S * L) := by
    have : logScale x ≤ S * L := hlog_pow.trans (Nat.le_mul_of_pos_left L h1_le)
    omega
  have hRMl_SL : 2 * caps.2.2.1.log2 ≤ 2 * C_logRM * (S * L) := by
    calc 2 * caps.2.2.1.log2 ≤ 2 * (C_logRM * logScale x) := Nat.mul_le_mul_left 2 hRM_log
      _ = 2 * C_logRM * logScale x := by ring
      _ ≤ 2 * C_logRM * (S * L) :=
        Nat.mul_le_mul_left _ (hlog_pow.trans (Nat.le_mul_of_pos_left L h1_le))
  have hconst_SL : 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 115 ≤
      (174 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr) * (S * L) := by
    have h1 := Nat.le_mul_of_pos_right (174 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr) hSL
    omega
  have hdist : (200 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 2 * C_logRM +
      3 * C_st + 3 * C_rt) * S * L =
      10 * (S * L) + 16 * (S * L) + (174 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr) * (S * L) +
      2 * C_logRM * (S * L) + 3 * (C_st * S * L) + 3 * (C_rt * S * L) := by ring
  rw [hdist]
  change (dualFlatPrepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr).plan.cost
    (DirectedCutData.toFlat d, xs) ≤ _
  omega

private theorem dv_solve_cost_bound
    (C_ts d_ts C_cs d_cs C_ms d_ms C_ks d_ks C_tr d_tr d_cost : ℕ)
    {solveRun : DirectedSpectralFlat × List ℕ → Output} (solveReg : VerifiedRegion solveRun)
    (hSolve_cost : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      solveReg.plan.cost (DirectedSpectralData.toFlat xS.1, xs) ≤
        C_cs * (PublicInput.size xS + xs.length + 1) * (logScale xS) ^ d_cs)
    (x : DirectedCutInput) (xs : List ℕ) (hd_tscs : d_ts + d_cs ≤ d_cost) :
    let d := x.1
    let xS : SpectralSolveInput := ⟨cutToSpectral d, cutToSpectral_valid x.2⟩
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
    let C_st := C_ts * 2187 * 8 ^ d_ts
    solveReg.plan.cost (DirectedSpectralData.toFlat xS.1, dcSliceBits 0 caps.1.2.1 xs) ≤
      C_cs * (2188 + C_st) * 8 ^ d_cs *
        (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
  intro d xS caps C_st
  have h := x.2
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hpow_ts : 1 ≤ (logScale x) ^ d_ts := Nat.one_le_pow _ _ hlog1
  obtain ⟨_, hlogRS, _, hL1_le, _, _, _, _, _⟩ :=
    dv_caps_poly_bounds C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
  have hsc := hSolve_cost xS (dcSliceBits 0 caps.1.2.1 xs)
  rw [dvSliceBit_length, cutToSpectral_size_eq h] at hsc
  have hsz_le : d.n + d.m + 1 ≤ PublicInput.size x + xs.length + 1 := by
    change d.n + d.m + 1 ≤ (d.n + d.m + 1) + xs.length + 1; omega
  have hbase : 2187 * PublicInput.size x + caps.1.2.1 + 1 ≤
      (2188 + C_st) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_ts := by
    have h1 : 2187 * PublicInput.size x + 1 ≤ 2188 * (PublicInput.size x + xs.length + 1) := by
      have : 1 ≤ PublicInput.size x + xs.length + 1 := by omega
      omega
    have h1' : 2187 * PublicInput.size x + 1 ≤
        2188 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_ts :=
      h1.trans (Nat.le_mul_of_pos_right _ hpow_ts)
    have h2 : caps.1.2.1 ≤ C_st * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_ts :=
      hL1_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C_st hsz_le))
    have hd : (2188 + C_st) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_ts =
        2188 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_ts +
        C_st * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_ts := by ring
    omega
  have hpow_cs : (logScale xS) ^ d_cs ≤ 8 ^ d_cs * (logScale x) ^ d_cs := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlogRS d_cs
  calc solveReg.plan.cost (DirectedSpectralData.toFlat xS.1, dcSliceBits 0 caps.1.2.1 xs)
      ≤ C_cs * (2187 * PublicInput.size x + caps.1.2.1 + 1) * (logScale xS) ^ d_cs := hsc
    _ ≤ C_cs * ((2188 + C_st) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_ts) *
          (8 ^ d_cs * (logScale x) ^ d_cs) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left C_cs hbase) hpow_cs
    _ = C_cs * (2188 + C_st) * 8 ^ d_cs * (PublicInput.size x + xs.length + 1) *
          (logScale x) ^ (d_ts + d_cs) := by rw [pow_add]; ring
    _ ≤ C_cs * (2188 + C_st) * 8 ^ d_cs * (PublicInput.size x + xs.length + 1) *
          (logScale x) ^ d_cost :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 hd_tscs)

private theorem dv_verify_cost_bound
    (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr C_cr d_cr d_cost : ℕ)
    {roundRun : RoundCoreFlat × List ℕ → Output} (roundReg : VerifiedRegion roundRun)
    (hRound_cost : ∀ (I : RoundCoreData) (_ : I.Valid) (xs : List ℕ),
      roundReg.plan.cost (I.toFlat, xs) ≤
        C_cr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr)
    (x : DirectedCutInput) (xs : List ℕ) (ySolve : Output)
    (hd_kcr : d_ks + d_cr ≤ d_cost) :
    let d := x.1
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
    let C_M0 := 1100 + C_ts * 2187 * 16 ^ d_ts
    let d_M0 := 16 + d_ts
    let C_RM := 1500 + 2 * C_ks * 24 ^ d_ks + 2 * C_ms * C_M0 ^ d_ms
    let d_RM := max (max 3 d_ks) (d_M0 * d_ms)
    let C_logRM := C_RM.log2 + d_RM + 3
    (dvVerifyAndRoundRegion roundReg).plan.cost
        (ySolve, (DirectedCutData.toFlat d, caps, dcSliceBits caps.1.2.1 caps.2.2.2 xs)) ≤
      (300 + 20 * (C_ks * 24 ^ d_ks + 1) +
        C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr) *
        (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
  intro d caps C_M0 d_M0 C_RM d_RM C_logRM
  have h := x.2
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hpow1 : 1 ≤ (logScale x) ^ d_cost := Nat.one_le_pow _ _ hlog1
  have hsz_le : d.n + d.m + 1 ≤ PublicInput.size x + xs.length + 1 := by
    change d.n + d.m + 1 ≤ (d.n + d.m + 1) + xs.length + 1; omega
  have hn_le : d.n ≤ PublicInput.size x + xs.length + 1 := by omega
  have h1_le : 1 ≤ PublicInput.size x + xs.length + 1 := by omega
  have hSL : 1 ≤ (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
    Nat.mul_pos h1_le hpow1
  obtain ⟨_, _, _, _, _, hkM_le, _, hlogRMax, _⟩ :=
    dv_caps_poly_bounds C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
  set xs2 := dcSliceBits caps.1.2.1 caps.2.2.2 xs
  set z : DvVerifyIn := (ySolve, (DirectedCutData.toFlat d, caps, xs2))
  set k := (ySolve.2.2.1.getD 1 (0, 0)).1
  set s : DvPreState := ((ySolve.1, ySolve.2.1, ySolve.2.2.1.length, k, ySolve.2.2.2.length), z)
  have hv0 := dvVerifyAndRoundRegion_cost roundReg z
  change (dvVerifyAndRoundRegion roundReg).plan.cost z ≤
    2 + (if dvPreCheckPred s then
      let u := dvExtractAndMaxFn s
      10 * (d.n * k) + 21 +
        (if u.1.1 ≤ caps.2.1 then
          let w := dvCheckAndAssembleFn u
          6 * (d.n * k) + 14 * d.n + 36 +
            (if w.1.1 = 1 ∧ w.1.2 = 1 then 1 + roundReg.plan.cost w.2 else 16)
        else 16)
    else 16) at hv0
  have h300 : 14 * d.n + 100 ≤
      300 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
    have h1 : d.n ≤ (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
      hn_le.trans (Nat.le_mul_of_pos_right _ hpow1)
    have hd : 300 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost =
        300 * ((PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) := by ring
    rw [hd]; omega
  have hdist : (300 + 20 * (C_ks * 24 ^ d_ks + 1) +
        C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr) *
      (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost =
      300 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
      20 * (C_ks * 24 ^ d_ks + 1) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
      C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr *
        (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by ring
  rw [hdist]
  by_cases hpre : dvPreCheckPred s
  · rw [if_pos hpre] at hv0
    dsimp only at hv0
    have hk_le : k ≤ caps.1.2.2 := hpre.2.2.2.2.2.1
    have hkM_le' : caps.1.2.2 ≤ C_ks * 24 ^ d_ks * (logScale x) ^ d_ks := hkM_le
    have hnk_le : 20 * (d.n * k) ≤
        20 * (C_ks * 24 ^ d_ks + 1) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
      have hk1 : k ≤ (C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks := by
        have hp1 : 1 ≤ (logScale x) ^ d_ks := Nat.one_le_pow _ _ hlog1
        have hd : (C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks =
            C_ks * 24 ^ d_ks * (logScale x) ^ d_ks + (logScale x) ^ d_ks := by ring
        omega
      calc 20 * (d.n * k)
          ≤ 20 * ((PublicInput.size x + xs.length + 1) * ((C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks)) :=
            Nat.mul_le_mul_left 20 (Nat.mul_le_mul hn_le hk1)
        _ = 20 * (C_ks * 24 ^ d_ks + 1) * (PublicInput.size x + xs.length + 1) *
              (logScale x) ^ d_ks := by ring
        _ ≤ 20 * (C_ks * 24 ^ d_ks + 1) * (PublicInput.size x + xs.length + 1) *
              (logScale x) ^ d_cost :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (by omega))
    set u := dvExtractAndMaxFn s
    by_cases hem : u.1.1 ≤ caps.2.1
    · rw [if_pos hem] at hv0
      set w := dvCheckAndAssembleFn u
      by_cases hfin : w.1.1 = 1 ∧ w.1.2 = 1
      · rw [if_pos hfin] at hv0
        obtain ⟨hI, htoFlat, hIk, hIR⟩ :=
          dv_verifier_sound C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr d h ySolve xs2
            hpre hem hfin.1 hfin.2
        set I := dvBuildRoundCore d ySolve
        change I.k ≤ caps.1.2.2 at hIk
        change I.R ≤ caps.2.2.1 at hIR
        have hrc := hRound_cost I hI xs2
        have hround_le : roundReg.plan.cost w.2 ≤
            C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr *
              (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
          have hw2 : w.2 = (I.toFlat, xs2) := Prod.ext htoFlat.symm rfl
          rw [hw2]
          have hIk1 : I.k + 1 ≤ (C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks := by
            have hp1 : 1 ≤ (logScale x) ^ d_ks := Nat.one_le_pow _ _ hlog1
            have hd : (C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks =
                C_ks * 24 ^ d_ks * (logScale x) ^ d_ks + (logScale x) ^ d_ks := by ring
            omega
          have hclogI : Nat.clog 2 I.R + 1 ≤ C_logRM * logScale x :=
            (Nat.add_le_add_right (Nat.clog_mono_right 2 hIR) 1).trans hlogRMax
          have hpowI : (Nat.clog 2 I.R + 1) ^ d_cr ≤ C_logRM ^ d_cr * (logScale x) ^ d_cr := by
            rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hclogI d_cr
          calc roundReg.plan.cost (I.toFlat, xs2)
              ≤ C_cr * (d.n + d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr := hrc
            _ ≤ C_cr * (PublicInput.size x + xs.length + 1) *
                  ((C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks) *
                  (C_logRM ^ d_cr * (logScale x) ^ d_cr) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C_cr hsz_le) hIk1) hpowI
            _ = C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr *
                  (PublicInput.size x + xs.length + 1) * (logScale x) ^ (d_ks + d_cr) := by
                rw [pow_add]; ring
            _ ≤ C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr *
                  (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 hd_kcr)
        omega
      · rw [if_neg hfin] at hv0; omega
    · rw [if_neg hem] at hv0; omega
  · rw [if_neg hpre] at hv0; omega

/-- Reusable `Õ(n + m)` cost bound for `dualFlatPipelineRegion` on ANY `(x, xs)`. -/
private theorem dualFlatPipeline_cost_bound
    (C_ts d_ts C_cs d_cs C_ms d_ms C_ks d_ks C_tr d_tr C_cr d_cr : ℕ)
    {solveRun : DirectedSpectralFlat × List ℕ → Output} (solveReg : VerifiedRegion solveRun)
    {roundRun : RoundCoreFlat × List ℕ → Output} (roundReg : VerifiedRegion roundRun)
    (hSolve_cost : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      solveReg.plan.cost (DirectedSpectralData.toFlat xS.1, xs) ≤
        C_cs * (PublicInput.size xS + xs.length + 1) * (logScale xS) ^ d_cs)
    (hRound_cost : ∀ (I : RoundCoreData) (_ : I.Valid) (xs : List ℕ),
      roundReg.plan.cost (I.toFlat, xs) ≤
        C_cr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr)
    (x : DirectedCutInput) (xs : List ℕ) :
    let C_M0 := 1100 + C_ts * 2187 * 16 ^ d_ts
    let d_M0 := 16 + d_ts
    let C_RM := 1500 + 2 * C_ks * 24 ^ d_ks + 2 * C_ms * C_M0 ^ d_ms
    let d_RM := max (max 3 d_ks) (d_M0 * d_ms)
    let C_logRM := C_RM.log2 + d_RM + 3
    let C_st := C_ts * 2187 * 8 ^ d_ts
    let C_rt := C_tr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_tr
    let d_cost := max (max (d_ts + d_cs) (d_ks + d_tr)) (d_ks + d_cr) + 1
    let C_cost := 500 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 2 * C_logRM +
      3 * C_st + 3 * C_rt +
      C_cs * (2188 + C_st) * 8 ^ d_cs +
      20 * (C_ks * 24 ^ d_ks + 1) +
      C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr
    (dualFlatPipelineRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveReg roundReg).plan.cost
        (DirectedCutData.toFlat x.1, xs) ≤
      C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
  intro C_M0 d_M0 C_RM d_RM C_logRM C_st C_rt d_cost C_cost
  set d := x.1
  set xS : SpectralSolveInput := ⟨cutToSpectral d, cutToSpectral_valid x.2⟩
  set caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
  have hprep_eq : dualFlatPrepFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr
      (DirectedCutData.toFlat d, xs) =
      ((DirectedSpectralData.toFlat xS.1, dcSliceBits 0 caps.1.2.1 xs),
       (DirectedCutData.toFlat d, caps, dcSliceBits caps.1.2.1 caps.2.2.2 xs)) := by
    unfold dualFlatPrepFn; dsimp only [caps, xS]; rw [cutToSpectralFlat_eq_toFlat d]
  rw [dualFlatPipelineRegion_cost_eq, hprep_eq]
  dsimp only
  have hprep_c := dv_prep_cost_bound C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr d_cost x xs
    (by dsimp only [d_cost]; omega) (by dsimp only [d_cost]; omega) (by dsimp only [d_cost]; omega)
  have hsolve_c := dv_solve_cost_bound C_ts d_ts C_cs d_cs C_ms d_ms C_ks d_ks C_tr d_tr d_cost
    solveReg hSolve_cost x xs (by dsimp only [d_cost]; omega)
  have hver_c := dv_verify_cost_bound C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr C_cr d_cr d_cost
    roundReg hRound_cost x xs
    (solveRun (DirectedSpectralData.toFlat xS.1, dcSliceBits 0 caps.1.2.1 xs))
    (by dsimp only [d_cost]; omega)
  change (dualFlatPrepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr).plan.cost
      (DirectedCutData.toFlat d, xs) ≤
    (200 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 2 * C_logRM +
      3 * C_st + 3 * C_rt) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost at hprep_c
  change solveReg.plan.cost (DirectedSpectralData.toFlat xS.1, dcSliceBits 0 caps.1.2.1 xs) ≤
    C_cs * (2188 + C_st) * 8 ^ d_cs *
      (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost at hsolve_c
  change (dvVerifyAndRoundRegion roundReg).plan.cost
      (solveRun (DirectedSpectralData.toFlat xS.1, dcSliceBits 0 caps.1.2.1 xs),
       (DirectedCutData.toFlat d, caps, dcSliceBits caps.1.2.1 caps.2.2.2 xs)) ≤
    (300 + 20 * (C_ks * 24 ^ d_ks + 1) +
      C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr) *
      (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost at hver_c
  have hd_tot : (200 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 2 * C_logRM +
        3 * C_st + 3 * C_rt) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
      C_cs * (2188 + C_st) * 8 ^ d_cs * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
      (300 + 20 * (C_ks * 24 ^ d_ks + 1) +
        C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr) *
        (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost =
      C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
    dsimp only [C_cost]; ring
  omega

/-! ### Reusable Two-Stage Tape Union Bound & General Pipeline Risk Theorem -/

private theorem dv_tapeFraction_real_eq (n : ℕ) (event : List Bool → Prop)
    [DecidablePred fun bits : Fin n → Fin 2 => event ((List.ofFn bits).map finTwoEquiv)] :
    (tapeFraction n event : ℝ) =
      ((Finset.univ.filter fun bits : Fin n → Fin 2 =>
        event ((List.ofFn bits).map finTwoEquiv)).card : ℝ) / (2 : ℝ) ^ n := by
  unfold tapeFraction
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  congr 3
  ext bits
  simp

private theorem dvTapeFraction_two_stage_le (L1 L2 N : ℕ) (hN : L1 + L2 ≤ N)
    (bad1 : List Bool → Prop) (bad2 : List Bool → List Bool → Prop)
    {p1 p2 : ℝ} (hp2_nn : 0 ≤ p2) (hp1 : (tapeFraction L1 bad1 : ℝ) ≤ p1)
    (hp2 : ∀ bs1 : List Bool, bs1.length = L1 → ¬ bad1 bs1 →
      (tapeFraction L2 (bad2 bs1) : ℝ) ≤ p2) :
    (tapeFraction N (fun bs => bad1 (bs.take L1) ∨ bad2 (bs.take L1) ((bs.drop L1).take L2)) : ℝ) ≤
      p1 + p2 := by
  classical
  let bits : ∀ {k : ℕ}, (Fin k → Fin 2) → List Bool := fun f => (List.ofFn f).map finTwoEquiv
  let R := N - (L1 + L2)
  let e : (Fin N → Fin 2) ≃ (Fin L1 → Fin 2) × (Fin L2 → Fin 2) × (Fin R → Fin 2) :=
    { toFun := fun f =>
        (fun i => f ⟨i.val, by omega⟩, fun j => f ⟨L1 + j.val, by omega⟩,
         fun k => f ⟨L1 + L2 + k.val, by omega⟩)
      invFun := fun g i =>
        if h1 : i.val < L1 then g.1 ⟨i.val, h1⟩
        else if h2 : i.val < L1 + L2 then g.2.1 ⟨i.val - L1, by omega⟩
        else g.2.2 ⟨i.val - (L1 + L2), by omega⟩
      left_inv := fun f => by
        funext i
        by_cases h1 : i.val < L1
        · simp [h1]
        · by_cases h2 : i.val < L1 + L2
          · simp only [h1, ↓reduceDIte, h2]; congr 1; apply Fin.ext; dsimp only; omega
          · simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨g1, g2, g3⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext i; simp [i.isLt]
        · funext j
          have h1 : ¬ L1 + j.val < L1 := by omega
          have h2 : L1 + j.val < L1 + L2 := by omega
          simp only [h1, ↓reduceDIte, h2]; congr 1; apply Fin.ext; dsimp only; omega
        · funext k
          have h1 : ¬ L1 + L2 + k.val < L1 := by omega
          have h2 : ¬ L1 + L2 + k.val < L1 + L2 := by omega
          simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
  have htake : ∀ f : Fin N → Fin 2, (bits f).take L1 = bits (e f).1 := by
    intro f; apply List.ext_getElem (by simp [bits]; omega)
    intro i _ hi2; have hi : i < L1 := by simpa [bits] using hi2
    simp [bits, e, hi]
  have hdrop : ∀ f : Fin N → Fin 2, ((bits f).drop L1).take L2 = bits (e f).2.1 := by
    intro f; apply List.ext_getElem (by simp [bits]; omega)
    intro i _ hi2; have hi : i < L2 := by simpa [bits] using hi2
    simp [bits, e, hi]
  have hcard_eq :
      (Finset.univ.filter fun f : Fin N → Fin 2 =>
        bad1 ((bits f).take L1) ∨ bad2 ((bits f).take L1) (((bits f).drop L1).take L2)).card =
      ((Finset.univ : Finset (Fin L1 → Fin 2)).sum fun g1 =>
        (Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card) * 2 ^ R := by
    let S := Finset.univ.filter fun p : (Fin L1 → Fin 2) × (Fin L2 → Fin 2) × (Fin R → Fin 2) =>
      bad1 (bits p.1) ∨ bad2 (bits p.1) (bits p.2.1)
    have hbij : (Finset.univ.filter fun f : Fin N → Fin 2 =>
        bad1 ((bits f).take L1) ∨ bad2 ((bits f).take L1) (((bits f).drop L1).take L2)).card =
        S.card := by
      refine Finset.card_bij (fun f _ => e f) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hf ⊢
        rwa [htake f, hdrop f] at hf
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp ⊢
        rw [htake (e.symm p), hdrop (e.symm p), e.apply_symm_apply p]; exact hp
    rw [hbij]
    have hS : S.card = ∑ g1 : Fin L1 → Fin 2, ∑ g2 : Fin L2 → Fin 2, ∑ _g3 : Fin R → Fin 2,
        if bad1 (bits g1) ∨ bad2 (bits g1) (bits g2) then (1 : ℕ) else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun g1 _ => Fintype.sum_prod_type _
    rw [hS]
    have hinner : ∀ g1 : Fin L1 → Fin 2,
        ∑ g2 : Fin L2 → Fin 2, ∑ _g3 : Fin R → Fin 2,
          (if bad1 (bits g1) ∨ bad2 (bits g1) (bits g2) then (1 : ℕ) else 0) =
        (Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card * 2 ^ R := by
      intro g1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        smul_eq_mul, ← Finset.mul_sum, ← Finset.card_filter]
      exact Nat.mul_comm _ _
    simp_rw [hinner, ← Finset.sum_mul]
  have h2L1 : (0 : ℝ) < (2 : ℝ) ^ L1 := by positivity
  have h2L2 : (0 : ℝ) < (2 : ℝ) ^ L2 := by positivity
  have h2R : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
  have h2N : (2 : ℝ) ^ N = (2 : ℝ) ^ L1 * (2 : ℝ) ^ L2 * (2 : ℝ) ^ R := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hterm : ∀ g1 : Fin L1 → Fin 2,
      ((Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card : ℝ) ≤
        (if bad1 (bits g1) then (2 : ℝ) ^ L2 else 0) + p2 * (2 : ℝ) ^ L2 := by
    intro g1
    by_cases h1 : bad1 (bits g1)
    · rw [if_pos h1]
      have hc : (Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card ≤ 2 ^ L2 := by
        calc _ ≤ (Finset.univ : Finset (Fin L2 → Fin 2)).card := Finset.card_le_univ _
          _ = 2 ^ L2 := by simp [Fintype.card_fun, Fintype.card_fin]
      have hcR : ((Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card : ℝ) ≤ (2 : ℝ) ^ L2 := by
        exact_mod_cast hc
      have hp2m : 0 ≤ p2 * (2 : ℝ) ^ L2 := mul_nonneg hp2_nn (le_of_lt h2L2)
      linarith only [hcR, hp2m]
    · rw [if_neg h1, zero_add]
      have hp2' := hp2 (bits g1) (by simp [bits]) h1
      rw [dv_tapeFraction_real_eq] at hp2'
      have hsub : (Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card =
          (Finset.univ.filter fun g2 : Fin L2 → Fin 2 => bad2 (bits g1) (bits g2)).card := by
        congr 1; ext g2; simp [h1]
      rw [hsub]
      exact (div_le_iff₀ h2L2).mp hp2'
  have hbad1_card : ((Finset.univ.filter fun g1 : Fin L1 → Fin 2 => bad1 (bits g1)).card : ℝ) ≤
      p1 * (2 : ℝ) ^ L1 := by
    rw [dv_tapeFraction_real_eq] at hp1
    exact (div_le_iff₀ h2L1).mp hp1
  have hsum_le : ∑ g1 : Fin L1 → Fin 2,
      ((Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card : ℝ) ≤
      (p1 + p2) * ((2 : ℝ) ^ L1 * (2 : ℝ) ^ L2) := by
    have h1 := Finset.sum_le_sum fun g1 (_ : g1 ∈ Finset.univ) => hterm g1
    rw [Finset.sum_add_distrib] at h1
    have hA : ∑ g1 : Fin L1 → Fin 2, (if bad1 (bits g1) then (2 : ℝ) ^ L2 else 0) =
        ((Finset.univ.filter fun g1 : Fin L1 → Fin 2 => bad1 (bits g1)).card : ℝ) * (2 : ℝ) ^ L2 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hB : ∑ _g1 : Fin L1 → Fin 2, p2 * (2 : ℝ) ^ L2 =
        (2 : ℝ) ^ L1 * (p2 * (2 : ℝ) ^ L2) := by
      simp [Finset.sum_const, Fintype.card_fun, Fintype.card_fin]
    rw [hA, hB] at h1
    have hA' : ((Finset.univ.filter fun g1 : Fin L1 → Fin 2 => bad1 (bits g1)).card : ℝ) * (2 : ℝ) ^ L2 ≤
        p1 * (2 : ℝ) ^ L1 * (2 : ℝ) ^ L2 :=
      mul_le_mul_of_nonneg_right hbad1_card (le_of_lt h2L2)
    linarith only [h1, hA']
  rw [dv_tapeFraction_real_eq]
  change ((Finset.univ.filter fun f : Fin N → Fin 2 =>
    bad1 ((bits f).take L1) ∨ bad2 ((bits f).take L1) (((bits f).drop L1).take L2)).card : ℝ) /
      (2 : ℝ) ^ N ≤ p1 + p2
  rw [hcard_eq, h2N]
  push_cast
  have hmul_le := mul_le_mul_of_nonneg_right hsum_le (le_of_lt h2R)
  rw [div_le_iff₀ (by positivity)]
  linarith only [hmul_le]

private theorem dv_stage1_caps_of_bools
    (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (solveRun : DirectedSpectralFlat × List ℕ → Output)
    (hSolve_met : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      inputMetric (solveRun (DirectedSpectralData.toFlat xS.1, xs)) ≤
        C_ms * (inputMetric (DirectedSpectralData.toFlat xS.1) +
          inputMetric xs + PublicInput.R xS + 2) ^ d_ms)
    (hSolve_dim : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      Output.embedDim (solveRun (DirectedSpectralData.toFlat xS.1, xs)) ≤
        C_ks * (xS.1.U / xS.1.eps + 1) ^ d_ks * (logScale xS) ^ d_ks)
    (x : DirectedCutInput) (bs1 : List Bool)
    (hbs1 : bs1.length =
      (dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat x.1)).1.2.1) :
    let d := x.1
    let xS : SpectralSolveInput := ⟨cutToSpectral d, cutToSpectral_valid x.2⟩
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
    let ySolve := solveRun (DirectedSpectralData.toFlat xS.1, bs1.map fun b => if b then 1 else 0)
    inputMetric ySolve ≤ caps.2.1 ∧ Output.embedDim ySolve ≤ caps.1.2.2 := by
  intro d xS caps ySolve
  have h := x.2
  set L1 := caps.1.2.1
  set xs1 := bs1.map fun b => if b then 1 else 0
  obtain ⟨_, _, _, _, hkM_eq, _, _, _, _⟩ :=
    dv_caps_poly_bounds C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
  have hxs1_met : inputMetric xs1 ≤ L1 + 2 := by
    refine dvInputMetric_listNat_le xs1 (L1 + 2) (by simp [xs1, hbs1, L1, caps, d]) fun a ha => ?_
    simp only [xs1, List.mem_map] at ha
    rcases ha with ⟨b, _, rfl⟩
    cases b <;> simp
  have hmet_y : inputMetric ySolve ≤ caps.2.1 := by
    have h1 := hSolve_met xS xs1
    have h2 := dvInputMetric_cutToSpectral_toFlat_le d h
    have hRS_eq : 2 * (2 + d.n + d.m + d.U * (2 * ((d.m + 1) * d.n * (d.n + 2) *
        d.U * d.U * d.U * d.U))) = xS.1.R := by
      dsimp only [xS]; unfold DirectedSpectralData.R cutToSpectral cutToSpectralScale
        cutToSpectralHalfScale; ring
    have hbase : inputMetric (DirectedSpectralData.toFlat xS.1) + inputMetric xs1 +
        PublicInput.R xS + 2 ≤ 30 * xS.1.R * xS.1.R + L1 + 4 := by
      have hRsq : xS.1.R ≤ xS.1.R * xS.1.R := by
        have : 1 ≤ xS.1.R := by unfold DirectedSpectralData.R; omega
        exact Nat.le_mul_of_pos_left _ this
      have hsq : xS.1.R ^ 2 = xS.1.R * xS.1.R := by ring
      have h2' : inputMetric (DirectedSpectralData.toFlat xS.1) ≤ 25 * (xS.1.R * xS.1.R) := by
        rw [← hsq]; exact h2
      have h30 : 30 * xS.1.R * xS.1.R = 30 * (xS.1.R * xS.1.R) := by ring
      change inputMetric (DirectedSpectralData.toFlat xS.1) + inputMetric xs1 + xS.1.R + 2 ≤ _
      rw [h30]; omega
    have hcap_def : caps.2.1 = C_ms * (30 * xS.1.R * xS.1.R + L1 + 4) ^ d_ms := by
      dsimp only [caps, dcComputeCaps, DirectedCutData.toFlat, L1]; rw [hRS_eq]
    rw [hcap_def]
    exact h1.trans (Nat.mul_le_mul_left C_ms (Nat.pow_le_pow_left hbase d_ms))
  have hdim_y : Output.embedDim ySolve ≤ caps.1.2.2 := by
    rw [hkM_eq]; exact hSolve_dim xS xs1
  exact ⟨hmet_y, hdim_y⟩

private theorem dvVerifyAndRoundFn_eq_of_ok
    (roundRun : RoundCoreFlat × List ℕ → Output) (z : DvVerifyIn) (rf : RoundCoreFlat)
    (hpre : dvPreCheckPred (((z.1.1, z.1.2.1, z.1.2.2.1.length,
      (z.1.2.2.1.getD 1 (0, 0)).1, z.1.2.2.2.length), z)))
    (hem : (dvExtractAndMaxFn (((z.1.1, z.1.2.1, z.1.2.2.1.length,
      (z.1.2.2.1.getD 1 (0, 0)).1, z.1.2.2.2.length), z))).1.1 ≤ z.2.2.1.2.1)
    (hcent : (dvCheckAndAssembleFn (dvExtractAndMaxFn (((z.1.1, z.1.2.1, z.1.2.2.1.length,
      (z.1.2.2.1.getD 1 (0, 0)).1, z.1.2.2.2.length), z)))).1.1 = 1)
    (hbal : (dvCheckAndAssembleFn (dvExtractAndMaxFn (((z.1.1, z.1.2.1, z.1.2.2.1.length,
      (z.1.2.2.1.getD 1 (0, 0)).1, z.1.2.2.2.length), z)))).1.2 = 1)
    (hrf : rf = (dvCheckAndAssembleFn (dvExtractAndMaxFn (((z.1.1, z.1.2.1, z.1.2.2.1.length,
      (z.1.2.2.1.getD 1 (0, 0)).1, z.1.2.2.2.length), z)))).2.1) :
    dvVerifyAndRoundFn roundRun z = roundRun (rf, z.2.2.2) := by
  unfold dvVerifyAndRoundFn
  dsimp only
  rw [if_pos hpre, if_pos hem, if_pos ⟨hcent, hbal⟩]
  refine congrArg roundRun (Prod.ext hrf.symm ?_)
  rw [dvCheckAndAssembleFn_snd_snd, dvExtractAndMaxFn_snd_snd]

private theorem dvVerifyAndRoundFn_of_accepts
    (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (roundRun : RoundCoreFlat × List ℕ → Output)
    (d : DirectedCutData) (h : d.Valid) (ySolve : Output) (caps : DcCaps) (xs2 : List ℕ)
    (hcaps : caps = dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d))
    (hf1 : ySolve.1 = 1)
    (hacc1 : SpectralSolveInput.accepts ⟨cutToSpectral d, cutToSpectral_valid h⟩ ySolve)
    (hmet1 : inputMetric ySolve ≤ caps.2.1)
    (hdim1 : Output.embedDim ySolve ≤ caps.1.2.2) :
    dvVerifyAndRoundFn roundRun (ySolve, (DirectedCutData.toFlat d, caps, xs2)) =
      roundRun ((dvBuildRoundCore d ySolve).toFlat, xs2) := by
  subst hcaps
  have hc := dv_verifier_complete C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr d h ySolve xs2
    hf1 hacc1 hmet1 hdim1
  have hs := dv_verifier_sound C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr d h ySolve xs2
    hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  exact dvVerifyAndRoundFn_eq_of_ok roundRun _ (dvBuildRoundCore d ySolve).toFlat
    hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hs.2.1

private theorem dv_stage2_good_exists {AcceptsRound : (I : RoundCoreData) → I.Valid → Output → Prop}
    (a : ℕ) (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (solveRun : DirectedSpectralFlat × List ℕ → Output)
    (roundRun : RoundCoreFlat × List ℕ → Output)
    (hSolve_met : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      inputMetric (solveRun (DirectedSpectralData.toFlat xS.1, xs)) ≤
        C_ms * (inputMetric (DirectedSpectralData.toFlat xS.1) +
          inputMetric xs + PublicInput.R xS + 2) ^ d_ms)
    (hSolve_dim : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      Output.embedDim (solveRun (DirectedSpectralData.toFlat xS.1, xs)) ≤
        C_ks * (xS.1.U / xS.1.eps + 1) ^ d_ks * (logScale xS) ^ d_ks)
    (hRound_risk : ∀ (I : RoundCoreData) (hI : I.Valid) (N : ℕ),
      C_tr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ (a + 1) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := roundRun (I.toFlat, bs.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ AcceptsRound I hI y)
    (x : DirectedCutInput) (bs1 : List Bool)
    (hbs1 : bs1.length =
      (dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat x.1)).1.2.1)
    (hf1 : (solveRun (DirectedSpectralData.toFlat (cutToSpectral x.1),
        bs1.map fun b => if b then 1 else 0)).1 = 1)
    (hacc1 : SpectralSolveInput.accepts ⟨cutToSpectral x.1, cutToSpectral_valid x.2⟩
        (solveRun (DirectedSpectralData.toFlat (cutToSpectral x.1),
          bs1.map fun b => if b then 1 else 0))) :
    let d := x.1
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
    let ySolve := solveRun (DirectedSpectralData.toFlat (cutToSpectral d),
      bs1.map fun b => if b then 1 else 0)
    let I := dvBuildRoundCore d ySolve
    ∃ (hI : I.Valid) (bad2 : List Bool → Prop),
      (tapeFraction caps.2.2.2 bad2 : ℝ) ≤ 1 / (d.R : ℝ) ^ (a + 1) ∧
      ∀ bs2 : List Bool, bs2.length = caps.2.2.2 → ¬ bad2 bs2 →
        let y := roundRun (I.toFlat, bs2.map fun b => if b then 1 else 0)
        y.1 = 1 ∧ AcceptsRound I hI y := by
  intro d caps ySolve I
  have h := x.2
  obtain ⟨hmet1, hdim1⟩ := dv_stage1_caps_of_bools C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr
    solveRun hSolve_met hSolve_dim x bs1 hbs1
  obtain ⟨hpre, hem, hcent, hbal⟩ :=
    dv_verifier_complete C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr d h ySolve []
      hf1 hacc1 hmet1 hdim1
  obtain ⟨hI, _, hIk, hIR⟩ :=
    dv_verifier_sound C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr d h ySolve []
      hpre hem hcent hbal
  change I.k ≤ caps.1.2.2 at hIk
  change I.R ≤ caps.2.2.1 at hIR
  have hneed2 : C_tr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr ≤
      caps.2.2.2 := by
    have hclog := Nat.add_le_add_right (Nat.clog_mono_right 2 hIR) 1
    change C_tr * (d.n + d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr ≤
      C_tr * (d.n + d.m + 1) * (caps.1.2.2 + 1) * (Nat.clog 2 caps.2.2.1 + 1) ^ d_tr
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left hclog d_tr)
  obtain ⟨bad2, hfrac2, hok2⟩ := hRound_risk I hI caps.2.2.2 hneed2
  have hR_le_IR : (d.R : ℝ) ≤ (I.R : ℝ) := by
    have : d.R ≤ I.R := by dsimp only [I, dvBuildRoundCore, RoundCoreData.R]; omega
    exact_mod_cast this
  have hR_pos : (0 : ℝ) < (d.R : ℝ) := by
    have : 4 ≤ d.R := by unfold DirectedCutData.R; omega
    exact_mod_cast (by omega : 0 < d.R)
  have hfrac2' : (tapeFraction caps.2.2.2 bad2 : ℝ) ≤ 1 / (d.R : ℝ) ^ (a + 1) :=
    hfrac2.trans (one_div_le_one_div_of_le (pow_pos hR_pos _)
      (pow_le_pow_left₀ (le_of_lt hR_pos) hR_le_IR _))
  exact ⟨hI, bad2, hfrac2', hok2⟩

private theorem dualFlatPipeline_sound_of_good
    {AcceptsRound : (I : RoundCoreData) → I.Valid → Output → Prop}
    {AcceptsTarget : DirectedCutInput → Output → Prop}
    (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (solveRun : DirectedSpectralFlat × List ℕ → Output)
    (roundRun : RoundCoreFlat × List ℕ → Output)
    (hBridge : ∀ (x : DirectedCutInput) (ySolve yCut : Output)
      (hacc1 : SpectralSolveInput.accepts ⟨cutToSpectral x.1, cutToSpectral_valid x.2⟩ ySolve)
      (hI : (dvBuildRoundCore x.1 ySolve).Valid),
      AcceptsRound (dvBuildRoundCore x.1 ySolve) hI yCut → AcceptsTarget x yCut)
    (x : DirectedCutInput) (bs : List Bool) (caps : DcCaps)
    (hcaps : caps = dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat x.1))
    (ySolve : Output)
    (hySolve : ySolve = solveRun (DirectedSpectralData.toFlat (cutToSpectral x.1),
      (bs.take caps.1.2.1).map fun b => if b then 1 else 0))
    (hL12 : caps.1.2.1 + caps.2.2.2 ≤ bs.length)
    (hf1 : ySolve.1 = 1)
    (hacc1 : SpectralSolveInput.accepts ⟨cutToSpectral x.1, cutToSpectral_valid x.2⟩ ySolve)
    (hmet1 : inputMetric ySolve ≤ caps.2.1)
    (hdim1 : Output.embedDim ySolve ≤ caps.1.2.2)
    (hI : (dvBuildRoundCore x.1 ySolve).Valid)
    (hok2 :
      let I := dvBuildRoundCore x.1 ySolve
      let y := roundRun (I.toFlat,
        ((bs.drop caps.1.2.1).take caps.2.2.2).map fun b => if b then 1 else 0)
      y.1 = 1 ∧ AcceptsRound I hI y) :
    let y := dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveRun roundRun
      (DirectedCutData.toFlat x.1, bs.map fun b => if b then 1 else 0)
    y.1 = 1 ∧ AcceptsTarget x y := by
  rcases x with ⟨d, h⟩
  have hxs1 : dcSliceBits 0 caps.1.2.1 (bs.map fun b => if b then 1 else 0) =
      (bs.take caps.1.2.1).map fun b => if b then 1 else 0 := by
    simpa using dvSliceBit_of_bools 0 caps.1.2.1 bs (by omega)
  have hxs2 : dcSliceBits caps.1.2.1 caps.2.2.2 (bs.map fun b => if b then 1 else 0) =
      ((bs.drop caps.1.2.1).take caps.2.2.2).map fun b => if b then 1 else 0 :=
    dvSliceBit_of_bools caps.1.2.1 caps.2.2.2 bs (by omega)
  have hprep : dualFlatPrepFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr
      (DirectedCutData.toFlat d, bs.map fun b => if b then 1 else 0) =
      ((DirectedSpectralData.toFlat (cutToSpectral d),
          (bs.take caps.1.2.1).map fun b => if b then 1 else 0),
       (DirectedCutData.toFlat d, caps,
          ((bs.drop caps.1.2.1).take caps.2.2.2).map fun b => if b then 1 else 0)) := by
    unfold dualFlatPrepFn; dsimp only
    rw [cutToSpectralFlat_eq_toFlat d, ← hcaps]
    exact Prod.ext (Prod.ext rfl hxs1) (Prod.ext rfl (Prod.ext rfl hxs2))
  have hout_eq : dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveRun roundRun
      (DirectedCutData.toFlat d, bs.map fun b => if b then 1 else 0) =
      roundRun ((dvBuildRoundCore d ySolve).toFlat,
        ((bs.drop caps.1.2.1).take caps.2.2.2).map fun b => if b then 1 else 0) := by
    unfold dualFlatRunFn; dsimp only; rw [hprep]; dsimp only; rw [← hySolve]
    exact dvVerifyAndRoundFn_of_accepts C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr roundRun
      d h ySolve caps _ hcaps hf1 hacc1 hmet1 hdim1
  dsimp only
  rw [hout_eq]
  exact ⟨hok2.1, hBridge ⟨d, h⟩ ySolve _ hacc1 hI hok2.2⟩

/-- Reusable two-stage risk and acceptance theorem for `dualFlatRunFn`, parameterized by any
rounding acceptance predicate `AcceptsRound` and target predicate `AcceptsTarget`. -/
private theorem dualFlatPipeline_risk_bound
    {AcceptsRound : (I : RoundCoreData) → I.Valid → Output → Prop}
    {AcceptsTarget : DirectedCutInput → Output → Prop}
    (a : ℕ) (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (solveRun : DirectedSpectralFlat × List ℕ → Output)
    (roundRun : RoundCoreFlat × List ℕ → Output)
    (hSolve_met : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      inputMetric (solveRun (DirectedSpectralData.toFlat xS.1, xs)) ≤
        C_ms * (inputMetric (DirectedSpectralData.toFlat xS.1) +
          inputMetric xs + PublicInput.R xS + 2) ^ d_ms)
    (hSolve_dim : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      Output.embedDim (solveRun (DirectedSpectralData.toFlat xS.1, xs)) ≤
        C_ks * (xS.1.U / xS.1.eps + 1) ^ d_ks * (logScale xS) ^ d_ks)
    (hSolve_risk : ∀ (xS : SpectralSolveInput) (N : ℕ),
      C_ts * PublicInput.size xS * (logScale xS) ^ d_ts ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R xS : ℝ) ^ (a + 1) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := solveRun (DirectedSpectralData.toFlat xS.1, bs.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ SpectralSolveInput.accepts xS y)
    (hRound_risk : ∀ (I : RoundCoreData) (hI : I.Valid) (N : ℕ),
      C_tr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ (a + 1) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := roundRun (I.toFlat, bs.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ AcceptsRound I hI y)
    (hBridge : ∀ (x : DirectedCutInput) (ySolve yCut : Output)
      (hacc1 : SpectralSolveInput.accepts ⟨cutToSpectral x.1, cutToSpectral_valid x.2⟩ ySolve)
      (hI : (dvBuildRoundCore x.1 ySolve).Valid),
      AcceptsRound (dvBuildRoundCore x.1 ySolve) hI yCut → AcceptsTarget x yCut)
    (x : DirectedCutInput) (N : ℕ) :
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat x.1)
    caps.1.2.1 + caps.2.2.2 ≤ N →
      ∃ bad : List Bool → Prop,
        (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
        ∀ bs : List Bool, bs.length = N → ¬ bad bs →
          let y := dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveRun roundRun
            (DirectedCutData.toFlat x.1, bs.map fun b => if b then 1 else 0)
          y.1 = 1 ∧ AcceptsTarget x y := by
  classical
  intro caps hL12_le
  set d := x.1
  have h := x.2
  set xS : SpectralSolveInput := ⟨cutToSpectral d, cutToSpectral_valid h⟩
  set L1 := caps.1.2.1
  set L2 := caps.2.2.2
  obtain ⟨hR_le_RS, _, hL1_eq, _, _, _, _, _, _⟩ :=
    dv_caps_poly_bounds C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
  obtain ⟨bad1, hbad1_frac, hbad1_ok⟩ := hSolve_risk xS L1 (le_of_eq hL1_eq.symm)
  have hstage2 : ∀ bs1 : List Bool, (h1 : bs1.length = L1) → (h2 : ¬ bad1 bs1) →
      ∃ (hI : (dvBuildRoundCore d (solveRun (DirectedSpectralData.toFlat (cutToSpectral d),
          bs1.map fun b => if b then 1 else 0))).Valid) (bad2 : List Bool → Prop),
        (tapeFraction L2 bad2 : ℝ) ≤ 1 / (d.R : ℝ) ^ (a + 1) ∧
        ∀ bs2 : List Bool, bs2.length = L2 → ¬ bad2 bs2 →
          let I := dvBuildRoundCore d (solveRun (DirectedSpectralData.toFlat (cutToSpectral d),
            bs1.map fun b => if b then 1 else 0))
          let y := roundRun (I.toFlat, bs2.map fun b => if b then 1 else 0)
          y.1 = 1 ∧ AcceptsRound I hI y := fun bs1 h1 h2 =>
    dv_stage2_good_exists a C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveRun roundRun
      hSolve_met hSolve_dim hRound_risk x bs1 h1 (hbad1_ok bs1 h1 h2).1 (hbad1_ok bs1 h1 h2).2
  let bad2 (bs1 : List Bool) (bs2 : List Bool) : Prop :=
    if h1 : bs1.length = L1 ∧ ¬ bad1 bs1 then
      Classical.choose (Classical.choose_spec (hstage2 bs1 h1.1 h1.2)) bs2
    else False
  have hbad2_eq : ∀ (bs1 : List Bool) (h1 : bs1.length = L1) (h2 : ¬ bad1 bs1),
      bad2 bs1 = Classical.choose (Classical.choose_spec (hstage2 bs1 h1 h2)) :=
    fun bs1 h1 h2 => funext fun bs2 => dif_pos ⟨h1, h2⟩
  let badAll (bs : List Bool) : Prop :=
    bad1 (bs.take L1) ∨ bad2 (bs.take L1) ((bs.drop L1).take L2)
  refine ⟨badAll, ?_, ?_⟩
  · have hR4 : 4 ≤ d.R := by unfold DirectedCutData.R; omega
    have hR_pos : (0 : ℝ) < (d.R : ℝ) := by exact_mod_cast (by omega : 0 < d.R)
    have hp1 : (tapeFraction L1 bad1 : ℝ) ≤ 1 / (d.R : ℝ) ^ (a + 1) := by
      have hR_le_RS' : (d.R : ℝ) ≤ (PublicInput.R xS : ℝ) := by exact_mod_cast hR_le_RS
      exact hbad1_frac.trans
        (one_div_le_one_div_of_le (pow_pos hR_pos _) (pow_le_pow_left₀ (le_of_lt hR_pos) hR_le_RS' _))
    have hp2 : ∀ bs1 : List Bool, bs1.length = L1 → ¬ bad1 bs1 →
        (tapeFraction L2 (bad2 bs1) : ℝ) ≤ 1 / (d.R : ℝ) ^ (a + 1) := by
      intro bs1 hbs1 hnb1
      rw [hbad2_eq bs1 hbs1 hnb1]
      exact (Classical.choose_spec (Classical.choose_spec (hstage2 bs1 hbs1 hnb1))).1
    have htot := dvTapeFraction_two_stage_le L1 L2 N hL12_le bad1 bad2 (by positivity) hp1 hp2
    have h2div : 1 / (d.R : ℝ) ^ (a + 1) + 1 / (d.R : ℝ) ^ (a + 1) ≤ 1 / (d.R : ℝ) ^ a := by
      rw [← add_div, pow_succ]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2R : (2 : ℝ) ≤ (d.R : ℝ) := by exact_mod_cast (by omega : 2 ≤ d.R)
      have hpa : (0 : ℝ) ≤ (d.R : ℝ) ^ a := by positivity
      nlinarith only [h2R, hpa]
    exact htot.trans h2div
  · intro bs hbs hnb
    have hnb1 : ¬ bad1 (bs.take L1) := fun h1 => hnb (Or.inl h1)
    have hnb2 : ¬ bad2 (bs.take L1) ((bs.drop L1).take L2) := fun h2 => hnb (Or.inr h2)
    have hbs1 : (bs.take L1).length = L1 := by simp [hbs]; omega
    have hbs2 : ((bs.drop L1).take L2).length = L2 := by simp [hbs]; omega
    rw [hbad2_eq (bs.take L1) hbs1 hnb1] at hnb2
    obtain ⟨hf1, hacc1⟩ := hbad1_ok (bs.take L1) hbs1 hnb1
    obtain ⟨hmet1, hdim1⟩ := dv_stage1_caps_of_bools C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr
      solveRun hSolve_met hSolve_dim x (bs.take L1) hbs1
    have hok2 := (Classical.choose_spec (Classical.choose_spec (hstage2 (bs.take L1) hbs1 hnb1))).2
      ((bs.drop L1).take L2) hbs2 hnb2
    exact dualFlatPipeline_sound_of_good C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveRun roundRun
      hBridge x bs caps rfl _ rfl (by change L1 + L2 ≤ bs.length; omega) hf1 hacc1 hmet1 hdim1
      (Classical.choose (hstage2 (bs.take L1) hbs1 hnb1)) hok2

private theorem dualFlatPipeline_binary_flag
    (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (solveRun : DirectedSpectralFlat × List ℕ → Output)
    (roundRun : RoundCoreFlat × List ℕ → Output)
    (hRound_flag : ∀ (I : RoundCoreData), I.Valid → ∀ xs : List ℕ,
      (roundRun (I.toFlat, xs)).1 = 0 ∨ (roundRun (I.toFlat, xs)).1 = 1)
    (x : DirectedCutInput) (xs : List ℕ) :
    let y := dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveRun roundRun
      (DirectedCutData.toFlat x.1, xs)
    y.1 = 0 ∨ y.1 = 1 := by
  set d := x.1
  set caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
  set xs1 := dcSliceBits 0 caps.1.2.1 xs
  set xs2 := dcSliceBits caps.1.2.1 caps.2.2.2 xs
  set ySolve := solveRun (cutToSpectralFlat (DirectedCutData.toFlat d), xs1)
  change (dvVerifyAndRoundFn roundRun (ySolve, (DirectedCutData.toFlat d, caps, xs2))).1 = 0 ∨
    (dvVerifyAndRoundFn roundRun (ySolve, (DirectedCutData.toFlat d, caps, xs2))).1 = 1
  unfold dvVerifyAndRoundFn; dsimp only
  set k := (ySolve.2.2.1.getD 1 (0, 0)).1
  set s : DvPreState :=
    ((ySolve.1, ySolve.2.1, ySolve.2.2.1.length, k, ySolve.2.2.2.length),
     (ySolve, (DirectedCutData.toFlat d, caps, xs2)))
  by_cases hpre : dvPreCheckPred s
  · rw [if_pos hpre]
    set u := dvExtractAndMaxFn s
    by_cases hem : u.1.1 ≤ caps.2.1
    · rw [if_pos hem]
      set w := dvCheckAndAssembleFn u
      by_cases hfin : w.1.1 = 1 ∧ w.1.2 = 1
      · rw [if_pos hfin]
        obtain ⟨hI, htoFlat, _, _⟩ :=
          dv_verifier_sound C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr d x.2 ySolve xs2
            hpre hem hfin.1 hfin.2
        have hw2 : w.2 = ((dvBuildRoundCore d ySolve).toFlat, xs2) := Prod.ext htoFlat.symm rfl
        rw [hw2]
        exact hRound_flag (dvBuildRoundCore d ySolve) hI xs2
      · rw [if_neg hfin]; exact Or.inl rfl
    · rw [if_neg hem]; exact Or.inl rfl
  · rw [if_neg hpre]; exact Or.inl rfl

/-! ### Compiled Dual-Cost Spectral Cut Wrapper (`tDualCostSpectralCut_of_dualRound`) -/

/-- Pure end-to-end dual-cost spectral cut on raw `(encode x, xs)`:
parses `DirectedCutInput`, runs `solveRun` on the caller's arbitrary vertex costs `c`,
verifies the embedding, projects rounding capacities to `(piNum, 0)` via `dualCostRoundRun`,
and invokes `baseRun`. -/
def dualCostFullRunFn (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (solveRun : DirectedSpectralFlat × List ℕ → Output)
    (baseRun : RoundCoreFlat × List ℕ → Output)
    (p : List ℕ × List ℕ) : Output :=
  dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveRun (dualCostRoundRun baseRun)
    (parseDirectedCut p.1, p.2)

/-- Compiled `VerifiedRegion` for `dualCostFullRunFn`. -/
noncomputable def dualCostFullRegionImpl (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    {solveRun : DirectedSpectralFlat × List ℕ → Output} (solveReg : VerifiedRegion solveRun)
    {baseRun : RoundCoreFlat × List ℕ → Output} (baseReg : VerifiedRegion baseRun) :
    VerifiedRegion (dualCostFullRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveRun baseRun) :=
  ((parseDirectedCutRegion.first (List ℕ))
    |>.thenDo (dualFlatPipelineRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr
      solveReg (dualCostRoundRegion baseReg)))
    |>.congr (fun _ => rfl)

/-- **Dual-Cost Near-Linear Monte Carlo Spectral Cut (`tDualCostSpectralCut_of_dualRound`)**:
Given any compiled rounding region `baseReg` acting on uniform vertex capacities
`I.withUniformVertexCaps` with dual-cost guarantee `AcceptsRound`, composes `spectralSolveCoreRegion`
(at the caller's arbitrary vertex costs `c`) with `dualCostRoundRegion baseReg` into a genuine
`Õ(n + m)` Monte Carlo word-RAM algorithm `SolvesNearLinearMC DirectedCutInput AcceptsDual a`! -/
theorem tDualCostSpectralCut_of_dualRound
    {AcceptsRound : (I : RoundCoreData) → I.Valid → Output → Prop}
    {AcceptsDual : DirectedCutInput → Output → Prop}
    (a : ℕ)
    (hRoundDual : ∃ (baseRun : RoundCoreFlat × List ℕ → Output)
      (baseReg : VerifiedRegion baseRun)
      (C_tr d_tr C_cr d_cr : ℕ),
      ∀ (I : RoundCoreData) (hI : I.Valid),
        let tapeNeed := C_tr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr
        (∀ xs : List ℕ, (baseRun (I.withUniformVertexCaps.toFlat, xs)).1 = 0 ∨
          (baseRun (I.withUniformVertexCaps.toFlat, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          baseReg.plan.cost (I.withUniformVertexCaps.toFlat, xs) ≤
            C_cr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ (a + 1) ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              let y := baseRun (I.withUniformVertexCaps.toFlat, bs.map fun b => if b then 1 else 0)
              y.1 = 1 ∧ AcceptsRound I hI y))
    (hBridge : ∀ (x : DirectedCutInput) (ySolve yCut : Output)
      (hacc1 : SpectralSolveInput.accepts ⟨cutToSpectral x.1, cutToSpectral_valid x.2⟩ ySolve)
      (hI : (dvBuildRoundCore x.1 ySolve).Valid),
      AcceptsRound (dvBuildRoundCore x.1 ySolve) hI yCut →
        AcceptsDual x yCut) :
    SolvesNearLinearMC DirectedCutInput AcceptsDual a := by
  obtain ⟨solveRun, solveReg, C_ts, d_ts, C_cs, d_cs, C_ms, d_ms, C_ks, d_ks, hSolve⟩ :=
    spectralSolveCoreRegion (a + 1)
  obtain ⟨baseRun, baseReg, C_tr, d_tr, C_cr, d_cr, hBase⟩ := hRoundDual
  let C_cr' := C_cr + 16
  let roundRun := dualCostRoundRun baseRun
  let roundReg := dualCostRoundRegion baseReg
  have hRound_flag : ∀ (I : RoundCoreData), I.Valid → ∀ xs : List ℕ,
      (roundRun (I.toFlat, xs)).1 = 0 ∨ (roundRun (I.toFlat, xs)).1 = 1 := by
    intro I hI xs
    dsimp only [roundRun, dualCostRoundRun]
    rw [dualUniformCapFlat_eq]
    exact (hBase I hI).1 xs
  have hRound_cost : ∀ (I : RoundCoreData) (_ : I.Valid) (xs : List ℕ),
      roundReg.plan.cost (I.toFlat, xs) ≤
        C_cr' * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr := by
    intro I hI xs
    have h1 := dualCostRoundRegion_cost baseReg I xs
    have h2 := (hBase I hI).2.1 xs
    have hpow : 1 ≤ (Nat.clog 2 I.R + 1) ^ d_cr := Nat.one_le_pow _ _ (by omega)
    have hnm : 7 * I.d.n + 3 * I.d.m + 16 ≤ 16 * (I.d.n + I.d.m + 1) := by omega
    have hnm' : 16 * (I.d.n + I.d.m + 1) ≤
        16 * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr := by
      have hk1 : 1 ≤ I.k + 1 := by omega
      calc 16 * (I.d.n + I.d.m + 1)
          ≤ 16 * (I.d.n + I.d.m + 1) * (I.k + 1) := Nat.le_mul_of_pos_right _ hk1
        _ ≤ 16 * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr :=
          Nat.le_mul_of_pos_right _ hpow
    have hdist : C_cr' * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr =
        C_cr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr +
        16 * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr := by
      dsimp only [C_cr']; ring
    rw [hdist]
    change (dualCostRoundRegion baseReg).plan.cost (I.toFlat, xs) ≤ _
    omega
  have hRound_risk : ∀ (I : RoundCoreData) (hI : I.Valid) (N : ℕ),
      C_tr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ (a + 1) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := roundRun (I.toFlat, bs.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ AcceptsRound I hI y := by
    intro I hI N hN
    obtain ⟨bad, hfrac, hok⟩ := (hBase I hI).2.2 N hN
    refine ⟨bad, hfrac, fun bs hbs hnb => ?_⟩
    have h := hok bs hbs hnb
    dsimp only [roundRun, dualCostRoundRun]
    rwa [dualUniformCapFlat_eq]
  let C_M0 := 1100 + C_ts * 2187 * 16 ^ d_ts
  let d_M0 := 16 + d_ts
  let C_RM := 1500 + 2 * C_ks * 24 ^ d_ks + 2 * C_ms * C_M0 ^ d_ms
  let d_RM := max (max 3 d_ks) (d_M0 * d_ms)
  let C_logRM := C_RM.log2 + d_RM + 3
  let C_st := C_ts * 2187 * 8 ^ d_ts
  let C_rt := C_tr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_tr
  let d_tape := max d_ts (d_ks + d_tr)
  let C_tape := C_st + C_rt
  let d_cost := max (max (d_ts + d_cs) (d_ks + d_tr)) (d_ks + d_cr) + 1
  let C_cost := 600 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 2 * C_logRM +
    3 * C_st + 3 * C_rt +
    C_cs * (2188 + C_st) * 8 ^ d_cs +
    20 * (C_ks * 24 ^ d_ks + 1) +
    C_cr' * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr
  refine solvesNearLinearMC_of_region
    (dualCostFullRegionImpl C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveReg baseReg)
    C_tape d_tape C_cost d_cost 20 2 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; change 1 ≤ x.1.n + x.1.m + 1; omega
  · intro x; change 2 ≤ 2 * (2 + x.1.n + x.1.m + x.1.U); omega
  · intro x
    change x.1.n + x.1.m + 1 ≤ (2 * (2 + x.1.n + x.1.m + x.1.U) + 2) ^ 1
    rw [pow_one]; omega
  · intro x
    have h1 := directedCut_encode_len_le x
    have hlog1 : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ (by unfold logScale; omega)
    calc (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length
        ≤ 16 * (x.1.n + x.1.m + 1) := h1
      _ ≤ 20 * (PublicInput.size x + 1) * 1 := by
          change 16 * (x.1.n + x.1.m + 1) ≤ 20 * ((x.1.n + x.1.m + 1) + 1) * 1; omega
      _ ≤ 20 * (PublicInput.size x + 1) * (logScale x) ^ 2 := Nat.mul_le_mul_left _ hlog1
  · intro x
    have h1 := directedCut_encode_metric_le x
    have h2 : PublicInput.R x + 2 ≤ PublicInput.R x + PublicInput.size x + 2 := by omega
    exact h1.trans (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left h2 2))
  · intro x xs
    set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    have hparse : parseDirectedCut raw = DirectedCutData.toFlat x.1 := parseDirectedCut_eq x.1
    dsimp only [dualCostFullRegionImpl]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost]
    rw [hparse]
    have hpc := parseDirectedCutRegion_cost raw
    have hget3 : raw.getD 3 0 = x.1.n := congrArg (fun f : DirectedCutFlat => f.1.1) hparse
    have hget4 : raw.getD 4 0 = x.1.m := congrArg (fun f : DirectedCutFlat => f.1.2.1) hparse
    rw [hget3, hget4] at hpc
    have hp_pipe := dualFlatPipeline_cost_bound C_ts d_ts C_cs d_cs C_ms d_ms C_ks d_ks C_tr d_tr
      C_cr' d_cr solveReg roundReg (fun xS xs' => (hSolve xS).2.1 xs') hRound_cost x xs
    have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
    have hpow1 : 1 ≤ (logScale x) ^ d_cost := Nat.one_le_pow _ _ hlog1
    have h1_le : 1 ≤ PublicInput.size x + xs.length + 1 := by omega
    have hSL : 1 ≤ (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
      Nat.mul_pos h1_le hpow1
    have hparse_le : parseDirectedCutRegion.plan.cost raw ≤
        100 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
      have hsz0 : x.1.n + x.1.m + 1 ≤ PublicInput.size x + xs.length + 1 := by
        change x.1.n + x.1.m + 1 ≤ (x.1.n + x.1.m + 1) + xs.length + 1; omega
      have hsz : x.1.n + x.1.m + 1 ≤
          (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
        hsz0.trans (Nat.le_mul_of_pos_right _ hpow1)
      have hd : 100 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost =
          100 * ((PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) := by ring
      rw [hd]; omega
    have hC_split : C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost =
        100 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
        (500 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 2 * C_logRM +
          3 * C_st + 3 * C_rt +
          C_cs * (2188 + C_st) * 8 ^ d_cs +
          20 * (C_ks * 24 ^ d_ks + 1) +
          C_cr' * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr) *
          (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
      dsimp only [C_cost]; ring
    rw [hC_split]
    exact Nat.add_le_add hparse_le hp_pipe
  · intro x N hN
    obtain ⟨_, _, _, hL1_le, _, _, _, _, hL2_le⟩ :=
      dv_caps_poly_bounds C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
    have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
    have hL12 : (dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr
        (DirectedCutData.toFlat x.1)).1.2.1 +
        (dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr
        (DirectedCutData.toFlat x.1)).2.2.2 ≤ N := by
      have h1 : (dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr
          (DirectedCutData.toFlat x.1)).1.2.1 ≤
          C_st * PublicInput.size x * (logScale x) ^ d_tape :=
        hL1_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_left _ _)))
      have h2 : (dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr
          (DirectedCutData.toFlat x.1)).2.2.2 ≤
          C_rt * PublicInput.size x * (logScale x) ^ d_tape :=
        hL2_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_right _ _)))
      have hd : C_tape * PublicInput.size x * (logScale x) ^ d_tape =
          C_st * PublicInput.size x * (logScale x) ^ d_tape +
          C_rt * PublicInput.size x * (logScale x) ^ d_tape := by dsimp only [C_tape]; ring
      omega
    obtain ⟨bad, hfrac, hok⟩ := dualFlatPipeline_risk_bound a C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr
      solveRun roundRun
      (fun xS xs => (hSolve xS).2.2.1 xs)
      (fun xS xs => (hSolve xS).2.2.2.1 xs)
      (fun xS N' hN' => (hSolve xS).2.2.2.2 N' hN')
      hRound_risk hBridge x N hL12
    refine ⟨bad, hfrac, fun bs hbs hnb => ?_⟩
    have h := hok bs hbs hnb
    dsimp only [dualCostFullRunFn]
    have hp : parseDirectedCut (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)) =
        DirectedCutData.toFlat x.1 := parseDirectedCut_eq x.1
    rwa [hp]

/-! ### Unconditional Dual-Cost Spectral Cut (`tDualCostSpectralCut`) via `DualSignRoundRisk` -/

/-- Rounding-level dual-cost acceptance predicate for `roundCoreRegion_combined` applied to
`I.withUniformVertexCaps`. -/
def dualRoundAccepts (I : RoundCoreData) (hI : I.Valid) (y : Output) : Prop :=
  let d := I.d
  let h := hI.d_valid
  let G := d.toDigraph
  let π := d.toMeasure h
  let S : Finset (Fin d.n) := Output.cutSet y
  y.2.2.1.length = d.n ∧
    1 / (65536 * I.kappaReal) ≤ min (π.measure S) (π.measure Sᶜ) ∧
    ((∃ Γ : SimpleGraph (Fin d.n), IsBidirectedOf G Γ) →
      (∀ v : Fin d.n, π v = 1 / (d.n : ℝ)) →
      (∀ v : Fin d.n, 0 < d.cVNum v) →
      (∀ e : Fin d.m, d.cENum e = 0) →
      directedVertexExpansion G π S ≤
        64 * (dualSignEdgeFactor d.m I.kappaReal *
          Real.sqrt ((2 * embedCost G (d.toCapacities h) (normalizeEmbed π I.toEmbedding) +
            I.deltaReal) * ∑ v : Fin d.n, (d.U : ℝ) / (d.cVNum v : ℝ)) / (d.n : ℝ)) +
        64 * I.deltaReal)

/-- **Acceptance predicate for unconditional dual-cost spectral cuts (`tDualCostSpectralCut`)**:
returns a balanced vertex cut `S = Output.cutSet y` (`min(π(S), π(Sᶜ)) ≥ 1 / (cutBalanceConst · effKappa)`)
such that whenever `(G, π, c)` is a bidirected uniform-measure pure vertex-cost instance
(`cVNum v > 0`, `cENum e = 0`), its uniform directed vertex expansion satisfies
`directedVertexExpansion G π S ≤ 64 * (dualSignEdgeFactor m (512 * effKappa) * √(3 * (targetGamma + δ) * ∑_v (U / cVNum v)) / n) + 64 * δ`. -/
def DirectedCutInput.acceptsDual (x : DirectedCutInput) (y : Output) : Prop :=
  let d := x.1
  let h := x.2
  let G := d.toDigraph
  let π := d.toMeasure h
  let S : Finset (Fin d.n) := Output.cutSet y
  y.2.2.1.length = d.n ∧
    1 / (cutBalanceConst * d.effKappa) ≤ min (π.measure S) (π.measure Sᶜ) ∧
    ((∃ Γ : SimpleGraph (Fin d.n), IsBidirectedOf G Γ) →
      (∀ v : Fin d.n, π v = 1 / (d.n : ℝ)) →
      (∀ v : Fin d.n, 0 < d.cVNum v) →
      (∀ e : Fin d.m, d.cENum e = 0) →
      directedVertexExpansion G π S ≤
        64 * (dualSignEdgeFactor d.m (512 * d.effKappa) *
          Real.sqrt (3 * (d.targetGamma h + d.δ) *
            ∑ v : Fin d.n, (d.U : ℝ) / (d.cVNum v : ℝ)) / (d.n : ℝ)) +
        64 * d.δ)

private theorem roundCoreRegion_dualRound (b : ℕ) :
    ∃ (baseRun : RoundCoreFlat × List ℕ → Output)
      (baseReg : VerifiedRegion baseRun)
      (C_tr d_tr C_cr d_cr : ℕ),
      ∀ (I : RoundCoreData) (hI : I.Valid),
        let tapeNeed := C_tr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr
        (∀ xs : List ℕ, (baseRun (I.withUniformVertexCaps.toFlat, xs)).1 = 0 ∨
          (baseRun (I.withUniformVertexCaps.toFlat, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          baseReg.plan.cost (I.withUniformVertexCaps.toFlat, xs) ≤
            C_cr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ b ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              let y := baseRun (I.withUniformVertexCaps.toFlat, bs.map fun b => if b then 1 else 0)
              y.1 = 1 ∧ dualRoundAccepts I hI y) := by
  obtain ⟨run, R_reg, C_t, d_t, C_c, d_c, hComb⟩ := roundCoreRegion_combined b
  refine ⟨run, R_reg, C_t * 5 ^ d_t, d_t, C_c * 5 ^ d_c, d_c, fun I hI => ?_⟩
  set I' := I.withUniformVertexCaps
  have hI' : I'.Valid := RoundCoreData.withUniformVertexCaps_valid hI
  have hclog : Nat.clog 2 I'.R + 1 ≤ 5 * (Nat.clog 2 I.R + 1) :=
    RoundCoreData.withUniformVertexCaps_clog_le hI
  have hR_le : I.R ≤ I'.R := (RoundCoreData.withUniformVertexCaps_R_bounds hI).1
  have hR_pos : (0 : ℝ) < (I.R : ℝ) := by
    have : 128 ≤ I.R := by unfold RoundCoreData.R; omega
    exact_mod_cast (by omega : 0 < I.R)
  have hR_frac : 1 / (I'.R : ℝ) ^ b ≤ 1 / (I.R : ℝ) ^ b :=
    one_div_le_one_div_of_le (pow_pos hR_pos b)
      (pow_le_pow_left₀ (le_of_lt hR_pos) (by exact_mod_cast hR_le) b)
  obtain ⟨hflag, hcost, hstd, hdual⟩ := hComb I' hI'
  refine ⟨hflag, ?_, ?_⟩
  · intro xs
    have hc := hcost xs
    have hpow : (Nat.clog 2 I'.R + 1) ^ d_c ≤ 5 ^ d_c * (Nat.clog 2 I.R + 1) ^ d_c := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hclog d_c
    calc R_reg.plan.cost (I'.toFlat, xs)
        ≤ C_c * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I'.R + 1) ^ d_c := hc
      _ ≤ C_c * (I.d.n + I.d.m + 1) * (I.k + 1) * (5 ^ d_c * (Nat.clog 2 I.R + 1) ^ d_c) :=
          Nat.mul_le_mul_left _ hpow
      _ = C_c * 5 ^ d_c * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_c := by ring
  · intro N hN
    have hneed' : C_t * (I'.d.n + I'.d.m + 1) * (I'.k + 1) * (Nat.clog 2 I'.R + 1) ^ d_t ≤ N := by
      have hpow : (Nat.clog 2 I'.R + 1) ^ d_t ≤ 5 ^ d_t * (Nat.clog 2 I.R + 1) ^ d_t := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hclog d_t
      calc C_t * (I'.d.n + I'.d.m + 1) * (I'.k + 1) * (Nat.clog 2 I'.R + 1) ^ d_t
          ≤ C_t * (I.d.n + I.d.m + 1) * (I.k + 1) * (5 ^ d_t * (Nat.clog 2 I.R + 1) ^ d_t) :=
            Nat.mul_le_mul_left _ hpow
        _ = C_t * 5 ^ d_t * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_t := by ring
        _ ≤ N := hN
    set d := I.d; have h := hI.d_valid; set G := d.toDigraph; set π := d.toMeasure h
    by_cases hcond : (∃ Γ : SimpleGraph (Fin d.n), IsBidirectedOf G Γ) ∧
        (∀ v : Fin d.n, π v = 1 / (d.n : ℝ)) ∧
        (∀ v : Fin d.n, 0 < d.cVNum v) ∧
        (∀ e : Fin d.m, d.cENum e = 0)
    · rcases hcond with ⟨⟨Γ, hbi⟩, hπ_unif, hcV_pos, hcE_zero⟩
      let cV : Fin d.n → ℝ := fun v => (d.cVNum v : ℝ) / (d.U : ℝ)
      have hcV : ∀ v : Fin d.n, 0 < cV v := fun v =>
        div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast h.U_pos)
      have hcaps_eq : d.toCapacities h = vertexCostCapacities G cV hcV := by
        refine capacities_eq_of_fields (funext fun v => ?_) (funext fun e => ?_)
        · unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
            DirectedCutData.toSpectralData vertexCostCapacities
          dsimp only [cV]
          rw [if_neg (Nat.ne_of_gt (hcV_pos v))]
        · unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
            DirectedCutData.toSpectralData vertexCostCapacities
          dsimp only
          rw [if_pos (hcE_zero e)]
      set fNorm := normalizeEmbed π I.toEmbedding
      have hξ_pos : 0 < I.deltaReal / 2 := by
        unfold RoundCoreData.deltaReal
        exact div_pos (div_pos (by exact_mod_cast hI.deltaNum_pos)
          (by exact_mod_cast hI.deltaDen_pos)) (by norm_num)
      have hB : embedCost G (vertexCostCapacities G cV hcV) fNorm ≤
          embedCost G (d.toCapacities h) fNorm := by rw [hcaps_eq]
      obtain ⟨ℓ, hℓ_nn, hℓ_lip, _, hℓ_sum⟩ :=
        dualVertexLengths_of_embedCost hbi hcV fNorm hB hξ_pos
      have hI'_caps : I'.d.toCapacities hI'.d_valid =
          vertexCapacities I'.d.toDigraph (I'.d.toMeasure hI'.d_valid) :=
        DirectedCutData.withUniformVertexCaps_toCapacities h
      obtain ⟨bad, hfrac, hok⟩ := hdual hbi hπ_unif hI'_caps hℓ_nn hℓ_lip N hneed'
      refine ⟨bad, hfrac.trans hR_frac, fun bs hbs hnb => ?_⟩
      obtain ⟨hy1, hacc⟩ := hok bs hbs hnb
      obtain ⟨hlen, hbal, hexp⟩ := hacc
      refine ⟨hy1, hlen, hbal, fun _ _ _ _ => ?_⟩
      have hsum_inv : ∑ v : Fin d.n, 1 / cV v = ∑ v : Fin d.n, (d.U : ℝ) / (d.cVNum v : ℝ) :=
        Finset.sum_congr rfl fun v _ => by dsimp only [cV]; rw [one_div_div]
      have hL_le : ∑ v : Fin d.n, ℓ v ≤
          Real.sqrt ((2 * embedCost G (d.toCapacities h) fNorm + I.deltaReal) *
            ∑ v : Fin d.n, (d.U : ℝ) / (d.cVNum v : ℝ)) := by
        have h1 : 0 ≤ 2 * (embedCost G (d.toCapacities h) fNorm + I.deltaReal / 2) := by
          have := embedCost_nonneg G (d.toCapacities h) fNorm; linarith
        have h2 : 2 * (embedCost G (d.toCapacities h) fNorm + I.deltaReal / 2) =
            2 * embedCost G (d.toCapacities h) fNorm + I.deltaReal := by ring
        calc ∑ v : Fin d.n, ℓ v
            ≤ Real.sqrt (2 * (embedCost G (d.toCapacities h) fNorm + I.deltaReal / 2)) *
                Real.sqrt (∑ v : Fin d.n, 1 / cV v) := hℓ_sum
          _ = Real.sqrt ((2 * embedCost G (d.toCapacities h) fNorm + I.deltaReal) *
                ∑ v : Fin d.n, (d.U : ℝ) / (d.cVNum v : ℝ)) := by
              rw [← Real.sqrt_mul h1, h2, hsum_inv]
      have hfac_nn : 0 ≤ dualSignEdgeFactor d.m I.kappaReal :=
        dualSignEdgeFactor_nonneg d.m I.kappaReal
      have hn_nn : (0 : ℝ) ≤ (d.n : ℝ) := Nat.cast_nonneg _
      have hmul : dualSignEdgeFactor d.m I.kappaReal * (∑ v : Fin d.n, ℓ v) / (d.n : ℝ) ≤
          dualSignEdgeFactor d.m I.kappaReal *
            Real.sqrt ((2 * embedCost G (d.toCapacities h) fNorm + I.deltaReal) *
              ∑ v : Fin d.n, (d.U : ℝ) / (d.cVNum v : ℝ)) / (d.n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le hfac_nn) hn_nn
      change directedVertexExpansion G π (Output.cutSet _) ≤
        64 * (dualSignEdgeFactor d.m I.kappaReal *
          Real.sqrt ((2 * embedCost G (d.toCapacities h) fNorm + I.deltaReal) *
            ∑ v : Fin d.n, (d.U : ℝ) / (d.cVNum v : ℝ)) / (d.n : ℝ)) + 64 * I.deltaReal
      change directedVertexExpansion G π (Output.cutSet _) ≤
        64 * (dualSignEdgeFactor d.m I.kappaReal * (∑ v : Fin d.n, ℓ v) / (d.n : ℝ)) +
        64 * I.deltaReal at hexp
      linarith only [hexp, hmul]
    · obtain ⟨bad, hfrac, hok⟩ := hstd N hneed'
      refine ⟨bad, hfrac.trans hR_frac, fun bs hbs hnb => ?_⟩
      obtain ⟨hy1, hlen, hbal, _⟩ := hok bs hbs hnb
      exact ⟨hy1, hlen, hbal, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hcond⟩

private theorem dualRoundAccepts_bridge (x : DirectedCutInput) (ySolve yCut : Output)
    (hacc1 : SpectralSolveInput.accepts ⟨cutToSpectral x.1, cutToSpectral_valid x.2⟩ ySolve)
    (hI : (dvBuildRoundCore x.1 ySolve).Valid)
    (hr : dualRoundAccepts (dvBuildRoundCore x.1 ySolve) hI yCut) :
    DirectedCutInput.acceptsDual x yCut := by
  set d := x.1; have h := x.2
  obtain ⟨hlen, hbal, hexp⟩ := hr
  rw [dvBuildRoundCore_kappaReal] at hbal hexp
  rw [dvBuildRoundCore_deltaReal, dvBuildRoundCore_toEmbedding] at hexp
  have hbal' : 1 / (cutBalanceConst * d.effKappa) ≤
      min ((d.toMeasure h).measure (Output.cutSet yCut))
          ((d.toMeasure h).measure (Output.cutSet yCut)ᶜ) := by
    have hconst : (65536 : ℝ) * (512 * d.effKappa) = cutBalanceConst * d.effKappa := by
      unfold cutBalanceConst; ring
    rwa [hconst] at hbal
  refine ⟨hlen, hbal', fun hbi hπ hcV hcE => ?_⟩
  have hex := hexp hbi hπ hcV hcE
  have hemb_le : embedCost d.toDigraph (d.toCapacities h)
      (normalizeEmbed (d.toMeasure h) (Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve)) ≤
      (3 / 2 : ℝ) * d.targetGamma h + d.δ / 2 := by
    have h1 := hacc1.2.2.2.2.2.2.2.1
    have h2 := hacc1.2.2.2.2.2.2.2.2
    have hle := h1.trans h2
    rw [cutToSpectral_measure_eq h, cutToSpectral_capacities_eq h, cutToSpectral_eps_eq h,
      cutToSpectral_targetGamma_eq h] at hle
    have hdel : (cutToSpectral d).δ ≤ d.δ / 2 := by
      unfold DirectedSpectralData.δ DirectedCutData.δ cutToSpectral
      dsimp only
      have hs2 : (2 : ℝ) ≤ (cutToSpectralScale d : ℝ) := by
        exact_mod_cast cutToSpectralScale_ge_two h
      have hUpos : (0 : ℝ) < (d.U : ℝ) := by exact_mod_cast h.U_pos
      have hd1 : (1 : ℝ) ≤ (d.delta : ℝ) := by exact_mod_cast h.delta_pos
      have hmul : (1 : ℝ) * 2 ≤ (d.delta : ℝ) * (cutToSpectralScale d : ℝ) :=
        mul_le_mul hd1 hs2 (by norm_num) (by positivity)
      push_cast
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hmul, hUpos]
    change embedCost d.toDigraph (d.toCapacities h)
      (normalizeEmbed (d.toMeasure h)
        (Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve)) ≤ _ at hle
    linarith only [hle, hdel]
  have hgam_nn : 0 ≤ d.targetGamma h :=
    (h.toSpectralData_valid h.U_pos le_rfl).targetGamma_nonneg
  have hdel_nn : 0 ≤ d.δ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hinner : 2 * embedCost d.toDigraph (d.toCapacities h)
      (normalizeEmbed (d.toMeasure h) (Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve)) +
      d.δ ≤ 3 * (d.targetGamma h + d.δ) := by
    linarith only [hemb_le, hgam_nn, hdel_nn]
  have hsum_nn : 0 ≤ ∑ v : Fin d.n, (d.U : ℝ) / (d.cVNum v : ℝ) :=
    Finset.sum_nonneg fun v _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsqrt : Real.sqrt ((2 * embedCost d.toDigraph (d.toCapacities h)
      (normalizeEmbed (d.toMeasure h) (Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve)) +
      d.δ) * ∑ v : Fin d.n, (d.U : ℝ) / (d.cVNum v : ℝ)) ≤
      Real.sqrt (3 * (d.targetGamma h + d.δ) * ∑ v : Fin d.n, (d.U : ℝ) / (d.cVNum v : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hinner hsum_nn)
  have hfac_nn : 0 ≤ dualSignEdgeFactor d.m (512 * d.effKappa) :=
    dualSignEdgeFactor_nonneg d.m (512 * d.effKappa)
  have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hfac_nn)
    (Nat.cast_nonneg d.n : (0 : ℝ) ≤ (d.n : ℝ))
  change directedVertexExpansion d.toDigraph (d.toMeasure h) (Output.cutSet yCut) ≤
    64 * (dualSignEdgeFactor d.m (512 * d.effKappa) *
      Real.sqrt ((2 * embedCost d.toDigraph (d.toCapacities h)
        (normalizeEmbed (d.toMeasure h) (Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve)) +
        d.δ) * ∑ v : Fin d.n, (d.U : ℝ) / (d.cVNum v : ℝ)) / (d.n : ℝ)) + 64 * d.δ at hex
  change directedVertexExpansion d.toDigraph (d.toMeasure h) (Output.cutSet yCut) ≤
    64 * (dualSignEdgeFactor d.m (512 * d.effKappa) *
      Real.sqrt (3 * (d.targetGamma h + d.δ) * ∑ v : Fin d.n, (d.U : ℝ) / (d.cVNum v : ℝ)) / (d.n : ℝ)) +
    64 * d.δ
  linarith only [hex, hmul]

/-- **Unconditional Dual-Cost Near-Linear Monte Carlo Spectral Cut (`tDualCostSpectralCut`)**:
genuine `Õ(n + m)` Monte Carlo Word-RAM algorithm on `tdWordRAM [.less, .add, .sub, .mul, .div]`
solving `γ_κ` at the caller's arbitrary vertex costs `c` and rounding at exact uniform vertex
capacities `vertexCapacities G π`, with ZERO leftover hypotheses! -/
theorem tDualCostSpectralCut (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput DirectedCutInput.acceptsDual a :=
  tDualCostSpectralCut_of_dualRound a (roundCoreRegion_dualRound (a + 1)) dualRoundAccepts_bridge

/-! ## Section 4: Parameter-Free Unified Vertex Cut (`UnifiedVertexCutInput` & `tUnifiedVertexCut_of_dualRound`) -/

/-- Parameter-free rational input data for unified directed vertex cuts:
takes ONLY `(n, m, U, delta, tail, head)` with NO capacities and NO structural graph parameters. -/
structure UnifiedVertexCutData where
  n : ℕ
  m : ℕ
  U : ℕ
  delta : ℕ
  tail : Fin m → Fin n
  head : Fin m → Fin n

namespace UnifiedVertexCutData

/-- Validity constraints for `UnifiedVertexCutData`: `n ≥ 2`, `1 ≤ delta ≤ U`. -/
structure Valid (u : UnifiedVertexCutData) : Prop where
  n_ge_two : 2 ≤ u.n
  U_pos : 0 < u.U
  delta_pos : 0 < u.delta
  delta_le : u.delta ≤ u.U

/-- Scale parameter `R = 2 * (2 + n + m + U)`. -/
def R (u : UnifiedVertexCutData) : ℕ := 2 * (2 + u.n + u.m + u.U)

/-- Underlying digraph `G` on `Fin u.n` with `u.m` arcs. -/
def toDigraph (u : UnifiedVertexCutData) :
    Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph u.n u.m where
  tail := u.tail
  head := u.head

/-- Out-degree of vertex `v` in `u`. -/
def degOut (u : UnifiedVertexCutData) (v : Fin u.n) : ℕ :=
  (Finset.univ.filter fun e : Fin u.m => u.tail e = v).card

/-- Internal denominator scale `K = max 3 u.U`. -/
def K (u : UnifiedVertexCutData) : ℕ := max 3 u.U

/-- Target accuracy parameter `δ = delta / max 3 U` (equals `delta / U` for `3 ≤ U`,
and always `≤ delta / U`). -/
noncomputable def δEff (u : UnifiedVertexCutData) : ℝ := (u.delta : ℝ) / (u.K : ℝ)

/-- Canonical uniform-capacity `DirectedCutData` at `κ = 5/3` and uniform measure `π_unif`:
`cVNum v = K`, `U_eff = n * K`, `cENum = 0`, giving `toCapacities = vertexCapacities G π_unif`
identically! -/
def toUniformCutData (u : UnifiedVertexCutData) : DirectedCutData where
  n := u.n
  m := u.m
  U := u.n * u.K
  delta := u.delta * u.n
  kappaNum := 5
  kappaDen := 3
  tail := u.tail
  head := u.head
  piNum := fun _ => 1
  cVNum := fun _ => u.K
  cENum := fun _ => 0

/-- Canonical inverse-degree `DirectedCutData` at `κ = 5/3` and uniform measure `π_unif`:
`cVNum v = K * ((n + degOut v) / (degOut v + 1))`, `U_eff = n * K`, `cENum = 0`.
Always satisfies `K ≤ cVNum v ≤ U_eff ≤ U_eff^2` (even on multigraphs), and on any vertex with
`degOut v ≤ n` gives a factor-2 rational approximation to `1 / (degOut v + 1)`. -/
def toInvDegCutData (u : UnifiedVertexCutData) : DirectedCutData where
  n := u.n
  m := u.m
  U := u.n * u.K
  delta := u.delta * u.n
  kappaNum := 5
  kappaDen := 3
  tail := u.tail
  head := u.head
  piNum := fun _ => 1
  cVNum := fun v => u.K * ((u.n + u.degOut v) / (u.degOut v + 1))
  cENum := fun _ => 0

/-- One binary-search step for the integer cube root of `A`. -/
def natCbrtStep (A : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let mid := (p.1 + p.2) / 2
  if mid * mid * mid ≤ A then (mid, p.2) else (p.1, mid)

/-- Clamped integer cube root of `⌊n^3 / (d + 1)^2⌋` in `[1, n]`, computed by
`Nat.clog 2 (n + 1) + 1` binary-search steps starting from `(0, n + 1)`. -/
def degTwoThirdsQ (n d : ℕ) : ℕ :=
  let A := n * n * n / ((d + 1) * (d + 1))
  let q0 := ((natCbrtStep A)^[Nat.clog 2 (n + 1) + 1] (0, n + 1)).1
  if q0 ≤ 1 then 1 else if q0 ≤ n then q0 else n

/-- Canonical two-thirds-degree `DirectedCutData` (`p = 2/3`) at `κ = 5/3` and uniform measure
`π_unif`: `cVNum v = 2 * K * degTwoThirdsQ n (degOut v)`, `U_eff = n * K`, `cENum = 0`.
Always satisfies `2 * K ≤ cVNum v ≤ 2 * U_eff ≤ U_eff^2` (even on multigraphs), and on any
vertex with `degOut v + 1 ≤ n` satisfies
`(degOut v + 1)^{-2/3} ≤ cV(v) ≤ 2 * (degOut v + 1)^{-2/3}`! -/
def toDegTwoThirdsCutData (u : UnifiedVertexCutData) : DirectedCutData where
  n := u.n
  m := u.m
  U := u.n * u.K
  delta := u.delta * u.n
  kappaNum := 5
  kappaDen := 3
  tail := u.tail
  head := u.head
  piNum := fun _ => 1
  cVNum := fun v => 2 * u.K * degTwoThirdsQ u.n (u.degOut v)
  cENum := fun _ => 0

theorem natCbrtStep_spec (A : ℕ) : ∀ (t lo hi : ℕ),
    lo * lo * lo ≤ A → A < hi * hi * hi → hi - lo ≤ 2 ^ t →
    let q := ((natCbrtStep A)^[t] (lo, hi)).1
    q * q * q ≤ A ∧ A < (q + 1) * (q + 1) * (q + 1) := by
  intro t
  induction t with
  | zero =>
    intro lo hi hlo hhi hdiff
    have hlt : lo < hi := by
      by_contra hge
      have hle : hi ≤ lo := by omega
      have hcube : hi * hi * hi ≤ lo * lo * lo :=
        Nat.mul_le_mul (Nat.mul_le_mul hle hle) hle
      omega
    have heq : hi = lo + 1 := by simp at hdiff; omega
    subst heq
    exact ⟨hlo, hhi⟩
  | succ t ih =>
    intro lo hi hlo hhi hdiff
    rw [Function.iterate_succ_apply]
    unfold natCbrtStep
    dsimp only
    set mid := (lo + hi) / 2
    have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    split_ifs with hmid
    · refine ih mid hi hmid hhi ?_
      have : hi - mid ≤ 2 ^ t := by omega
      exact this
    · refine ih lo mid hlo (by omega) ?_
      have : mid - lo ≤ 2 ^ t := by omega
      exact this

theorem degTwoThirdsQ_bounds {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    1 ≤ degTwoThirdsQ n d ∧ degTwoThirdsQ n d ≤ n := by
  unfold degTwoThirdsQ
  dsimp only
  split_ifs <;> omega

theorem degTwoThirdsQ_spec {n d : ℕ} (hn : 2 ≤ n) (hd : d + 1 ≤ n) :
    let A := n * n * n / ((d + 1) * (d + 1))
    let q := degTwoThirdsQ n d
    1 ≤ q ∧ q ≤ n ∧ q * q * q ≤ A ∧ A < (q + 1) * (q + 1) * (q + 1) := by
  intro A
  set t := Nat.clog 2 (n + 1) + 1
  set q0 := ((natCbrtStep A)^[t] (0, n + 1)).1
  have hA_le : A ≤ n * n * n := Nat.div_le_self _ _
  have hlt_hi : A < (n + 1) * (n + 1) * (n + 1) := by
    have h1 : n * n * n < (n + 1) * (n + 1) * (n + 1) := by nlinarith
    omega
  have hdiff : (n + 1) - 0 ≤ 2 ^ t := by
    have hcl := Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
    have hmono : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ t :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  obtain ⟨hlo, hhi⟩ := natCbrtStep_spec A t 0 (n + 1) (Nat.zero_le A) hlt_hi hdiff
  change q0 * q0 * q0 ≤ A at hlo
  change A < (q0 + 1) * (q0 + 1) * (q0 + 1) at hhi
  have hq0_le : q0 ≤ n := by
    by_contra hgt
    have hge : n + 1 ≤ q0 := by omega
    have hcube : (n + 1) * (n + 1) * (n + 1) ≤ q0 * q0 * q0 :=
      Nat.mul_le_mul (Nat.mul_le_mul hge hge) hge
    omega
  have hA_ge : 1 ≤ A := by
    have hsq : (d + 1) * (d + 1) ≤ n * n := Nat.mul_le_mul hd hd
    have hmul : (d + 1) * (d + 1) * 1 ≤ n * n * n := by nlinarith
    exact Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos d)) |>.mpr
      (by linarith)
  have hq0_ge : 1 ≤ q0 := by
    by_contra hzero
    have h0 : q0 = 0 := by omega
    rw [h0] at hhi
    omega
  have hq_eq : degTwoThirdsQ n d = q0 := by
    unfold degTwoThirdsQ
    dsimp only
    change (if q0 ≤ 1 then 1 else if q0 ≤ n then q0 else n) = q0
    split_ifs <;> omega
  rw [hq_eq]
  exact ⟨hq0_ge, hq0_le, hlo, hhi⟩

theorem K_ge_three (u : UnifiedVertexCutData) : 3 ≤ u.K := le_max_left 3 u.U
theorem U_le_K (u : UnifiedVertexCutData) : u.U ≤ u.K := le_max_right 3 u.U

private theorem kappa_five_thirds_feasible {n : ℕ} (hn : 2 ≤ n) :
    ∀ v : Fin n, ((1 : ℕ) : ℝ) / ((∑ _ : Fin n, (1 : ℕ) : ℕ) : ℝ) ≤
      ((5 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) / (1 + ((5 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) := by
  intro _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    Nat.cast_one]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hnR
  have h2 : (1 : ℝ) / 2 ≤ (5 : ℝ) / 3 / (1 + (5 : ℝ) / 3) := by norm_num
  exact h1.trans h2

theorem toUniformCutData_valid {u : UnifiedVertexCutData} (h : u.Valid) :
    u.toUniformCutData.Valid where
  n_ge_two := h.n_ge_two
  U_pos := Nat.mul_pos (by have := h.n_ge_two; omega) (by have := u.K_ge_three; omega)
  delta_pos := Nat.mul_pos h.delta_pos (by have := h.n_ge_two; omega)
  delta_le := by
    dsimp only [toUniformCutData]
    have h1 : u.delta ≤ u.K := h.delta_le.trans u.U_le_K
    calc u.delta * u.n = u.n * u.delta := by ring
      _ ≤ u.n * u.K := Nat.mul_le_mul_left u.n h1
  kappaDen_pos := by dsimp only [toUniformCutData]; omega
  kappaDen_le := by
    dsimp only [toUniformCutData]
    have h1 := h.n_ge_two; have h2 := u.K_ge_three
    have h3 : 2 * 3 ≤ u.n * u.K := Nat.mul_le_mul h1 h2
    omega
  kappaNum_le := by
    dsimp only [toUniformCutData]
    have h1 := h.n_ge_two; have h2 := u.K_ge_three
    have h3 : 6 ≤ u.n * u.K := by
      calc 6 = 2 * 3 := by norm_num
        _ ≤ u.n * u.K := Nat.mul_le_mul h1 h2
    calc 5 ≤ 6 ^ 2 := by norm_num
      _ ≤ (u.n * u.K) ^ 2 := Nat.pow_le_pow_left h3 2
  kappa_ge_one _ := by dsimp only [toUniformCutData]; omega
  pi_pos _ := by dsimp only [toUniformCutData]; omega
  pi_le _ := by
    dsimp only [toUniformCutData]
    have h1 := h.n_ge_two; have h2 := u.K_ge_three
    have h3 : 1 ≤ u.n * u.K := Nat.mul_pos (by omega) (by omega)
    exact Nat.one_le_pow 2 _ h3
  cV_le _ := by
    dsimp only [toUniformCutData]
    have h1 := h.n_ge_two; have h2 := u.K_ge_three
    have hle : u.K ≤ u.n * u.K := Nat.le_mul_of_pos_left _ (by omega)
    have hsq : u.n * u.K ≤ (u.n * u.K) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
    exact hle.trans hsq
  cE_le _ := Nat.zero_le _
  arc_finite _ := Or.inl (by dsimp only [toUniformCutData]; have := u.K_ge_three; omega)
  kappa_feasible _ := by
    dsimp only [toUniformCutData, DirectedCutData.piTotal, DirectedCutData.κ]
    exact kappa_five_thirds_feasible h.n_ge_two

theorem toInvDegCutData_valid {u : UnifiedVertexCutData} (h : u.Valid) :
    u.toInvDegCutData.Valid where
  n_ge_two := h.n_ge_two
  U_pos := Nat.mul_pos (by have := h.n_ge_two; omega) (by have := u.K_ge_three; omega)
  delta_pos := Nat.mul_pos h.delta_pos (by have := h.n_ge_two; omega)
  delta_le := by
    dsimp only [toInvDegCutData]
    have h1 : u.delta ≤ u.K := h.delta_le.trans u.U_le_K
    calc u.delta * u.n = u.n * u.delta := by ring
      _ ≤ u.n * u.K := Nat.mul_le_mul_left u.n h1
  kappaDen_pos := by dsimp only [toInvDegCutData]; omega
  kappaDen_le := by
    dsimp only [toInvDegCutData]
    have h1 := h.n_ge_two; have h2 := u.K_ge_three
    have h3 : 2 * 3 ≤ u.n * u.K := Nat.mul_le_mul h1 h2
    omega
  kappaNum_le := by
    dsimp only [toInvDegCutData]
    have h1 := h.n_ge_two; have h2 := u.K_ge_three
    have h3 : 6 ≤ u.n * u.K := by
      calc 6 = 2 * 3 := by norm_num
        _ ≤ u.n * u.K := Nat.mul_le_mul h1 h2
    calc 5 ≤ 6 ^ 2 := by norm_num
      _ ≤ (u.n * u.K) ^ 2 := Nat.pow_le_pow_left h3 2
  kappa_ge_one _ := by dsimp only [toInvDegCutData]; omega
  pi_pos _ := by dsimp only [toInvDegCutData]; omega
  pi_le _ := by
    dsimp only [toInvDegCutData]
    have h1 := h.n_ge_two; have h2 := u.K_ge_three
    exact Nat.one_le_pow 2 _ (Nat.mul_pos (by omega) (by omega))
  cV_le v := by
    change u.K * ((u.n + u.degOut v) / (u.degOut v + 1)) ≤ (u.n * u.K) ^ 2
    have hn1 : 1 ≤ u.n := by have := h.n_ge_two; omega
    have hq_le : (u.n + u.degOut v) / (u.degOut v + 1) ≤ u.n := by
      refine Nat.div_le_of_le_mul ?_
      have hmul : u.degOut v ≤ u.degOut v * u.n := Nat.le_mul_of_pos_right _ hn1
      calc u.n + u.degOut v ≤ u.n + u.degOut v * u.n := Nat.add_le_add_left hmul _
        _ = (u.degOut v + 1) * u.n := by ring
    have h1 : u.K * ((u.n + u.degOut v) / (u.degOut v + 1)) ≤ u.n * u.K := by
      calc u.K * ((u.n + u.degOut v) / (u.degOut v + 1))
          ≤ u.K * u.n := Nat.mul_le_mul_left u.K hq_le
        _ = u.n * u.K := by ring
    exact h1.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  cE_le _ := Nat.zero_le _
  arc_finite e := Or.inl (by
    dsimp only [toInvDegCutData]
    have hK : 3 ≤ u.K := u.K_ge_three
    have hn : 2 ≤ u.n := h.n_ge_two
    have hq : 1 ≤ (u.n + u.degOut (u.head e)) / (u.degOut (u.head e) + 1) :=
      Nat.div_pos (by omega) (Nat.succ_pos _)
    have hpos : 0 < u.K * ((u.n + u.degOut (u.head e)) / (u.degOut (u.head e) + 1)) :=
      Nat.mul_pos (by omega) hq
    omega)
  kappa_feasible _ := by
    dsimp only [toInvDegCutData, DirectedCutData.piTotal, DirectedCutData.κ]
    exact kappa_five_thirds_feasible h.n_ge_two

theorem toUniformCutData_toMeasure {u : UnifiedVertexCutData} (h : u.Valid) (v : Fin u.n) :
    u.toUniformCutData.toMeasure (toUniformCutData_valid h) v = 1 / (u.n : ℝ) := by
  change ((1 : ℕ) : ℝ) / ((∑ _ : Fin u.n, (1 : ℕ) : ℕ) : ℝ) = (1 : ℝ) / (u.n : ℝ)
  simp

theorem toInvDegCutData_toMeasure {u : UnifiedVertexCutData} (h : u.Valid) (v : Fin u.n) :
    u.toInvDegCutData.toMeasure (toInvDegCutData_valid h) v = 1 / (u.n : ℝ) := by
  change ((1 : ℕ) : ℝ) / ((∑ _ : Fin u.n, (1 : ℕ) : ℕ) : ℝ) = (1 : ℝ) / (u.n : ℝ)
  simp

theorem toDegTwoThirdsCutData_valid {u : UnifiedVertexCutData} (h : u.Valid) :
    u.toDegTwoThirdsCutData.Valid where
  n_ge_two := h.n_ge_two
  U_pos := Nat.mul_pos (by have := h.n_ge_two; omega) (by have := u.K_ge_three; omega)
  delta_pos := Nat.mul_pos h.delta_pos (by have := h.n_ge_two; omega)
  delta_le := by
    dsimp only [toDegTwoThirdsCutData]
    have h1 : u.delta ≤ u.K := h.delta_le.trans u.U_le_K
    calc u.delta * u.n = u.n * u.delta := by ring
      _ ≤ u.n * u.K := Nat.mul_le_mul_left u.n h1
  kappaDen_pos := by dsimp only [toDegTwoThirdsCutData]; omega
  kappaDen_le := by
    dsimp only [toDegTwoThirdsCutData]
    have h1 := h.n_ge_two; have h2 := u.K_ge_three
    have h3 : 2 * 3 ≤ u.n * u.K := Nat.mul_le_mul h1 h2
    omega
  kappaNum_le := by
    dsimp only [toDegTwoThirdsCutData]
    have h1 := h.n_ge_two; have h2 := u.K_ge_three
    have h3 : 6 ≤ u.n * u.K := by
      calc 6 = 2 * 3 := by norm_num
        _ ≤ u.n * u.K := Nat.mul_le_mul h1 h2
    calc 5 ≤ 6 ^ 2 := by norm_num
      _ ≤ (u.n * u.K) ^ 2 := Nat.pow_le_pow_left h3 2
  kappa_ge_one _ := by dsimp only [toDegTwoThirdsCutData]; omega
  pi_pos _ := by dsimp only [toDegTwoThirdsCutData]; omega
  pi_le _ := by
    dsimp only [toDegTwoThirdsCutData]
    have h1 := h.n_ge_two; have h2 := u.K_ge_three
    exact Nat.one_le_pow 2 _ (Nat.mul_pos (by omega) (by omega))
  cV_le v := by
    change 2 * u.K * degTwoThirdsQ u.n (u.degOut v) ≤ (u.n * u.K) ^ 2
    have hq := (degTwoThirdsQ_bounds h.n_ge_two (u.degOut v)).2
    have h1 : 2 * u.K * degTwoThirdsQ u.n (u.degOut v) ≤ 2 * (u.n * u.K) := by
      calc 2 * u.K * degTwoThirdsQ u.n (u.degOut v)
          ≤ 2 * u.K * u.n := Nat.mul_le_mul_left (2 * u.K) hq
        _ = 2 * (u.n * u.K) := by ring
    have hnK : 2 ≤ u.n * u.K := by
      have h2 := h.n_ge_two; have h3 := u.K_ge_three; nlinarith
    have h2 : 2 * (u.n * u.K) ≤ (u.n * u.K) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right (u.n * u.K) hnK
    exact h1.trans h2
  cE_le _ := Nat.zero_le _
  arc_finite e := Or.inl (by
    dsimp only [toDegTwoThirdsCutData]
    have hK : 3 ≤ u.K := u.K_ge_three
    have hq : 1 ≤ degTwoThirdsQ u.n (u.degOut (u.head e)) :=
      (degTwoThirdsQ_bounds h.n_ge_two _).1
    have hpos : 0 < 2 * u.K * degTwoThirdsQ u.n (u.degOut (u.head e)) :=
      Nat.mul_pos (by omega) (by omega)
    omega)
  kappa_feasible _ := by
    dsimp only [toDegTwoThirdsCutData, DirectedCutData.piTotal, DirectedCutData.κ]
    exact kappa_five_thirds_feasible h.n_ge_two

theorem toDegTwoThirdsCutData_toMeasure {u : UnifiedVertexCutData} (h : u.Valid) (v : Fin u.n) :
    u.toDegTwoThirdsCutData.toMeasure (toDegTwoThirdsCutData_valid h) v = 1 / (u.n : ℝ) := by
  change ((1 : ℕ) : ℝ) / ((∑ _ : Fin u.n, (1 : ℕ) : ℕ) : ℝ) = (1 : ℝ) / (u.n : ℝ)
  simp

theorem toUniformCutData_toCapacities {u : UnifiedVertexCutData} (h : u.Valid) :
    u.toUniformCutData.toCapacities (toUniformCutData_valid h) =
      vertexCapacities u.toUniformCutData.toDigraph
        (u.toUniformCutData.toMeasure (toUniformCutData_valid h)) := by
  refine capacities_eq_of_fields (funext fun v => ?_) (funext fun e => ?_)
  · unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
      DirectedCutData.toSpectralData toUniformCutData vertexCapacities
    dsimp only
    have hK0 : u.K ≠ 0 := by have := u.K_ge_three; omega
    rw [if_neg hK0]
    congr 1
    change (u.K : ℝ) / ((u.n * u.K : ℕ) : ℝ) =
      ((1 : ℕ) : ℝ) / ((∑ _ : Fin u.n, (1 : ℕ) : ℕ) : ℝ)
    have hKR : (u.K : ℝ) ≠ 0 := by exact_mod_cast hK0
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      Nat.cast_one, Nat.cast_mul]
    rw [mul_comm, div_mul_eq_div_div, div_self hKR]
  · unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
      DirectedCutData.toSpectralData toUniformCutData vertexCapacities
    simp

theorem toUniformCutData_R_bounds {u : UnifiedVertexCutData} (h : u.Valid) :
    u.R ≤ u.toUniformCutData.R ∧ u.toUniformCutData.R ≤ 3 * u.R ^ 2 := by
  have hn : 2 ≤ u.n := h.n_ge_two
  have hK : u.K ≤ u.U + 3 := by unfold K; omega
  have hUK : u.U ≤ u.n * u.K := by
    calc u.U ≤ u.K := u.U_le_K
      _ ≤ u.n * u.K := Nat.le_mul_of_pos_left _ (by omega)
  have hlo : u.R ≤ u.toUniformCutData.R := by
    unfold R DirectedCutData.R toUniformCutData; dsimp only; omega
  have hhi : u.toUniformCutData.R ≤ 3 * u.R ^ 2 := by
    have hR : 4 ≤ u.R := by unfold R; omega
    have hnR : u.n ≤ u.R := by unfold R; omega
    have hKR : u.K ≤ u.R := by unfold R; omega
    have hnK : u.n * u.K ≤ u.R ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hnR hKR
    have hbase : 2 * (2 + u.n + u.m) ≤ u.R ^ 2 := by
      have h1 : 2 * (2 + u.n + u.m) ≤ u.R := by unfold R; omega
      exact h1.trans (Nat.le_self_pow (by decide : 2 ≠ 0) u.R)
    unfold DirectedCutData.R toUniformCutData; dsimp only
    omega
  exact ⟨hlo, hhi⟩

theorem toInvDegCutData_R_eq (u : UnifiedVertexCutData) :
    u.toInvDegCutData.R = u.toUniformCutData.R := rfl

theorem toDegTwoThirdsCutData_R_eq (u : UnifiedVertexCutData) :
    u.toDegTwoThirdsCutData.R = u.toUniformCutData.R := rfl

theorem toInvDegCutData_cV_ge_exact {u : UnifiedVertexCutData} (h : u.Valid) (v : Fin u.n) :
    1 / ((u.degOut v : ℝ) + 1) ≤
      (((u.n + u.degOut v) / (u.degOut v + 1) : ℕ) : ℝ) / (u.n : ℝ) := by
  set d := u.degOut v
  set q := (u.n + d) / (d + 1)
  have hn : 2 ≤ u.n := h.n_ge_two
  have hnR : (0 : ℝ) < (u.n : ℝ) := by exact_mod_cast (by omega : 0 < u.n)
  have hd1R : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hd1R hnR]
  have h1 := Nat.div_add_mod (u.n + d) (d + 1)
  have h2 : (u.n + d) % (d + 1) ≤ d := by
    have := Nat.mod_lt (u.n + d) (by omega : 0 < d + 1); omega
  have hnat : u.n ≤ q * (d + 1) := by
    have : (d + 1) * q = q * (d + 1) := by ring
    dsimp only [q] at this ⊢; omega
  have hreal : (u.n : ℝ) ≤ (q : ℝ) * ((d : ℝ) + 1) := by exact_mod_cast hnat
  linarith only [hreal]

theorem toDegTwoThirdsCutData_cV_approx {u : UnifiedVertexCutData} (h : u.Valid)
    (v : Fin u.n) (hdeg : u.degOut v + 1 ≤ u.n) :
    ((u.degOut v : ℝ) + 1) ^ (-(2 : ℝ) / (3 : ℕ)) ≤
      (u.toDegTwoThirdsCutData.cVNum v : ℝ) / (u.toDegTwoThirdsCutData.U : ℝ) ∧
    (u.toDegTwoThirdsCutData.cVNum v : ℝ) / (u.toDegTwoThirdsCutData.U : ℝ) ≤
      2 * ((u.degOut v : ℝ) + 1) ^ (-(2 : ℝ) / (3 : ℕ)) := by
  set d := u.degOut v
  set A := u.n * u.n * u.n / ((d + 1) * (d + 1))
  set q := degTwoThirdsQ u.n d
  obtain ⟨hq1, _, hq_le, hq_gt⟩ := degTwoThirdsQ_spec h.n_ge_two hdeg
  have hn : 2 ≤ u.n := h.n_ge_two
  have hK0 : u.K ≠ 0 := by have := u.K_ge_three; omega
  have hKR : (u.K : ℝ) ≠ 0 := by exact_mod_cast hK0
  have hnR : (0 : ℝ) < (u.n : ℝ) := by exact_mod_cast (by omega : 0 < u.n)
  have hx_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hcv_eq : (u.toDegTwoThirdsCutData.cVNum v : ℝ) / (u.toDegTwoThirdsCutData.U : ℝ) =
      (2 * (q : ℝ)) / (u.n : ℝ) := by
    change ((2 * u.K * q : ℕ) : ℝ) / ((u.n * u.K : ℕ) : ℝ) = (2 * (q : ℝ)) / (u.n : ℝ)
    push_cast
    field_simp [hKR, ne_of_gt hnR]
  rw [hcv_eq]
  have hA_mul_le : A * ((d + 1) * (d + 1)) ≤ u.n * u.n * u.n := Nat.div_mul_le_self _ _
  have hA_mul_gt : u.n * u.n * u.n < (A + 1) * ((d + 1) * (d + 1)) := by
    have h1 := Nat.div_add_mod (u.n * u.n * u.n) ((d + 1) * (d + 1))
    have h2 : (u.n * u.n * u.n) % ((d + 1) * (d + 1)) < (d + 1) * (d + 1) :=
      Nat.mod_lt (u.n * u.n * u.n) (Nat.mul_pos (by omega) (by omega))
    have h3 : (d + 1) * (d + 1) * A = A * ((d + 1) * (d + 1)) := by ring
    have h4 : (A + 1) * ((d + 1) * (d + 1)) = A * ((d + 1) * (d + 1)) + (d + 1) * (d + 1) := by ring
    dsimp only [A] at h3 h4 ⊢
    omega
  have hpow_eq : ((d : ℝ) + 1) ^ (-(2 : ℝ) / (3 : ℕ)) =
      (((d : ℝ) + 1) ^ (-(2 : ℝ))) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_mul (le_of_lt hx_pos)]
    congr 1; push_cast; ring
  change q * q * q ≤ A at hq_le
  change A < (q + 1) * (q + 1) * (q + 1) at hq_gt
  have hlo : ((d : ℝ) + 1) ^ (-(2 : ℝ) / (3 : ℕ)) ≤ (2 * (q : ℝ)) / (u.n : ℝ) := by
    have hcube_nat : u.n * u.n * u.n ≤ (2 * q) * (2 * q) * (2 * q) * ((d + 1) * (d + 1)) := by
      have hq2 : q + 1 ≤ 2 * q := by omega
      have hq2_cube : (q + 1) * (q + 1) * (q + 1) ≤ (2 * q) * (2 * q) * (2 * q) :=
        Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2
      have hA1 : A + 1 ≤ (2 * q) * (2 * q) * (2 * q) := by omega
      have hmul := Nat.mul_le_mul_right ((d + 1) * (d + 1)) hA1
      omega
    have hcube_R : ((u.n : ℝ) ^ 3) ≤ ((2 * (q : ℝ)) ^ 3) * (((d : ℝ) + 1) ^ 2) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hcube_nat
      push_cast at h
      linarith only [h]
    have hdiv : ((d : ℝ) + 1) ^ (-(2 : ℝ)) ≤ ((2 * (q : ℝ)) / (u.n : ℝ)) ^ (3 : ℝ) := by
      rw [Real.rpow_neg (le_of_lt hx_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        div_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num at hcube_R ⊢
      linarith only [hcube_R]
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hx_pos) _) hdiv (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← hpow_eq, ← Real.rpow_mul (by positivity)] at hr
    simpa [show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num] using hr
  have hhi : (2 * (q : ℝ)) / (u.n : ℝ) ≤ 2 * ((d : ℝ) + 1) ^ (-(2 : ℝ) / (3 : ℕ)) := by
    have hcube_nat : q * q * q * ((d + 1) * (d + 1)) ≤ u.n * u.n * u.n := by
      exact (Nat.mul_le_mul_right ((d + 1) * (d + 1)) hq_le).trans hA_mul_le
    have hcube_R : (q : ℝ) ^ 3 * ((d : ℝ) + 1) ^ 2 ≤ (u.n : ℝ) ^ 3 := by
      have h := (Nat.cast_le (α := ℝ)).mpr hcube_nat
      push_cast at h
      linarith only [h]
    have hdiv : ((q : ℝ) / (u.n : ℝ)) ^ (3 : ℝ) ≤ ((d : ℝ) + 1) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hx_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        div_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hcube_R]
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hdiv (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← hpow_eq, ← Real.rpow_mul (by positivity)] at hr
    have hq_le_rpow : (q : ℝ) / (u.n : ℝ) ≤ ((d : ℝ) + 1) ^ (-(2 : ℝ) / (3 : ℕ)) := by
      simpa [show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num] using hr
    rw [show (2 * (q : ℝ)) / (u.n : ℝ) = 2 * ((q : ℝ) / (u.n : ℝ)) by ring]
    linarith only [hq_le_rpow]
  exact ⟨hlo, hhi⟩

theorem toInvDegCutData_cV_approx {u : UnifiedVertexCutData} (h : u.Valid)
    (v : Fin u.n) (hdeg : u.degOut v ≤ u.n) :
    (u.toInvDegCutData.toCapacities (toInvDegCutData_valid h)).cV v =
      some (((u.n + u.degOut v) / (u.degOut v + 1) : ℕ) / (u.n : ℝ)) ∧
    1 / (2 * ((u.degOut v : ℝ) + 1)) ≤
      (((u.n + u.degOut v) / (u.degOut v + 1) : ℕ) : ℝ) / (u.n : ℝ) ∧
    (((u.n + u.degOut v) / (u.degOut v + 1) : ℕ) : ℝ) / (u.n : ℝ) ≤
      2 / ((u.degOut v : ℝ) + 1) := by
  set d := u.degOut v
  set q := (u.n + d) / (d + 1)
  have hn : 2 ≤ u.n := h.n_ge_two
  have hq1 : 1 ≤ q := Nat.div_pos (by omega) (Nat.succ_pos _)
  have hK0 : u.K ≠ 0 := by have := u.K_ge_three; omega
  have hKq0 : u.K * q ≠ 0 := Nat.mul_ne_zero hK0 (by omega)
  have hKR : (u.K : ℝ) ≠ 0 := by exact_mod_cast hK0
  have hnR : (0 : ℝ) < (u.n : ℝ) := by exact_mod_cast (by omega : 0 < u.n)
  have hd1R : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hcap : (u.toInvDegCutData.toCapacities (toInvDegCutData_valid h)).cV v =
      some ((q : ℝ) / (u.n : ℝ)) := by
    unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
      DirectedCutData.toSpectralData toInvDegCutData
    dsimp only
    rw [if_neg hKq0]
    congr 1
    push_cast
    dsimp only [q, d]
    field_simp [hKR, ne_of_gt hnR]
  have hdiv_le : q * (d + 1) ≤ u.n + d := Nat.div_mul_le_self (u.n + d) (d + 1)
  have hdiv_lt : u.n + d < (q + 1) * (d + 1) := by
    have h1 := Nat.div_add_mod (u.n + d) (d + 1)
    have h2 : (u.n + d) % (d + 1) < d + 1 := Nat.mod_lt (u.n + d) (Nat.succ_pos d)
    have h3 : (d + 1) * q = q * (d + 1) := by ring
    have h4 : (q + 1) * (d + 1) = q * (d + 1) + (d + 1) := by ring
    dsimp only [q] at h3 h4 ⊢
    omega
  have hlo : 1 / (2 * ((d : ℝ) + 1)) ≤ (q : ℝ) / (u.n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hnR]
    have h2q : u.n ≤ 2 * q * (d + 1) := by
      have : q + 1 ≤ 2 * q := by omega
      have hmul : (q + 1) * (d + 1) ≤ (2 * q) * (d + 1) := Nat.mul_le_mul_right _ this
      omega
    have h2qR : (u.n : ℝ) ≤ 2 * (q : ℝ) * ((d : ℝ) + 1) := by exact_mod_cast h2q
    linarith only [h2qR]
  have hhi : (q : ℝ) / (u.n : ℝ) ≤ 2 / ((d : ℝ) + 1) := by
    rw [div_le_div_iff₀ hnR hd1R]
    have hq2 : q * (d + 1) ≤ 2 * u.n := by omega
    have hq2R : (q : ℝ) * ((d : ℝ) + 1) ≤ 2 * (u.n : ℝ) := by exact_mod_cast hq2
    linarith only [hq2R]
  exact ⟨hcap, hlo, hhi⟩

/-- Flat 2-section encoding of `UnifiedVertexCutData`:
section 0 = `[[n, m, U, delta]]`, section 1 = `m` rows `[tail e, head e]`. -/
def sections (u : UnifiedVertexCutData) : List (List (List ℕ)) :=
  [[[u.n, u.m, u.U, u.delta]],
   List.ofFn fun e : Fin u.m => [(u.tail e).val, (u.head e).val]]

theorem sections_injective : Function.Injective sections := by
  intro a b hab
  unfold sections at hab
  simp only [List.cons.injEq, and_true] at hab
  rcases hab with ⟨hhdr, harcs⟩
  have hn : a.n = b.n := hhdr.1
  have hm : a.m = b.m := hhdr.2.1
  have hU : a.U = b.U := hhdr.2.2.1
  have hd : a.delta = b.delta := hhdr.2.2.2
  cases a; cases b
  dsimp only at hn hm hU hd
  subst hn; subst hm; subst hU; subst hd
  congr 1
  · funext e
    have h1 := congrArg (fun l => l.getD e.val []) harcs
    rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getD_eq_getElem _ _ (by simp [e.isLt]),
      List.getElem_ofFn, List.getElem_ofFn] at h1
    simp only [List.cons.injEq, and_true] at h1
    exact Fin.ext h1.1
  · funext e
    have h1 := congrArg (fun l => l.getD e.val []) harcs
    rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getD_eq_getElem _ _ (by simp [e.isLt]),
      List.getElem_ofFn, List.getElem_ofFn] at h1
    simp only [List.cons.injEq, and_true] at h1
    exact Fin.ext h1.2

/-- Trivial valid witness for `PublicInput UnifiedVertexCutInput`. -/
def emptyData : UnifiedVertexCutData where
  n := 2
  m := 0
  U := 1
  delta := 1
  tail := Fin.elim0
  head := Fin.elim0

theorem emptyData_valid : emptyData.Valid where
  n_ge_two := le_rfl
  U_pos := by dsimp only [emptyData]; omega
  delta_pos := by dsimp only [emptyData]; omega
  delta_le := le_rfl

/-- Flat word-RAM representation of `UnifiedVertexCutData`. -/
abbrev UnifiedFlat := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)

def toFlat (u : UnifiedVertexCutData) : UnifiedFlat :=
  ((u.n, u.m, u.U, u.delta),
   (List.ofFn fun e : Fin u.m => (u.tail e).val,
    List.ofFn fun e : Fin u.m => (u.head e).val))

end UnifiedVertexCutData

/-- Valid parameter-free inputs for unified directed vertex cuts (`tUnifiedVertexCut_of_dualRound`). -/
abbrev UnifiedVertexCutInput := {u : UnifiedVertexCutData // u.Valid}

noncomputable instance : PublicInput UnifiedVertexCutInput where
  encode x := x.1.sections
  injective _ _ h := Subtype.ext (UnifiedVertexCutData.sections_injective h)
  witness := ⟨UnifiedVertexCutData.emptyData, UnifiedVertexCutData.emptyData_valid⟩
  R x := x.1.R
  size x := x.1.n + x.1.m + 1

def UnifiedVertexCutInput.toUniformCutInput (x : UnifiedVertexCutInput) : DirectedCutInput :=
  ⟨x.1.toUniformCutData, UnifiedVertexCutData.toUniformCutData_valid x.2⟩

def UnifiedVertexCutInput.toInvDegCutInput (x : UnifiedVertexCutInput) : DirectedCutInput :=
  ⟨x.1.toInvDegCutData, UnifiedVertexCutData.toInvDegCutData_valid x.2⟩

def UnifiedVertexCutInput.toDegTwoThirdsCutInput (x : UnifiedVertexCutInput) : DirectedCutInput :=
  ⟨x.1.toDegTwoThirdsCutData, UnifiedVertexCutData.toDegTwoThirdsCutData_valid x.2⟩

/-- **Unified Vertex Cut Acceptance Predicate (3 Branches, `p ∈ {0, 1, 2/3}`)**:
returns a balanced vertex cut `S = Output.cutSet y` (`min(π_unif(S), π_unif(Sᶜ)) ≥ 3 / (5 · cutBalanceConst)`)
whose out-boundary `min |∂⁺ S| |∂⁺ Sᶜ|` is simultaneously `≤` ALL THREE branches:
(1) uniform-capacity spectral cut (`DirectedCutInput.accepts x.toUniformCutInput`),
(2) inverse-degree dual-cost spectral cut (`AcceptsDual x.toInvDegCutInput`, `p = 1`), and
(3) two-thirds-degree dual-cost spectral cut (`AcceptsDual x.toDegTwoThirdsCutInput`, `p = 2/3`)! -/
def UnifiedVertexCutInput.accepts (AcceptsDual : DirectedCutInput → Output → Prop)
    (x : UnifiedVertexCutInput) (y : Output) : Prop :=
  let G := x.1.toDigraph
  let S : Finset (Fin x.1.n) := Output.cutSet y
  y.2.2.1.length = x.1.n ∧
    3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
    (∃ y1 : Output, DirectedCutInput.accepts x.toUniformCutInput y1 ∧
      min (G.outBoundary S).card (G.outBoundary Sᶜ).card ≤
        min (G.outBoundary (Output.cutSet (n := x.1.n) y1)).card
            (G.outBoundary (Output.cutSet (n := x.1.n) y1)ᶜ).card) ∧
    (∃ y2 : Output, AcceptsDual x.toInvDegCutInput y2 ∧
      min (G.outBoundary S).card (G.outBoundary Sᶜ).card ≤
        min (G.outBoundary (Output.cutSet (n := x.1.n) y2)).card
            (G.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card) ∧
    (∃ y3 : Output, AcceptsDual x.toDegTwoThirdsCutInput y3 ∧
      min (G.outBoundary S).card (G.outBoundary Sᶜ).card ≤
        min (G.outBoundary (Output.cutSet (n := x.1.n) y3)).card
            (G.outBoundary (Output.cutSet (n := x.1.n) y3)ᶜ).card)

/-! ### Encoding Bounds & `O(m)` Stream Parser for `UnifiedVertexCutData` -/

private theorem unified_encode_eq (u : UnifiedVertexCutData) :
    Formalgo.Code.encode (Value := ℕ) u.sections =
      [2, 1, 4, u.n, u.m, u.U, u.delta, u.m] ++
        (List.ofFn fun e : Fin u.m => [2, (u.tail e).val, (u.head e).val]).flatten := by
  have hflat : ∀ (rows : List (List ℕ)),
      Formalgo.Code.encode (Value := ℕ) rows =
        rows.length :: (rows.map fun r => r.length :: r).flatten := by
    intro rows
    change rows.length :: rows.flatMap (Formalgo.Code.encode (Value := ℕ)) = _
    congr 1
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]
      rw [dvCode_encode_listNat]
  change (u.sections).length :: (u.sections).flatMap (Formalgo.Code.encode (Value := ℕ)) = _
  unfold UnifiedVertexCutData.sections
  simp only [List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [hflat [[u.n, u.m, u.U, u.delta]], hflat (List.ofFn fun e : Fin u.m => [(u.tail e).val, (u.head e).val])]
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.length_ofFn, List.map_ofFn, Function.comp_def,
    List.cons_append, List.nil_append]

private theorem unified_encode_len_eq (u : UnifiedVertexCutData) :
    (Formalgo.Code.encode (Value := ℕ) u.sections).length = 8 + 3 * u.m := by
  rw [unified_encode_eq, List.length_append]
  have h1 : ([2, 1, 4, u.n, u.m, u.U, u.delta, u.m] : List ℕ).length = 8 := rfl
  have h2 : ((List.ofFn fun e : Fin u.m => [2, (u.tail e).val, (u.head e).val]).flatten).length =
      3 * u.m := by
    have haux : ∀ (k : ℕ) (f : Fin k → List ℕ), (∀ i, (f i).length = 3) →
        ((List.ofFn f).flatten).length = 3 * k := by
      intro k
      induction k with
      | zero => intro _ _; simp
      | succ k ih =>
        intro f hf
        rw [List.ofFn_succ, List.flatten_cons, List.length_append, hf 0,
          ih (fun i => f i.succ) (fun i => hf i.succ)]
        ring
    exact haux u.m _ (fun _ => rfl)
  rw [h1, h2]

private theorem unified_encode_metric_le (x : UnifiedVertexCutInput) :
    inputMetric (PublicInput.encode x) ≤ 20 * (PublicInput.R x + PublicInput.size x + 2) ^ 2 := by
  set u := x.1
  have h := x.2
  refine dvInputMetric_le_of_code_le (PublicInput.encode x)
    (20 * (PublicInput.R x + PublicInput.size x + 2) ^ 2) ?_ ?_
  · change (Formalgo.Code.encode (Value := ℕ) u.sections).length ≤ _
    rw [unified_encode_len_eq]
    have hsz : u.m ≤ PublicInput.size x := by change u.m ≤ u.n + u.m + 1; omega
    have h1 : 1 ≤ PublicInput.R x + PublicInput.size x + 2 := by omega
    have hsq : PublicInput.R x + PublicInput.size x + 2 ≤
        (PublicInput.R x + PublicInput.size x + 2) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
    omega
  · intro w hw
    change w ∈ Formalgo.Code.encode (Value := ℕ) u.sections at hw
    rw [unified_encode_eq] at hw
    have hR : 4 ≤ PublicInput.R x := by change 4 ≤ 2 * (2 + u.n + u.m + u.U); omega
    have hsq : PublicInput.R x + PublicInput.size x + 2 ≤
        (PublicInput.R x + PublicInput.size x + 2) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
    have hnR : u.n ≤ PublicInput.R x := by change u.n ≤ 2 * (2 + u.n + u.m + u.U); omega
    have hmR : u.m ≤ PublicInput.R x := by change u.m ≤ 2 * (2 + u.n + u.m + u.U); omega
    have hUR : u.U ≤ PublicInput.R x := by change u.U ≤ 2 * (2 + u.n + u.m + u.U); omega
    have hdR : u.delta ≤ PublicInput.R x := h.delta_le.trans hUR
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatten,
      List.mem_ofFn] at hw
    rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, ⟨e, rfl⟩, he⟩
    all_goals try omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · omega
    · have := (u.tail e).isLt; omega
    · have := (u.head e).isLt; omega

private theorem unified_flatten_getElem (u : UnifiedVertexCutData) (e : Fin u.m) :
    let flat := (List.ofFn fun i : Fin u.m => [2, (u.tail i).val, (u.head i).val]).flatten
    flat.getD (3 * e.val + 1) 0 = (u.tail e).val ∧
    flat.getD (3 * e.val + 2) 0 = (u.head e).val := by
  have haux : ∀ (k : ℕ) (f g : Fin k → ℕ) (i : Fin k),
      let fl := (List.ofFn fun e : Fin k => [2, f e, g e]).flatten
      fl.getD (3 * i.val + 1) 0 = f i ∧ fl.getD (3 * i.val + 2) 0 = g i := by
    intro k
    induction k with
    | zero => intro _ _ i; exact Fin.elim0 i
    | succ k ih =>
      intro f g i
      refine Fin.cases ?_ ?_ i
      · simp [List.ofFn_succ]
      · intro j
        have hrec := ih (fun e => f e.succ) (fun e => g e.succ) j
        dsimp only at hrec ⊢
        rw [List.ofFn_succ, List.flatten_cons]
        have h1 : 3 * (j.succ).val + 1 = 3 + (3 * j.val + 1) := by simp; ring
        have h2 : 3 * (j.succ).val + 2 = 3 + (3 * j.val + 2) := by simp; ring
        rw [h1, h2]
        have hdrop3 : ∀ (a b c : ℕ) (L : List ℕ) (t : ℕ),
            ([a, b, c] ++ L).getD (3 + t) 0 = L.getD t 0 := by
          intro a b c L t
          rw [show 3 + t = t + 1 + 1 + 1 by omega]
          simp [List.getD]
        rw [hdrop3, hdrop3]
        exact hrec
  exact haux u.m (fun i => (u.tail i).val) (fun i => (u.head i).val) e

/-- Pure stream parser `List ℕ → UnifiedFlat`. -/
def parseUnifiedVertexCut (raw : List ℕ) : UnifiedVertexCutData.UnifiedFlat :=
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let U := raw.getD 5 0
  let delta := raw.getD 6 0
  let tail := (List.range m).map fun e => raw.getD (8 + 3 * e + 1) 0
  let head := (List.range m).map fun e => raw.getD (8 + 3 * e + 2) 0
  ((n, m, U, delta), (tail, head))

theorem parseUnifiedVertexCut_eq (u : UnifiedVertexCutData) :
    parseUnifiedVertexCut (Formalgo.Code.encode (Value := ℕ) u.sections) = u.toFlat := by
  have henc := unified_encode_eq u
  set hdr : List ℕ := [2, 1, 4, u.n, u.m, u.U, u.delta, u.m]
  set flat := (List.ofFn fun e : Fin u.m => [2, (u.tail e).val, (u.head e).val]).flatten
  have hget : ∀ idx : ℕ, (hdr ++ flat).getD (8 + idx) 0 = flat.getD idx 0 := by
    intro idx
    by_cases hlt : idx < flat.length
    · rw [List.getD_eq_getElem _ _ (by simp [hdr]; omega),
        List.getElem_append_right (by simp [hdr]),
        List.getD_eq_getElem _ _ hlt]
      simp [hdr]
    · rw [List.getD_eq_default _ _ (by simp [hdr]; omega),
        List.getD_eq_default _ _ (by omega)]
  unfold parseUnifiedVertexCut UnifiedVertexCutData.toFlat
  rw [henc]
  dsimp only [hdr, flat]
  have h3 : (hdr ++ flat).getD 3 0 = u.n := rfl
  have h4 : (hdr ++ flat).getD 4 0 = u.m := rfl
  have h5 : (hdr ++ flat).getD 5 0 = u.U := rfl
  have h6 : (hdr ++ flat).getD 6 0 = u.delta := rfl
  rw [h3, h4, h5, h6]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · apply List.ext_getElem (by simp)
    intro i hi1 _
    have hi : i < u.m := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [show 8 + 3 * i + 1 = 8 + (3 * i + 1) by omega, hget]
    exact (unified_flatten_getElem u ⟨i, hi⟩).1
  · apply List.ext_getElem (by simp)
    intro i hi1 _
    have hi : i < u.m := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [show 8 + 3 * i + 2 = 8 + (3 * i + 2) by omega, hget]
    exact (unified_flatten_getElem u ⟨i, hi⟩).2

private abbrev UParseState := (ℕ × ℕ × ℕ × ℕ) × List ℕ
private def uTailWord (s : UParseState) (e : ℕ) : ℕ := s.2.getD (8 + 3 * e + 1) 0
private def uHeadWord (s : UParseState) (e : ℕ) : ℕ := s.2.getD (8 + 3 * e + 2) 0
private def uArcWork (s : UParseState) : ℕ := 3 * s.1.2.1 + 4
private instance : Growth uArcWork := by unfold uArcWork; infer_instance

private noncomputable def uTailReg :
    VerifiedRegion (fun s : UParseState => (s, (List.range s.1.2.1).map (uTailWord s))) :=
  verified_bounded(Algorithm.fillRows (fun s : UParseState => s.1.2.1) uTailWord,
    uArcWork, fill_cost (fun s : UParseState => s.1.2.1) uTailWord)

private noncomputable def uHeadReg :
    VerifiedRegion (fun s : UParseState => (s, (List.range s.1.2.1).map (uHeadWord s))) :=
  verified_bounded(Algorithm.fillRows (fun s : UParseState => s.1.2.1) uHeadWord,
    uArcWork, fill_cost (fun s : UParseState => s.1.2.1) uHeadWord)

/-- Compiled `O(m + 1)` stream parser for `UnifiedVertexCutData`. -/
noncomputable def parseUnifiedVertexCutRegion : VerifiedRegion parseUnifiedVertexCut :=
  ((verified_moving_action (fun raw : List ℕ =>
      (((raw.getD 3 0, raw.getD 4 0, raw.getD 5 0, raw.getD 6 0), raw) : UParseState)))
    |>.thenDo uTailReg
    |>.thenDo (uHeadReg.first (List ℕ))
    |>.thenDo (verified_moving_action (fun z : (UParseState × List ℕ) × List ℕ =>
      ((z.1.1.1, (z.2, z.1.2)) : UnifiedVertexCutData.UnifiedFlat))))
    |>.congr (fun _ => rfl)

theorem parseUnifiedVertexCutRegion_cost (raw : List ℕ) :
    parseUnifiedVertexCutRegion.plan.cost raw ≤ 6 * raw.getD 4 0 + 12 := by
  dsimp only [parseUnifiedVertexCutRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((1 + (3 * raw.getD 4 0 + 4)) + (3 * raw.getD 4 0 + 4)) + 1 ≤ _
  omega

/-! ### Compiled `O(n + m)` Builders for `toUniformCutData` and `toInvDegCutData` -/

private def uConstWord (z : ℕ × ℕ) (_i : ℕ) : ℕ := z.2
private def uConstWork (z : ℕ × ℕ) : ℕ := 3 * z.1 + 4
private instance : Growth uConstWork := by unfold uConstWork; infer_instance

private noncomputable def uConstArrReg :
    VerifiedRegion (fun z : ℕ × ℕ => (z, (List.range z.1).map (uConstWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × ℕ => z.1) uConstWord,
    uConstWork, fill_cost (fun z : ℕ × ℕ => z.1) uConstWord)

private theorem uConstArr_eq (n c : ℕ) :
    (List.range n).map (uConstWord (n, c)) = List.replicate n c := by
  apply List.ext_getElem (by simp)
  intro i _ _; simp [uConstWord]

/-- Pure flat builder converting `UnifiedFlat` into `(u.toUniformCutData.toFlat, uf)`. -/
def unifiedBuildUniformKeepFn (uf : UnifiedVertexCutData.UnifiedFlat) :
    DirectedCutFlat × UnifiedVertexCutData.UnifiedFlat :=
  let n := uf.1.1; let m := uf.1.2.1; let U := uf.1.2.2.1; let delta := uf.1.2.2.2
  let K := if 3 ≤ U then U else 3
  let tail := (List.range m).map fun e => uf.2.1.getD e 0
  let head := (List.range m).map fun e => uf.2.2.getD e 0
  let cE := List.replicate m 0
  let piN := List.replicate n 1
  let cV := List.replicate n K
  (((n, m, n * K, delta * n, 5, 3), (tail, head, cE, piN, cV)), uf)

theorem unifiedBuildUniformKeepFn_eq (u : UnifiedVertexCutData) :
    unifiedBuildUniformKeepFn u.toFlat = (DirectedCutData.toFlat u.toUniformCutData, u.toFlat) := by
  have hK : (if 3 ≤ u.U then u.U else 3) = u.K := by
    unfold UnifiedVertexCutData.K; split_ifs <;> omega
  have htail : (List.range u.m).map (fun e => (List.ofFn fun i : Fin u.m => (u.tail i).val).getD e 0) =
      List.ofFn fun i : Fin u.m => (u.tail i).val := by
    apply List.ext_getElem (by simp)
    intro i hi1 _; have hi : i < u.m := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  have hhead : (List.range u.m).map (fun e => (List.ofFn fun i : Fin u.m => (u.head i).val).getD e 0) =
      List.ofFn fun i : Fin u.m => (u.head i).val := by
    apply List.ext_getElem (by simp)
    intro i hi1 _; have hi : i < u.m := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  have hcE : List.replicate u.m 0 = List.ofFn (fun _ : Fin u.m => (0 : ℕ)) := by
    apply List.ext_getElem (by simp); intro i _ _; simp
  have hpi : List.replicate u.n 1 = List.ofFn (fun _ : Fin u.n => (1 : ℕ)) := by
    apply List.ext_getElem (by simp); intro i _ _; simp
  have hcV : List.replicate u.n u.K = List.ofFn (fun _ : Fin u.n => u.K) := by
    apply List.ext_getElem (by simp); intro i _ _; simp
  unfold unifiedBuildUniformKeepFn UnifiedVertexCutData.toFlat
    DirectedCutData.toFlat UnifiedVertexCutData.toUniformCutData
  dsimp only
  rw [hK, htail, hhead, hcE, hpi, hcV]

/-- Compiled `O(n + m + 1)` region building `(toUniformCutData.toFlat, uf)` (zero array aliasing). -/
noncomputable def unifiedBuildUniformKeepReg : VerifiedRegion unifiedBuildUniformKeepFn :=
  ((verified_moving_action (fun uf : UnifiedVertexCutData.UnifiedFlat =>
      ((uf.1.2.1, uf.2.1), (uf.1, uf.2.2))))
    |>.thenDo (dualCopyArrReg.first ((ℕ × ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × List ℕ) × ((ℕ × ℕ × ℕ × ℕ) × List ℕ) =>
        ((z.2.1.2.1, z.2.2), (z.1.2, z.2.1, z.1.1.2))))
    |>.thenDo (dualCopyArrReg.first (List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × List ℕ) × (List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) =>
        let uf : UnifiedVertexCutData.UnifiedFlat := (z.2.2.1, (z.2.2.2, z.1.1.2))
        (uf.1.2.1, (z.2.1, z.1.2, uf))))
    |>.thenDo (dualZeroNatReg.first (List ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) × (List ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat) =>
        ((z.2.2.2.1.1, (1 : ℕ)), (z.2.1, z.2.2.1, z.1.2, z.2.2.2))))
    |>.thenDo (uConstArrReg.first (List ℕ × List ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × ℕ) × List ℕ) × (List ℕ × List ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat) =>
        let U := z.2.2.2.2.1.2.2.1
        let K := if 3 ≤ U then U else 3
        ((z.2.2.2.2.1.1, K), (z.2.1, z.2.2.1, z.2.2.2.1, z.1.2, z.2.2.2.2))))
    |>.thenDo (uConstArrReg.first
      (List ℕ × List ℕ × List ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × ℕ) × List ℕ) ×
          (List ℕ × List ℕ × List ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat) =>
        let uf := z.2.2.2.2.2
        let n := uf.1.1; let m := uf.1.2.1; let U := uf.1.2.2.1; let delta := uf.1.2.2.2
        let K := if 3 ≤ U then U else 3
        ((((n, m, n * K, delta * n, 5, 3),
          (z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.1.2)) : DirectedCutFlat), uf))))
    |>.congr (fun uf => by
      unfold unifiedBuildUniformKeepFn
      dsimp only
      have hc1 : dualCopyWord (uf.1.2.1, uf.2.1) = fun e => uf.2.1.getD e 0 := rfl
      have hc2 : dualCopyWord (uf.1.2.1, uf.2.2) = fun e => uf.2.2.getD e 0 := rfl
      rw [hc1, hc2, dualZeroNat_eq, uConstArr_eq, uConstArr_eq])

theorem unifiedBuildUniformKeepReg_cost (uf : UnifiedVertexCutData.UnifiedFlat) :
    unifiedBuildUniformKeepReg.plan.cost uf ≤ 6 * uf.1.1 + 9 * uf.1.2.1 + 30 := by
  dsimp only [unifiedBuildUniformKeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set n := uf.1.1; set m := uf.1.2.1
  change ((((((((((1 + (3 * m + 4)) + 1) + (3 * m + 4)) + 1) + (3 * m + 4)) + 1) +
    (3 * n + 4)) + 1) + (3 * n + 4)) + 1) ≤ _
  omega

/-- Out-degree counting `Countdown` loop (`O(m)`). -/
private abbrev UDegState := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ)
private def uDegRem (s : UDegState) : ℕ := s.1.1
private def uDegFlag (_ : UDegState) : ℕ := 0
private def uDegStep (s : UDegState) : UDegState :=
  let rem := s.1.1; let e := s.1.2.1; let cap := s.1.2.2
  let tail := s.2.1; let deg := s.2.2
  let v := tail.getD e 0
  let cur := deg.getD v 0
  let nxt := if cur + 1 ≤ cap then cur + 1 else cap
  ((rem - 1, e + 1, cap), (tail, deg.set v nxt))

private noncomputable def uDegStepReg : VerifiedRegion uDegStep := verified_moving_action(uDegStep)
private noncomputable def uDegProbe : CheckedProbe (Countdown.more uDegRem uDegFlag) :=
  compile_checked_probe(Countdown.more uDegRem uDegFlag)
private instance : Growth uDegRem := by unfold uDegRem; infer_instance

private def uDegBound : IterationBound (Kernel.call uDegStep uDegStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧ SizeOK m s.1.2.2 ∧
    SizeOK m s.2.1 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hrem, h1'⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨he, hcap⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨htail, hdeg⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp hrem; omega
    exact ⟨hm, hrem.widen (by omega), he.widen (by omega), hcap, htail, hdeg⟩
  step := by
    intro m t s y _ hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, he, hcap, htail, hdeg⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hev := SizeOK.nat_iff.mp he
    have hcapv := SizeOK.nat_iff.mp hcap
    unfold uDegStep; dsimp only
    have hnxt : SizeOK m (if s.2.2.getD (s.2.1.getD s.1.2.1 0) 0 + 1 ≤ s.1.2.2
        then s.2.2.getD (s.2.1.getD s.1.2.1 0) 0 + 1 else s.1.2.2) := by
      split_ifs <;> exact SizeOK.nat_iff.mpr (by omega)
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hcap,
      htail, SizeOK.rowSet hdeg hnxt⟩
  fits := by
    intro m t s hm1 hst
    obtain ⟨_, hrem, he, hcap, htail, hdeg⟩ := hst
    change SizeOK (m + 2 * t) s
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
      SizeOK.pair_iff.mpr ⟨he.widen (by omega), hcap.widen (by omega)⟩⟩,
      SizeOK.pair_iff.mpr ⟨htail.widen (by omega), hdeg.widen (by omega)⟩⟩

private noncomputable def uDegLoopReg :
    VerifiedRegion (Countdown.output uDegRem uDegFlag uDegStep) :=
  VerifiedRegion.countdown uDegRem uDegFlag uDegStep uDegStepReg uDegProbe
    (fun s _ => by unfold uDegRem uDegStep; rfl) uDegBound

private theorem uDegLoopReg_cost (s : UDegState) : uDegLoopReg.plan.cost s ≤ 3 * s.1.1 + 5 :=
  (countdown_charge_le_const_one uDegFlag uDegStep s.1.1 s).trans (by omega)

private theorem uDegLoop_eq (u : UnifiedVertexCutData) :
    let tail := List.ofFn fun e : Fin u.m => (u.tail e).val
    let res := Countdown.run uDegFlag uDegStep u.m
      ((u.m, 0, u.m + 1), (tail, List.replicate u.n 0))
    res.2.1 = tail ∧
    res.2.2.length = u.n ∧
    ∀ v : Fin u.n, res.2.2.getD v.val 0 = u.degOut v := by
  intro tail
  have hinv : ∀ r ≤ u.m,
      let res := Countdown.run uDegFlag uDegStep r
        ((u.m, 0, u.m + 1), (tail, List.replicate u.n 0))
      res.1 = (u.m - r, r, u.m + 1) ∧ res.2.1 = tail ∧ res.2.2.length = u.n ∧
      ∀ v : Fin u.n, res.2.2.getD v.val 0 =
        (Finset.univ.filter fun e : Fin u.m => e.val < r ∧ u.tail e = v).card := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨rfl, rfl, by simp [Countdown.run], fun v => ?_⟩
      change (List.replicate u.n 0).getD v.val 0 = _
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt])]
      simp
    | succ r ih =>
      intro hr
      obtain ⟨h1, h2, hlen, hcnt⟩ := ih (by omega)
      set prev := Countdown.run uDegFlag uDegStep r
        ((u.m, 0, u.m + 1), (tail, List.replicate u.n 0))
      have hrun : Countdown.run uDegFlag uDegStep (r + 1)
          ((u.m, 0, u.m + 1), (tail, List.replicate u.n 0)) = uDegStep prev := by
        rw [show uDegFlag = fun _ => 0 from rfl, dvCountdown_run_add,
          show (fun _ => (0 : ℕ)) = uDegFlag from rfl]
        simp [Countdown.run, uDegFlag, prev]
      rw [hrun]
      have hpe : prev.1.2.1 = r := by rw [h1]
      have hpcap : prev.1.2.2 = u.m + 1 := by rw [h1]
      have hprem : prev.1.1 = u.m - r := by rw [h1]
      have hrlt : r < u.m := by omega
      have htail_r : prev.2.1.getD r 0 = (u.tail ⟨r, hrlt⟩).val := by
        rw [h2]; dsimp only [tail]
        rw [List.getD_eq_getElem _ _ (by simp [hrlt]), List.getElem_ofFn]
      have hcur_le : prev.2.2.getD (u.tail ⟨r, hrlt⟩).val 0 ≤ u.m := by
        rw [hcnt (u.tail ⟨r, hrlt⟩)]
        have hle := Finset.card_le_univ
          (Finset.univ.filter fun e : Fin u.m => e.val < r ∧ u.tail e = u.tail ⟨r, hrlt⟩)
        simpa [Fintype.card_fin] using hle
      have hstep_eq : uDegStep prev =
          ((u.m - (r + 1), r + 1, u.m + 1),
           (tail, prev.2.2.set (u.tail ⟨r, hrlt⟩).val
             (prev.2.2.getD (u.tail ⟨r, hrlt⟩).val 0 + 1))) := by
        unfold uDegStep
        dsimp only
        rw [hprem, hpe, hpcap, htail_r, if_pos (by omega), h2]
        have hsub : u.m - r - 1 = u.m - (r + 1) := by omega
        rw [hsub]
      rw [hstep_eq]
      refine ⟨rfl, rfl, by simp [hlen], fun v => ?_⟩
      have hv_lt : v.val < prev.2.2.length := by rw [hlen]; exact v.isLt
      rw [List.getD_eq_getElem _ _ (by simp [hv_lt]), List.getElem_set]
      have hset_card :
          (Finset.univ.filter fun e : Fin u.m => e.val < r + 1 ∧ u.tail e = v).card =
          (Finset.univ.filter fun e : Fin u.m => e.val < r ∧ u.tail e = v).card +
            if u.tail ⟨r, hrlt⟩ = v then 1 else 0 := by
        by_cases htv : u.tail ⟨r, hrlt⟩ = v
        · rw [if_pos htv]
          have heq : (Finset.univ.filter fun e : Fin u.m => e.val < r + 1 ∧ u.tail e = v) =
              insert ⟨r, hrlt⟩ (Finset.univ.filter fun e : Fin u.m => e.val < r ∧ u.tail e = v) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hlt, ht⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
              · exact Or.inr ⟨h', ht⟩
              · exact Or.inl (Fin.ext h')
            · rintro (rfl | ⟨h', ht⟩)
              · exact ⟨Nat.lt_succ_self r, htv⟩
              · exact ⟨Nat.lt_succ_of_lt h', ht⟩
          rw [heq, Finset.card_insert_of_notMem (by simp)]
        · rw [if_neg htv, add_zero]
          congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, ht⟩
            refine ⟨?_, ht⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
            · exact h'
            · exfalso; exact htv (by have : e = ⟨r, hrlt⟩ := Fin.ext h'; rwa [← this])
          · rintro ⟨h', ht⟩; exact ⟨Nat.lt_succ_of_lt h', ht⟩
      rw [hset_card, ← hcnt v]
      by_cases heq : (u.tail ⟨r, hrlt⟩).val = v.val
      · have hfv : u.tail ⟨r, hrlt⟩ = v := Fin.ext heq
        rw [if_pos heq, if_pos hfv, hfv]
      · have hfv : u.tail ⟨r, hrlt⟩ ≠ v := fun h => heq (congrArg Fin.val h)
        rw [if_neg heq, if_neg hfv, add_zero, List.getD_eq_getElem _ _ hv_lt]
  obtain ⟨_, h2, hlen, hcnt⟩ := hinv u.m le_rfl
  refine ⟨h2, hlen, fun v => ?_⟩
  rw [hcnt v]
  unfold UnifiedVertexCutData.degOut
  congr 1; ext e; simp [e.isLt]

private def uInvDegWord (z : (ℕ × ℕ) × List ℕ) (v : ℕ) : ℕ :=
  let d := z.2.getD v 0
  z.1.2 * ((z.1.1 + d) / (d + 1))
private def uInvDegWork (z : (ℕ × ℕ) × List ℕ) : ℕ := 3 * z.1.1 + 4
private instance : Growth uInvDegWork := by unfold uInvDegWork; infer_instance

private noncomputable def uInvDegArrReg :
    VerifiedRegion (fun z : (ℕ × ℕ) × List ℕ => (z, (List.range z.1.1).map (uInvDegWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : (ℕ × ℕ) × List ℕ => z.1.1) uInvDegWord,
    uInvDegWork, fill_cost (fun z : (ℕ × ℕ) × List ℕ => z.1.1) uInvDegWord)

/-- Pure flat builder converting `UnifiedFlat` into `(u.toInvDegCutData.toFlat, uf)`. -/
def unifiedBuildInvDegKeepFn (uf : UnifiedVertexCutData.UnifiedFlat) :
    DirectedCutFlat × UnifiedVertexCutData.UnifiedFlat :=
  let n := uf.1.1; let m := uf.1.2.1; let U := uf.1.2.2.1; let delta := uf.1.2.2.2
  let K := if 3 ≤ U then U else 3
  let degRes := Countdown.run uDegFlag uDegStep m ((m, 0, m + 1), (uf.2.1, List.replicate n 0))
  let degArr := degRes.2.2
  let tail := (List.range m).map fun e => degRes.2.1.getD e 0
  let head := (List.range m).map fun e => uf.2.2.getD e 0
  let cE := List.replicate m 0
  let piN := List.replicate n 1
  let cV := (List.range n).map fun v =>
    let d := degArr.getD v 0; K * ((n + d) / (d + 1))
  (((n, m, n * K, delta * n, 5, 3), (tail, head, cE, piN, cV)), (uf.1, (degRes.2.1, uf.2.2)))

theorem unifiedBuildInvDegKeepFn_eq (u : UnifiedVertexCutData) :
    unifiedBuildInvDegKeepFn u.toFlat = (DirectedCutData.toFlat u.toInvDegCutData, u.toFlat) := by
  have hK : (if 3 ≤ u.U then u.U else 3) = u.K := by
    unfold UnifiedVertexCutData.K; split_ifs <;> omega
  obtain ⟨htail_eq, _, hdeg_eq⟩ := uDegLoop_eq u
  have htail : (List.range u.m).map (fun e => (List.ofFn fun i : Fin u.m => (u.tail i).val).getD e 0) =
      List.ofFn fun i : Fin u.m => (u.tail i).val := by
    apply List.ext_getElem (by simp)
    intro i hi1 _; have hi : i < u.m := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  have hhead : (List.range u.m).map (fun e => (List.ofFn fun i : Fin u.m => (u.head i).val).getD e 0) =
      List.ofFn fun i : Fin u.m => (u.head i).val := by
    apply List.ext_getElem (by simp)
    intro i hi1 _; have hi : i < u.m := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  have hcE : List.replicate u.m 0 = List.ofFn (fun _ : Fin u.m => (0 : ℕ)) := by
    apply List.ext_getElem (by simp); intro i _ _; simp
  have hpi : List.replicate u.n 1 = List.ofFn (fun _ : Fin u.n => (1 : ℕ)) := by
    apply List.ext_getElem (by simp); intro i _ _; simp
  unfold unifiedBuildInvDegKeepFn UnifiedVertexCutData.toFlat
    DirectedCutData.toFlat UnifiedVertexCutData.toInvDegCutData
  dsimp only
  rw [hK, htail_eq, htail, hhead, hcE, hpi]
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))) rfl
  apply List.ext_getElem (by simp)
  intro i hi1 _; have hi : i < u.n := by simpa using hi1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [hdeg_eq ⟨i, hi⟩]

/-- Compiled `O(n + m + 1)` region building `(toInvDegCutData.toFlat, uf)` (zero array aliasing). -/
noncomputable def unifiedBuildInvDegKeepReg : VerifiedRegion unifiedBuildInvDegKeepFn :=
  ((verified_moving_action (fun uf : UnifiedVertexCutData.UnifiedFlat => (uf.1.1, uf)))
    |>.thenDo (dualZeroNatReg.first UnifiedVertexCutData.UnifiedFlat)
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) × UnifiedVertexCutData.UnifiedFlat =>
        let uf := z.2
        ((((uf.1.2.1, 0, uf.1.2.1 + 1), (uf.2.1, z.1.2)) : UDegState), (uf.1, uf.2.2))))
    |>.thenDo (uDegLoopReg.first ((ℕ × ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : UDegState × ((ℕ × ℕ × ℕ × ℕ) × List ℕ) =>
        ((z.2.1.2.1, z.1.2.1), (z.1.2.2, z.2.1, z.2.2))))
    |>.thenDo (dualCopyArrReg.first (List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × List ℕ) × (List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) =>
        ((z.2.2.1.2.1, z.2.2.2), (z.1.2, z.2.1, z.2.2.1, z.1.1.2))))
    |>.thenDo (dualCopyArrReg.first (List ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × List ℕ) × (List ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) =>
        let uf' : UnifiedVertexCutData.UnifiedFlat := (z.2.2.2.1, (z.2.2.2.2, z.1.1.2))
        (uf'.1.2.1, (z.2.1, z.1.2, z.2.2.1, uf'))))
    |>.thenDo (dualZeroNatReg.first (List ℕ × List ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat) =>
        ((z.2.2.2.2.1.1, (1 : ℕ)), (z.2.1, z.2.2.1, z.1.2, z.2.2.2.1, z.2.2.2.2))))
    |>.thenDo (uConstArrReg.first
      (List ℕ × List ℕ × List ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × ℕ) × List ℕ) ×
          (List ℕ × List ℕ × List ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat) =>
        let uf' := z.2.2.2.2.2
        let K := if 3 ≤ uf'.1.2.2.1 then uf'.1.2.2.1 else 3
        (((uf'.1.1, K), z.2.2.2.2.1), (z.2.1, z.2.2.1, z.2.2.2.1, z.1.2, uf'))))
    |>.thenDo (uInvDegArrReg.first
      (List ℕ × List ℕ × List ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          (List ℕ × List ℕ × List ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat) =>
        let uf' := z.2.2.2.2.2
        let n := uf'.1.1; let m := uf'.1.2.1; let U := uf'.1.2.2.1; let delta := uf'.1.2.2.2
        let K := if 3 ≤ U then U else 3
        ((((n, m, n * K, delta * n, 5, 3),
          (z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.1.2)) : DirectedCutFlat), uf'))))
    |>.congr (fun uf => by
      unfold unifiedBuildInvDegKeepFn Countdown.output uDegRem
      dsimp only
      have hc1 : ∀ a b, dualCopyWord (a, b) = fun e => b.getD e 0 := fun _ _ => rfl
      have hinv : ∀ a b c, uInvDegWord ((a, b), c) =
          fun v => let d := c.getD v 0; b * ((a + d) / (d + 1)) := fun _ _ _ => rfl
      rw [dualZeroNat_eq, dualZeroNat_eq, uConstArr_eq, hc1, hc1, hinv])

theorem unifiedBuildInvDegKeepReg_cost (uf : UnifiedVertexCutData.UnifiedFlat) :
    unifiedBuildInvDegKeepReg.plan.cost uf ≤ 9 * uf.1.1 + 12 * uf.1.2.1 + 40 := by
  dsimp only [unifiedBuildInvDegKeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set n := uf.1.1; set m := uf.1.2.1
  set s0 : UDegState := ((m, 0, m + 1), (uf.2.1, (List.range n).map (dualZeroNatWord n)))
  have hd := uDegLoopReg_cost s0
  have hs0 : s0.1.1 = m := rfl
  rw [hs0] at hd
  change ((((((((((((((1 + (3 * n + 4)) + 1) + uDegLoopReg.plan.cost s0) + 1) +
    (3 * m + 4)) + 1) + (3 * m + 4)) + 1) + (3 * m + 4)) + 1) + (3 * n + 4)) + 1) +
    (3 * n + 4)) + 1) ≤ _
  omega

/-- Per-vertex `O(log n)`-step integer cube-root binary search `Countdown` loop for
`toDegTwoThirdsCutData` (`p = 2/3`). -/
private abbrev UCbrtState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)
private def uCbrtRem (s : UCbrtState) : ℕ := s.1.1
private def uCbrtFlag (_ : UCbrtState) : ℕ := 0

private def uCbrtStep (s : UCbrtState) : UCbrtState :=
  let rem := s.1.1; let v := s.1.2.1; let st := s.1.2.2.1
  let lo := s.1.2.2.2.1; let hi := s.1.2.2.2.2.1
  let n := s.1.2.2.2.2.2.1; let K := s.1.2.2.2.2.2.2.1
  let steps := s.1.2.2.2.2.2.2.2.1; let nCube := s.1.2.2.2.2.2.2.2.2.1
  let cap := s.1.2.2.2.2.2.2.2.2.2
  let degArr := s.2.1; let cVArr := s.2.2
  let d := degArr.getD v 0
  let A := nCube / ((d + 1) * (d + 1))
  let mid := (lo + hi) / 2
  let lo' := if mid * mid * mid ≤ A then mid else lo
  let hi' := if mid * mid * mid ≤ A then hi else mid
  if st + 1 < steps then
    ((rem - 1, v, st + 1, lo', hi', n, K, steps, nCube, cap), (degArr, cVArr))
  else
    let q := if lo' ≤ 1 then 1 else if lo' ≤ n then lo' else n
    let val := 2 * K * q
    let valc := if val ≤ cap then val else cap
    ((rem - 1, v + 1, 0, 0, n + 1, n, K, steps, nCube, cap), (degArr, cVArr.set v valc))

private noncomputable def uCbrtStepReg : VerifiedRegion uCbrtStep :=
  verified_moving_action(uCbrtStep)
private noncomputable def uCbrtProbe : CheckedProbe (Countdown.more uCbrtRem uCbrtFlag) :=
  compile_checked_probe(Countdown.more uCbrtRem uCbrtFlag)
private instance : Growth uCbrtRem := by unfold uCbrtRem; infer_instance

private def uCbrtBound : IterationBound (Kernel.call uCbrtStep uCbrtStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧ SizeOK (m + t) s.1.2.2.1 ∧
    SizeOK (m + t) s.1.2.2.2.1 ∧ SizeOK (m + t) s.1.2.2.2.2.1 ∧
    SizeOK m s.1.2.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2.2.1 ∧
    SizeOK m s.1.2.2.2.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2.2.2.2.1 ∧
    SizeOK m s.1.2.2.2.2.2.2.2.2.2 ∧ SizeOK m s.2.1 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hrem, h1'⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨hv, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hst, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hlo, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hhi, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hn, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hK, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hsteps, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hnC, hcap⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hdeg, hcV⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp hrem; omega
    exact ⟨hm, hrem.widen (by omega), hv.widen (by omega), hst.widen (by omega),
      hlo.widen (by omega), hhi.widen (by omega), hn, hK, hsteps, hnC, hcap, hdeg, hcV⟩
  step := by
    intro m t s y _ hst_inv hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hv, hst, hlo, hhi, hn, hK, hsteps, hnC, hcap, hdeg, hcV⟩ := hst_inv
    have hremv := SizeOK.nat_iff.mp hrem
    have hvv := SizeOK.nat_iff.mp hv
    have hstv := SizeOK.nat_iff.mp hst
    have hlov := SizeOK.nat_iff.mp hlo
    have hhiv := SizeOK.nat_iff.mp hhi
    have hnv := SizeOK.nat_iff.mp hn
    have hcapv := SizeOK.nat_iff.mp hcap
    unfold uCbrtStep; dsimp only
    by_cases hlt : s.1.2.2.1 + 1 < s.1.2.2.2.2.2.2.2.1
    · rw [if_pos hlt]; dsimp only
      refine ⟨hm, SizeOK.nat_iff.mpr (by omega), hv.widen (by omega),
        SizeOK.nat_iff.mpr (by omega), ?_, ?_, hn, hK, hsteps, hnC, hcap, hdeg, hcV⟩
      · split_ifs <;> exact SizeOK.nat_iff.mpr (by omega)
      · split_ifs <;> exact SizeOK.nat_iff.mpr (by omega)
    · rw [if_neg hlt]; dsimp only
      have hvalc : SizeOK m (if 2 * s.1.2.2.2.2.2.2.1 *
          (if (if ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) * ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) *
              ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) ≤
              s.1.2.2.2.2.2.2.2.2.1 / ((s.2.1.getD s.1.2.1 0 + 1) * (s.2.1.getD s.1.2.1 0 + 1))
            then (s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2 else s.1.2.2.2.1) ≤ 1 then 1
           else if (if ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) * ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) *
              ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) ≤
              s.1.2.2.2.2.2.2.2.2.1 / ((s.2.1.getD s.1.2.1 0 + 1) * (s.2.1.getD s.1.2.1 0 + 1))
            then (s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2 else s.1.2.2.2.1) ≤ s.1.2.2.2.2.2.1
            then (if ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) * ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) *
              ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) ≤
              s.1.2.2.2.2.2.2.2.2.1 / ((s.2.1.getD s.1.2.1 0 + 1) * (s.2.1.getD s.1.2.1 0 + 1))
            then (s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2 else s.1.2.2.2.1) else s.1.2.2.2.2.2.1) ≤
          s.1.2.2.2.2.2.2.2.2.2
        then 2 * s.1.2.2.2.2.2.2.1 *
          (if (if ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) * ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) *
              ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) ≤
              s.1.2.2.2.2.2.2.2.2.1 / ((s.2.1.getD s.1.2.1 0 + 1) * (s.2.1.getD s.1.2.1 0 + 1))
            then (s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2 else s.1.2.2.2.1) ≤ 1 then 1
           else if (if ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) * ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) *
              ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) ≤
              s.1.2.2.2.2.2.2.2.2.1 / ((s.2.1.getD s.1.2.1 0 + 1) * (s.2.1.getD s.1.2.1 0 + 1))
            then (s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2 else s.1.2.2.2.1) ≤ s.1.2.2.2.2.2.1
            then (if ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) * ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) *
              ((s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2) ≤
              s.1.2.2.2.2.2.2.2.2.1 / ((s.2.1.getD s.1.2.1 0 + 1) * (s.2.1.getD s.1.2.1 0 + 1))
            then (s.1.2.2.2.1 + s.1.2.2.2.2.1) / 2 else s.1.2.2.2.1) else s.1.2.2.2.2.2.1)
        else s.1.2.2.2.2.2.2.2.2.2) := by
        split_ifs <;> exact SizeOK.nat_iff.mpr (by omega)
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hn, hK, hsteps, hnC, hcap, hdeg,
        SizeOK.rowSet hcV hvalc⟩
  fits := by
    intro m t s _ hst_inv
    obtain ⟨_, hrem, hv, hst, hlo, hhi, hn, hK, hsteps, hnC, hcap, hdeg, hcV⟩ := hst_inv
    change SizeOK (m + 2 * t) s
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
      SizeOK.pair_iff.mpr ⟨hv.widen (by omega), SizeOK.pair_iff.mpr ⟨hst.widen (by omega),
      SizeOK.pair_iff.mpr ⟨hlo.widen (by omega), SizeOK.pair_iff.mpr ⟨hhi.widen (by omega),
      SizeOK.pair_iff.mpr ⟨hn.widen (by omega), SizeOK.pair_iff.mpr ⟨hK.widen (by omega),
      SizeOK.pair_iff.mpr ⟨hsteps.widen (by omega), SizeOK.pair_iff.mpr ⟨hnC.widen (by omega),
      hcap.widen (by omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩,
      SizeOK.pair_iff.mpr ⟨hdeg.widen (by omega), hcV.widen (by omega)⟩⟩

private noncomputable def uCbrtLoopReg :
    VerifiedRegion (Countdown.output uCbrtRem uCbrtFlag uCbrtStep) :=
  VerifiedRegion.countdown uCbrtRem uCbrtFlag uCbrtStep uCbrtStepReg uCbrtProbe
    (fun s _ => by unfold uCbrtRem uCbrtStep; dsimp only; split_ifs <;> rfl) uCbrtBound

private theorem uCbrtLoopReg_cost (s : UCbrtState) :
    uCbrtLoopReg.plan.cost s ≤ 3 * s.1.1 + 5 :=
  (countdown_charge_le_const_one uCbrtFlag uCbrtStep s.1.1 s).trans (by omega)

private theorem uCbrtLoop_eq (u : UnifiedVertexCutData) (degArr : List ℕ)
    (hdeg : ∀ v : Fin u.n, degArr.getD v.val 0 = u.degOut v) :
    let steps := Nat.clog 2 (u.n + 1) + 1
    let res := Countdown.run uCbrtFlag uCbrtStep (u.n * steps)
      ((u.n * steps, 0, 0, 0, u.n + 1, u.n, u.K, steps, u.n * u.n * u.n, 2 * u.K * u.n),
       (degArr, List.replicate u.n 0))
    res.2.2 = List.ofFn fun v : Fin u.n => 2 * u.K * UnifiedVertexCutData.degTwoThirdsQ u.n (u.degOut v) := by
  intro steps
  set nCube := u.n * u.n * u.n
  set cap := 2 * u.K * u.n
  have hsteps_pos : 1 ≤ steps := by dsimp only [steps]; omega
  have hv_run : ∀ (v : ℕ) (rem0 : ℕ) (cV : List ℕ), steps ≤ rem0 →
      let d := degArr.getD v 0
      let A := nCube / ((d + 1) * (d + 1))
      let q0 := ((UnifiedVertexCutData.natCbrtStep A)^[steps] (0, u.n + 1)).1
      let q := if q0 ≤ 1 then 1 else if q0 ≤ u.n then q0 else u.n
      let val := if 2 * u.K * q ≤ cap then 2 * u.K * q else cap
      Countdown.run uCbrtFlag uCbrtStep steps
        ((rem0, v, 0, 0, u.n + 1, u.n, u.K, steps, nCube, cap), (degArr, cV)) =
      ((rem0 - steps, v + 1, 0, 0, u.n + 1, u.n, u.K, steps, nCube, cap), (degArr, cV.set v val)) := by
    intro v rem0 cV hrem0
    set d := degArr.getD v 0
    set A := nCube / ((d + 1) * (d + 1))
    have hinner : ∀ r ≤ steps - 1,
        let p := (UnifiedVertexCutData.natCbrtStep A)^[r] (0, u.n + 1)
        Countdown.run uCbrtFlag uCbrtStep r
          ((rem0, v, 0, 0, u.n + 1, u.n, u.K, steps, nCube, cap), (degArr, cV)) =
        ((rem0 - r, v, r, p.1, p.2, u.n, u.K, steps, nCube, cap), (degArr, cV)) := by
      intro r
      induction r with
      | zero => intro _; simp [Countdown.run]
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        rw [show uCbrtFlag = fun _ => 0 from rfl, dvCountdown_run_add,
          show (fun _ => (0 : ℕ)) = uCbrtFlag from rfl]
        simp only [Countdown.run, uCbrtFlag, ↓reduceIte]
        rw [hprev]
        unfold uCbrtStep
        dsimp only
        rw [if_pos (by omega)]
        rw [show rem0 - r - 1 = rem0 - (r + 1) by omega]
        rw [Function.iterate_succ_apply']
        unfold UnifiedVertexCutData.natCbrtStep
        dsimp only
        split_ifs <;> rfl
    have hsplit : steps = (steps - 1) + 1 := by omega
    dsimp only
    have hstep_run : Countdown.run uCbrtFlag uCbrtStep steps
        ((rem0, v, 0, 0, u.n + 1, u.n, u.K, steps, nCube, cap), (degArr, cV)) =
        uCbrtStep (Countdown.run uCbrtFlag uCbrtStep (steps - 1)
          ((rem0, v, 0, 0, u.n + 1, u.n, u.K, steps, nCube, cap), (degArr, cV))) := by
      have h1 := dvCountdown_run_add uCbrtStep (steps - 1) 1
        ((rem0, v, 0, 0, u.n + 1, u.n, u.K, steps, nCube, cap), (degArr, cV))
      rw [← hsplit] at h1
      rw [show (fun _ => (0 : ℕ)) = uCbrtFlag from rfl] at h1
      simpa [Countdown.run, uCbrtFlag] using h1
    rw [hstep_run, hinner (steps - 1) le_rfl]
    unfold uCbrtStep
    dsimp only
    rw [if_neg (by omega)]
    rw [show rem0 - (steps - 1) - 1 = rem0 - steps by omega]
    set p := (UnifiedVertexCutData.natCbrtStep A)^[steps - 1] (0, u.n + 1)
    set mid := (p.1 + p.2) / 2
    have hfst : (if mid * mid * mid ≤ A then mid else p.1) =
        ((UnifiedVertexCutData.natCbrtStep A)^[steps] (0, u.n + 1)).1 := by
      have hiter : (UnifiedVertexCutData.natCbrtStep A)^[steps] (0, u.n + 1) =
          UnifiedVertexCutData.natCbrtStep A p := by
        rw [hsplit, Function.iterate_succ_apply']
      rw [hiter]
      unfold UnifiedVertexCutData.natCbrtStep; dsimp only [mid]; split_ifs <;> rfl
    change ((rem0 - steps, v + 1, 0, 0, u.n + 1, u.n, u.K, steps, nCube, cap), (degArr,
      cV.set v (if 2 * u.K * (if (if mid * mid * mid ≤ A then mid else p.1) ≤ 1 then 1
        else if (if mid * mid * mid ≤ A then mid else p.1) ≤ u.n
          then (if mid * mid * mid ≤ A then mid else p.1) else u.n) ≤ cap
        then 2 * u.K * (if (if mid * mid * mid ≤ A then mid else p.1) ≤ 1 then 1
        else if (if mid * mid * mid ≤ A then mid else p.1) ≤ u.n
          then (if mid * mid * mid ≤ A then mid else p.1) else u.n)
        else cap))) = _
    rw [hfst]
  have houter : ∀ r ≤ u.n,
      let res := Countdown.run uCbrtFlag uCbrtStep (r * steps)
        ((u.n * steps, 0, 0, 0, u.n + 1, u.n, u.K, steps, nCube, cap),
         (degArr, List.replicate u.n 0))
      res.1 = (u.n * steps - r * steps, r, 0, 0, u.n + 1, u.n, u.K, steps, nCube, cap) ∧
      res.2.1 = degArr ∧ res.2.2.length = u.n ∧
      ∀ v : Fin u.n, v.val < r →
        res.2.2.getD v.val 0 = 2 * u.K * UnifiedVertexCutData.degTwoThirdsQ u.n (u.degOut v) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simp [Countdown.run], by simp [Countdown.run], by simp [Countdown.run], fun v hv => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨h1, h2, hlen, hget⟩ := ih (by omega)
      rw [show (r + 1) * steps = r * steps + steps by ring]
      rw [show uCbrtFlag = fun _ => 0 from rfl, dvCountdown_run_add,
        show (fun _ => (0 : ℕ)) = uCbrtFlag from rfl]
      set prev := Countdown.run uCbrtFlag uCbrtStep (r * steps)
        ((u.n * steps, 0, 0, 0, u.n + 1, u.n, u.K, steps, nCube, cap),
         (degArr, List.replicate u.n 0))
      have hprev_eq : prev = ((u.n * steps - r * steps, r, 0, 0, u.n + 1, u.n, u.K, steps, nCube, cap),
          (degArr, prev.2.2)) :=
        Prod.ext h1 (Prod.ext h2 rfl)
      rw [hprev_eq]
      have hrem_ge : steps ≤ u.n * steps - r * steps := by
        have h1 : (r + 1) * steps ≤ u.n * steps := Nat.mul_le_mul_right steps hr
        have h2 : (r + 1) * steps = r * steps + steps := by ring
        omega
      rw [hv_run r (u.n * steps - r * steps) prev.2.2 hrem_ge]
      refine ⟨?_, rfl, by simp [hlen], fun v hv => ?_⟩
      · have hsub : u.n * steps - r * steps - steps = u.n * steps - (r * steps + steps) := by omega
        dsimp only; rw [hsub]
      · have hv_lt : v.val < prev.2.2.length := by rw [hlen]; exact v.isLt
        rw [List.getD_eq_getElem _ _ (by simp [hv_lt]), List.getElem_set]
        by_cases heq : r = v.val
        · rw [if_pos heq]
          have hfv : (⟨r, by omega⟩ : Fin u.n) = v := Fin.ext heq
          have hdv : degArr.getD r 0 = u.degOut v := by rw [heq]; exact hdeg v
          have hq_eq : (if ((UnifiedVertexCutData.natCbrtStep
              (nCube / ((degArr.getD r 0 + 1) * (degArr.getD r 0 + 1))))^[steps] (0, u.n + 1)).1 ≤ 1
              then 1 else if ((UnifiedVertexCutData.natCbrtStep
                (nCube / ((degArr.getD r 0 + 1) * (degArr.getD r 0 + 1))))^[steps] (0, u.n + 1)).1 ≤ u.n
              then ((UnifiedVertexCutData.natCbrtStep
                (nCube / ((degArr.getD r 0 + 1) * (degArr.getD r 0 + 1))))^[steps] (0, u.n + 1)).1
              else u.n) = UnifiedVertexCutData.degTwoThirdsQ u.n (u.degOut v) := by
            unfold UnifiedVertexCutData.degTwoThirdsQ
            dsimp only [nCube, steps]
            rw [hdv]
          rw [hq_eq]
          have hq_le : UnifiedVertexCutData.degTwoThirdsQ u.n (u.degOut v) ≤ u.n := by
            unfold UnifiedVertexCutData.degTwoThirdsQ; dsimp only; split_ifs <;> omega
          rw [if_pos (Nat.mul_le_mul_left (2 * u.K) hq_le)]
        · rw [if_neg heq, ← List.getD_eq_getElem _ _ hv_lt]
          exact hget v (by omega)
  obtain ⟨_, _, hlen, hget⟩ := houter u.n le_rfl
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 _
  have hi : i < u.n := by omega
  rw [List.getElem_ofFn, ← List.getD_eq_getElem _ _ hi1]
  exact hget ⟨i, hi⟩ hi

/-- Pure flat builder converting `UnifiedFlat` into `(u.toDegTwoThirdsCutData.toFlat, uf)`. -/
def unifiedBuildDegTwoThirdsKeepFn (uf : UnifiedVertexCutData.UnifiedFlat) :
    DirectedCutFlat × UnifiedVertexCutData.UnifiedFlat :=
  let n := uf.1.1; let m := uf.1.2.1; let U := uf.1.2.2.1; let delta := uf.1.2.2.2
  let K := if 3 ≤ U then U else 3
  let degRes := Countdown.run uDegFlag uDegStep m ((m, 0, m + 1), (uf.2.1, List.replicate n 0))
  let degArr := degRes.2.2
  let steps := Nat.clog 2 (n + 1) + 1
  let cbrtRes := Countdown.run uCbrtFlag uCbrtStep (n * steps)
    ((n * steps, 0, 0, 0, n + 1, n, K, steps, n * n * n, 2 * K * n),
     (degArr, List.replicate n 0))
  let tail := (List.range m).map fun e => degRes.2.1.getD e 0
  let head := (List.range m).map fun e => uf.2.2.getD e 0
  let cE := List.replicate m 0
  let piN := List.replicate n 1
  (((n, m, n * K, delta * n, 5, 3), (tail, head, cE, piN, cbrtRes.2.2)),
   (uf.1, (degRes.2.1, uf.2.2)))

theorem unifiedBuildDegTwoThirdsKeepFn_eq (u : UnifiedVertexCutData) :
    unifiedBuildDegTwoThirdsKeepFn u.toFlat =
      (DirectedCutData.toFlat u.toDegTwoThirdsCutData, u.toFlat) := by
  have hK : (if 3 ≤ u.U then u.U else 3) = u.K := by
    unfold UnifiedVertexCutData.K; split_ifs <;> omega
  obtain ⟨htail_eq, _, hdeg_eq⟩ := uDegLoop_eq u
  have hcbrt_eq := uCbrtLoop_eq u
    (Countdown.run uDegFlag uDegStep u.m
      ((u.m, 0, u.m + 1), (List.ofFn fun e : Fin u.m => (u.tail e).val, List.replicate u.n 0))).2.2
    hdeg_eq
  have htail : (List.range u.m).map (fun e => (List.ofFn fun i : Fin u.m => (u.tail i).val).getD e 0) =
      List.ofFn fun i : Fin u.m => (u.tail i).val := by
    apply List.ext_getElem (by simp)
    intro i hi1 _; have hi : i < u.m := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  have hhead : (List.range u.m).map (fun e => (List.ofFn fun i : Fin u.m => (u.head i).val).getD e 0) =
      List.ofFn fun i : Fin u.m => (u.head i).val := by
    apply List.ext_getElem (by simp)
    intro i hi1 _; have hi : i < u.m := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  have hcE : List.replicate u.m 0 = List.ofFn (fun _ : Fin u.m => (0 : ℕ)) := by
    apply List.ext_getElem (by simp); intro i _ _; simp
  have hpi : List.replicate u.n 1 = List.ofFn (fun _ : Fin u.n => (1 : ℕ)) := by
    apply List.ext_getElem (by simp); intro i _ _; simp
  unfold unifiedBuildDegTwoThirdsKeepFn UnifiedVertexCutData.toFlat
    DirectedCutData.toFlat UnifiedVertexCutData.toDegTwoThirdsCutData
  dsimp only
  rw [hK, htail_eq, htail, hhead, hcE, hpi, hcbrt_eq]

/-- Compiled `O(n log n + m + 1)` region building `(toDegTwoThirdsCutData.toFlat, uf)`
(zero array aliasing). -/
noncomputable def unifiedBuildDegTwoThirdsKeepReg : VerifiedRegion unifiedBuildDegTwoThirdsKeepFn :=
  ((verified_moving_action (fun uf : UnifiedVertexCutData.UnifiedFlat => (uf.1.1, uf)))
    |>.thenDo (dualZeroNatReg.first UnifiedVertexCutData.UnifiedFlat)
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) × UnifiedVertexCutData.UnifiedFlat =>
        let uf := z.2
        ((((uf.1.2.1, 0, uf.1.2.1 + 1), (uf.2.1, z.1.2)) : UDegState), (uf.1, uf.2.2))))
    |>.thenDo (uDegLoopReg.first ((ℕ × ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : UDegState × ((ℕ × ℕ × ℕ × ℕ) × List ℕ) =>
        (z.2.1.1 + 1, (z.1.2.1, z.1.2.2, z.2.1, z.2.2))))
    |>.thenDo (ceilLogRegion.first (List ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ℕ × (List ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) =>
        (z.2.2.2.1.1, (z.1 + 1, z.2))))
    |>.thenDo (dualZeroNatReg.first (ℕ × List ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) × (ℕ × List ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) =>
        let steps := z.2.1; let hdr := z.2.2.2.2.1
        let n := hdr.1; let U := hdr.2.2.1
        let K := if 3 ≤ U then U else 3
        ((((n * steps, 0, 0, 0, n + 1, n, K, steps, n * n * n, 2 * K * n),
           (z.2.2.2.1, z.1.2)) : UCbrtState),
         (z.2.2.1, hdr, z.2.2.2.2.2))))
    |>.thenDo (uCbrtLoopReg.first (List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : UCbrtState × (List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) =>
        ((z.2.2.1.2.1, z.2.1), (z.1.2.2, z.2.2.1, z.2.2.2))))
    |>.thenDo (dualCopyArrReg.first (List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × List ℕ) × (List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) =>
        ((z.2.2.1.2.1, z.2.2.2), (z.1.2, z.2.1, z.2.2.1, z.1.1.2))))
    |>.thenDo (dualCopyArrReg.first (List ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × List ℕ) × (List ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) =>
        let uf' : UnifiedVertexCutData.UnifiedFlat := (z.2.2.2.1, (z.2.2.2.2, z.1.1.2))
        (uf'.1.2.1, (z.2.1, z.1.2, z.2.2.1, uf'))))
    |>.thenDo (dualZeroNatReg.first (List ℕ × List ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat) =>
        ((z.2.2.2.2.1.1, (1 : ℕ)), (z.2.1, z.2.2.1, z.1.2, z.2.2.2.1, z.2.2.2.2))))
    |>.thenDo (uConstArrReg.first
      (List ℕ × List ℕ × List ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × ℕ) × List ℕ) ×
          (List ℕ × List ℕ × List ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat) =>
        let uf' := z.2.2.2.2.2
        let n := uf'.1.1; let m := uf'.1.2.1; let U := uf'.1.2.2.1; let delta := uf'.1.2.2.2
        let K := if 3 ≤ U then U else 3
        ((((n, m, n * K, delta * n, 5, 3),
          (z.2.1, z.2.2.1, z.2.2.2.1, z.1.2, z.2.2.2.2.1)) : DirectedCutFlat), uf'))))
    |>.congr (fun uf => by
      unfold unifiedBuildDegTwoThirdsKeepFn Countdown.output uDegRem uCbrtRem
      dsimp only
      have hc1 : ∀ a b, dualCopyWord (a, b) = fun e => b.getD e 0 := fun _ _ => rfl
      rw [dualZeroNat_eq, dualZeroNat_eq, uConstArr_eq, hc1, hc1])

theorem unifiedBuildDegTwoThirdsKeepReg_cost (uf : UnifiedVertexCutData.UnifiedFlat) :
    unifiedBuildDegTwoThirdsKeepReg.plan.cost uf ≤
      3 * (uf.1.1 * (Nat.clog 2 (uf.1.1 + 1) + 1)) + 9 * uf.1.1 + 12 * uf.1.2.1 +
        2 * (uf.1.1 + 1).log2 + 55 := by
  dsimp only [unifiedBuildDegTwoThirdsKeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set n := uf.1.1; set m := uf.1.2.1; set U := uf.1.2.2.1
  set K := if 3 ≤ U then U else 3
  set s0 : UDegState := ((m, 0, m + 1), (uf.2.1, (List.range n).map (dualZeroNatWord n)))
  have hd := uDegLoopReg_cost s0
  have hs0 : s0.1.1 = m := rfl
  rw [hs0] at hd
  set steps := Nat.clog 2 (n + 1) + 1
  set s1 : UCbrtState :=
    ((n * steps, 0, 0, 0, n + 1, n, K, steps, n * n * n, 2 * K * n),
     ((Countdown.output uDegRem uDegFlag uDegStep s0).2.2, (List.range n).map (dualZeroNatWord n)))
  have hc := uCbrtLoopReg_cost s1
  have hs1 : s1.1.1 = n * steps := rfl
  rw [hs1] at hc
  have hcl : ceilLogRegion.plan.cost (n + 1) = 2 * (n + 1).log2 + 6 := rfl
  change ((((((((((((((((((1 + (3 * n + 4)) + 1) + uDegLoopReg.plan.cost s0) + 1) +
    ceilLogRegion.plan.cost (n + 1)) + 1) + (3 * n + 4)) + 1) +
    uCbrtLoopReg.plan.cost s1) + 1) + (3 * m + 4)) + 1) + (3 * m + 4)) + 1) +
    (3 * m + 4)) + 1) + (3 * n + 4)) + 1) ≤ _
  omega

/-! ### Compiled `O(n + m)` Cut Evaluator (`unifiedEvalCutReg`) & Alias-Free Picker (`unifiedPickBetterCutReg`) -/

private def uInSWord (z : ℕ × List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  let p := z.2.getD v (0, 0)
  if p.1 = 1 ∧ p.2 = 0 then 1 else 0
private def uInSWork (z : ℕ × List (ℕ × ℕ)) : ℕ := 3 * z.1 + 4
private instance : Growth uInSWork := by unfold uInSWork; infer_instance

private noncomputable def uInSReg :
    VerifiedRegion (fun z : ℕ × List (ℕ × ℕ) => (z, (List.range z.1).map (uInSWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List (ℕ × ℕ) => z.1) uInSWord,
    uInSWork, fill_cost (fun z : ℕ × List (ℕ × ℕ) => z.1) uInSWord)

private def uSumArrStep (z : ℕ × List ℕ) (acc v : ℕ) : ℕ := acc + z.2.getD v 0
private def uSumArrWork (p : (ℕ × List ℕ) × ℕ) : ℕ := 4 * p.1.1 + 3
private instance : Growth uSumArrWork := by unfold uSumArrWork; infer_instance

private noncomputable def uSumArrReg :
    VerifiedRegion (fun p : (ℕ × List ℕ) × ℕ =>
      (p.1, (List.range p.1.1).foldl (uSumArrStep p.1) p.2)) :=
  verified_bounded(foldPlan (fun z : ℕ × List ℕ => z.1) uSumArrStep,
    uSumArrWork, foldPlan_cost (fun z : ℕ × List ℕ => z.1) uSumArrStep)

private abbrev UMarkState := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)
private def uMarkRem (s : UMarkState) : ℕ := s.1.1
private def uMarkFlag (_ : UMarkState) : ℕ := 0
private def uMarkStep (s : UMarkState) : UMarkState :=
  let rem := s.1.1; let e := s.1.2.1; let tgt := s.1.2.2
  let tail := s.2.1; let head := s.2.2.1; let inS := s.2.2.2.1; let mark := s.2.2.2.2
  let u := tail.getD e 0; let v := head.getD e 0
  let iu := inS.getD u 0; let iv := inS.getD v 0
  let mark' := if (tgt = 1 ∧ iu = 1 ∧ iv = 0) ∨ (tgt = 0 ∧ iu = 0 ∧ iv = 1)
    then mark.set v 1 else mark
  ((rem - 1, e + 1, tgt), (tail, head, inS, mark'))

private noncomputable def uMarkStepReg : VerifiedRegion uMarkStep := verified_moving_action(uMarkStep)
private noncomputable def uMarkProbe : CheckedProbe (Countdown.more uMarkRem uMarkFlag) :=
  compile_checked_probe(Countdown.more uMarkRem uMarkFlag)
private instance : Growth uMarkRem := by unfold uMarkRem; infer_instance

private def uMarkBound : IterationBound (Kernel.call uMarkStep uMarkStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧ SizeOK m s.1.2.2 ∧
    SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧ SizeOK (max 2 m) s.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hrem, h1'⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨he, htgt⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨htail, h2'⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨hhead, h2''⟩ := SizeOK.pair_iff.mp h2'
    obtain ⟨hinS, hmark⟩ := SizeOK.pair_iff.mp h2''
    have hm : 0 < m := by have := SizeOK.nat_iff.mp hrem; omega
    exact ⟨hm, hrem.widen (by omega), he.widen (by omega), htgt, htail, hhead, hinS,
      hmark.widen (le_max_right 2 m)⟩
  step := by
    intro m t s y _ hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, he, htgt, htail, hhead, hinS, hmark⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hev := SizeOK.nat_iff.mp he
    unfold uMarkStep; dsimp only
    refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), htgt,
      htail, hhead, hinS, ?_⟩
    split_ifs
    · exact SizeOK.rowSet hmark (SizeOK.nat_iff.mpr (by omega))
    · exact hmark
  fits := by
    intro m t s hm1 hst
    obtain ⟨_, hrem, he, htgt, htail, hhead, hinS, hmark⟩ := hst
    change SizeOK (m + 2 * t) s
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
      SizeOK.pair_iff.mpr ⟨he.widen (by omega), htgt.widen (by omega)⟩⟩,
      SizeOK.pair_iff.mpr ⟨htail.widen (by omega), SizeOK.pair_iff.mpr ⟨hhead.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hinS.widen (by omega), hmark.widen (by omega)⟩⟩⟩⟩

private noncomputable def uMarkLoopReg :
    VerifiedRegion (Countdown.output uMarkRem uMarkFlag uMarkStep) :=
  VerifiedRegion.countdown uMarkRem uMarkFlag uMarkStep uMarkStepReg uMarkProbe
    (fun s _ => by unfold uMarkRem uMarkStep; rfl) uMarkBound

private theorem uMarkLoopReg_cost (s : UMarkState) : uMarkLoopReg.plan.cost s ≤ 3 * s.1.1 + 5 :=
  (countdown_charge_le_const_one uMarkFlag uMarkStep s.1.1 s).trans (by omega)

private theorem uMarkLoop_eq (u : UnifiedVertexCutData) (S : Finset (Fin u.n))
    (inS : List ℕ) (hinS : ∀ v : Fin u.n, inS.getD v.val 0 = if v ∈ S then 1 else 0)
    (tgt : ℕ) (htgt : tgt = 1 ∨ tgt = 0) :
    let tail := List.ofFn fun e : Fin u.m => (u.tail e).val
    let head := List.ofFn fun e : Fin u.m => (u.head e).val
    let res := Countdown.run uMarkFlag uMarkStep u.m
      ((u.m, 0, tgt), (tail, head, inS, List.replicate u.n 0))
    res.2.1 = tail ∧ res.2.2.1 = head ∧ res.2.2.2.1 = inS ∧
    res.2.2.2.2.length = u.n ∧
    ∀ v : Fin u.n, res.2.2.2.2.getD v.val 0 =
      if (if tgt = 1 then v ∈ u.toDigraph.outBoundary S else v ∈ u.toDigraph.outBoundary Sᶜ)
      then 1 else 0 := by
  intro tail head
  let cross (e : Fin u.m) : Prop :=
    if tgt = 1 then u.tail e ∈ S ∧ u.head e ∉ S else u.tail e ∉ S ∧ u.head e ∈ S
  have hinv : ∀ r ≤ u.m,
      let res := Countdown.run uMarkFlag uMarkStep r
        ((u.m, 0, tgt), (tail, head, inS, List.replicate u.n 0))
      res.1 = (u.m - r, r, tgt) ∧ res.2.1 = tail ∧ res.2.2.1 = head ∧
      res.2.2.2.1 = inS ∧ res.2.2.2.2.length = u.n ∧
      ∀ v : Fin u.n, res.2.2.2.2.getD v.val 0 =
        if ∃ e : Fin u.m, e.val < r ∧ cross e ∧ u.head e = v then 1 else 0 := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨rfl, rfl, rfl, rfl, by simp [Countdown.run], fun v => ?_⟩
      change (List.replicate u.n 0).getD v.val 0 = _
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt])]
      simp
    | succ r ih =>
      intro hr
      obtain ⟨h1, h2, h3, h4, hlen, hmk⟩ := ih (by omega)
      set prev := Countdown.run uMarkFlag uMarkStep r
        ((u.m, 0, tgt), (tail, head, inS, List.replicate u.n 0))
      have hrun : Countdown.run uMarkFlag uMarkStep (r + 1)
          ((u.m, 0, tgt), (tail, head, inS, List.replicate u.n 0)) = uMarkStep prev := by
        rw [show uMarkFlag = fun _ => 0 from rfl, dvCountdown_run_add,
          show (fun _ => (0 : ℕ)) = uMarkFlag from rfl]
        simp [Countdown.run, uMarkFlag, prev]
      rw [hrun]
      have hprem : prev.1.1 = u.m - r := by rw [h1]
      have hpe : prev.1.2.1 = r := by rw [h1]
      have hptgt : prev.1.2.2 = tgt := by rw [h1]
      have hrlt : r < u.m := by omega
      set er : Fin u.m := ⟨r, hrlt⟩
      have htail_r : prev.2.1.getD r 0 = (u.tail er).val := by
        rw [h2]; dsimp only [tail]
        rw [List.getD_eq_getElem _ _ (by simp [hrlt]), List.getElem_ofFn]
      have hhead_r : prev.2.2.1.getD r 0 = (u.head er).val := by
        rw [h3]; dsimp only [head]
        rw [List.getD_eq_getElem _ _ (by simp [hrlt]), List.getElem_ofFn]
      have hcond_iff :
          ((tgt = 1 ∧ inS.getD (u.tail er).val 0 = 1 ∧ inS.getD (u.head er).val 0 = 0) ∨
           (tgt = 0 ∧ inS.getD (u.tail er).val 0 = 0 ∧ inS.getD (u.head er).val 0 = 1)) ↔
          cross er := by
        rw [hinS (u.tail er), hinS (u.head er)]
        dsimp only [cross]
        rcases htgt with rfl | rfl
        · simp only [↓reduceIte, true_and, OfNat.one_ne_ofNat, false_and, or_false]
          by_cases hu : u.tail er ∈ S <;> by_cases hv : u.head er ∈ S <;> simp [hu, hv]
        · simp only [OfNat.zero_ne_ofNat, false_and, true_and, false_or, ↓reduceIte]
          by_cases hu : u.tail er ∈ S <;> by_cases hv : u.head er ∈ S <;> simp [hu, hv]
      have hstep_eq : uMarkStep prev =
          ((u.m - (r + 1), r + 1, tgt),
           (tail, head, inS, if cross er then prev.2.2.2.2.set (u.head er).val 1 else prev.2.2.2.2)) := by
        unfold uMarkStep; dsimp only
        rw [hprem, hpe, hptgt, htail_r, hhead_r, h2, h3, h4]
        have hsub : u.m - r - 1 = u.m - (r + 1) := by omega
        rw [hsub]
        by_cases hc : cross er
        · rw [if_pos (hcond_iff.mpr hc), if_pos hc]
        · rw [if_neg (fun h => hc (hcond_iff.mp h)), if_neg hc]
      rw [hstep_eq]
      refine ⟨rfl, rfl, rfl, rfl, by split_ifs <;> simp [hlen], fun v => ?_⟩
      have hv_lt : v.val < prev.2.2.2.2.length := by rw [hlen]; exact v.isLt
      by_cases hc : cross er
      · rw [if_pos hc, List.getD_eq_getElem _ _ (by simp [hv_lt]), List.getElem_set]
        by_cases heq : (u.head er).val = v.val
        · have hfv : u.head er = v := Fin.ext heq
          rw [if_pos heq, if_pos ⟨er, Nat.lt_succ_self r, hc, hfv⟩]
        · have hfv : u.head er ≠ v := fun h => heq (congrArg Fin.val h)
          rw [if_neg heq, ← List.getD_eq_getElem _ _ hv_lt, hmk v]
          refine if_congr ?_ rfl rfl
          constructor
          · rintro ⟨e, hlt, hce, hhe⟩; exact ⟨e, Nat.lt_succ_of_lt hlt, hce, hhe⟩
          · rintro ⟨e, hlt, hce, hhe⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
            · exact ⟨e, h', hce, hhe⟩
            · exfalso; exact hfv (by have : e = er := Fin.ext h'; rwa [← this])
      · rw [if_neg hc, hmk v]
        refine if_congr ?_ rfl rfl
        constructor
        · rintro ⟨e, hlt, hce, hhe⟩; exact ⟨e, Nat.lt_succ_of_lt hlt, hce, hhe⟩
        · rintro ⟨e, hlt, hce, hhe⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
          · exact ⟨e, h', hce, hhe⟩
          · exfalso; exact hc (by have : e = er := Fin.ext h'; rwa [← this])
  obtain ⟨_, h2, h3, h4, hlen, hmk⟩ := hinv u.m le_rfl
  refine ⟨h2, h3, h4, hlen, fun v => ?_⟩
  rw [hmk v]
  refine if_congr ?_ rfl rfl
  rcases htgt with rfl | rfl
  · simp only [↓reduceIte, Digraph.outBoundary, Finset.mem_filter, Finset.mem_compl,
      UnifiedVertexCutData.toDigraph, cross]
    constructor
    · rintro ⟨e, _, ⟨hu, hv⟩, rfl⟩; exact ⟨hv, ⟨e, hu, rfl⟩⟩
    · rintro ⟨hv, ⟨e, hu, rfl⟩⟩; exact ⟨e, e.isLt, ⟨hu, hv⟩, rfl⟩
  · simp only [OfNat.zero_ne_ofNat, ↓reduceIte, Digraph.outBoundary, Finset.mem_filter,
      Finset.mem_compl, not_not, UnifiedVertexCutData.toDigraph, cross]
    constructor
    · rintro ⟨e, _, ⟨hu, hv⟩, rfl⟩; exact ⟨hv, ⟨e, hu, rfl⟩⟩
    · rintro ⟨hv, ⟨e, hu, rfl⟩⟩; exact ⟨e, e.isLt, ⟨hu, hv⟩, rfl⟩

/-- Pure cut evaluator returning `((balOk, minBnd), (uf, y))`. -/
def unifiedEvalCutKeepFn (p : UnifiedVertexCutData.UnifiedFlat × Output) :
    (ℕ × ℕ) × (UnifiedVertexCutData.UnifiedFlat × Output) :=
  let uf := p.1; let y := p.2
  let n := uf.1.1; let m := uf.1.2.1
  let inS := (List.range n).map fun v =>
    let q := y.2.2.1.getD v (0, 0); if q.1 = 1 ∧ q.2 = 0 then 1 else 0
  let sCard := (List.range n).foldl (fun acc v => acc + inS.getD v 0) 0
  let scCard := n - sCard
  let minCard := if sCard ≤ scCard then sCard else scCard
  let balOk := if y.1 = 1 ∧ y.2.2.1.length = n ∧ 3 * n ≤ 167772160 * minCard then 1 else 0
  let r1 := Countdown.run uMarkFlag uMarkStep m ((m, 0, 1), (uf.2.1, uf.2.2, inS, List.replicate n 0))
  let bndS := (List.range n).foldl (fun acc v => acc + r1.2.2.2.2.getD v 0) 0
  let r2 := Countdown.run uMarkFlag uMarkStep m ((m, 0, 0), (r1.2.1, r1.2.2.1, r1.2.2.2.1, List.replicate n 0))
  let bndSc := (List.range n).foldl (fun acc v => acc + r2.2.2.2.2.getD v 0) 0
  let minBnd := if bndS ≤ bndSc then bndS else bndSc
  ((balOk, minBnd), ((uf.1, (r2.2.1, r2.2.2.1)), y))

theorem unifiedEvalCutKeepFn_eq (u : UnifiedVertexCutData) (y : Output) :
    let S : Finset (Fin u.n) := Output.cutSet y
    let res := unifiedEvalCutKeepFn (u.toFlat, y)
    res.2 = (u.toFlat, y) ∧
    (res.1.1 = 1 ↔ y.1 = 1 ∧ y.2.2.1.length = u.n ∧ 3 * u.n ≤ 167772160 * min S.card Sᶜ.card) ∧
    res.1.2 = min (u.toDigraph.outBoundary S).card (u.toDigraph.outBoundary Sᶜ).card := by
  intro S
  set inS := (List.range u.n).map fun v =>
    let q := y.2.2.1.getD v (0, 0); if q.1 = 1 ∧ q.2 = 0 then 1 else 0
  have hinS : ∀ v : Fin u.n, inS.getD v.val 0 = if v ∈ S then 1 else 0 := by
    intro v
    dsimp only [inS]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    dsimp only [S, Output.cutSet]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases y.2.2.1.getD v.val (0, 0) with ⟨a, b⟩
    simp [Prod.mk.injEq]
  have hsCard : (List.range u.n).foldl (fun acc v => acc + inS.getD v 0) 0 = S.card := by
    rw [dvFoldl_range_sum_eq]
    calc ∑ v : Fin u.n, inS.getD v.val 0
        = ∑ v : Fin u.n, if v ∈ S then (1 : ℕ) else 0 := Finset.sum_congr rfl fun v _ => hinS v
      _ = S.card := by simp [Finset.sum_boole]
  have hscCard : u.n - S.card = Sᶜ.card := by
    have := Finset.card_compl S; rw [Fintype.card_fin] at this; exact this.symm
  have hr1 := uMarkLoop_eq u S inS hinS 1 (Or.inl rfl)
  have hr2 := uMarkLoop_eq u S inS hinS 0 (Or.inr rfl)
  have hbndS : (List.range u.n).foldl (fun acc v => acc +
      (Countdown.run uMarkFlag uMarkStep u.m
        ((u.m, 0, 1), (List.ofFn fun e : Fin u.m => (u.tail e).val,
          List.ofFn fun e : Fin u.m => (u.head e).val, inS, List.replicate u.n 0))).2.2.2.2.getD v 0) 0 =
      (u.toDigraph.outBoundary S).card := by
    rw [dvFoldl_range_sum_eq]
    calc ∑ v : Fin u.n, _ = ∑ v : Fin u.n, if v ∈ u.toDigraph.outBoundary S then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun v _ => by simpa using hr1.2.2.2.2 v
      _ = (u.toDigraph.outBoundary S).card := by simp [Finset.sum_boole]
  have hbndSc : (List.range u.n).foldl (fun acc v => acc +
      (Countdown.run uMarkFlag uMarkStep u.m
        ((u.m, 0, 0), (List.ofFn fun e : Fin u.m => (u.tail e).val,
          List.ofFn fun e : Fin u.m => (u.head e).val, inS, List.replicate u.n 0))).2.2.2.2.getD v 0) 0 =
      (u.toDigraph.outBoundary Sᶜ).card := by
    rw [dvFoldl_range_sum_eq]
    calc ∑ v : Fin u.n, _ = ∑ v : Fin u.n, if v ∈ u.toDigraph.outBoundary Sᶜ then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun v _ => by simpa using hr2.2.2.2.2 v
      _ = (u.toDigraph.outBoundary Sᶜ).card := by simp [Finset.sum_boole]
  unfold unifiedEvalCutKeepFn UnifiedVertexCutData.toFlat
  dsimp only
  rw [hsCard, hscCard, hbndS, hr1.1, hr1.2.1, hr1.2.2.1, hbndSc, hr2.1, hr2.2.1]
  refine ⟨rfl, ?_, ?_⟩
  · have hmin : (if S.card ≤ Sᶜ.card then S.card else Sᶜ.card) = min S.card Sᶜ.card := by
      split_ifs <;> omega
    rw [hmin]
    split_ifs with h <;> simp [h]
  · split_ifs <;> omega

/-- Compiled `O(n + m + 1)` region implementing `unifiedEvalCutKeepFn`. -/
noncomputable def unifiedEvalCutKeepReg : VerifiedRegion unifiedEvalCutKeepFn :=
  ((verified_moving_action (fun p : UnifiedVertexCutData.UnifiedFlat × Output =>
      ((p.1.1.1, p.2.2.2.1), (p.1, p.2.1, p.2.2.1, p.2.2.2.2))))
    |>.thenDo (uInSReg.first (UnifiedVertexCutData.UnifiedFlat × ℕ × ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List (ℕ × ℕ)) × List ℕ) ×
          (UnifiedVertexCutData.UnifiedFlat × ℕ × ℕ × List (ℕ × ℕ)) =>
        (((z.2.1.1.1, z.1.2), (0 : ℕ)),
         (z.2.1, ((z.2.2.1, z.2.2.2.1, z.1.1.2, z.2.2.2.2) : Output)))))
    |>.thenDo (uSumArrReg.first (UnifiedVertexCutData.UnifiedFlat × Output))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × ℕ) × (UnifiedVertexCutData.UnifiedFlat × Output) =>
        let uf := z.2.1; let y := z.2.2
        let n := uf.1.1; let sCard := z.1.2; let scCard := n - sCard
        let minCard := if sCard ≤ scCard then sCard else scCard
        let balOk := if y.1 = 1 ∧ y.2.2.1.length = n ∧ 3 * n ≤ 167772160 * minCard then 1 else 0
        (n, (balOk, z.1.1.2, uf, y))))
    |>.thenDo (dualZeroNatReg.first (ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat × Output))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) × (ℕ × List ℕ × UnifiedVertexCutData.UnifiedFlat × Output) =>
        let uf := z.2.2.2.1; let m := uf.1.2.1
        ((((m, 0, 1), (uf.2.1, uf.2.2, z.2.2.1, z.1.2)) : UMarkState),
         (z.2.1, uf.1, z.2.2.2.2))))
    |>.thenDo (uMarkLoopReg.first (ℕ × (ℕ × ℕ × ℕ × ℕ) × Output))
    |>.thenDo (verified_moving_action
      (fun z : UMarkState × (ℕ × (ℕ × ℕ × ℕ × ℕ) × Output) =>
        (((z.2.2.1.1, z.1.2.2.2.2), (0 : ℕ)),
         (z.2.1, z.2.2.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2.1, z.2.2.2))))
    |>.thenDo (uSumArrReg.first
      (ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ × Output))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × ℕ) ×
          (ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ × Output) =>
        (z.2.2.1.1, (z.2.1, z.1.2, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2))))
    |>.thenDo (dualZeroNatReg.first
      (ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ × Output))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) ×
          (ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ × Output) =>
        let hdr := z.2.2.2.1; let m := hdr.2.1
        ((((m, 0, 0), (z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.1.2)) : UMarkState),
         (z.2.1, z.2.2.1, hdr, z.2.2.2.2.2.2.2))))
    |>.thenDo (uMarkLoopReg.first (ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) × Output))
    |>.thenDo (verified_moving_action
      (fun z : UMarkState × (ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) × Output) =>
        (((z.2.2.2.1.1, z.1.2.2.2.2), (0 : ℕ)),
         (z.2.1, z.2.2.1, z.2.2.2.1, z.1.2.1, z.1.2.2.1, z.2.2.2.2))))
    |>.thenDo (uSumArrReg.first
      (ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × Output))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × ℕ) ×
          (ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × Output) =>
        let balOk := z.2.1; let bndS := z.2.2.1; let bndSc := z.1.2
        let minBnd := if bndS ≤ bndSc then bndS else bndSc
        ((balOk, minBnd), ((z.2.2.2.1, (z.2.2.2.2.1, z.2.2.2.2.2.1)), z.2.2.2.2.2.2)))))
    |>.congr (fun p => by
      unfold unifiedEvalCutKeepFn Countdown.output uMarkRem
      dsimp only
      have hin : ∀ a b, uInSWord (a, b) = fun v =>
          let q := b.getD v (0, 0); if q.1 = 1 ∧ q.2 = 0 then 1 else 0 := fun _ _ => rfl
      have hsum : ∀ a b, uSumArrStep (a, b) = fun acc v => acc + b.getD v 0 := fun _ _ => rfl
      rw [dualZeroNat_eq, hin, hsum, hsum, hsum])

theorem unifiedEvalCutKeepReg_cost (p : UnifiedVertexCutData.UnifiedFlat × Output) :
    unifiedEvalCutKeepReg.plan.cost p ≤ 21 * p.1.1.1 + 6 * p.1.1.2.1 + 45 := by
  dsimp only [unifiedEvalCutKeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set n := p.1.1.1; set m := p.1.1.2.1
  have hm1 := uMarkLoopReg_cost
    ((m, 0, 1), (p.1.2.1, p.1.2.2, (List.range n).map (uInSWord (n, p.2.2.2.1)),
      (List.range n).map (dualZeroNatWord n)))
  set r1 := Countdown.output uMarkRem uMarkFlag uMarkStep
    ((m, 0, 1), (p.1.2.1, p.1.2.2, (List.range n).map (uInSWord (n, p.2.2.2.1)),
      (List.range n).map (dualZeroNatWord n)))
  have hm2 := uMarkLoopReg_cost
    ((m, 0, 0), (r1.2.1, r1.2.2.1, r1.2.2.2.1, (List.range n).map (dualZeroNatWord n)))
  dsimp only at hm1 hm2
  change ((((((((((((((((1 + (3 * n + 4)) + 1) + (4 * n + 3)) + 1) + (3 * n + 4)) + 1) +
    uMarkLoopReg.plan.cost _) + 1) + (4 * n + 3)) + 1) + (3 * n + 4)) + 1) +
    uMarkLoopReg.plan.cost _) + 1) + (4 * n + 3)) + 1) ≤ _
  omega

/-- Alias-free `O(n)` picker: selects the better balanced cut between `y1` and `y2`
via a single `fillRows` copy into a fresh output array (ZERO `branch` array aliasing!). -/
private abbrev UPickIn := (ℕ × ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)
private def uPickWord (z : UPickIn) (v : ℕ) : ℕ × ℕ :=
  if z.1.2.1 = 1 then z.2.1.getD v (0, 0) else z.2.2.getD v (0, 0)
private def uPickWork (z : UPickIn) : ℕ := 3 * z.1.1 + 4
private instance : Growth uPickWork := by unfold uPickWork; infer_instance

private noncomputable def uPickArrReg :
    VerifiedRegion (fun z : UPickIn => (z, (List.range z.1.1).map (uPickWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : UPickIn => z.1.1) uPickWord,
    uPickWork, fill_cost (fun z : UPickIn => z.1.1) uPickWord)

def unifiedPickBetterCutFn (p : ℕ × (ℕ × ℕ) × Output × (ℕ × ℕ) × Output) : Output :=
  let n := p.1; let ev1 := p.2.1; let y1 := p.2.2.1; let ev2 := p.2.2.2.1; let y2 := p.2.2.2.2
  let anyOk := if ev1.1 = 1 ∨ ev2.1 = 1 then 1 else 0
  let pick1 := if ev1.1 = 1 ∧ (ev2.1 = 0 ∨ ev1.2 ≤ ev2.2) then 1 else 0
  let cutOut := (List.range n).map fun v =>
    if pick1 = 1 then y1.2.2.1.getD v (0, 0) else y2.2.2.1.getD v (0, 0)
  (anyOk, 1, cutOut, [])

noncomputable def unifiedPickBetterCutReg : VerifiedRegion unifiedPickBetterCutFn :=
  ((verified_moving_action (fun p : ℕ × (ℕ × ℕ) × Output × (ℕ × ℕ) × Output =>
      let n := p.1; let ev1 := p.2.1; let y1 := p.2.2.1; let ev2 := p.2.2.2.1; let y2 := p.2.2.2.2
      let anyOk := if ev1.1 = 1 ∨ ev2.1 = 1 then 1 else 0
      let pick1 := if ev1.1 = 1 ∧ (ev2.1 = 0 ∨ ev1.2 ≤ ev2.2) then 1 else 0
      ((((n, pick1, anyOk), y1.2.2.1, y2.2.2.1) : UPickIn), (0 : ℕ))))
    |>.thenDo (uPickArrReg.first ℕ)
    |>.thenDo (verified_moving_action (fun z : (UPickIn × List (ℕ × ℕ)) × ℕ =>
      (z.2, (z.1.1.1.2.2, z.1.2))))
    |>.thenDo (dvZeroPairFillReg.first (ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ)) =>
      ((z.2.1, (1 : ℕ), z.2.2, z.1.2) : Output))))
    |>.congr (fun p => by
      unfold unifiedPickBetterCutFn
      dsimp only
      have h0 : (List.range 0).map (dvZeroPairWord 0) = [] := rfl
      rw [h0]
      rfl)

theorem unifiedPickBetterCutReg_cost (p : ℕ × (ℕ × ℕ) × Output × (ℕ × ℕ) × Output) :
    unifiedPickBetterCutReg.plan.cost p ≤ 3 * p.1 + 15 := by
  dsimp only [unifiedPickBetterCutReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((1 + (3 * p.1 + 4)) + 1) + (3 * 0 + 4)) + 1) ≤ _
  omega

theorem unifiedPickBetterCut_sound (u : UnifiedVertexCutData) (y1 y2 : Output)
    (ev1 ev2 : ℕ × ℕ)
    (hev1 : ev1.1 = 1 ∧ ev1.2 =
      min (u.toDigraph.outBoundary (Output.cutSet (n := u.n) y1)).card
          (u.toDigraph.outBoundary (Output.cutSet (n := u.n) y1)ᶜ).card)
    (hev2 : ev2.1 = 1 ∧ ev2.2 =
      min (u.toDigraph.outBoundary (Output.cutSet (n := u.n) y2)).card
          (u.toDigraph.outBoundary (Output.cutSet (n := u.n) y2)ᶜ).card) :
    let y := unifiedPickBetterCutFn (u.n, ev1, y1, ev2, y2)
    let S : Finset (Fin u.n) := Output.cutSet y
    y.1 = 1 ∧ y.2.2.1.length = u.n ∧
    ((S = Output.cutSet y1 ∧ ev1.2 ≤ ev2.2) ∨ (S = Output.cutSet y2 ∧ ev2.2 < ev1.2)) := by
  unfold unifiedPickBetterCutFn
  dsimp only
  rw [hev1.1, hev2.1]
  have h10 : (1 = 0 ∨ ev1.2 ≤ ev2.2) ↔ ev1.2 ≤ ev2.2 := by omega
  simp only [true_or, ↓reduceIte, true_and, h10, List.length_map, List.length_range]
  by_cases hle : ev1.2 ≤ ev2.2
  · left
    refine ⟨?_, hle⟩
    ext v
    simp only [Output.cutSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range,
      if_pos hle, if_pos rfl]
  · right
    refine ⟨?_, by omega⟩
    ext v
    simp only [Output.cutSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range,
      if_neg hle, if_neg (by decide)]

/-! ### Section 4B: End-to-End Parameter-Free `unifiedFullRegionImpl` & Unconditional `tUnifiedVertexCut` -/

private abbrev UPrepOut :=
  (DirectedCutFlat × List ℕ) × (DirectedCutFlat × List ℕ) × (DirectedCutFlat × List ℕ) ×
    UnifiedVertexCutData.UnifiedFlat

private theorem unified_caps_degTwoThirds_eq_invDeg
    (C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB : ℕ) (u : UnifiedVertexCutData) :
    dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB
      (DirectedCutData.toFlat u.toDegTwoThirdsCutData) =
    dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB
      (DirectedCutData.toFlat u.toInvDegCutData) := rfl

private def unifiedPrepFn (C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB : ℕ)
    (p : List ℕ × List ℕ) : UPrepOut :=
  let uf0 := parseUnifiedVertexCut p.1
  let b1 := unifiedBuildUniformKeepFn uf0
  let dUnif := b1.1
  let b2 := unifiedBuildInvDegKeepFn b1.2
  let dInv := b2.1
  let b3 := unifiedBuildDegTwoThirdsKeepFn b2.2
  let dTwoThirds := b3.1
  let uf := b3.2
  let capsA := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA dUnif
  let capsB := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB dInv
  let LA := capsA.1.2.1 + capsA.2.2.2
  let LB := capsB.1.2.1 + capsB.2.2.2
  let xsA := dcSliceBits 0 LA p.2
  let xsB := dcSliceBits LA LB p.2
  let xsC := dcSliceBits (LA + LB) LB p.2
  ((dUnif, xsA), (dInv, xsB), (dTwoThirds, xsC), uf)

private noncomputable def unifiedPrepRegion
    (C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB : ℕ) :
    VerifiedRegion (unifiedPrepFn C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB) :=
  ((parseUnifiedVertexCutRegion.first (List ℕ))
    |>.thenDo (unifiedBuildUniformKeepReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DirectedCutFlat × UnifiedVertexCutData.UnifiedFlat) × List ℕ =>
        (z.1.2, (z.1.1, z.2))))
    |>.thenDo (unifiedBuildInvDegKeepReg.first (DirectedCutFlat × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DirectedCutFlat × UnifiedVertexCutData.UnifiedFlat) × (DirectedCutFlat × List ℕ) =>
        (z.1.2, (z.2.1, z.1.1, z.2.2))))
    |>.thenDo (unifiedBuildDegTwoThirdsKeepReg.first (DirectedCutFlat × DirectedCutFlat × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DirectedCutFlat × UnifiedVertexCutData.UnifiedFlat) ×
          (DirectedCutFlat × DirectedCutFlat × List ℕ) =>
        (z.2.1, (z.2.2.1, z.1.1, z.1.2, z.2.2.2))))
    |>.thenDo ((dcComputeCapsKeepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA).first
      (DirectedCutFlat × DirectedCutFlat × UnifiedVertexCutData.UnifiedFlat × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DirectedCutFlat × DcCaps) ×
          (DirectedCutFlat × DirectedCutFlat × UnifiedVertexCutData.UnifiedFlat × List ℕ) =>
        (z.2.1, (z.1.1, z.1.2, z.2.2.1, z.2.2.2.1, z.2.2.2.2))))
    |>.thenDo ((dcComputeCapsKeepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB).first
      (DirectedCutFlat × DcCaps × DirectedCutFlat × UnifiedVertexCutData.UnifiedFlat × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DirectedCutFlat × DcCaps) ×
          (DirectedCutFlat × DcCaps × DirectedCutFlat × UnifiedVertexCutData.UnifiedFlat × List ℕ) =>
        let LA := z.2.2.1.1.2.1 + z.2.2.1.2.2.2
        let LB := z.1.2.1.2.1 + z.1.2.2.2.2
        ((((0 : ℕ), LA), z.2.2.2.2.2), (LA, LB, z.2.1, z.1.1, z.2.2.2.1, z.2.2.2.2.1))))
    |>.thenDo (dvSliceWinReg.first
      (ℕ × ℕ × DirectedCutFlat × DirectedCutFlat × DirectedCutFlat × UnifiedVertexCutData.UnifiedFlat))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          (ℕ × ℕ × DirectedCutFlat × DirectedCutFlat × DirectedCutFlat × UnifiedVertexCutData.UnifiedFlat) =>
        (((z.2.1, z.2.2.1), z.1.1.2),
         (z.2.1 + z.2.2.1, z.2.2.1, z.1.2, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2))))
    |>.thenDo (dvSliceWinReg.first
      (ℕ × ℕ × List ℕ × DirectedCutFlat × DirectedCutFlat × DirectedCutFlat × UnifiedVertexCutData.UnifiedFlat))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          (ℕ × ℕ × List ℕ × DirectedCutFlat × DirectedCutFlat × DirectedCutFlat × UnifiedVertexCutData.UnifiedFlat) =>
        (((z.2.1, z.2.2.1), z.1.1.2),
         (z.2.2.2.1, z.1.2, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2))))
    |>.thenDo (dvSliceWinReg.first
      (List ℕ × List ℕ × DirectedCutFlat × DirectedCutFlat × DirectedCutFlat × UnifiedVertexCutData.UnifiedFlat))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          (List ℕ × List ℕ × DirectedCutFlat × DirectedCutFlat × DirectedCutFlat × UnifiedVertexCutData.UnifiedFlat) =>
        (((z.2.2.2.1, z.2.1), (z.2.2.2.2.1, z.2.2.1), (z.2.2.2.2.2.1, z.1.2), z.2.2.2.2.2.2) : UPrepOut))))
    |>.congr (fun _ => rfl)

private def unifiedPostFn
    (p : Output × Output × Output × UnifiedVertexCutData.UnifiedFlat) : Output :=
  let y1 := p.1; let y2 := p.2.1; let y3 := p.2.2.1; let uf := p.2.2.2
  let r1 := unifiedEvalCutKeepFn (uf, y1)
  let r2 := unifiedEvalCutKeepFn (r1.2.1, y2)
  let r3 := unifiedEvalCutKeepFn (r2.2.1, y3)
  let n := r3.2.1.1.1
  let y12 := unifiedPickBetterCutFn (n, r1.1, r1.2.2, r2.1, r2.2.2)
  let ev12 : ℕ × ℕ :=
    (if r1.1.1 = 1 ∨ r2.1.1 = 1 then 1 else 0,
     if r1.1.1 = 1 ∧ (r2.1.1 = 0 ∨ r1.1.2 ≤ r2.1.2) then r1.1.2 else r2.1.2)
  unifiedPickBetterCutFn (n, ev12, y12, r3.1, r3.2.2)

private noncomputable def unifiedPostRegion : VerifiedRegion unifiedPostFn :=
  ((verified_moving_action (fun p : Output × Output × Output × UnifiedVertexCutData.UnifiedFlat =>
      ((p.2.2.2, p.1), (p.2.1, p.2.2.1))))
    |>.thenDo (unifiedEvalCutKeepReg.first (Output × Output))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × ℕ) × (UnifiedVertexCutData.UnifiedFlat × Output)) × (Output × Output) =>
        ((z.1.2.1, z.2.1), (z.1.1, z.1.2.2, z.2.2))))
    |>.thenDo (unifiedEvalCutKeepReg.first ((ℕ × ℕ) × Output × Output))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × ℕ) × (UnifiedVertexCutData.UnifiedFlat × Output)) × ((ℕ × ℕ) × Output × Output) =>
        ((z.1.2.1, z.2.2.2), (z.2.1, z.2.2.1, z.1.1, z.1.2.2))))
    |>.thenDo (unifiedEvalCutKeepReg.first ((ℕ × ℕ) × Output × (ℕ × ℕ) × Output))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × ℕ) × (UnifiedVertexCutData.UnifiedFlat × Output)) ×
          ((ℕ × ℕ) × Output × (ℕ × ℕ) × Output) =>
        let n := z.1.2.1.1.1
        let ev1 := z.2.1; let y1 := z.2.2.1; let ev2 := z.2.2.2.1; let y2 := z.2.2.2.2
        let ev12 : ℕ × ℕ :=
          (if ev1.1 = 1 ∨ ev2.1 = 1 then 1 else 0,
           if ev1.1 = 1 ∧ (ev2.1 = 0 ∨ ev1.2 ≤ ev2.2) then ev1.2 else ev2.2)
        ((n, ev1, y1, ev2, y2), (n, ev12, z.1.1, z.1.2.2))))
    |>.thenDo (unifiedPickBetterCutReg.first (ℕ × (ℕ × ℕ) × (ℕ × ℕ) × Output))
    |>.thenDo (verified_moving_action
      (fun z : Output × (ℕ × (ℕ × ℕ) × (ℕ × ℕ) × Output) =>
        (z.2.1, z.2.2.1, z.1, z.2.2.2.1, z.2.2.2.2)))
    |>.thenDo unifiedPickBetterCutReg)
    |>.congr (fun _ => rfl)

private theorem unifiedPostRegion_cost
    (p : Output × Output × Output × UnifiedVertexCutData.UnifiedFlat) :
    let n := p.2.2.2.1.1; let m := p.2.2.2.1.2.1
    let r1 := unifiedEvalCutKeepFn (p.2.2.2, p.1)
    let r2 := unifiedEvalCutKeepFn (r1.2.1, p.2.1)
    let r3 := unifiedEvalCutKeepFn (r2.2.1, p.2.2.1)
    unifiedPostRegion.plan.cost p ≤
      21 * n + 6 * m + 21 * r1.2.1.1.1 + 6 * r1.2.1.1.2.1 +
        21 * r2.2.1.1.1 + 6 * r2.2.1.1.2.1 + 6 * r3.2.1.1.1 + 175 := by
  dsimp only [unifiedPostRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set r1 := unifiedEvalCutKeepFn (p.2.2.2, p.1)
  set r2 := unifiedEvalCutKeepFn (r1.2.1, p.2.1)
  set r3 := unifiedEvalCutKeepFn (r2.2.1, p.2.2.1)
  have h1 := unifiedEvalCutKeepReg_cost (p.2.2.2, p.1)
  have h2 := unifiedEvalCutKeepReg_cost (r1.2.1, p.2.1)
  have h3 := unifiedEvalCutKeepReg_cost (r2.2.1, p.2.2.1)
  have h4 := unifiedPickBetterCutReg_cost (r3.2.1.1.1, r1.1, r1.2.2, r2.1, r2.2.2)
  set y12 := unifiedPickBetterCutFn (r3.2.1.1.1, r1.1, r1.2.2, r2.1, r2.2.2)
  set ev12 : ℕ × ℕ :=
    (if r1.1.1 = 1 ∨ r2.1.1 = 1 then 1 else 0,
     if r1.1.1 = 1 ∧ (r2.1.1 = 0 ∨ r1.1.2 ≤ r2.1.2) then r1.1.2 else r2.1.2)
  have h5 := unifiedPickBetterCutReg_cost (r3.2.1.1.1, ev12, y12, r3.1, r3.2.2)
  dsimp only at h1 h2 h3 h4 h5
  omega

/-- Pure end-to-end parameter-free 3-branch (`p ∈ {0, 1, 2/3}`) unified vertex cut on raw
`(encode x, xs)`: builds `toUniformCutData`, `toInvDegCutData`, and `toDegTwoThirdsCutData`,
runs standard uniform-capacity spectral cut (`roundRunA`) and both dual-cost pipelines
(`dualCostRoundRun baseRunB`) on three disjoint tape slices, evaluates exact balance and
`min |∂⁺ S| |∂⁺ Sᶜ|` for all three, and returns the smallest balanced cut. -/
def unifiedFullRunFn (C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB : ℕ)
    (solveRun : DirectedSpectralFlat × List ℕ → Output)
    (roundRunA : RoundCoreFlat × List ℕ → Output)
    (baseRunB : RoundCoreFlat × List ℕ → Output)
    (p : List ℕ × List ℕ) : Output :=
  let prep := unifiedPrepFn C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB p
  let y1 := dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA solveRun roundRunA prep.1
  let y2 := dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB solveRun
    (dualCostRoundRun baseRunB) prep.2.1
  let y3 := dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB solveRun
    (dualCostRoundRun baseRunB) prep.2.2.1
  unifiedPostFn (y1, y2, y3, prep.2.2.2)

/-- Compiled `VerifiedRegion` for `unifiedFullRunFn`. -/
noncomputable def unifiedFullRegionImpl
    (C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB : ℕ)
    {solveRun : DirectedSpectralFlat × List ℕ → Output} (solveReg : VerifiedRegion solveRun)
    {roundRunA : RoundCoreFlat × List ℕ → Output} (roundRegA : VerifiedRegion roundRunA)
    {baseRunB : RoundCoreFlat × List ℕ → Output} (baseRegB : VerifiedRegion baseRunB) :
    VerifiedRegion (unifiedFullRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB
      solveRun roundRunA baseRunB) :=
  let pipeA := dualFlatPipelineRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA solveReg roundRegA
  let pipeB := dualFlatPipelineRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB solveReg
    (dualCostRoundRegion baseRegB)
  ((unifiedPrepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB)
    |>.thenDo (pipeA.first ((DirectedCutFlat × List ℕ) × (DirectedCutFlat × List ℕ) ×
      UnifiedVertexCutData.UnifiedFlat))
    |>.thenDo (verified_moving_action
      (fun z : Output × ((DirectedCutFlat × List ℕ) × (DirectedCutFlat × List ℕ) ×
          UnifiedVertexCutData.UnifiedFlat) =>
        (z.2.1, (z.1, z.2.2))))
    |>.thenDo (pipeB.first (Output × (DirectedCutFlat × List ℕ) ×
      UnifiedVertexCutData.UnifiedFlat))
    |>.thenDo (verified_moving_action
      (fun z : Output × (Output × (DirectedCutFlat × List ℕ) ×
          UnifiedVertexCutData.UnifiedFlat) =>
        (z.2.2.1, (z.2.1, z.1, z.2.2.2))))
    |>.thenDo (pipeB.first (Output × Output × UnifiedVertexCutData.UnifiedFlat))
    |>.thenDo (verified_moving_action
      (fun z : Output × (Output × Output × UnifiedVertexCutData.UnifiedFlat) =>
        (z.2.1, z.2.2.1, z.1, z.2.2.2)))
    |>.thenDo unifiedPostRegion)
    |>.congr (fun _ => rfl)

private theorem unified_logScale_sub_le (x : UnifiedVertexCutInput) :
    logScale x.toUniformCutInput ≤ 4 * logScale x ∧
    logScale x.toInvDegCutInput ≤ 4 * logScale x ∧
    logScale x.toDegTwoThirdsCutInput ≤ 4 * logScale x := by
  have hhi := (UnifiedVertexCutData.toUniformCutData_R_bounds x.2).2
  have h1 : 3 ≤ 2 ^ 2 := by decide
  have h2 : x.1.R ≤ 2 ^ Nat.clog 2 x.1.R := Nat.le_pow_clog (by decide) x.1.R
  have hpow : x.1.toUniformCutData.R ≤ 2 ^ (2 + 2 * Nat.clog 2 x.1.R) := by
    calc x.1.toUniformCutData.R ≤ 3 * x.1.R ^ 2 := hhi
      _ ≤ 2 ^ 2 * (2 ^ Nat.clog 2 x.1.R) ^ 2 := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 2)
      _ = 2 ^ (2 + 2 * Nat.clog 2 x.1.R) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hc := Nat.clog_le_of_le_pow hpow
  have hA : logScale x.toUniformCutInput ≤ 4 * logScale x := by
    unfold logScale
    change Nat.clog 2 x.1.toUniformCutData.R + 1 ≤ 4 * (Nat.clog 2 x.1.R + 1)
    omega
  exact ⟨hA, hA, hA⟩

private theorem unifiedPrepFn_eq (C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB : ℕ)
    (u : UnifiedVertexCutData) (xs : List ℕ) :
    let capsA := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA
      (DirectedCutData.toFlat u.toUniformCutData)
    let capsB := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB
      (DirectedCutData.toFlat u.toInvDegCutData)
    let LA := capsA.1.2.1 + capsA.2.2.2
    let LB := capsB.1.2.1 + capsB.2.2.2
    unifiedPrepFn C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB
      (Formalgo.Code.encode (Value := ℕ) u.sections, xs) =
    ((DirectedCutData.toFlat u.toUniformCutData, dcSliceBits 0 LA xs),
     (DirectedCutData.toFlat u.toInvDegCutData, dcSliceBits LA LB xs),
     (DirectedCutData.toFlat u.toDegTwoThirdsCutData, dcSliceBits (LA + LB) LB xs),
     u.toFlat) := by
  unfold unifiedPrepFn
  dsimp only
  rw [parseUnifiedVertexCut_eq u, unifiedBuildUniformKeepFn_eq u, unifiedBuildInvDegKeepFn_eq u,
    unifiedBuildDegTwoThirdsKeepFn_eq u]

private theorem unified_caps_tape_le (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (x : UnifiedVertexCutInput) (xSub : DirectedCutInput)
    (hsz : PublicInput.size xSub = PublicInput.size x)
    (hlog : logScale xSub ≤ 4 * logScale x) :
    let C_M0 := 1100 + C_ts * 2187 * 16 ^ d_ts
    let d_M0 := 16 + d_ts
    let C_RM := 1500 + 2 * C_ks * 24 ^ d_ks + 2 * C_ms * C_M0 ^ d_ms
    let d_RM := max (max 3 d_ks) (d_M0 * d_ms)
    let C_logRM := C_RM.log2 + d_RM + 3
    let C_st := C_ts * 2187 * 8 ^ d_ts
    let C_rt := C_tr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_tr
    let d_t := max d_ts (d_ks + d_tr)
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat xSub.1)
    caps.1.2.1 + caps.2.2.2 ≤
      (C_st + C_rt) * 4 ^ d_t * PublicInput.size x * (logScale x) ^ d_t := by
  intro C_M0 d_M0 C_RM d_RM C_logRM C_st C_rt d_t caps
  obtain ⟨_, _, _, hL1, _, _, _, _, hL2⟩ :=
    dv_caps_poly_bounds C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr xSub
  have hlog1 : 1 ≤ logScale xSub := by unfold logScale; omega
  have h1 : caps.1.2.1 ≤ C_st * PublicInput.size xSub * (logScale xSub) ^ d_t :=
    hL1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_left _ _)))
  have h2 : caps.2.2.2 ≤ C_rt * PublicInput.size xSub * (logScale xSub) ^ d_t :=
    hL2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_right _ _)))
  have hpow : (logScale xSub) ^ d_t ≤ 4 ^ d_t * (logScale x) ^ d_t := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlog d_t
  calc caps.1.2.1 + caps.2.2.2
      ≤ C_st * PublicInput.size xSub * (logScale xSub) ^ d_t +
          C_rt * PublicInput.size xSub * (logScale xSub) ^ d_t := Nat.add_le_add h1 h2
    _ = (C_st + C_rt) * PublicInput.size x * (logScale xSub) ^ d_t := by rw [hsz]; ring
    _ ≤ (C_st + C_rt) * PublicInput.size x * (4 ^ d_t * (logScale x) ^ d_t) :=
        Nat.mul_le_mul_left _ hpow
    _ = (C_st + C_rt) * 4 ^ d_t * PublicInput.size x * (logScale x) ^ d_t := by ring

private theorem unified_prep_cost_bound
    (C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB : ℕ)
    (x : UnifiedVertexCutInput) (xs : List ℕ) :
    let C_M0 := 1100 + C_ts * 2187 * 16 ^ d_ts
    let d_M0 := 16 + d_ts
    let C_RM := 1500 + 2 * C_ks * 24 ^ d_ks + 2 * C_ms * C_M0 ^ d_ms
    let d_RM := max (max 3 d_ks) (d_M0 * d_ms)
    let C_logRM := C_RM.log2 + d_RM + 3
    let C_st := C_ts * 2187 * 8 ^ d_ts
    let C_rtA := C_trA * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_trA
    let C_rtB := C_trB * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_trB
    let d_tA := max d_ts (d_ks + d_trA)
    let d_tB := max d_ts (d_ks + d_trB)
    let d_prep := max d_tA d_tB + 1
    let C_tA := (C_st + C_rtA) * 4 ^ d_tA
    let C_tB := (C_st + C_rtB) * 4 ^ d_tB
    let C_prep := 420 + 4 * d_ts + 4 * d_ks + 4 * d_ms + 2 * d_trA + 2 * d_trB +
      16 * C_logRM + 3 * C_tA + 6 * C_tB
    (unifiedPrepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB).plan.cost
        (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
      C_prep * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_prep := by
  intro C_M0 d_M0 C_RM d_RM C_logRM C_st C_rtA C_rtB d_tA d_tB d_prep C_tA C_tB C_prep
  set u := x.1; set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
  have hparse : parseUnifiedVertexCut raw = u.toFlat := parseUnifiedVertexCut_eq u
  have hget4 : raw.getD 4 0 = u.m := congrArg (fun f : UnifiedVertexCutData.UnifiedFlat => f.1.2.1) hparse
  set xA := x.toUniformCutInput; set xB := x.toInvDegCutInput
  set capsA := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA (DirectedCutData.toFlat xA.1)
  set capsB := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB (DirectedCutData.toFlat xB.1)
  have hLA := unified_caps_tape_le C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA x xA rfl
    (unified_logScale_sub_le x).1
  have hLB := unified_caps_tape_le C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB x xB rfl
    (unified_logScale_sub_le x).2.1
  obtain ⟨_, hlogRSA, _, _, _, _, _, hlogRMA, _⟩ :=
    dv_caps_poly_bounds C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA xA
  obtain ⟨_, hlogRSB, _, _, _, _, _, hlogRMB, _⟩ :=
    dv_caps_poly_bounds C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB xB
  have hlogA_le : logScale xA ≤ 4 * logScale x := (unified_logScale_sub_le x).1
  have hlogB_le : logScale xB ≤ 4 * logScale x := (unified_logScale_sub_le x).2.1
  have hRS_eqA : 2 * (2 + u.n + u.m + (u.n * u.K) * (2 * ((u.m + 1) * u.n * (u.n + 2) *
      (u.n * u.K) * (u.n * u.K) * (u.n * u.K) * (u.n * u.K)))) = (cutToSpectral xA.1).R := by
    dsimp only [xA, UnifiedVertexCutInput.toUniformCutInput]
    unfold DirectedSpectralData.R cutToSpectral cutToSpectralScale cutToSpectralHalfScale
      UnifiedVertexCutData.toUniformCutData; ring
  have hRS_eqB : 2 * (2 + u.n + u.m + (u.n * u.K) * (2 * ((u.m + 1) * u.n * (u.n + 2) *
      (u.n * u.K) * (u.n * u.K) * (u.n * u.K) * (u.n * u.K)))) = (cutToSpectral xB.1).R := by
    dsimp only [xB, UnifiedVertexCutInput.toInvDegCutInput]
    unfold DirectedSpectralData.R cutToSpectral cutToSpectralScale cutToSpectralHalfScale
      UnifiedVertexCutData.toInvDegCutData; ring
  have hp1 := parseUnifiedVertexCutRegion_cost raw
  rw [hget4] at hp1
  have hp2 := unifiedBuildUniformKeepReg_cost u.toFlat
  have hp3 := unifiedBuildInvDegKeepReg_cost u.toFlat
  have hp3c := unifiedBuildDegTwoThirdsKeepReg_cost u.toFlat
  have hp4 := dcComputeCapsKeepRegion_cost C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA
    (DirectedCutData.toFlat xA.1)
  have hp5 := dcComputeCapsKeepRegion_cost C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB
    (DirectedCutData.toFlat xB.1)
  have hcost_sum : (unifiedPrepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB).plan.cost
      (raw, xs) ≤
      parseUnifiedVertexCutRegion.plan.cost raw +
      unifiedBuildUniformKeepReg.plan.cost u.toFlat +
      unifiedBuildInvDegKeepReg.plan.cost u.toFlat +
      unifiedBuildDegTwoThirdsKeepReg.plan.cost u.toFlat +
      (dcComputeCapsKeepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA).plan.cost
        (DirectedCutData.toFlat xA.1) +
      (dcComputeCapsKeepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB).plan.cost
        (DirectedCutData.toFlat xB.1) +
      3 * (capsA.1.2.1 + capsA.2.2.2) + 6 * (capsB.1.2.1 + capsB.2.2.2) + 30 := by
    dsimp only [unifiedPrepRegion]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.action_cost]
    rw [hparse, unifiedBuildUniformKeepFn_eq u, unifiedBuildInvDegKeepFn_eq u]
    change (((((((((((((((parseUnifiedVertexCutRegion.plan.cost raw +
      unifiedBuildUniformKeepReg.plan.cost u.toFlat) + 1) +
      unifiedBuildInvDegKeepReg.plan.cost u.toFlat) + 1) +
      unifiedBuildDegTwoThirdsKeepReg.plan.cost u.toFlat) + 1) +
      (dcComputeCapsKeepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA).plan.cost
        (DirectedCutData.toFlat xA.1)) + 1) +
      (dcComputeCapsKeepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB).plan.cost
        (DirectedCutData.toFlat xB.1)) + 1) +
      (3 * (capsA.1.2.1 + capsA.2.2.2) + 4)) + 1) +
      (3 * (capsB.1.2.1 + capsB.2.2.2) + 4)) + 1) +
      (3 * (capsB.1.2.1 + capsB.2.2.2) + 4)) + 1 ≤ _
    omega
  have hp4' : (dcComputeCapsKeepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA).plan.cost
      (DirectedCutData.toFlat xA.1) ≤
      4 * u.n + 2 * (cutToSpectral xA.1).R.log2 + 2 * capsA.2.2.1.log2 +
      2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_trA + 55 := by
    rw [← hRS_eqA]; exact hp4
  have hp5' : (dcComputeCapsKeepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB).plan.cost
      (DirectedCutData.toFlat xB.1) ≤
      4 * u.n + 2 * (cutToSpectral xB.1).R.log2 + 2 * capsB.2.2.1.log2 +
      2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_trB + 55 := by
    rw [← hRS_eqB]; exact hp5
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hpow1 : 1 ≤ (logScale x) ^ d_prep := Nat.one_le_pow _ _ hlog1
  have hlog_pow : logScale x ≤ (logScale x) ^ d_prep :=
    Nat.le_self_pow (by dsimp only [d_prep]; omega) _
  set S := PublicInput.size x + xs.length + 1
  set L := (logScale x) ^ d_prep
  have h1S : 1 ≤ S := by omega
  have hSL : 1 ≤ S * L := Nat.mul_pos h1S hpow1
  have hS4 : 4 ≤ S := by
    have hn2 : 2 ≤ u.n := x.2.n_ge_two
    change 4 ≤ (u.n + u.m + 1) + xs.length + 1; omega
  have hSL4 : 4 ≤ S * L := hS4.trans (Nat.le_mul_of_pos_right S hpow1)
  have hlog_SL : logScale x ≤ S * L := hlog_pow.trans (Nat.le_mul_of_pos_left L h1S)
  have hsz_SL : PublicInput.size x ≤ S := by omega
  have hnm_SL : 32 * u.n + 39 * u.m ≤ 39 * (S * L) := by
    have h1 : u.n + u.m ≤ S := by change u.n + u.m ≤ (u.n + u.m + 1) + xs.length + 1; omega
    have h2 : S ≤ S * L := Nat.le_mul_of_pos_right S hpow1
    omega
  have hclog_n1 : Nat.clog 2 (u.n + 1) + 1 ≤ logScale x := by
    have hn1R : u.n + 1 ≤ u.R := by unfold UnifiedVertexCutData.R; omega
    have hcl := Nat.clog_mono_right 2 hn1R
    unfold logScale; change Nat.clog 2 (u.n + 1) + 1 ≤ Nat.clog 2 u.R + 1; omega
  have hn_clog_SL : 3 * (u.n * (Nat.clog 2 (u.n + 1) + 1)) + 2 * (u.n + 1).log2 ≤ 5 * (S * L) := by
    have hn_le_S : u.n ≤ S := by change u.n ≤ (u.n + u.m + 1) + xs.length + 1; omega
    have h1 : u.n * (Nat.clog 2 (u.n + 1) + 1) ≤ S * L :=
      Nat.mul_le_mul hn_le_S (hclog_n1.trans hlog_pow)
    have h2 : (u.n + 1).log2 ≤ S * L :=
      ((dvLog2_le_clog _).trans (by omega : Nat.clog 2 (u.n + 1) ≤ logScale x)).trans hlog_SL
    omega
  have hlogRSA' : Nat.clog 2 (cutToSpectral xA.1).R + 1 ≤ 8 * logScale xA := hlogRSA
  have hlogRSB' : Nat.clog 2 (cutToSpectral xB.1).R + 1 ≤ 8 * logScale xB := hlogRSB
  have hlogRMA' : Nat.clog 2 capsA.2.2.1 + 1 ≤ C_logRM * logScale xA := hlogRMA
  have hlogRMB' : Nat.clog 2 capsB.2.2.1 + 1 ≤ C_logRM * logScale xB := hlogRMB
  have hRSA_log : (cutToSpectral xA.1).R.log2 ≤ 32 * logScale x :=
    (dvLog2_le_clog _).trans (by omega)
  have hRSB_log : (cutToSpectral xB.1).R.log2 ≤ 32 * logScale x :=
    (dvLog2_le_clog _).trans (by omega)
  have hRMA_log : capsA.2.2.1.log2 ≤ 4 * C_logRM * logScale x := by
    have h1 : capsA.2.2.1.log2 ≤ C_logRM * logScale xA := (dvLog2_le_clog _).trans (by omega)
    calc capsA.2.2.1.log2 ≤ C_logRM * logScale xA := h1
      _ ≤ C_logRM * (4 * logScale x) := Nat.mul_le_mul_left _ hlogA_le
      _ = 4 * C_logRM * logScale x := by ring
  have hRMB_log : capsB.2.2.1.log2 ≤ 4 * C_logRM * logScale x := by
    have h1 : capsB.2.2.1.log2 ≤ C_logRM * logScale xB := (dvLog2_le_clog _).trans (by omega)
    calc capsB.2.2.1.log2 ≤ C_logRM * logScale xB := h1
      _ ≤ C_logRM * (4 * logScale x) := Nat.mul_le_mul_left _ hlogB_le
      _ = 4 * C_logRM * logScale x := by ring
  have hRMA_SL : 2 * capsA.2.2.1.log2 ≤ 8 * C_logRM * (S * L) := by
    calc 2 * capsA.2.2.1.log2 ≤ 2 * (4 * C_logRM * logScale x) := Nat.mul_le_mul_left 2 hRMA_log
      _ = 8 * C_logRM * logScale x := by ring
      _ ≤ 8 * C_logRM * (S * L) := Nat.mul_le_mul_left _ hlog_SL
  have hRMB_SL : 2 * capsB.2.2.1.log2 ≤ 8 * C_logRM * (S * L) := by
    calc 2 * capsB.2.2.1.log2 ≤ 2 * (4 * C_logRM * logScale x) := Nat.mul_le_mul_left 2 hRMB_log
      _ = 8 * C_logRM * logScale x := by ring
      _ ≤ 8 * C_logRM * (S * L) := Nat.mul_le_mul_left _ hlog_SL
  have hLA_SL : capsA.1.2.1 + capsA.2.2.2 ≤ C_tA * (S * L) := by
    calc capsA.1.2.1 + capsA.2.2.2
        ≤ C_tA * PublicInput.size x * (logScale x) ^ d_tA := hLA
      _ ≤ C_tA * S * L := Nat.mul_le_mul (Nat.mul_le_mul_left C_tA hsz_SL)
          (Nat.pow_le_pow_right hlog1 (by dsimp only [d_prep]; omega))
      _ = C_tA * (S * L) := by ring
  have hLB_SL : capsB.1.2.1 + capsB.2.2.2 ≤ C_tB * (S * L) := by
    calc capsB.1.2.1 + capsB.2.2.2
        ≤ C_tB * PublicInput.size x * (logScale x) ^ d_tB := hLB
      _ ≤ C_tB * S * L := Nat.mul_le_mul (Nat.mul_le_mul_left C_tB hsz_SL)
          (Nat.pow_le_pow_right hlog1 (by dsimp only [d_prep]; omega))
      _ = C_tB * (S * L) := by ring
  have h248_4 : 277 + 4 * d_ts + 4 * d_ks + 4 * d_ms + 2 * d_trA + 2 * d_trB ≤
      (248 + 4 * d_ts + 4 * d_ks + 4 * d_ms + 2 * d_trA + 2 * d_trB) * (S * L) := by
    have hA : 277 ≤ 248 * (S * L) := by omega
    have hB := Nat.le_mul_of_pos_right (4 * d_ts + 4 * d_ks + 4 * d_ms + 2 * d_trA + 2 * d_trB) hSL
    have hD : (248 + 4 * d_ts + 4 * d_ks + 4 * d_ms + 2 * d_trA + 2 * d_trB) * (S * L) =
        248 * (S * L) + (4 * d_ts + 4 * d_ks + 4 * d_ms + 2 * d_trA + 2 * d_trB) * (S * L) := by ring
    omega
  have hdist : C_prep * S * L =
      39 * (S * L) + 5 * (S * L) + 128 * (S * L) +
      (248 + 4 * d_ts + 4 * d_ks + 4 * d_ms + 2 * d_trA + 2 * d_trB) * (S * L) +
      8 * C_logRM * (S * L) + 8 * C_logRM * (S * L) +
      3 * (C_tA * (S * L)) + 6 * (C_tB * (S * L)) := by
    dsimp only [C_prep]; ring
  change (unifiedPrepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB).plan.cost
    (raw, xs) ≤ C_prep * S * L
  rw [hdist]
  change unifiedBuildUniformKeepReg.plan.cost u.toFlat ≤ 6 * u.n + 9 * u.m + 30 at hp2
  change unifiedBuildInvDegKeepReg.plan.cost u.toFlat ≤ 9 * u.n + 12 * u.m + 40 at hp3
  change unifiedBuildDegTwoThirdsKeepReg.plan.cost u.toFlat ≤
    3 * (u.n * (Nat.clog 2 (u.n + 1) + 1)) + 9 * u.n + 12 * u.m + 2 * (u.n + 1).log2 + 55 at hp3c
  have hRS_sum : 2 * (cutToSpectral xA.1).R.log2 + 2 * (cutToSpectral xB.1).R.log2 ≤
      128 * (S * L) := by omega
  omega

private theorem unified_sub_pipe_cost_bound
    (C_ts d_ts C_cs d_cs C_ms d_ms C_ks d_ks C_tr d_tr C_cr d_cr : ℕ)
    {solveRun : DirectedSpectralFlat × List ℕ → Output} (solveReg : VerifiedRegion solveRun)
    {roundRun : RoundCoreFlat × List ℕ → Output} (roundReg : VerifiedRegion roundRun)
    (hSolve_cost : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      solveReg.plan.cost (DirectedSpectralData.toFlat xS.1, xs) ≤
        C_cs * (PublicInput.size xS + xs.length + 1) * (logScale xS) ^ d_cs)
    (hRound_cost : ∀ (I : RoundCoreData) (_ : I.Valid) (xs : List ℕ),
      roundReg.plan.cost (I.toFlat, xs) ≤
        C_cr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr)
    (x : UnifiedVertexCutInput) (xSub : DirectedCutInput)
    (hsz : PublicInput.size xSub = PublicInput.size x)
    (hlog : logScale xSub ≤ 4 * logScale x)
    (off : ℕ) (xs : List ℕ) :
    let C_M0 := 1100 + C_ts * 2187 * 16 ^ d_ts
    let d_M0 := 16 + d_ts
    let C_RM := 1500 + 2 * C_ks * 24 ^ d_ks + 2 * C_ms * C_M0 ^ d_ms
    let d_RM := max (max 3 d_ks) (d_M0 * d_ms)
    let C_logRM := C_RM.log2 + d_RM + 3
    let C_st := C_ts * 2187 * 8 ^ d_ts
    let C_rt := C_tr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_tr
    let d_t := max d_ts (d_ks + d_tr)
    let d_c := max (max (d_ts + d_cs) (d_ks + d_tr)) (d_ks + d_cr) + 1
    let C_c := 500 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 2 * C_logRM +
      3 * C_st + 3 * C_rt +
      C_cs * (2188 + C_st) * 8 ^ d_cs +
      20 * (C_ks * 24 ^ d_ks + 1) +
      C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat xSub.1)
    let xsSub := dcSliceBits off (caps.1.2.1 + caps.2.2.2) xs
    (dualFlatPipelineRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveReg roundReg).plan.cost
        (DirectedCutData.toFlat xSub.1, xsSub) ≤
      C_c * (1 + (C_st + C_rt) * 4 ^ d_t) * 4 ^ d_c *
        (PublicInput.size x + xs.length + 1) * (logScale x) ^ (d_t + d_c) := by
  intro C_M0 d_M0 C_RM d_RM C_logRM C_st C_rt d_t d_c C_c caps xsSub
  have hp := dualFlatPipeline_cost_bound C_ts d_ts C_cs d_cs C_ms d_ms C_ks d_ks C_tr d_tr C_cr d_cr
    solveReg roundReg hSolve_cost hRound_cost xSub xsSub
  have hlen : xsSub.length = caps.1.2.1 + caps.2.2.2 := dvSliceBit_length _ _ _
  have hcap := unified_caps_tape_le C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x xSub hsz hlog
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hpow_t : 1 ≤ (logScale x) ^ d_t := Nat.one_le_pow _ _ hlog1
  have hsz_sum : PublicInput.size xSub + xsSub.length + 1 ≤
      (1 + (C_st + C_rt) * 4 ^ d_t) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_t := by
    rw [hsz, hlen]
    have h1 : PublicInput.size x + 1 ≤ (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_t :=
      (by omega : PublicInput.size x + 1 ≤ PublicInput.size x + xs.length + 1).trans
        (Nat.le_mul_of_pos_right _ hpow_t)
    have h2 : caps.1.2.1 + caps.2.2.2 ≤
        (C_st + C_rt) * 4 ^ d_t * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_t :=
      hcap.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    have hd : (1 + (C_st + C_rt) * 4 ^ d_t) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_t =
        (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_t +
        (C_st + C_rt) * 4 ^ d_t * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_t := by ring
    omega
  have hpow_c : (logScale xSub) ^ d_c ≤ 4 ^ d_c * (logScale x) ^ d_c := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlog d_c
  calc (dualFlatPipelineRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveReg roundReg).plan.cost
        (DirectedCutData.toFlat xSub.1, xsSub)
      ≤ C_c * (PublicInput.size xSub + xsSub.length + 1) * (logScale xSub) ^ d_c := hp
    _ ≤ C_c * ((1 + (C_st + C_rt) * 4 ^ d_t) * (PublicInput.size x + xs.length + 1) *
          (logScale x) ^ d_t) * (4 ^ d_c * (logScale x) ^ d_c) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left C_c hsz_sum) hpow_c
    _ = C_c * (1 + (C_st + C_rt) * 4 ^ d_t) * 4 ^ d_c *
          (PublicInput.size x + xs.length + 1) * (logScale x) ^ (d_t + d_c) := by
        rw [pow_add]; ring

private theorem uniform_balance_nat_of_real (d : DirectedCutData) (hd : d.Valid)
    (hkap : d.effKappa = 5 / 3)
    (hpi : ∀ v : Fin d.n, (d.toMeasure hd) v = 1 / (d.n : ℝ))
    (y : Output)
    (hbal : 1 / (cutBalanceConst * d.effKappa) ≤
      min ((d.toMeasure hd).measure (Output.cutSet y))
          ((d.toMeasure hd).measure (Output.cutSet y)ᶜ)) :
    let S : Finset (Fin d.n) := Output.cutSet y
    3 * d.n ≤ 167772160 * min S.card Sᶜ.card := by
  intro S
  have hn_pos : (0 : ℝ) < (d.n : ℝ) := by have := hd.n_ge_two; exact_mod_cast (by omega : 0 < d.n)
  have hmS : (d.toMeasure hd).measure S = (S.card : ℝ) / (d.n : ℝ) := by
    unfold ProbMeasure.measure
    rw [Finset.sum_congr rfl fun v _ => hpi v, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hmSc : (d.toMeasure hd).measure Sᶜ = (Sᶜ.card : ℝ) / (d.n : ℝ) := by
    unfold ProbMeasure.measure
    rw [Finset.sum_congr rfl fun v _ => hpi v, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hmS, hmSc, hkap] at hbal
  have hconst : 1 / (cutBalanceConst * (5 / 3 : ℝ)) = 3 / 167772160 := by
    unfold cutBalanceConst; norm_num
  rw [hconst] at hbal
  have hmin : min ((S.card : ℝ) / (d.n : ℝ)) ((Sᶜ.card : ℝ) / (d.n : ℝ)) =
      ((min S.card Sᶜ.card : ℕ) : ℝ) / (d.n : ℝ) := by
    by_cases hle : S.card ≤ Sᶜ.card
    · rw [Nat.min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt hn_pos))]
    · rw [Nat.min_eq_right (by omega), min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : Sᶜ.card ≤ S.card)) (le_of_lt hn_pos))]
  rw [hmin, div_le_div_iff₀ (by norm_num) hn_pos] at hbal
  have hnat : 3 * d.n ≤ min S.card Sᶜ.card * 167772160 := by exact_mod_cast hbal
  omega

/-- Reusable compiled genuine `Õ(n + m)` Word-RAM core region underlying
`tUnifiedVertexCut_of_dualRound` (directly composable by `MasterUnifiedCut.lean`!). -/
theorem unifiedVertexCutCoreRegion_of_dualRound
    {AcceptsRound : (I : RoundCoreData) → I.Valid → Output → Prop}
    {AcceptsDual : DirectedCutInput → Output → Prop}
    (a : ℕ)
    (hRoundDual : ∃ (baseRun : RoundCoreFlat × List ℕ → Output)
      (baseReg : VerifiedRegion baseRun)
      (C_tr d_tr C_cr d_cr : ℕ),
      ∀ (I : RoundCoreData) (hI : I.Valid),
        let tapeNeed := C_tr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr
        (∀ xs : List ℕ, (baseRun (I.withUniformVertexCaps.toFlat, xs)).1 = 0 ∨
          (baseRun (I.withUniformVertexCaps.toFlat, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          baseReg.plan.cost (I.withUniformVertexCaps.toFlat, xs) ≤
            C_cr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ (a + 2) ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              let y := baseRun (I.withUniformVertexCaps.toFlat, bs.map fun b => if b then 1 else 0)
              y.1 = 1 ∧ AcceptsRound I hI y))
    (hBridge : ∀ (x : DirectedCutInput) (ySolve yCut : Output)
      (hacc1 : SpectralSolveInput.accepts ⟨cutToSpectral x.1, cutToSpectral_valid x.2⟩ ySolve)
      (hI : (dvBuildRoundCore x.1 ySolve).Valid),
      AcceptsRound (dvBuildRoundCore x.1 ySolve) hI yCut → AcceptsDual x yCut)
    (hDualBalB : ∀ (x : UnifiedVertexCutInput) (y : Output),
      AcceptsDual x.toInvDegCutInput y →
        y.2.2.1.length = x.1.n ∧
        3 * x.1.n ≤ 167772160 * min (Output.cutSet (n := x.1.n) y).card
          (Output.cutSet (n := x.1.n) y)ᶜ.card)
    (hDualBalC : ∀ (x : UnifiedVertexCutInput) (y : Output),
      AcceptsDual x.toDegTwoThirdsCutInput y →
        y.2.2.1.length = x.1.n ∧
        3 * x.1.n ≤ 167772160 * min (Output.cutSet (n := x.1.n) y).card
          (Output.cutSet (n := x.1.n) y)ᶜ.card) :
    ∃ (run : List ℕ × List ℕ → Output) (reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost : ℕ),
      (∀ (x : UnifiedVertexCutInput) (xs : List ℕ),
        reg.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
          C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) ∧
      (∀ (x : UnifiedVertexCutInput) (N : ℕ),
        C_tape * PublicInput.size x * (logScale x) ^ d_tape ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              let y := run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
                bs.map fun b => if b then 1 else 0)
              y.1 = 1 ∧ UnifiedVertexCutInput.accepts AcceptsDual x y) := by
  obtain ⟨solveRun, solveReg, C_ts, d_ts, C_cs, d_cs, C_ms, d_ms, C_ks, d_ks, hSolve⟩ :=
    spectralSolveCoreRegion (a + 2)
  obtain ⟨roundRunA, roundRegA, C_trA, d_trA, C_crA, d_crA, hRoundA⟩ :=
    roundCoreRegion (a + 2)
  obtain ⟨baseRunB, baseRegB, C_trB, d_trB, C_crB, d_crB, hBaseB⟩ := hRoundDual
  let C_crB' := C_crB + 16
  let roundRunB := dualCostRoundRun baseRunB
  let roundRegB := dualCostRoundRegion baseRegB
  have hRoundB_cost : ∀ (I : RoundCoreData) (_ : I.Valid) (xs : List ℕ),
      roundRegB.plan.cost (I.toFlat, xs) ≤
        C_crB' * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_crB := by
    intro I hI xs
    have h1 := dualCostRoundRegion_cost baseRegB I xs
    have h2 := (hBaseB I hI).2.1 xs
    have hpow : 1 ≤ (Nat.clog 2 I.R + 1) ^ d_crB := Nat.one_le_pow _ _ (by omega)
    have hnm' : 16 * (I.d.n + I.d.m + 1) ≤
        16 * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_crB := by
      calc 16 * (I.d.n + I.d.m + 1)
          ≤ 16 * (I.d.n + I.d.m + 1) * (I.k + 1) := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ 16 * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_crB :=
          Nat.le_mul_of_pos_right _ hpow
    have hdist : C_crB' * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_crB =
        C_crB * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_crB +
        16 * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_crB := by
      dsimp only [C_crB']; ring
    rw [hdist]
    change (dualCostRoundRegion baseRegB).plan.cost (I.toFlat, xs) ≤ _
    omega
  have hRoundB_risk : ∀ (I : RoundCoreData) (hI : I.Valid) (N : ℕ),
      C_trB * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_trB ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ (a + 2) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := roundRunB (I.toFlat, bs.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ AcceptsRound I hI y := by
    intro I hI N hN
    obtain ⟨bad, hfrac, hok⟩ := (hBaseB I hI).2.2 N hN
    refine ⟨bad, hfrac, fun bs hbs hnb => ?_⟩
    have h := hok bs hbs hnb
    dsimp only [roundRunB, dualCostRoundRun]
    rwa [dualUniformCapFlat_eq]
  let C_M0 := 1100 + C_ts * 2187 * 16 ^ d_ts
  let d_M0 := 16 + d_ts
  let C_RM := 1500 + 2 * C_ks * 24 ^ d_ks + 2 * C_ms * C_M0 ^ d_ms
  let d_RM := max (max 3 d_ks) (d_M0 * d_ms)
  let C_logRM := C_RM.log2 + d_RM + 3
  let C_st := C_ts * 2187 * 8 ^ d_ts
  let C_rtA := C_trA * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_trA
  let C_rtB := C_trB * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_trB
  let d_tA := max d_ts (d_ks + d_trA)
  let d_tB := max d_ts (d_ks + d_trB)
  let C_tA := (C_st + C_rtA) * 4 ^ d_tA
  let C_tB := (C_st + C_rtB) * 4 ^ d_tB
  let d_tape := max d_tA d_tB
  let C_tape := C_tA + 2 * C_tB
  let d_prep := max d_tA d_tB + 1
  let C_prep := 420 + 4 * d_ts + 4 * d_ks + 4 * d_ms + 2 * d_trA + 2 * d_trB +
    16 * C_logRM + 3 * C_tA + 6 * C_tB
  let d_cA := max (max (d_ts + d_cs) (d_ks + d_trA)) (d_ks + d_crA) + 1
  let C_cA := 500 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_trA + 2 * C_logRM +
    3 * C_st + 3 * C_rtA + C_cs * (2188 + C_st) * 8 ^ d_cs +
    20 * (C_ks * 24 ^ d_ks + 1) + C_crA * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_crA
  let d_cB := max (max (d_ts + d_cs) (d_ks + d_trB)) (d_ks + d_crB) + 1
  let C_cB := 500 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_trB + 2 * C_logRM +
    3 * C_st + 3 * C_rtB + C_cs * (2188 + C_st) * 8 ^ d_cs +
    20 * (C_ks * 24 ^ d_ks + 1) + C_crB' * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_crB
  let C_pA := C_cA * (1 + C_tA) * 4 ^ d_cA
  let C_pB := C_cB * (1 + C_tB) * 4 ^ d_cB
  let d_cost := max d_prep (max (d_tA + d_cA) (d_tB + d_cB))
  let C_cost := C_prep + C_pA + 2 * C_pB + 300
  refine ⟨unifiedFullRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB
      solveRun roundRunA baseRunB,
    unifiedFullRegionImpl C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB
      solveReg roundRegA baseRegB,
    C_tape, d_tape, C_cost, d_cost, ?_, ?_⟩
  · intro x xs
    set u := x.1; set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    set xA := x.toUniformCutInput; set xB := x.toInvDegCutInput; set xC := x.toDegTwoThirdsCutInput
    set capsA := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA (DirectedCutData.toFlat xA.1)
    set capsB := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB (DirectedCutData.toFlat xB.1)
    set LA := capsA.1.2.1 + capsA.2.2.2
    set LB := capsB.1.2.1 + capsB.2.2.2
    have hcapsC_eq : dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB
        (DirectedCutData.toFlat xC.1) = capsB :=
      unified_caps_degTwoThirds_eq_invDeg C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB u
    have hprep_eq : unifiedPrepFn C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB (raw, xs) =
        ((DirectedCutData.toFlat u.toUniformCutData, dcSliceBits 0 LA xs),
         (DirectedCutData.toFlat u.toInvDegCutData, dcSliceBits LA LB xs),
         (DirectedCutData.toFlat u.toDegTwoThirdsCutData, dcSliceBits (LA + LB) LB xs),
         u.toFlat) :=
      unifiedPrepFn_eq C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB u xs
    have hprep_c := unified_prep_cost_bound C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB x xs
    have hpA_c := unified_sub_pipe_cost_bound C_ts d_ts C_cs d_cs C_ms d_ms C_ks d_ks C_trA d_trA
      C_crA d_crA solveReg roundRegA (fun xS w => (hSolve xS).2.1 w)
      (fun I hI w => (hRoundA I hI).2.1 w) x xA rfl (unified_logScale_sub_le x).1 0 xs
    have hpB_c := unified_sub_pipe_cost_bound C_ts d_ts C_cs d_cs C_ms d_ms C_ks d_ks C_trB d_trB
      C_crB' d_crB solveReg roundRegB (fun xS w => (hSolve xS).2.1 w) hRoundB_cost
      x xB rfl (unified_logScale_sub_le x).2.1 LA xs
    have hpC_c0 := unified_sub_pipe_cost_bound C_ts d_ts C_cs d_cs C_ms d_ms C_ks d_ks C_trB d_trB
      C_crB' d_crB solveReg roundRegB (fun xS w => (hSolve xS).2.1 w) hRoundB_cost
      x xC rfl (unified_logScale_sub_le x).2.2 (LA + LB) xs
    dsimp only at hpA_c hpB_c hpC_c0
    rw [hcapsC_eq] at hpC_c0
    dsimp only [unifiedFullRegionImpl]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.action_cost]
    change ((((((unifiedPrepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB).plan.cost
      (raw, xs) +
      (dualFlatPipelineRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA solveReg roundRegA).plan.cost
        (unifiedPrepFn C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB (raw, xs)).1) + 1) +
      (dualFlatPipelineRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB solveReg roundRegB).plan.cost
        (unifiedPrepFn C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB (raw, xs)).2.1) + 1) +
      (dualFlatPipelineRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB solveReg roundRegB).plan.cost
        (unifiedPrepFn C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB (raw, xs)).2.2.1) + 1 +
      unifiedPostRegion.plan.cost _ ≤ _
    rw [hprep_eq]
    dsimp only
    set y1 := dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA solveRun roundRunA
      (DirectedCutData.toFlat u.toUniformCutData, dcSliceBits 0 LA xs)
    set y2 := dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB solveRun roundRunB
      (DirectedCutData.toFlat u.toInvDegCutData, dcSliceBits LA LB xs)
    set y3 := dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB solveRun roundRunB
      (DirectedCutData.toFlat u.toDegTwoThirdsCutData, dcSliceBits (LA + LB) LB xs)
    have hpost_c := unifiedPostRegion_cost (y1, y2, y3, u.toFlat)
    have hr1_eq := (unifiedEvalCutKeepFn_eq u y1).1
    have hr2_eq := (unifiedEvalCutKeepFn_eq u y2).1
    have hr3_eq := (unifiedEvalCutKeepFn_eq u y3).1
    have hpost_u : unifiedPostRegion.plan.cost (y1, y2, y3, u.toFlat) ≤ 69 * u.n + 18 * u.m + 175 := by
      dsimp only at hpost_c
      have h1 : (unifiedEvalCutKeepFn (u.toFlat, y1)).2.1 = u.toFlat := congrArg Prod.fst hr1_eq
      rw [h1] at hpost_c
      have h2 : (unifiedEvalCutKeepFn (u.toFlat, y2)).2.1 = u.toFlat := congrArg Prod.fst hr2_eq
      rw [h2] at hpost_c
      have h3 : (unifiedEvalCutKeepFn (u.toFlat, y3)).2.1 = u.toFlat := congrArg Prod.fst hr3_eq
      rw [h3] at hpost_c
      have hfn : u.toFlat.1.1 = u.n := rfl
      have hfm : u.toFlat.1.2.1 = u.m := rfl
      rw [hfn, hfm] at hpost_c
      omega
    have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
    have hpow_c : 1 ≤ (logScale x) ^ d_cost := Nat.one_le_pow _ _ hlog1
    set S := PublicInput.size x + xs.length + 1
    have hpost_le : 69 * u.n + 18 * u.m + 178 ≤ 300 * S * (logScale x) ^ d_cost := by
      have h1 : u.n + u.m + 1 ≤ S := by change u.n + u.m + 1 ≤ (u.n + u.m + 1) + xs.length + 1; omega
      have h2 : S ≤ S * (logScale x) ^ d_cost := Nat.le_mul_of_pos_right S hpow_c
      have h3 : 69 * u.n + 18 * u.m + 178 ≤ 300 * S := by omega
      have h4 : 300 * S * (logScale x) ^ d_cost = 300 * (S * (logScale x) ^ d_cost) := by ring
      rw [h4]; omega
    have hprep_d : (unifiedPrepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB).plan.cost
        (raw, xs) ≤ C_prep * S * (logScale x) ^ d_cost :=
      hprep_c.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_left _ _)))
    have hpA_d : (dualFlatPipelineRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA solveReg roundRegA).plan.cost
        (DirectedCutData.toFlat u.toUniformCutData, dcSliceBits 0 LA xs) ≤
        C_pA * S * (logScale x) ^ d_cost :=
      hpA_c.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1
        ((le_max_left _ _).trans (le_max_right _ _))))
    have hpB_d : (dualFlatPipelineRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB solveReg roundRegB).plan.cost
        (DirectedCutData.toFlat u.toInvDegCutData, dcSliceBits LA LB xs) ≤
        C_pB * S * (logScale x) ^ d_cost :=
      hpB_c.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1
        ((le_max_right _ _).trans (le_max_right _ _))))
    have hpC_d : (dualFlatPipelineRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB solveReg roundRegB).plan.cost
        (DirectedCutData.toFlat u.toDegTwoThirdsCutData, dcSliceBits (LA + LB) LB xs) ≤
        C_pB * S * (logScale x) ^ d_cost :=
      hpC_c0.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1
        ((le_max_right _ _).trans (le_max_right _ _))))
    have hdist : C_cost * S * (logScale x) ^ d_cost =
        C_prep * S * (logScale x) ^ d_cost + C_pA * S * (logScale x) ^ d_cost +
        C_pB * S * (logScale x) ^ d_cost + C_pB * S * (logScale x) ^ d_cost +
        300 * S * (logScale x) ^ d_cost := by
      dsimp only [C_cost]; ring
    change (unifiedPrepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB).plan.cost
        (raw, xs) +
      (dualFlatPipelineRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA solveReg roundRegA).plan.cost
        (DirectedCutData.toFlat u.toUniformCutData, dcSliceBits 0 LA xs) + 1 +
      (dualFlatPipelineRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB solveReg roundRegB).plan.cost
        (DirectedCutData.toFlat u.toInvDegCutData, dcSliceBits LA LB xs) + 1 +
      (dualFlatPipelineRegion C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB solveReg roundRegB).plan.cost
        (DirectedCutData.toFlat u.toDegTwoThirdsCutData, dcSliceBits (LA + LB) LB xs) + 1 +
      unifiedPostRegion.plan.cost (y1, y2, y3, u.toFlat) ≤ C_cost * S * (logScale x) ^ d_cost
    rw [hdist]
    omega
  · intro x N hN
    set u := x.1
    set xA := x.toUniformCutInput; set xB := x.toInvDegCutInput; set xC := x.toDegTwoThirdsCutInput
    set capsA := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA (DirectedCutData.toFlat xA.1)
    set capsB := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB (DirectedCutData.toFlat xB.1)
    set LA := capsA.1.2.1 + capsA.2.2.2
    set LB := capsB.1.2.1 + capsB.2.2.2
    have hcapsC_eq : dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB
        (DirectedCutData.toFlat xC.1) = capsB :=
      unified_caps_degTwoThirds_eq_invDeg C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB u
    have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
    have hLA_le := unified_caps_tape_le C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA x xA rfl
      (unified_logScale_sub_le x).1
    have hLB_le := unified_caps_tape_le C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB x xB rfl
      (unified_logScale_sub_le x).2.1
    have hLABC_le : LA + (LB + LB) ≤ N := by
      have h1 : LA ≤ C_tA * PublicInput.size x * (logScale x) ^ d_tape :=
        hLA_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_left _ _)))
      have h2 : LB ≤ C_tB * PublicInput.size x * (logScale x) ^ d_tape :=
        hLB_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_right _ _)))
      have hd : C_tape * PublicInput.size x * (logScale x) ^ d_tape =
          C_tA * PublicInput.size x * (logScale x) ^ d_tape +
          2 * (C_tB * PublicInput.size x * (logScale x) ^ d_tape) := by dsimp only [C_tape]; ring
      omega
    have hBridgeA : ∀ (xc : DirectedCutInput) (ySolve yCut : Output)
        (_ : SpectralSolveInput.accepts ⟨cutToSpectral xc.1, cutToSpectral_valid xc.2⟩ ySolve)
        (hI : (dvBuildRoundCore xc.1 ySolve).Valid),
        (dvBuildRoundCore xc.1 ySolve).AcceptsCut hI yCut.2.2.1 →
          DirectedCutInput.accepts xc yCut := by
      intro xc ySolve yCut hacc1 hI ⟨hlen_c, hbal_c, hexp_c⟩
      rw [dvBuildRoundCore_kappaReal] at hbal_c
      rw [dvBuildRoundCore_deltaReal, dvBuildRoundCore_toEmbedding] at hexp_c
      exact cutToSpectral_round_accepts xc hacc1 hlen_c hbal_c hexp_c
    obtain ⟨badA, hfracA, hokA⟩ := dualFlatPipeline_risk_bound
      (AcceptsRound := fun I hI y => I.AcceptsCut hI y.2.2.1)
      (a + 1) C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA solveRun roundRunA
      (fun xS w => (hSolve xS).2.2.1 w)
      (fun xS w => (hSolve xS).2.2.2.1 w)
      (fun xS N' hN' => (hSolve xS).2.2.2.2 N' hN')
      (fun I hI N' hN' => (hRoundA I hI).2.2 N' hN')
      hBridgeA xA LA le_rfl
    obtain ⟨badB, hfracB, hokB⟩ := dualFlatPipeline_risk_bound
      (a + 1) C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB solveRun roundRunB
      (fun xS w => (hSolve xS).2.2.1 w)
      (fun xS w => (hSolve xS).2.2.2.1 w)
      (fun xS N' hN' => (hSolve xS).2.2.2.2 N' hN')
      hRoundB_risk hBridge xB LB le_rfl
    obtain ⟨badC, hfracC, hokC⟩ := dualFlatPipeline_risk_bound
      (a + 1) C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB solveRun roundRunB
      (fun xS w => (hSolve xS).2.2.1 w)
      (fun xS w => (hSolve xS).2.2.2.1 w)
      (fun xS N' hN' => (hSolve xS).2.2.2.2 N' hN')
      hRoundB_risk hBridge xC LB (by rw [hcapsC_eq])
    let badBC (bs2 : List Bool) : Prop := badB (bs2.take LB) ∨ badC ((bs2.drop LB).take LB)
    let badAll (bs : List Bool) : Prop :=
      badA (bs.take LA) ∨ badBC ((bs.drop LA).take (LB + LB))
    refine ⟨badAll, ?_, ?_⟩
    · have hR4 : 4 ≤ u.R := by unfold UnifiedVertexCutData.R; omega
      have hR_pos : (0 : ℝ) < (u.R : ℝ) := by exact_mod_cast (by omega : 0 < u.R)
      have hR_leA : (u.R : ℝ) ≤ (PublicInput.R xA : ℝ) := by
        exact_mod_cast (UnifiedVertexCutData.toUniformCutData_R_bounds x.2).1
      have hR_leB : (u.R : ℝ) ≤ (PublicInput.R xB : ℝ) := hR_leA
      have hR_leC : (u.R : ℝ) ≤ (PublicInput.R xC : ℝ) := hR_leA
      have hpA : (tapeFraction LA badA : ℝ) ≤ 1 / (u.R : ℝ) ^ (a + 1) :=
        hfracA.trans (one_div_le_one_div_of_le (pow_pos hR_pos _)
          (pow_le_pow_left₀ (le_of_lt hR_pos) hR_leA _))
      have hpB : (tapeFraction LB badB : ℝ) ≤ 1 / (u.R : ℝ) ^ (a + 1) :=
        hfracB.trans (one_div_le_one_div_of_le (pow_pos hR_pos _)
          (pow_le_pow_left₀ (le_of_lt hR_pos) hR_leB _))
      have hpC : (tapeFraction LB badC : ℝ) ≤ 1 / (u.R : ℝ) ^ (a + 1) :=
        hfracC.trans (one_div_le_one_div_of_le (pow_pos hR_pos _)
          (pow_le_pow_left₀ (le_of_lt hR_pos) hR_leC _))
      have hpBC : (tapeFraction (LB + LB) badBC : ℝ) ≤
          1 / (u.R : ℝ) ^ (a + 1) + 1 / (u.R : ℝ) ^ (a + 1) :=
        dvTapeFraction_two_stage_le LB LB (LB + LB) le_rfl badB (fun _ => badC)
          (by positivity) hpB (fun _ _ _ => hpC)
      have htot := dvTapeFraction_two_stage_le LA (LB + LB) N hLABC_le badA (fun _ => badBC)
        (by positivity) hpA (fun _ _ _ => hpBC)
      have h3div : 1 / (u.R : ℝ) ^ (a + 1) +
          (1 / (u.R : ℝ) ^ (a + 1) + 1 / (u.R : ℝ) ^ (a + 1)) ≤ 1 / (u.R : ℝ) ^ a := by
        rw [← add_div, ← add_div, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
        have h3R : (3 : ℝ) ≤ (u.R : ℝ) := by exact_mod_cast (by omega : 3 ≤ u.R)
        have hpa : (0 : ℝ) ≤ (u.R : ℝ) ^ a := by positivity
        nlinarith only [h3R, hpa]
      exact htot.trans h3div
    · intro bs hbs hnb
      have hnbA : ¬ badA (bs.take LA) := fun h1 => hnb (Or.inl h1)
      have hnbBC : ¬ badBC ((bs.drop LA).take (LB + LB)) := fun h2 => hnb (Or.inr h2)
      have htakeB : ((bs.drop LA).take (LB + LB)).take LB = (bs.drop LA).take LB := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have htakeC : (((bs.drop LA).take (LB + LB)).drop LB).take LB = (bs.drop (LA + LB)).take LB := by
        rw [List.drop_take, List.drop_drop, List.take_take,
          show LB + LB - LB = LB by omega, Nat.min_eq_left le_rfl]
      have hnbB : ¬ badB ((bs.drop LA).take LB) := fun h => hnbBC (Or.inl (by rwa [htakeB]))
      have hnbC : ¬ badC ((bs.drop (LA + LB)).take LB) := fun h => hnbBC (Or.inr (by rwa [htakeC]))
      have hbsA : (bs.take LA).length = LA := by simp [hbs]; omega
      have hbsB : ((bs.drop LA).take LB).length = LB := by simp [hbs]; omega
      have hbsC : ((bs.drop (LA + LB)).take LB).length = LB := by simp [hbs]; omega
      obtain ⟨hf1, hacc1⟩ := hokA (bs.take LA) hbsA hnbA
      obtain ⟨hf2, hacc2⟩ := hokB ((bs.drop LA).take LB) hbsB hnbB
      obtain ⟨hf3, hacc3⟩ := hokC ((bs.drop (LA + LB)).take LB) hbsC hnbC
      have hxsA : dcSliceBits 0 LA (bs.map fun b => if b then 1 else 0) =
          (bs.take LA).map fun b => if b then 1 else 0 := by
        simpa using dvSliceBit_of_bools 0 LA bs (by omega)
      have hxsB : dcSliceBits LA LB (bs.map fun b => if b then 1 else 0) =
          ((bs.drop LA).take LB).map fun b => if b then 1 else 0 :=
        dvSliceBit_of_bools LA LB bs (by omega)
      have hxsC : dcSliceBits (LA + LB) LB (bs.map fun b => if b then 1 else 0) =
          ((bs.drop (LA + LB)).take LB).map fun b => if b then 1 else 0 :=
        dvSliceBit_of_bools (LA + LB) LB bs (by omega)
      set y1 := dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA solveRun roundRunA
        (DirectedCutData.toFlat xA.1, (bs.take LA).map fun b => if b then 1 else 0)
      set y2 := dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB solveRun roundRunB
        (DirectedCutData.toFlat xB.1, ((bs.drop LA).take LB).map fun b => if b then 1 else 0)
      set y3 := dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB solveRun roundRunB
        (DirectedCutData.toFlat xC.1, ((bs.drop (LA + LB)).take LB).map fun b => if b then 1 else 0)
      have hout_eq : unifiedFullRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB
          solveRun roundRunA baseRunB
          (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
            bs.map fun b => if b then 1 else 0) =
          unifiedPostFn (y1, y2, y3, u.toFlat) := by
        unfold unifiedFullRunFn
        dsimp only
        change unifiedPostFn (dualFlatRunFn _ _ _ _ _ _ _ _ _ _
            (unifiedPrepFn _ _ _ _ _ _ _ _ _ _ (Formalgo.Code.encode (Value := ℕ) u.sections, _)).1,
          dualFlatRunFn _ _ _ _ _ _ _ _ _ _
            (unifiedPrepFn _ _ _ _ _ _ _ _ _ _ (Formalgo.Code.encode (Value := ℕ) u.sections, _)).2.1,
          dualFlatRunFn _ _ _ _ _ _ _ _ _ _
            (unifiedPrepFn _ _ _ _ _ _ _ _ _ _ (Formalgo.Code.encode (Value := ℕ) u.sections, _)).2.2.1,
          (unifiedPrepFn _ _ _ _ _ _ _ _ _ _ (Formalgo.Code.encode (Value := ℕ) u.sections, _)).2.2.2) = _
        rw [unifiedPrepFn_eq C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA C_trB d_trB u]
        change unifiedPostFn
          (dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_trA d_trA solveRun roundRunA
            (DirectedCutData.toFlat xA.1, dcSliceBits 0 LA (bs.map fun b => if b then 1 else 0)),
           dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB solveRun roundRunB
            (DirectedCutData.toFlat xB.1, dcSliceBits LA LB (bs.map fun b => if b then 1 else 0)),
           dualFlatRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_trB d_trB solveRun roundRunB
            (DirectedCutData.toFlat xC.1, dcSliceBits (LA + LB) LB (bs.map fun b => if b then 1 else 0)),
           u.toFlat) = unifiedPostFn (y1, y2, y3, u.toFlat)
        rw [hxsA, hxsB, hxsC]
      have hev1 := unifiedEvalCutKeepFn_eq u y1
      have hev2 := unifiedEvalCutKeepFn_eq u y2
      have hev3 := unifiedEvalCutKeepFn_eq u y3
      have hbal1 : 3 * u.n ≤ 167772160 * min (Output.cutSet (n := u.n) y1).card
          (Output.cutSet (n := u.n) y1)ᶜ.card := by
        have hkapA : xA.1.effKappa = 5 / 3 := by
          change (if (5 : ℕ) = 0 then _ else (5 : ℝ) / (3 : ℝ)) = 5 / 3; norm_num
        exact uniform_balance_nat_of_real xA.1 xA.2 hkapA
          (UnifiedVertexCutData.toUniformCutData_toMeasure x.2) y1 hacc1.2.1
      have hbal2 := hDualBalB x y2 hacc2
      have hbal3 := hDualBalC x y3 hacc3
      set ev1 := (unifiedEvalCutKeepFn (u.toFlat, y1)).1
      set ev2 := (unifiedEvalCutKeepFn (u.toFlat, y2)).1
      set ev3 := (unifiedEvalCutKeepFn (u.toFlat, y3)).1
      have hok_ev1 : ev1.1 = 1 := hev1.2.1.mpr ⟨hf1, hacc1.1, hbal1⟩
      have hok_ev2 : ev2.1 = 1 := hev2.2.1.mpr ⟨hf2, hbal2.1, hbal2.2⟩
      have hok_ev3 : ev3.1 = 1 := hev3.2.1.mpr ⟨hf3, hbal3.1, hbal3.2⟩
      set y12 := unifiedPickBetterCutFn (u.n, ev1, y1, ev2, y2)
      set ev12 : ℕ × ℕ :=
        (if ev1.1 = 1 ∨ ev2.1 = 1 then 1 else 0,
         if ev1.1 = 1 ∧ (ev2.1 = 0 ∨ ev1.2 ≤ ev2.2) then ev1.2 else ev2.2)
      have hpost_eq : unifiedPostFn (y1, y2, y3, u.toFlat) =
          unifiedPickBetterCutFn (u.n, ev12, y12, ev3, y3) := by
        unfold unifiedPostFn; dsimp only
        rw [hev1.1]; dsimp only; rw [hev2.1]; dsimp only; rw [hev3.1]; rfl
      have hpick12 := unifiedPickBetterCut_sound u y1 y2 ev1 ev2
        ⟨hok_ev1, hev1.2.2⟩ ⟨hok_ev2, hev2.2.2⟩
      have hev12_spec : ev12.1 = 1 ∧ ev12.2 =
          min (u.toDigraph.outBoundary (Output.cutSet (n := u.n) y12)).card
              (u.toDigraph.outBoundary (Output.cutSet (n := u.n) y12)ᶜ).card ∧
          ev12.2 ≤ ev1.2 ∧ ev12.2 ≤ ev2.2 := by
        dsimp only [ev12]
        rw [hok_ev1, hok_ev2]
        have h10 : (1 = 0 ∨ ev1.2 ≤ ev2.2) ↔ ev1.2 ≤ ev2.2 := by omega
        simp only [true_or, ↓reduceIte, true_and, h10]
        rcases hpick12.2.2 with ⟨hS12, hle⟩ | ⟨hS12, hlt⟩
        · rw [if_pos hle, hS12]; exact ⟨hev1.2.2, le_rfl, hle⟩
        · rw [if_neg (by omega), hS12]; exact ⟨hev2.2.2, le_of_lt hlt, le_rfl⟩
      have hbal12 : 3 * u.n ≤ 167772160 * min (Output.cutSet (n := u.n) y12).card
          (Output.cutSet (n := u.n) y12)ᶜ.card := by
        rcases hpick12.2.2 with ⟨hS12, _⟩ | ⟨hS12, _⟩
        · rw [hS12]; exact hbal1
        · rw [hS12]; exact hbal2.2
      have hpick123 := unifiedPickBetterCut_sound u y12 y3 ev12 ev3
        ⟨hev12_spec.1, hev12_spec.2.1⟩ ⟨hok_ev3, hev3.2.2⟩
      set yOut := unifiedPickBetterCutFn (u.n, ev12, y12, ev3, y3)
      set bndS := min (u.toDigraph.outBoundary (Output.cutSet (n := u.n) yOut)).card
          (u.toDigraph.outBoundary (Output.cutSet (n := u.n) yOut)ᶜ).card
      have hbnd_le12 : bndS ≤ ev12.2 := by
        rcases hpick123.2.2 with ⟨hS, _⟩ | ⟨hS, hlt⟩
        · dsimp only [bndS]; rw [hS, ← hev12_spec.2.1]
        · dsimp only [bndS]; rw [hS, ← hev3.2.2]; exact le_of_lt hlt
      have hbnd_le3 : bndS ≤ ev3.2 := by
        rcases hpick123.2.2 with ⟨hS, hle⟩ | ⟨hS, _⟩
        · dsimp only [bndS]; rw [hS, ← hev12_spec.2.1]; exact hle
        · dsimp only [bndS]; rw [hS, ← hev3.2.2]
      dsimp only
      rw [hout_eq, hpost_eq]
      refine ⟨hpick123.1, hpick123.2.1, ?_, ?_, ?_, ?_⟩
      · rcases hpick123.2.2 with ⟨hS, _⟩ | ⟨hS, _⟩
        · rw [hS]; exact hbal12
        · rw [hS]; exact hbal3.2
      · refine ⟨y1, hacc1, ?_⟩
        rw [← hev1.2.2]; exact hbnd_le12.trans hev12_spec.2.2.1
      · refine ⟨y2, hacc2, ?_⟩
        rw [← hev2.2.2]; exact hbnd_le12.trans hev12_spec.2.2.2
      · refine ⟨y3, hacc3, ?_⟩
        rw [← hev3.2.2]; exact hbnd_le3

/-- **Parameter-Free 3-Branch Unified Near-Linear Monte Carlo Vertex Cut
(`tUnifiedVertexCut_of_dualRound`)**:
takes ONLY `(n, m, U, delta, tail, head)` (NO capacities, NO graph parameters), runs all THREE
pipelines — uniform (`p = 0`), inverse-degree (`p = 1`), and two-thirds-degree (`p = 2/3`) — on
three disjoint tape slices, evaluates exact balance and `min |∂⁺ S| |∂⁺ Sᶜ|` for all three in
`O(n + m)` steps, and returns the smallest balanced cut! -/
theorem tUnifiedVertexCut_of_dualRound
    {AcceptsRound : (I : RoundCoreData) → I.Valid → Output → Prop}
    {AcceptsDual : DirectedCutInput → Output → Prop}
    (a : ℕ)
    (hRoundDual : ∃ (baseRun : RoundCoreFlat × List ℕ → Output)
      (baseReg : VerifiedRegion baseRun)
      (C_tr d_tr C_cr d_cr : ℕ),
      ∀ (I : RoundCoreData) (hI : I.Valid),
        let tapeNeed := C_tr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr
        (∀ xs : List ℕ, (baseRun (I.withUniformVertexCaps.toFlat, xs)).1 = 0 ∨
          (baseRun (I.withUniformVertexCaps.toFlat, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          baseReg.plan.cost (I.withUniformVertexCaps.toFlat, xs) ≤
            C_cr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ (a + 2) ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              let y := baseRun (I.withUniformVertexCaps.toFlat, bs.map fun b => if b then 1 else 0)
              y.1 = 1 ∧ AcceptsRound I hI y))
    (hBridge : ∀ (x : DirectedCutInput) (ySolve yCut : Output)
      (hacc1 : SpectralSolveInput.accepts ⟨cutToSpectral x.1, cutToSpectral_valid x.2⟩ ySolve)
      (hI : (dvBuildRoundCore x.1 ySolve).Valid),
      AcceptsRound (dvBuildRoundCore x.1 ySolve) hI yCut → AcceptsDual x yCut)
    (hDualBalB : ∀ (x : UnifiedVertexCutInput) (y : Output),
      AcceptsDual x.toInvDegCutInput y →
        y.2.2.1.length = x.1.n ∧
        3 * x.1.n ≤ 167772160 * min (Output.cutSet (n := x.1.n) y).card
          (Output.cutSet (n := x.1.n) y)ᶜ.card)
    (hDualBalC : ∀ (x : UnifiedVertexCutInput) (y : Output),
      AcceptsDual x.toDegTwoThirdsCutInput y →
        y.2.2.1.length = x.1.n ∧
        3 * x.1.n ≤ 167772160 * min (Output.cutSet (n := x.1.n) y).card
          (Output.cutSet (n := x.1.n) y)ᶜ.card) :
    SolvesNearLinearMC UnifiedVertexCutInput (UnifiedVertexCutInput.accepts AcceptsDual) a := by
  obtain ⟨_, reg, C_tape, d_tape, C_cost, d_cost, hcost, hrisk⟩ :=
    unifiedVertexCutCoreRegion_of_dualRound a hRoundDual hBridge hDualBalB hDualBalC
  refine solvesNearLinearMC_of_region reg C_tape d_tape C_cost d_cost 20 2 1 ?_ ?_ ?_ ?_ ?_
    hcost hrisk
  · intro x; change 1 ≤ x.1.n + x.1.m + 1; omega
  · intro x; change 2 ≤ 2 * (2 + x.1.n + x.1.m + x.1.U); omega
  · intro x
    change x.1.n + x.1.m + 1 ≤ (2 * (2 + x.1.n + x.1.m + x.1.U) + 2) ^ 1
    rw [pow_one]; omega
  · intro x
    have hlen : (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length = 8 + 3 * x.1.m :=
      unified_encode_len_eq x.1
    have hlog1 : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ (by unfold logScale; omega)
    rw [hlen]
    calc 8 + 3 * x.1.m ≤ 20 * (PublicInput.size x + 1) * 1 := by
          change 8 + 3 * x.1.m ≤ 20 * ((x.1.n + x.1.m + 1) + 1) * 1; omega
      _ ≤ 20 * (PublicInput.size x + 1) * (logScale x) ^ 2 := Nat.mul_le_mul_left _ hlog1
  · intro x; exact unified_encode_metric_le x

/-- Reusable compiled genuine `Õ(n + m)` core region for `tUnifiedVertexCut`. -/
theorem unifiedVertexCutCoreRegion (a : ℕ) :
    ∃ (run : List ℕ × List ℕ → Output) (reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost : ℕ),
      (∀ (x : UnifiedVertexCutInput) (xs : List ℕ),
        reg.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
          C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) ∧
      (∀ (x : UnifiedVertexCutInput) (N : ℕ),
        C_tape * PublicInput.size x * (logScale x) ^ d_tape ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              let y := run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
                bs.map fun b => if b then 1 else 0)
              y.1 = 1 ∧ UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y) :=
  unifiedVertexCutCoreRegion_of_dualRound a (roundCoreRegion_dualRound (a + 2))
    dualRoundAccepts_bridge
    (fun x y hacc => by
      have hkap : x.toInvDegCutInput.1.effKappa = 5 / 3 := by
        change (if (5 : ℕ) = 0 then _ else (5 : ℝ) / (3 : ℝ)) = 5 / 3; norm_num
      exact ⟨hacc.1, uniform_balance_nat_of_real x.toInvDegCutInput.1 x.toInvDegCutInput.2
        hkap (UnifiedVertexCutData.toInvDegCutData_toMeasure x.2) y hacc.2.1⟩)
    (fun x y hacc => by
      have hkap : x.toDegTwoThirdsCutInput.1.effKappa = 5 / 3 := by
        change (if (5 : ℕ) = 0 then _ else (5 : ℝ) / (3 : ℝ)) = 5 / 3; norm_num
      exact ⟨hacc.1, uniform_balance_nat_of_real x.toDegTwoThirdsCutInput.1 x.toDegTwoThirdsCutInput.2
        hkap (UnifiedVertexCutData.toDegTwoThirdsCutData_toMeasure x.2) y hacc.2.1⟩)

/-- **Unconditional Parameter-Free 3-Branch Unified Near-Linear Monte Carlo Vertex Cut
(`tUnifiedVertexCut`)**:
genuine `Õ(n + m)` Monte Carlo Word-RAM algorithm on `tdWordRAM [.less, .add, .sub, .mul, .div]`
taking ONLY `(n, m, U, delta, tail, head)` (NO capacities, NO graph parameters `g, h, d, p, k, L`),
running uniform (`p = 0`), inverse-degree (`p = 1`), and two-thirds-degree (`p = 2/3`) spectral
cuts internally, and returning a balanced vertex cut whose out-boundary `min |∂⁺ S| |∂⁺ Sᶜ|` is
simultaneously `≤` ALL THREE! -/
theorem tUnifiedVertexCut (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual) a :=
  tUnifiedVertexCut_of_dualRound a (roundCoreRegion_dualRound (a + 2)) dualRoundAccepts_bridge
    (fun x y hacc => by
      have hkap : x.toInvDegCutInput.1.effKappa = 5 / 3 := by
        change (if (5 : ℕ) = 0 then _ else (5 : ℝ) / (3 : ℝ)) = 5 / 3; norm_num
      exact ⟨hacc.1, uniform_balance_nat_of_real x.toInvDegCutInput.1 x.toInvDegCutInput.2
        hkap (UnifiedVertexCutData.toInvDegCutData_toMeasure x.2) y hacc.2.1⟩)
    (fun x y hacc => by
      have hkap : x.toDegTwoThirdsCutInput.1.effKappa = 5 / 3 := by
        change (if (5 : ℕ) = 0 then _ else (5 : ℝ) / (3 : ℝ)) = 5 / 3; norm_num
      exact ⟨hacc.1, uniform_balance_nat_of_real x.toDegTwoThirdsCutInput.1 x.toDegTwoThirdsCutInput.2
        hkap (UnifiedVertexCutData.toDegTwoThirdsCutData_toMeasure x.2) y hacc.2.1⟩)

end BlockFlow.Word.DirectedSpectral
