import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DualCostCutRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DegreeSignUnifiedCut
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.TaRoundCorollaries
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.FarSetsCorollaries
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.UnifiedCutCorollaries
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MixedSphere3Exact
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MixedSphere2K5Free

set_option linter.all false

/-!
# Master Unified Vertex-Cut Algorithms

Crowning composition module assembling ONE parameter-free genuine `Õ(n + m)` Word-RAM algorithm
(`tMasterUnifiedVertexCut`) and ONE parameter-free almost-linear `m^{1 + o(1)}` Word-RAM algorithm
(`tMasterUnifiedVertexCutAlmostLinear`) on `UnifiedVertexCutInput` (`tdWordRAM [.less, .add, .sub,
.mul, .div]`), taking ONLY `(n, m, U, delta, tail, head)` with ZERO graph-class parameters!

## Architecture
1. **Section 1 — Generic 2-Way Balanced-Cut Selector (`masterCombineTwoReg`):**
   Duplicates raw input, parses `(n, m, U)`, computes tape budgets `L_A, L_B`, slices the random
   tape into disjoint sub-tapes, runs both regions, checks `3 * n ≤ 838860800 * min |S| |Sᶜ|`
   balance and `min |∂⁺ S| |∂⁺ Sᶜ|` for both via `masterEvalCutKeepReg`, and picks the better
   balanced cut via `unifiedPickBetterCutReg`.
2. **Section 2 — Master Compiled Algorithms (`tMasterUnifiedVertexCut` & Almost-Linear):**
   - `masterUnifiedCoreRegion` / `tMasterUnifiedVertexCut` (`SolvesNearLinearMC`):
     composes ALL 4 genuine `Õ(n + m)` branches:
     - Branch 1: `unifiedVertexCutCoreRegion` (`accepts Dual`)
     - Branch 2: `degreeSignUnifiedCoreRegion` (`accepts DegreeSignDual`)
     - Branch 3: `spectralTaCoreRegion` (`TaCutAccepts`)
     - Branch 4: `spectralFarSetsCoreRegion` (`FarSetsCutAccepts`)
   - `tMasterUnifiedVertexCutAlmostLinear` (`SolvesAlmostLinearMC`):
     composes `masterUnifiedCoreRegion` + `spectralFarSetsAlmostLinearCoreRegion`, simultaneously
     inheriting ALL bounds of `MasterCutAccepts` AND unrestricted `FarSetsAlmostLinearAccepts`.
3. **Section 3 — Headline Corollaries of `tMasterUnifiedVertexCut`:**
   - Unconditional `O(√(2m + n) + n · δEff)` for 2D mixed disk–circle, 2D disk, and 2D circle
     (ZERO `L`, ZERO ply, ZERO `√(log m)`, ZERO `Γ.Connected`, via `MixedSphere2K5Free` + Br. 4).
   - Unconditional exact `O(D^{1/3} n^{1/3} √(log(8 D / n)))` for 3D mixed & hollow spheres
     (ZERO `L`, ZERO ply, ZERO `√(log m)`, ZERO `n · δEff`, via `MixedSphere3Exact` + Br. 2).
   - **Single unified `∀ d ≥ 2` theorems** for ALL ball, mixed ball–sphere, and hollow-sphere
     graphs (`O(D^{1/d} n^{1 - 2/d} √(log(8 D / n)) + n · δEff)`, ZERO `L`, ZERO ply,
     ZERO `d`-dep, ZERO `√(log m)`!).
   - Clean corollaries for planar, bounded-genus, `K_h`-minor-free, `k`-NN, `p`-ply ball,
     kissing-sphere, weak-diameter separating / sparse-cover / padded-decomp, region-intersection
     (`h²`), polylog-capped & degree-sensitive induced-minor-free, and `L₁` / line avg-distortion.
4. **Section 4 — Unrestricted Corollaries of `tMasterUnifiedVertexCutAlmostLinear`:**
   - **UNRESTRICTED** arbitrary-`H` induced-minor-free (ZERO cap on `H`, ZERO `Γ.Connected`).
   - **UNRESTRICTED** hereditary `L₁` & line average-distortion (ZERO cap on `D`).
   - Full inheritance of the unified `∀ d ≥ 2` mixed ball–sphere & ball-graph theorems.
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
open BlockFlow.Word.Applications.Multi

/-! ## Section 1: Generic 2-Way Balanced-Cut Selector (`masterCombineTwoReg`) -/

/-! ### 1.1 `O(n)` List Duplication & `O(n + m)` Master Cut Evaluator (`3/838860800` Balance) -/

private def masterCopyWord (xs : List ℕ) (i : ℕ) : ℕ := xs.getD i 0
private def masterCopyWork (xs : List ℕ) : ℕ := 3 * xs.length + 4
private instance : Growth masterCopyWork := by unfold masterCopyWork; infer_instance

private noncomputable def masterCopyKeepReg :
    VerifiedRegion (fun xs : List ℕ => (xs, (List.range xs.length).map (masterCopyWord xs))) :=
  verified_bounded(Algorithm.fillRows (fun xs : List ℕ => xs.length) masterCopyWord,
    masterCopyWork, fill_cost (fun xs : List ℕ => xs.length) masterCopyWord)

private theorem masterCopy_eq (xs : List ℕ) :
    (List.range xs.length).map (masterCopyWord xs) = xs := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [List.getElem_map, List.getElem_range]
  unfold masterCopyWord
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]

private def masterCountStep (z : ℕ × List (ℕ × ℕ)) (acc : ℕ) (v : ℕ) : ℕ :=
  let q := z.2.getD v (0, 0)
  acc + if q.1 = 1 ∧ q.2 = 0 then 1 else 0

private def masterCountWork (z : (ℕ × List (ℕ × ℕ)) × ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth masterCountWork := by unfold masterCountWork; infer_instance

private noncomputable def masterCountSReg :
    VerifiedRegion (fun z : (ℕ × List (ℕ × ℕ)) × ℕ =>
      (z.1, (List.range z.1.1).foldl (masterCountStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun z : ℕ × List (ℕ × ℕ) => z.1) masterCountStep,
    masterCountWork, foldPlan_cost (fun z : ℕ × List (ℕ × ℕ) => z.1) masterCountStep)

private theorem masterCountS_spec (n : ℕ) (cutL : List (ℕ × ℕ)) :
    (List.range n).foldl (masterCountStep (n, cutL)) 0 =
      (Finset.univ.filter fun v : Fin n => cutL.getD v.val (0, 0) = (1, 0)).card := by
  have hinv : ∀ k ≤ n, (List.range k).foldl (masterCountStep (n, cutL)) 0 =
      (Finset.univ.filter fun v : Fin n =>
        v.val < k ∧ cutL.getD v.val (0, 0) = (1, 0)).card := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      unfold masterCountStep; dsimp only
      let fk : Fin n := ⟨k, by omega⟩
      by_cases hc : (cutL.getD k (0, 0)).1 = 1 ∧ (cutL.getD k (0, 0)).2 = 0
      · have hceq : cutL.getD fk.val (0, 0) = (1, 0) := Prod.ext hc.1 hc.2
        rw [if_pos hc]
        have hf : (Finset.univ.filter fun v : Fin n =>
            v.val < k + 1 ∧ cutL.getD v.val (0, 0) = (1, 0)) =
          insert fk (Finset.univ.filter fun v : Fin n =>
            v.val < k ∧ cutL.getD v.val (0, 0) = (1, 0)) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          constructor
          · rintro ⟨hv, hcv⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
            · exact Or.inr ⟨hlt, hcv⟩
            · exact Or.inl heq
          · rintro (rfl | ⟨hv, hcv⟩)
            · exact ⟨Nat.lt_succ_self _, hceq⟩
            · exact ⟨Nat.lt_succ_of_lt hv, hcv⟩
        rw [hf, Finset.card_insert_of_notMem (by simp [fk]), Nat.add_comm]
      · rw [if_neg hc, Nat.add_zero]
        congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hv, hcv⟩; exact ⟨Nat.lt_succ_of_lt hv, hcv⟩
        · rintro ⟨hv, hcv⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
          · exact ⟨hlt, hcv⟩
          · exfalso; apply hc; rw [← heq, hcv]; exact ⟨rfl, rfl⟩
  have hfin := hinv n le_rfl
  rw [hfin]; congr 1; ext v; simp

/-- Pure `O(n + m)` cut evaluator checking `y.1 = 1 ∧ y.2.2.1.length = n ∧
3 * n ≤ 838860800 * min |S| |Sᶜ|` and computing `min |∂⁺ S| |∂⁺ Sᶜ|` (accepting ALL 4 branches
cleanly!), returning `((balOk, minBnd), (uf, y))`. -/
def masterEvalCutKeepFn (p : UnifiedVertexCutData.UnifiedFlat × Output) :
    (ℕ × ℕ) × (UnifiedVertexCutData.UnifiedFlat × Output) :=
  let ev := unifiedEvalCutKeepFn p
  let uf := ev.2.1; let y := ev.2.2; let n := uf.1.1
  let sCard := (List.range n).foldl (masterCountStep (n, y.2.2.1)) 0
  let scCard := n - sCard
  let minCard := if sCard ≤ scCard then sCard else scCard
  let balOk := if y.1 = 1 ∧ y.2.2.1.length = n ∧ 3 * n ≤ 838860800 * minCard then 1 else 0
  ((balOk, ev.1.2), (uf, y))

noncomputable def masterEvalCutKeepReg : VerifiedRegion masterEvalCutKeepFn :=
  (unifiedEvalCutKeepReg
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × ℕ) × (UnifiedVertexCutData.UnifiedFlat × Output) =>
        (((z.2.1.1.1, z.2.2.2.2.1), (0 : ℕ)),
          (z.1.2, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.2))))
    |>.thenDo (masterCountSReg.first
      (ℕ × UnifiedVertexCutData.UnifiedFlat × ℕ × ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List (ℕ × ℕ)) × ℕ) ×
          (ℕ × UnifiedVertexCutData.UnifiedFlat × ℕ × ℕ × List (ℕ × ℕ)) =>
        let n := z.1.1.1; let cutL := z.1.1.2; let sCard := z.1.2
        let minBnd := z.2.1; let uf := z.2.2.1
        let y : Output := (z.2.2.2.1, z.2.2.2.2.1, cutL, z.2.2.2.2.2)
        let scCard := n - sCard
        let minCard := if sCard ≤ scCard then sCard else scCard
        let balOk := if y.1 = 1 ∧ y.2.2.1.length = n ∧ 3 * n ≤ 838860800 * minCard then 1 else 0
        ((balOk, minBnd), (uf, y)))))
    |>.congr (fun _ => rfl)

theorem masterEvalCutKeepReg_cost (p : UnifiedVertexCutData.UnifiedFlat × Output) :
    masterEvalCutKeepReg.plan.cost p ≤ 25 * p.1.1.1 + 6 * p.1.1.2.1 + 60 := by
  dsimp only [masterEvalCutKeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have h1 := unifiedEvalCutKeepReg_cost p
  have hn : (unifiedEvalCutKeepFn p).2.1.1.1 = p.1.1.1 := rfl
  change (((unifiedEvalCutKeepReg.plan.cost p + 1) +
      (4 * (unifiedEvalCutKeepFn p).2.1.1.1 + 3)) + 1) ≤ _
  rw [hn]; omega

theorem masterEvalCutKeepFn_eq (u : UnifiedVertexCutData) (y : Output) :
    let S : Finset (Fin u.n) := Output.cutSet y
    let res := masterEvalCutKeepFn (u.toFlat, y)
    res.2 = (u.toFlat, y) ∧
    (res.1.1 = 1 ↔
      y.1 = 1 ∧ y.2.2.1.length = u.n ∧ 3 * u.n ≤ 838860800 * min S.card Sᶜ.card) ∧
    res.1.2 = min (u.toDigraph.outBoundary S).card (u.toDigraph.outBoundary Sᶜ).card := by
  intro S
  have hev := unifiedEvalCutKeepFn_eq u y
  dsimp only at hev
  unfold masterEvalCutKeepFn; dsimp only
  rw [hev.1, hev.2.2]
  have hcnt := masterCountS_spec u.n y.2.2.1
  have hsCard : (List.range u.n).foldl (masterCountStep (u.n, y.2.2.1)) 0 = S.card := hcnt
  have hscCard : u.n - S.card = Sᶜ.card := by
    have := Finset.card_compl S; rw [Fintype.card_fin] at this; exact this.symm
  have hmin : (if S.card ≤ Sᶜ.card then S.card else Sᶜ.card) = min S.card Sᶜ.card := by
    split_ifs <;> omega
  refine ⟨rfl, ?_, rfl⟩
  change (if y.1 = 1 ∧ y.2.2.1.length = u.n ∧
      3 * u.n ≤ 838860800 *
        (if (List.range u.n).foldl (masterCountStep (u.n, y.2.2.1)) 0 ≤
            u.n - (List.range u.n).foldl (masterCountStep (u.n, y.2.2.1)) 0
          then (List.range u.n).foldl (masterCountStep (u.n, y.2.2.1)) 0
          else u.n - (List.range u.n).foldl (masterCountStep (u.n, y.2.2.1)) 0)
    then 1 else 0) = 1 ↔ _
  rw [hsCard, hscCard, hmin]
  split_ifs with h <;> simp [h]

/-! ### 1.2 Generic 2-Way Tape-Slicing & Better-Balanced-Cut Combinator (`masterCombineTwoReg`) -/

private abbrev MasterPrepOut :=
  (List ℕ × List ℕ) × (List ℕ × List ℕ) × UnifiedVertexCutData.UnifiedFlat

private def masterTapeBudgets (C_A d_A C_B d_B : ℕ) (hdr : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let n := hdr.1; let m := hdr.2.1; let U := hdr.2.2
  let R := 2 * (2 + n + m + U)
  let logR := Nat.clog 2 R + 1
  (C_A * (n + m + 1) * logR ^ d_A, C_B * (n + m + 1) * logR ^ d_B)

private noncomputable def masterPowReg : (d : ℕ) → VerifiedRegion (fun b : ℕ => b ^ d)
  | 0 => verified_moving_action (fun _ : ℕ => (1 : ℕ))
  | d + 1 =>
    ((verified_moving_action (fun b : ℕ => (b, b)))
      |>.thenDo ((masterPowReg d).first ℕ)
      |>.thenDo (verified_moving_action (fun z : ℕ × ℕ => z.1 * z.2)))
      |>.congr (fun b => by simp [pow_succ])

private theorem masterPowReg_cost (d b : ℕ) : (masterPowReg d).plan.cost b ≤ 2 * d + 1 := by
  induction d with
  | zero => simp [masterPowReg, VerifiedRegion.action_cost]
  | succ d ih =>
    dsimp only [masterPowReg]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.action_cost]
    omega

private noncomputable def masterTapeBudgetsReg (C_A d_A C_B d_B : ℕ) :
    VerifiedRegion (masterTapeBudgets C_A d_A C_B d_B) :=
  ((verified_moving_action (fun hdr : ℕ × ℕ × ℕ => ((0 : ℕ), hdr)))
    |>.thenDo ((BlockFlow.MaxFlow.Public.Write.tableRegion [C_A, C_B]).first (ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : List ℕ × (ℕ × ℕ × ℕ) =>
      let n := z.2.1; let m := z.2.2.1; let U := z.2.2.2
      (2 * (2 + n + m + U), (z.1, n, m))))
    |>.thenDo (ceilLogRegion.first (List ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : ℕ × (List ℕ × ℕ × ℕ) =>
      (z.1 + 1, (z.1 + 1, z.2))))
    |>.thenDo ((masterPowReg d_A).first (ℕ × List ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × List ℕ × ℕ × ℕ) =>
      (z.2.1, (z.1, z.2.2))))
    |>.thenDo ((masterPowReg d_B).first (ℕ × List ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × List ℕ × ℕ × ℕ) =>
      let pB := z.1; let pA := z.2.1; let tbl := z.2.2.1
      let n := z.2.2.2.1; let m := z.2.2.2.2
      (tbl.getD 0 0 * (n + m + 1) * pA, tbl.getD 1 0 * (n + m + 1) * pB))))
    |>.congr (fun _ => rfl)

private theorem masterTapeBudgetsReg_cost (C_A d_A C_B d_B : ℕ) (hdr : ℕ × ℕ × ℕ) :
    (masterTapeBudgetsReg C_A d_A C_B d_B).plan.cost hdr ≤
      2 * (2 * (2 + hdr.1 + hdr.2.1 + hdr.2.2)).log2 + 2 * d_A + 2 * d_B + 40 := by
  dsimp only [masterTapeBudgetsReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have ht : (BlockFlow.MaxFlow.Public.Write.tableRegion [C_A, C_B]).plan.cost 0 = 7 := by
    rw [BlockFlow.MaxFlow.Public.Write.table_cost]; rfl
  have hcl : ceilLogRegion.plan.cost (2 * (2 + hdr.1 + hdr.2.1 + hdr.2.2)) =
      2 * (2 * (2 + hdr.1 + hdr.2.1 + hdr.2.2)).log2 + 6 := rfl
  have hpA := masterPowReg_cost d_A (Nat.clog 2 (2 * (2 + hdr.1 + hdr.2.1 + hdr.2.2)) + 1)
  have hpB := masterPowReg_cost d_B (Nat.clog 2 (2 * (2 + hdr.1 + hdr.2.1 + hdr.2.2)) + 1)
  omega

private def masterPrepFn (C_A d_A C_B d_B : ℕ) (p : List ℕ × List ℕ) : MasterPrepOut :=
  let raw := p.1; let xs := p.2
  let uf := parseUnifiedVertexCut raw
  let bud := masterTapeBudgets C_A d_A C_B d_B (uf.1.1, uf.1.2.1, uf.1.2.2.1)
  let xsA := dcSliceBits 0 bud.1 xs
  let xsB := dcSliceBits bud.1 bud.2 xs
  ((raw, xsA), (raw, xsB), uf)

private noncomputable def masterPrepReg (C_A d_A C_B d_B : ℕ) :
    VerifiedRegion (masterPrepFn C_A d_A C_B d_B) :=
  (masterCopyKeepReg.first (List ℕ)
    |>.thenDo (verified_moving_action (fun z : (List ℕ × List ℕ) × List ℕ =>
      (z.1.1, (z.1.2, z.2))))
    |>.thenDo (masterCopyKeepReg.first (List ℕ × List ℕ))
    |>.thenDo (verified_moving_action (fun z : (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
      (z.1.1, (z.1.2, z.2.1, z.2.2))))
    |>.thenDo (parseUnifiedVertexCutRegion.first (List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : UnifiedVertexCutData.UnifiedFlat × (List ℕ × List ℕ × List ℕ) =>
        ((z.1.1.1, z.1.1.2.1, z.1.1.2.2.1), (z.1, z.2))))
    |>.thenDo ((masterTapeBudgetsReg C_A d_A C_B d_B).first
      (UnifiedVertexCutData.UnifiedFlat × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × ℕ) × (UnifiedVertexCutData.UnifiedFlat × List ℕ × List ℕ × List ℕ) =>
        (((0, z.1.1), z.2.2.2.2), (z.1, z.2.1, z.2.2.1, z.2.2.2.1))))
    |>.thenDo (stSliceReg.first
      ((ℕ × ℕ) × UnifiedVertexCutData.UnifiedFlat × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          ((ℕ × ℕ) × UnifiedVertexCutData.UnifiedFlat × List ℕ × List ℕ) =>
        (((z.2.1.1, z.2.1.2), z.1.1.2), (z.1.2, z.2.2.1, z.2.2.2.1, z.2.2.2.2))))
    |>.thenDo (stSliceReg.first
      (List ℕ × UnifiedVertexCutData.UnifiedFlat × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          (List ℕ × UnifiedVertexCutData.UnifiedFlat × List ℕ × List ℕ) =>
        (((z.2.2.2.1, z.2.1), (z.2.2.2.2, z.1.2), z.2.2.1) : MasterPrepOut))))
    |>.congr (fun p => by
      unfold masterPrepFn; dsimp only; rw [masterCopy_eq p.1])

private theorem masterPrepReg_cost (C_A d_A C_B d_B : ℕ) (x : UnifiedVertexCutInput)
    (xs : List ℕ) :
    let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    let bud := masterTapeBudgets C_A d_A C_B d_B (x.1.n, x.1.m, x.1.U)
    (masterPrepReg C_A d_A C_B d_B).plan.cost (raw, xs) ≤
      24 * x.1.m + 2 * x.1.R.log2 + 3 * bud.1 + 3 * bud.2 + 2 * d_A + 2 * d_B + 140 := by
  intro raw bud
  dsimp only [masterPrepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hcopy := masterCopy_eq raw
  have hparse_eq : parseUnifiedVertexCut raw = x.1.toFlat := parseUnifiedVertexCut_eq x.1
  have hraw_len : raw.length = 8 + 3 * x.1.m := stUnified_encode_len_eq x.1
  have hparse_c := parseUnifiedVertexCutRegion_cost raw
  have hget4 : raw.getD 4 0 = x.1.m := by
    change (Formalgo.Code.encode (Value := ℕ) x.1.sections).getD 4 0 = x.1.m
    rw [stUnified_encode_eq]; rfl
  rw [hget4] at hparse_c
  have hbud_c := masterTapeBudgetsReg_cost C_A d_A C_B d_B (x.1.n, x.1.m, x.1.U)
  have hR_eq : 2 * (2 + x.1.n + x.1.m + x.1.U) = x.1.R := rfl
  rw [hR_eq] at hbud_c
  change (((((((((((3 * raw.length + 4 + 1) + (3 * raw.length + 4)) + 1) +
    parseUnifiedVertexCutRegion.plan.cost raw) + 1) +
    (masterTapeBudgetsReg C_A d_A C_B d_B).plan.cost
      ((parseUnifiedVertexCut raw).1.1, (parseUnifiedVertexCut raw).1.2.1,
        (parseUnifiedVertexCut raw).1.2.2.1)) + 1) +
    (3 * (masterTapeBudgets C_A d_A C_B d_B
      ((parseUnifiedVertexCut raw).1.1, (parseUnifiedVertexCut raw).1.2.1,
        (parseUnifiedVertexCut raw).1.2.2.1)).1 + 4)) + 1) +
    (3 * (masterTapeBudgets C_A d_A C_B d_B
      ((parseUnifiedVertexCut raw).1.1, (parseUnifiedVertexCut raw).1.2.1,
        (parseUnifiedVertexCut raw).1.2.2.1)).2 + 4)) + 1) ≤ _
  rw [hparse_eq]
  change (((((((((((3 * raw.length + 4 + 1) + (3 * raw.length + 4)) + 1) +
    parseUnifiedVertexCutRegion.plan.cost raw) + 1) +
    (masterTapeBudgetsReg C_A d_A C_B d_B).plan.cost (x.1.n, x.1.m, x.1.U)) + 1) +
    (3 * bud.1 + 4)) + 1) + (3 * bud.2 + 4)) + 1) ≤ _
  omega

/-- Generic 2-way balanced-cut selector combinator: runs `runA` and `runB` on disjoint slices of
the random tape, evaluates exact `(3 / 838860800)` balance and `min |∂⁺ S| |∂⁺ Sᶜ|` for both,
and returns the balanced cut with smaller `min |∂⁺ S| |∂⁺ Sᶜ|`. -/
def masterCombineTwoFn (C_A d_A C_B d_B : ℕ)
    (runA runB : List ℕ × List ℕ → Output) (p : List ℕ × List ℕ) : Output :=
  let prep := masterPrepFn C_A d_A C_B d_B p
  let yA := runA prep.1
  let yB := runB prep.2.1
  let uf := prep.2.2
  let evA := masterEvalCutKeepFn (uf, yA)
  let evB := masterEvalCutKeepFn (evA.2.1, yB)
  unifiedPickBetterCutFn (evB.2.1.1.1, evA.1, evA.2.2, evB.1, evB.2.2)

noncomputable def masterCombineTwoReg (C_A d_A C_B d_B : ℕ)
    {runA : List ℕ × List ℕ → Output} (regA : VerifiedRegion runA)
    {runB : List ℕ × List ℕ → Output} (regB : VerifiedRegion runB) :
    VerifiedRegion (masterCombineTwoFn C_A d_A C_B d_B runA runB) :=
  (masterPrepReg C_A d_A C_B d_B
    |>.thenDo (regA.first ((List ℕ × List ℕ) × UnifiedVertexCutData.UnifiedFlat))
    |>.thenDo (verified_moving_action
      (fun z : Output × ((List ℕ × List ℕ) × UnifiedVertexCutData.UnifiedFlat) =>
        (z.2.1, (z.1, z.2.2))))
    |>.thenDo (regB.first (Output × UnifiedVertexCutData.UnifiedFlat))
    |>.thenDo (verified_moving_action
      (fun z : Output × (Output × UnifiedVertexCutData.UnifiedFlat) =>
        ((z.2.2, z.2.1), z.1)))
    |>.thenDo (masterEvalCutKeepReg.first Output)
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × ℕ) × (UnifiedVertexCutData.UnifiedFlat × Output)) × Output =>
        ((z.1.2.1, z.2), (z.1.1, z.1.2.2))))
    |>.thenDo (masterEvalCutKeepReg.first ((ℕ × ℕ) × Output))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × ℕ) × (UnifiedVertexCutData.UnifiedFlat × Output)) × ((ℕ × ℕ) × Output) =>
        (z.1.2.1.1.1, z.2.1, z.2.2, z.1.1, z.1.2.2)))
    |>.thenDo unifiedPickBetterCutReg)
    |>.congr (fun _ => rfl)

private theorem masterLog2_le_logScale (x : UnifiedVertexCutInput) :
    x.1.R.log2 ≤ logScale x := by
  have h1 : x.1.R.log2 ≤ Nat.clog 2 x.1.R := by
    by_cases h0 : x.1.R = 0
    · simp [h0]
    · rw [Nat.log2_eq_log_two]
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.pow_log_le_self 2 h0).trans (Nat.le_pow_clog (by decide) x.1.R))
  change x.1.R.log2 ≤ Nat.clog 2 x.1.R + 1
  omega

/-- Near-linear cost bound for `masterCombineTwoReg`. -/
theorem masterCombineTwo_cost_nearLinear (C_A d_A C_B d_B C_cA d_cA C_cB d_cB : ℕ)
    {runA : List ℕ × List ℕ → Output} (regA : VerifiedRegion runA)
    {runB : List ℕ × List ℕ → Output} (regB : VerifiedRegion runB)
    (hcostA : ∀ (x : UnifiedVertexCutInput) (xs : List ℕ),
      regA.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
        C_cA * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cA)
    (hcostB : ∀ (x : UnifiedVertexCutInput) (xs : List ℕ),
      regB.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
        C_cB * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cB) :
    ∃ (C_cost d_cost : ℕ), ∀ (x : UnifiedVertexCutInput) (xs : List ℕ),
      (masterCombineTwoReg C_A d_A C_B d_B regA regB).plan.cost
        (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
        C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
  let d_cost := max (max 1 (max d_A d_B)) (max (d_A + d_cA) (d_B + d_cB))
  let C_cost := 350 + 2 * d_A + 2 * d_B + 3 * C_A + 3 * C_B +
    C_cA * (C_A + 2) + C_cB * (C_B + 2)
  refine ⟨C_cost, d_cost, fun x xs => ?_⟩
  set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
  set S := PublicInput.size x + xs.length + 1
  set L := (logScale x) ^ d_cost
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hL1 : 1 ≤ L := Nat.one_le_pow _ _ hlog1
  have hpow : ∀ d, d ≤ d_cost → (logScale x) ^ d ≤ L := fun d hd => Nat.pow_le_pow_right hlog1 hd
  have hnmS : x.1.n + x.1.m + 1 ≤ S := by
    change x.1.n + x.1.m + 1 ≤ (x.1.n + x.1.m + 1) + xs.length + 1; omega
  have h1SL : 1 ≤ S * L := Nat.mul_pos (by omega) hL1
  have hparse_eq : parseUnifiedVertexCut raw = x.1.toFlat := parseUnifiedVertexCut_eq x.1
  set bud := masterTapeBudgets C_A d_A C_B d_B (x.1.n, x.1.m, x.1.U)
  have hbud_eq : bud = (C_A * PublicInput.size x * (logScale x) ^ d_A,
      C_B * PublicInput.size x * (logScale x) ^ d_B) := rfl
  have hprep_eq : masterPrepFn C_A d_A C_B d_B (raw, xs) =
      ((raw, dcSliceBits 0 bud.1 xs), (raw, dcSliceBits bud.1 bud.2 xs), x.1.toFlat) := by
    unfold masterPrepFn; dsimp only; rw [hparse_eq]; rfl
  have hprep_c := masterPrepReg_cost C_A d_A C_B d_B x xs
  have hxsA_len : (dcSliceBits 0 bud.1 xs).length = bud.1 := stSliceBits_length 0 bud.1 xs
  have hxsB_len : (dcSliceBits bud.1 bud.2 xs).length = bud.2 := stSliceBits_length bud.1 bud.2 xs
  have hA_c : regA.plan.cost (raw, dcSliceBits 0 bud.1 xs) ≤ C_cA * (C_A + 2) * S * L := by
    have h1 := hcostA x (dcSliceBits 0 bud.1 xs)
    rw [hxsA_len] at h1
    have hsum : PublicInput.size x + bud.1 + 1 ≤ (C_A + 2) * S * (logScale x) ^ d_A := by
      have h1p : 1 ≤ (logScale x) ^ d_A := Nat.one_le_pow _ _ hlog1
      have hsz1 : PublicInput.size x + 1 ≤ 2 * S * (logScale x) ^ d_A := by
        calc PublicInput.size x + 1 ≤ 2 * S := by omega
          _ ≤ 2 * S * (logScale x) ^ d_A := Nat.le_mul_of_pos_right _ h1p
      have hb1 : bud.1 ≤ C_A * S * (logScale x) ^ d_A := by
        rw [hbud_eq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C_A (by omega))
      have hd : (C_A + 2) * S * (logScale x) ^ d_A =
          C_A * S * (logScale x) ^ d_A + 2 * S * (logScale x) ^ d_A := by ring
      omega
    calc regA.plan.cost (raw, dcSliceBits 0 bud.1 xs)
        ≤ C_cA * ((C_A + 2) * S * (logScale x) ^ d_A) * (logScale x) ^ d_cA :=
          h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C_cA hsum))
      _ = C_cA * (C_A + 2) * S * (logScale x) ^ (d_A + d_cA) := by rw [pow_add]; ring
      _ ≤ C_cA * (C_A + 2) * S * L :=
          Nat.mul_le_mul_left _ (hpow (d_A + d_cA) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hB_c : regB.plan.cost (raw, dcSliceBits bud.1 bud.2 xs) ≤ C_cB * (C_B + 2) * S * L := by
    have h1 := hcostB x (dcSliceBits bud.1 bud.2 xs)
    rw [hxsB_len] at h1
    have hsum : PublicInput.size x + bud.2 + 1 ≤ (C_B + 2) * S * (logScale x) ^ d_B := by
      have h1p : 1 ≤ (logScale x) ^ d_B := Nat.one_le_pow _ _ hlog1
      have hsz1 : PublicInput.size x + 1 ≤ 2 * S * (logScale x) ^ d_B := by
        calc PublicInput.size x + 1 ≤ 2 * S := by omega
          _ ≤ 2 * S * (logScale x) ^ d_B := Nat.le_mul_of_pos_right _ h1p
      have hb2 : bud.2 ≤ C_B * S * (logScale x) ^ d_B := by
        rw [hbud_eq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C_B (by omega))
      have hd : (C_B + 2) * S * (logScale x) ^ d_B =
          C_B * S * (logScale x) ^ d_B + 2 * S * (logScale x) ^ d_B := by ring
      omega
    calc regB.plan.cost (raw, dcSliceBits bud.1 bud.2 xs)
        ≤ C_cB * ((C_B + 2) * S * (logScale x) ^ d_B) * (logScale x) ^ d_cB :=
          h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C_cB hsum))
      _ = C_cB * (C_B + 2) * S * (logScale x) ^ (d_B + d_cB) := by rw [pow_add]; ring
      _ ≤ C_cB * (C_B + 2) * S * L :=
          Nat.mul_le_mul_left _ (hpow (d_B + d_cB) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hbud1_SL : bud.1 ≤ C_A * (S * L) := by
    rw [hbud_eq]
    calc C_A * PublicInput.size x * (logScale x) ^ d_A
        ≤ C_A * S * L := Nat.mul_le_mul (Nat.mul_le_mul_left C_A (by omega))
          (hpow d_A (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))
      _ = C_A * (S * L) := by ring
  have hbud2_SL : bud.2 ≤ C_B * (S * L) := by
    rw [hbud_eq]
    calc C_B * PublicInput.size x * (logScale x) ^ d_B
        ≤ C_B * S * L := Nat.mul_le_mul (Nat.mul_le_mul_left C_B (by omega))
          (hpow d_B (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))
      _ = C_B * (S * L) := by ring
  have hlog_L : logScale x ≤ L := by
    simpa using hpow 1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hlogR_SL : x.1.R.log2 ≤ S * L :=
    (masterLog2_le_logScale x).trans (hlog_L.trans (Nat.le_mul_of_pos_left L (by omega)))
  dsimp only [masterCombineTwoReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  rw [hprep_eq]; dsimp only
  set yA := runA (raw, dcSliceBits 0 bud.1 xs)
  set yB := runB (raw, dcSliceBits bud.1 bud.2 xs)
  have hevA_c := masterEvalCutKeepReg_cost (x.1.toFlat, yA)
  have hevA_eq := (masterEvalCutKeepFn_eq x.1 yA).1
  have hevB_c := masterEvalCutKeepReg_cost (x.1.toFlat, yB)
  have hevB_eq := (masterEvalCutKeepFn_eq x.1 yB).1
  have hpick_c := unifiedPickBetterCutReg_cost
    (x.1.n, (masterEvalCutKeepFn (x.1.toFlat, yA)).1, yA,
      (masterEvalCutKeepFn (x.1.toFlat, yB)).1, yB)
  have huf1 : (masterEvalCutKeepFn (x.1.toFlat, yA)).2.1 = x.1.toFlat := congrArg Prod.fst hevA_eq
  have huf2 : (masterEvalCutKeepFn (x.1.toFlat, yB)).2.1 = x.1.toFlat := congrArg Prod.fst hevB_eq
  have hyA2 : (masterEvalCutKeepFn (x.1.toFlat, yA)).2.2 = yA := congrArg Prod.snd hevA_eq
  have hyB2 : (masterEvalCutKeepFn (x.1.toFlat, yB)).2.2 = yB := congrArg Prod.snd hevB_eq
  rw [huf1, huf2, hyA2, hyB2]
  have hnmSL : x.1.n + x.1.m + 1 ≤ S * L := hnmS.trans (Nat.le_mul_of_pos_right S hL1)
  have hd_SL : 2 * d_A + 2 * d_B ≤ (2 * d_A + 2 * d_B) * (S * L) :=
    Nat.le_mul_of_pos_right _ h1SL
  have hdist : C_cost * S * L =
      350 * (S * L) + (2 * d_A + 2 * d_B) * (S * L) +
      3 * (C_A * (S * L)) + 3 * (C_B * (S * L)) +
      C_cA * (C_A + 2) * S * L + C_cB * (C_B + 2) * S * L := by
    dsimp only [C_cost]; ring
  rw [hdist]
  change (((((((((masterPrepReg C_A d_A C_B d_B).plan.cost (raw, xs) +
      regA.plan.cost (raw, dcSliceBits 0 bud.1 xs)) + 1) +
      regB.plan.cost (raw, dcSliceBits bud.1 bud.2 xs)) + 1) +
      masterEvalCutKeepReg.plan.cost (x.1.toFlat, yA)) + 1) +
      masterEvalCutKeepReg.plan.cost (x.1.toFlat, yB)) + 1) +
      unifiedPickBetterCutReg.plan.cost
        (x.1.n, (masterEvalCutKeepFn (x.1.toFlat, yA)).1, yA,
          (masterEvalCutKeepFn (x.1.toFlat, yB)).1, yB) ≤ _
  have hprep_c' : (masterPrepReg C_A d_A C_B d_B).plan.cost (raw, xs) ≤
      24 * x.1.m + 2 * x.1.R.log2 + 3 * bud.1 + 3 * bud.2 + 2 * d_A + 2 * d_B + 140 := hprep_c
  have huf_n : x.1.toFlat.1.1 = x.1.n := rfl
  have huf_m : x.1.toFlat.1.2.1 = x.1.m := rfl
  rw [huf_n, huf_m] at hevA_c hevB_c
  omega

/-- Almost-linear (`m^{1 + o(1)}`) cost bound for `masterCombineTwoReg` when Branch A is
near-linear and Branch B is almost-linear (`2^(√(clog 2 n) + 2)`). -/
theorem masterCombineTwo_cost_almostLinear (C_A d_A C_B d_B C_cA d_cA C_cB d_cB : ℕ)
    {runA : List ℕ × List ℕ → Output} (regA : VerifiedRegion runA)
    {runB : List ℕ × List ℕ → Output} (regB : VerifiedRegion runB)
    (hcostA : ∀ (x : UnifiedVertexCutInput) (xs : List ℕ),
      regA.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
        C_cA * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cA)
    (hcostB : ∀ (x : UnifiedVertexCutInput) (xs : List ℕ),
      regB.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
        C_cB * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cB *
          2 ^ (Nat.sqrt (Nat.clog 2 x.1.n) + 2)) :
    ∃ (C_cost d_cost : ℕ), ∀ (x : UnifiedVertexCutInput) (xs : List ℕ),
      (masterCombineTwoReg C_A d_A C_B d_B regA regB).plan.cost
        (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
        C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost *
          2 ^ (Nat.sqrt (Nat.clog 2 x.1.n) + 2) := by
  let d_cost := max (max 1 (max d_A d_B)) (max (d_A + d_cA) (d_B + d_cB))
  let C_cost := 350 + 2 * d_A + 2 * d_B + 3 * C_A + 3 * C_B +
    C_cA * (C_A + 2) + C_cB * (C_B + 2)
  refine ⟨C_cost, d_cost, fun x xs => ?_⟩
  set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
  set S := PublicInput.size x + xs.length + 1
  set L := (logScale x) ^ d_cost
  set P2 := 2 ^ (Nat.sqrt (Nat.clog 2 x.1.n) + 2)
  have hP2 : 1 ≤ P2 := Nat.one_le_pow _ _ (by decide)
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hL1 : 1 ≤ L := Nat.one_le_pow _ _ hlog1
  have hpow : ∀ d, d ≤ d_cost → (logScale x) ^ d ≤ L := fun d hd => Nat.pow_le_pow_right hlog1 hd
  have hnmS : x.1.n + x.1.m + 1 ≤ S := by
    change x.1.n + x.1.m + 1 ≤ (x.1.n + x.1.m + 1) + xs.length + 1; omega
  have h1SL : 1 ≤ S * L := Nat.mul_pos (by omega) hL1
  have hparse_eq : parseUnifiedVertexCut raw = x.1.toFlat := parseUnifiedVertexCut_eq x.1
  set bud := masterTapeBudgets C_A d_A C_B d_B (x.1.n, x.1.m, x.1.U)
  have hbud_eq : bud = (C_A * PublicInput.size x * (logScale x) ^ d_A,
      C_B * PublicInput.size x * (logScale x) ^ d_B) := rfl
  have hprep_eq : masterPrepFn C_A d_A C_B d_B (raw, xs) =
      ((raw, dcSliceBits 0 bud.1 xs), (raw, dcSliceBits bud.1 bud.2 xs), x.1.toFlat) := by
    unfold masterPrepFn; dsimp only; rw [hparse_eq]; rfl
  have hprep_c := masterPrepReg_cost C_A d_A C_B d_B x xs
  have hxsA_len : (dcSliceBits 0 bud.1 xs).length = bud.1 := stSliceBits_length 0 bud.1 xs
  have hxsB_len : (dcSliceBits bud.1 bud.2 xs).length = bud.2 := stSliceBits_length bud.1 bud.2 xs
  have hA_c : regA.plan.cost (raw, dcSliceBits 0 bud.1 xs) ≤ C_cA * (C_A + 2) * S * L * P2 := by
    have h1 := hcostA x (dcSliceBits 0 bud.1 xs)
    rw [hxsA_len] at h1
    have hsum : PublicInput.size x + bud.1 + 1 ≤ (C_A + 2) * S * (logScale x) ^ d_A := by
      have h1p : 1 ≤ (logScale x) ^ d_A := Nat.one_le_pow _ _ hlog1
      have hsz1 : PublicInput.size x + 1 ≤ 2 * S * (logScale x) ^ d_A := by
        calc PublicInput.size x + 1 ≤ 2 * S := by omega
          _ ≤ 2 * S * (logScale x) ^ d_A := Nat.le_mul_of_pos_right _ h1p
      have hb1 : bud.1 ≤ C_A * S * (logScale x) ^ d_A := by
        rw [hbud_eq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C_A (by omega))
      have hd : (C_A + 2) * S * (logScale x) ^ d_A =
          C_A * S * (logScale x) ^ d_A + 2 * S * (logScale x) ^ d_A := by ring
      omega
    have hA0 : regA.plan.cost (raw, dcSliceBits 0 bud.1 xs) ≤ C_cA * (C_A + 2) * S * L := by
      calc regA.plan.cost (raw, dcSliceBits 0 bud.1 xs)
          ≤ C_cA * ((C_A + 2) * S * (logScale x) ^ d_A) * (logScale x) ^ d_cA :=
            h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C_cA hsum))
        _ = C_cA * (C_A + 2) * S * (logScale x) ^ (d_A + d_cA) := by rw [pow_add]; ring
        _ ≤ C_cA * (C_A + 2) * S * L :=
            Nat.mul_le_mul_left _
              (hpow (d_A + d_cA) (le_trans (le_max_left _ _) (le_max_right _ _)))
    exact hA0.trans (Nat.le_mul_of_pos_right _ hP2)
  have hB_c : regB.plan.cost (raw, dcSliceBits bud.1 bud.2 xs) ≤ C_cB * (C_B + 2) * S * L * P2 := by
    have h1 := hcostB x (dcSliceBits bud.1 bud.2 xs)
    rw [hxsB_len] at h1
    have hsum : PublicInput.size x + bud.2 + 1 ≤ (C_B + 2) * S * (logScale x) ^ d_B := by
      have h1p : 1 ≤ (logScale x) ^ d_B := Nat.one_le_pow _ _ hlog1
      have hsz1 : PublicInput.size x + 1 ≤ 2 * S * (logScale x) ^ d_B := by
        calc PublicInput.size x + 1 ≤ 2 * S := by omega
          _ ≤ 2 * S * (logScale x) ^ d_B := Nat.le_mul_of_pos_right _ h1p
      have hb2 : bud.2 ≤ C_B * S * (logScale x) ^ d_B := by
        rw [hbud_eq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C_B (by omega))
      have hd : (C_B + 2) * S * (logScale x) ^ d_B =
          C_B * S * (logScale x) ^ d_B + 2 * S * (logScale x) ^ d_B := by ring
      omega
    calc regB.plan.cost (raw, dcSliceBits bud.1 bud.2 xs)
        ≤ C_cB * ((C_B + 2) * S * (logScale x) ^ d_B) * (logScale x) ^ d_cB * P2 :=
          h1.trans (Nat.mul_le_mul_right P2
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C_cB hsum)))
      _ = C_cB * (C_B + 2) * S * (logScale x) ^ (d_B + d_cB) * P2 := by rw [pow_add]; ring
      _ ≤ C_cB * (C_B + 2) * S * L * P2 :=
          Nat.mul_le_mul_right P2 (Nat.mul_le_mul_left _
            (hpow (d_B + d_cB) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hbud1_SL : bud.1 ≤ C_A * (S * L) := by
    rw [hbud_eq]
    calc C_A * PublicInput.size x * (logScale x) ^ d_A
        ≤ C_A * S * L := Nat.mul_le_mul (Nat.mul_le_mul_left C_A (by omega))
          (hpow d_A (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))
      _ = C_A * (S * L) := by ring
  have hbud2_SL : bud.2 ≤ C_B * (S * L) := by
    rw [hbud_eq]
    calc C_B * PublicInput.size x * (logScale x) ^ d_B
        ≤ C_B * S * L := Nat.mul_le_mul (Nat.mul_le_mul_left C_B (by omega))
          (hpow d_B (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))
      _ = C_B * (S * L) := by ring
  have hlog_L : logScale x ≤ L := by
    simpa using hpow 1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hlogR_SL : x.1.R.log2 ≤ S * L :=
    (masterLog2_le_logScale x).trans (hlog_L.trans (Nat.le_mul_of_pos_left L (by omega)))
  dsimp only [masterCombineTwoReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  rw [hprep_eq]; dsimp only
  set yA := runA (raw, dcSliceBits 0 bud.1 xs)
  set yB := runB (raw, dcSliceBits bud.1 bud.2 xs)
  have hevA_c := masterEvalCutKeepReg_cost (x.1.toFlat, yA)
  have hevA_eq := (masterEvalCutKeepFn_eq x.1 yA).1
  have hevB_c := masterEvalCutKeepReg_cost (x.1.toFlat, yB)
  have hevB_eq := (masterEvalCutKeepFn_eq x.1 yB).1
  have hpick_c := unifiedPickBetterCutReg_cost
    (x.1.n, (masterEvalCutKeepFn (x.1.toFlat, yA)).1, yA,
      (masterEvalCutKeepFn (x.1.toFlat, yB)).1, yB)
  have huf1 : (masterEvalCutKeepFn (x.1.toFlat, yA)).2.1 = x.1.toFlat := congrArg Prod.fst hevA_eq
  have huf2 : (masterEvalCutKeepFn (x.1.toFlat, yB)).2.1 = x.1.toFlat := congrArg Prod.fst hevB_eq
  have hyA2 : (masterEvalCutKeepFn (x.1.toFlat, yA)).2.2 = yA := congrArg Prod.snd hevA_eq
  have hyB2 : (masterEvalCutKeepFn (x.1.toFlat, yB)).2.2 = yB := congrArg Prod.snd hevB_eq
  rw [huf1, huf2, hyA2, hyB2]
  have hnmSL : x.1.n + x.1.m + 1 ≤ S * L := hnmS.trans (Nat.le_mul_of_pos_right S hL1)
  have hd_SL : 2 * d_A + 2 * d_B ≤ (2 * d_A + 2 * d_B) * (S * L) :=
    Nat.le_mul_of_pos_right _ h1SL
  have hSL_P2 : S * L ≤ S * L * P2 := Nat.le_mul_of_pos_right _ hP2
  have hbase_le : (350 + 2 * d_A + 2 * d_B + 3 * C_A + 3 * C_B) * (S * L) ≤
      (350 + 2 * d_A + 2 * d_B + 3 * C_A + 3 * C_B) * (S * L * P2) :=
    Nat.mul_le_mul_left _ hSL_P2
  have hdist0 : (350 + 2 * d_A + 2 * d_B + 3 * C_A + 3 * C_B) * (S * L) =
      350 * (S * L) + (2 * d_A + 2 * d_B) * (S * L) +
      3 * (C_A * (S * L)) + 3 * (C_B * (S * L)) := by ring
  have hdist : C_cost * S * L * P2 =
      (350 + 2 * d_A + 2 * d_B + 3 * C_A + 3 * C_B) * (S * L * P2) +
      C_cA * (C_A + 2) * S * L * P2 + C_cB * (C_B + 2) * S * L * P2 := by
    dsimp only [C_cost]; ring
  rw [hdist]
  change (((((((((masterPrepReg C_A d_A C_B d_B).plan.cost (raw, xs) +
      regA.plan.cost (raw, dcSliceBits 0 bud.1 xs)) + 1) +
      regB.plan.cost (raw, dcSliceBits bud.1 bud.2 xs)) + 1) +
      masterEvalCutKeepReg.plan.cost (x.1.toFlat, yA)) + 1) +
      masterEvalCutKeepReg.plan.cost (x.1.toFlat, yB)) + 1) +
      unifiedPickBetterCutReg.plan.cost
        (x.1.n, (masterEvalCutKeepFn (x.1.toFlat, yA)).1, yA,
          (masterEvalCutKeepFn (x.1.toFlat, yB)).1, yB) ≤ _
  have hprep_c' : (masterPrepReg C_A d_A C_B d_B).plan.cost (raw, xs) ≤
      24 * x.1.m + 2 * x.1.R.log2 + 3 * bud.1 + 3 * bud.2 + 2 * d_A + 2 * d_B + 140 := hprep_c
  have huf_n : x.1.toFlat.1.1 = x.1.n := rfl
  have huf_m : x.1.toFlat.1.2.1 = x.1.m := rfl
  rw [huf_n, huf_m] at hevA_c hevB_c
  omega

/-- Union-bound Monte Carlo soundness theorem for `masterCombineTwoFn`:
assuming `AcceptsA` always guarantees `(3 / 838860800)` balance, `masterCombineTwoFn` fails with
probability `≤ 1 / R^a` and otherwise returns a `(3 / 838860800)`-balanced cut `y` witnessing
`yA` (`AcceptsA x yA`, `minBnd(y) ≤ minBnd(yA)`) AND `yB` (`AcceptsB x yB`, such that whenever
`yB` has length `n` and `(3 / 838860800)` balance, `minBnd(y) ≤ minBnd(yB)`). -/
theorem masterCombineTwo_risk (a C_A d_A C_B d_B : ℕ)
    (runA runB : List ℕ × List ℕ → Output)
    (AcceptsA AcceptsB : UnifiedVertexCutInput → Output → Prop)
    (hBalA : ∀ (x : UnifiedVertexCutInput) (y : Output), AcceptsA x y →
      y.2.2.1.length = x.1.n ∧
      3 * x.1.n ≤ 838860800 *
        min (Output.cutSet (n := x.1.n) y).card (Output.cutSet (n := x.1.n) y)ᶜ.card)
    (hriskA : ∀ (x : UnifiedVertexCutInput) (N : ℕ),
      C_A * PublicInput.size x * (logScale x) ^ d_A ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ (a + 1) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := runA (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
              bs.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ AcceptsA x y)
    (hriskB : ∀ (x : UnifiedVertexCutInput) (N : ℕ),
      C_B * PublicInput.size x * (logScale x) ^ d_B ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ (a + 1) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := runB (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
              bs.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ AcceptsB x y) :
    ∀ (x : UnifiedVertexCutInput) (N : ℕ),
      (C_A + C_B) * PublicInput.size x * (logScale x) ^ (max d_A d_B) ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := masterCombineTwoFn C_A d_A C_B d_B runA runB
              (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
                bs.map fun b => if b then 1 else 0)
            let S := Output.cutSet (n := x.1.n) y
            y.1 = 1 ∧ y.2.2.1.length = x.1.n ∧
            3 * x.1.n ≤ 838860800 * min S.card Sᶜ.card ∧
            (∃ yA, AcceptsA x yA ∧
              min (x.1.toDigraph.outBoundary S).card (x.1.toDigraph.outBoundary Sᶜ).card ≤
              min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) yA)).card
                  (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) yA)ᶜ).card) ∧
            (∃ yB, AcceptsB x yB ∧
              (yB.2.2.1.length = x.1.n ∧
                3 * x.1.n ≤ 838860800 *
                  min (Output.cutSet (n := x.1.n) yB).card (Output.cutSet (n := x.1.n) yB)ᶜ.card →
                min (x.1.toDigraph.outBoundary S).card (x.1.toDigraph.outBoundary Sᶜ).card ≤
                min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) yB)).card
                    (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) yB)ᶜ).card)) := by
  classical
  intro x N hN
  set L_A := C_A * PublicInput.size x * (logScale x) ^ d_A
  set L_B := C_B * PublicInput.size x * (logScale x) ^ d_B
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hLAB : L_A + L_B ≤ N := by
    have h1 : L_A ≤ C_A * PublicInput.size x * (logScale x) ^ max d_A d_B :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_left _ _))
    have h2 : L_B ≤ C_B * PublicInput.size x * (logScale x) ^ max d_A d_B :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_right _ _))
    have hd : (C_A + C_B) * PublicInput.size x * (logScale x) ^ max d_A d_B =
        C_A * PublicInput.size x * (logScale x) ^ max d_A d_B +
        C_B * PublicInput.size x * (logScale x) ^ max d_A d_B := by ring
    omega
  obtain ⟨badA, hfracA, hokA⟩ := hriskA x L_A le_rfl
  obtain ⟨badB, hfracB, hokB⟩ := hriskB x L_B le_rfl
  let bad : List Bool → Prop := fun bs =>
    badA (bs.take L_A) ∨ badB ((bs.drop L_A).take L_B)
  have hR_ge2 : (2 : ℝ) ≤ (PublicInput.R x : ℝ) := by
    exact_mod_cast (by change 2 ≤ 2 * (2 + x.1.n + x.1.m + x.1.U); omega : 2 ≤ PublicInput.R x)
  have hR_pos : (0 : ℝ) < (PublicInput.R x : ℝ) := by linarith
  have hfrac : (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a := by
    have hle1 : (tapeFraction N bad : ℝ) ≤
        1 / (PublicInput.R x : ℝ) ^ (a + 1) + 1 / (PublicInput.R x : ℝ) ^ (a + 1) :=
      stTwoStage_tapeFraction_le L_A L_B N hLAB badA (fun _ => badB)
        (by positivity) hfracA (fun _ _ _ => hfracB)
    have hsum_R : 1 / (PublicInput.R x : ℝ) ^ (a + 1) + 1 / (PublicInput.R x : ℝ) ^ (a + 1) ≤
        1 / (PublicInput.R x : ℝ) ^ a := by
      rw [pow_succ, ← add_div]
      rw [div_le_div_iff₀ (mul_pos (pow_pos hR_pos a) hR_pos) (pow_pos hR_pos a)]
      have hpa : 0 < (PublicInput.R x : ℝ) ^ a := pow_pos hR_pos a
      nlinarith
    linarith
  refine ⟨bad, hfrac, fun bs hbs hnb => ?_⟩
  have hnbA : ¬ badA (bs.take L_A) := fun h => hnb (Or.inl h)
  have hnbB : ¬ badB ((bs.drop L_A).take L_B) := fun h => hnb (Or.inr h)
  have hlenA : (bs.take L_A).length = L_A := by simp [hbs]; omega
  have hlenB : ((bs.drop L_A).take L_B).length = L_B := by simp [hbs]; omega
  obtain ⟨hyA_flag, hyA_acc⟩ := hokA (bs.take L_A) hlenA hnbA
  obtain ⟨hyB_flag, hyB_acc⟩ := hokB ((bs.drop L_A).take L_B) hlenB hnbB
  set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
  set xs := bs.map fun b => if b then 1 else 0
  have hparse_eq : parseUnifiedVertexCut raw = x.1.toFlat := parseUnifiedVertexCut_eq x.1
  have hsliceA : dcSliceBits 0 L_A xs = (bs.take L_A).map fun b => if b then 1 else 0 := by
    have h := stSliceBits_of_bools 0 L_A bs (by omega)
    simpa [xs] using h
  have hsliceB : dcSliceBits L_A L_B xs =
      ((bs.drop L_A).take L_B).map fun b => if b then 1 else 0 :=
    stSliceBits_of_bools L_A L_B bs (by omega)
  have hprep_eq : masterPrepFn C_A d_A C_B d_B (raw, xs) =
      ((raw, (bs.take L_A).map fun b => if b then 1 else 0),
       (raw, ((bs.drop L_A).take L_B).map fun b => if b then 1 else 0),
       x.1.toFlat) := by
    unfold masterPrepFn; dsimp only; rw [hparse_eq]
    change ((raw, dcSliceBits 0 L_A xs), (raw, dcSliceBits L_A L_B xs), x.1.toFlat) = _
    rw [hsliceA, hsliceB]
  set yA := runA (raw, (bs.take L_A).map fun b => if b then 1 else 0)
  set yB := runB (raw, ((bs.drop L_A).take L_B).map fun b => if b then 1 else 0)
  have hevA := masterEvalCutKeepFn_eq x.1 yA
  have hevB := masterEvalCutKeepFn_eq x.1 yB
  dsimp only at hevA hevB
  have hcomb_eq : masterCombineTwoFn C_A d_A C_B d_B runA runB (raw, xs) =
      unifiedPickBetterCutFn (x.1.n, (masterEvalCutKeepFn (x.1.toFlat, yA)).1, yA,
        (masterEvalCutKeepFn (x.1.toFlat, yB)).1, yB) := by
    unfold masterCombineTwoFn; dsimp only; rw [hprep_eq]; dsimp only
    have huf1 : (masterEvalCutKeepFn (x.1.toFlat, yA)).2.1 = x.1.toFlat := congrArg Prod.fst hevA.1
    have huf2 : (masterEvalCutKeepFn (x.1.toFlat, yB)).2.1 = x.1.toFlat := congrArg Prod.fst hevB.1
    have hyA2 : (masterEvalCutKeepFn (x.1.toFlat, yA)).2.2 = yA := congrArg Prod.snd hevA.1
    have hyB2 : (masterEvalCutKeepFn (x.1.toFlat, yB)).2.2 = yB := congrArg Prod.snd hevB.1
    rw [huf1, huf2, hyA2, hyB2]; rfl
  obtain ⟨hyA_len, hyA_bal⟩ := hBalA x yA hyA_acc
  have hevA_ok : (masterEvalCutKeepFn (x.1.toFlat, yA)).1.1 = 1 :=
    hevA.2.1.mpr ⟨hyA_flag, hyA_len, hyA_bal⟩
  dsimp only
  rw [hcomb_eq]
  set evA := (masterEvalCutKeepFn (x.1.toFlat, yA)).1
  set evB := (masterEvalCutKeepFn (x.1.toFlat, yB)).1
  by_cases hevB_ok : evB.1 = 1
  · have hpick := unifiedPickBetterCut_sound x.1 yA yB evA evB
      ⟨hevA_ok, hevA.2.2⟩ ⟨hevB_ok, hevB.2.2⟩
    dsimp only at hpick
    have hbalB := (hevB.2.1.mp hevB_ok).2.2
    refine ⟨hpick.1, hpick.2.1, ?_, ⟨yA, hyA_acc, ?_⟩, ⟨yB, hyB_acc, fun _ => ?_⟩⟩
    · rcases hpick.2.2 with ⟨hS, _⟩ | ⟨hS, _⟩
      · rw [hS]; exact hyA_bal
      · rw [hS]; exact hbalB
    · rcases hpick.2.2 with ⟨hS, _⟩ | ⟨hS, hlt⟩
      · rw [hS]
      · rw [hS, ← hevB.2.2, ← hevA.2.2]; exact le_of_lt hlt
    · rcases hpick.2.2 with ⟨hS, hle⟩ | ⟨hS, _⟩
      · rw [hS, ← hevA.2.2, ← hevB.2.2]; exact hle
      · rw [hS]
  · have hevB_01 : evB.1 = 0 ∨ evB.1 = 1 := by
      unfold evB masterEvalCutKeepFn; dsimp only; split_ifs <;> simp
    have hevB_zero : evB.1 = 0 := hevB_01.resolve_right hevB_ok
    set yOut := unifiedPickBetterCutFn (x.1.n, evA, yA, evB, yB)
    have hyOut_eq : yOut = (1, 1, (List.range x.1.n).map fun v => yA.2.2.1.getD v (0, 0), []) := by
      unfold yOut unifiedPickBetterCutFn; dsimp only
      rw [hevA_ok, hevB_zero]; simp
    have hS_eq : Output.cutSet (n := x.1.n) yOut = Output.cutSet (n := x.1.n) yA := by
      ext v; rw [hyOut_eq]
      simp only [Output.cutSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    refine ⟨by rw [hyOut_eq], by rw [hyOut_eq]; simp, by rw [hS_eq]; exact hyA_bal,
      ⟨yA, hyA_acc, by rw [hS_eq]⟩, ⟨yB, hyB_acc, fun ⟨hyB_len, hyB_bal⟩ => ?_⟩⟩
    exact absurd (hevB.2.1.mpr ⟨hyB_flag, hyB_len, hyB_bal⟩) hevB_ok

/-! ## Section 2: Master Compiled Algorithms (`tMasterUnifiedVertexCut` & `AlmostLinear`) -/

/-- Unified acceptance predicate for the single parameter-free genuine `Õ(n + m)` master
algorithm `tMasterUnifiedVertexCut`: certifies `(3 / 838860800)` balance AND witnesses outputs
`y1, y2, y3, y4` from all 4 branches whose `min |∂⁺ S| |∂⁺ Sᶜ|` bounds that of `y` whenever
balanced. -/
def MasterCutAccepts (x : UnifiedVertexCutInput) (y : Output) : Prop :=
  let u := x.1
  let G := u.toDigraph
  let S := Output.cutSet (n := u.n) y
  y.2.2.1.length = u.n ∧
  3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
  (∃ y1, UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y1 ∧
    min (G.outBoundary S).card (G.outBoundary Sᶜ).card ≤
    min (G.outBoundary (Output.cutSet (n := u.n) y1)).card
        (G.outBoundary (Output.cutSet (n := u.n) y1)ᶜ).card) ∧
  (∃ y2, UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDegreeSignDual x y2 ∧
    min (G.outBoundary S).card (G.outBoundary Sᶜ).card ≤
    min (G.outBoundary (Output.cutSet (n := u.n) y2)).card
        (G.outBoundary (Output.cutSet (n := u.n) y2)ᶜ).card) ∧
  (∃ y3, TaCutAccepts x y3 ∧
    (y3.2.2.1.length = u.n ∧
      3 * u.n ≤ 838860800 *
        min (Output.cutSet (n := u.n) y3).card (Output.cutSet (n := u.n) y3)ᶜ.card →
      min (G.outBoundary S).card (G.outBoundary Sᶜ).card ≤
      min (G.outBoundary (Output.cutSet (n := u.n) y3)).card
          (G.outBoundary (Output.cutSet (n := u.n) y3)ᶜ).card)) ∧
  (∃ y4, FarSetsCutAccepts x y4 ∧
    (y4.2.2.1.length = u.n ∧
      3 * u.n ≤ 838860800 *
        min (Output.cutSet (n := u.n) y4).card (Output.cutSet (n := u.n) y4)ᶜ.card →
      min (G.outBoundary S).card (G.outBoundary Sᶜ).card ≤
      min (G.outBoundary (Output.cutSet (n := u.n) y4)).card
          (G.outBoundary (Output.cutSet (n := u.n) y4)ᶜ).card))

/-- Reusable compiled genuine `Õ(n + m)` Word-RAM core region composing all 4 branches via
`masterCombineTwoReg`. -/
theorem masterUnifiedCoreRegion (a : ℕ) :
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
              y.1 = 1 ∧ MasterCutAccepts x y) := by
  obtain ⟨run1, reg1, C_t1, d_t1, C_c1, d_c1, hcost1, hrisk1⟩ :=
    unifiedVertexCutCoreRegion (a + 3)
  obtain ⟨run2, reg2, C_t2, d_t2, C_c2, d_c2, hcost2, hrisk2⟩ :=
    degreeSignUnifiedCoreRegion (a + 3)
  obtain ⟨run3, reg3, C_t3, d_t3, C_c3, d_c3, hcost3, hrisk3⟩ :=
    spectralTaCoreRegion (a + 2)
  obtain ⟨run4, reg4, C_t4, d_t4, C_c4, d_c4, hcost4, hrisk4⟩ :=
    spectralFarSetsCoreRegion (a + 1)
  -- Step 1: Combine Branch 1 and Branch 2 (`run12`)
  let run12 := masterCombineTwoFn C_t1 d_t1 C_t2 d_t2 run1 run2
  let reg12 := masterCombineTwoReg C_t1 d_t1 C_t2 d_t2 reg1 reg2
  let C_t12 := C_t1 + C_t2; let d_t12 := max d_t1 d_t2
  obtain ⟨C_c12, d_c12, hcost12⟩ := masterCombineTwo_cost_nearLinear
    C_t1 d_t1 C_t2 d_t2 C_c1 d_c1 C_c2 d_c2 reg1 reg2 hcost1 hcost2
  let Acc12 : UnifiedVertexCutInput → Output → Prop := fun x y =>
    let S := Output.cutSet (n := x.1.n) y
    y.2.2.1.length = x.1.n ∧ 3 * x.1.n ≤ 838860800 * min S.card Sᶜ.card ∧
    (∃ y1, UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y1 ∧
      min (x.1.toDigraph.outBoundary S).card (x.1.toDigraph.outBoundary Sᶜ).card ≤
      min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y1)).card
          (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y1)ᶜ).card) ∧
    (∃ y2, UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDegreeSignDual x y2 ∧
      min (x.1.toDigraph.outBoundary S).card (x.1.toDigraph.outBoundary Sᶜ).card ≤
      min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)).card
          (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card)
  have hrisk12 : ∀ (x : UnifiedVertexCutInput) (N : ℕ),
      C_t12 * PublicInput.size x * (logScale x) ^ d_t12 ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ (a + 2) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := run12 (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
              bs.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ Acc12 x y := by
    intro x N hN
    obtain ⟨bad, hfrac, hok⟩ := masterCombineTwo_risk (a + 2) C_t1 d_t1 C_t2 d_t2 run1 run2
      (UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual)
      (UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDegreeSignDual)
      (fun _ _ h => ⟨h.1, by have := h.2.1; omega⟩)
      hrisk1 hrisk2 x N hN
    refine ⟨bad, hfrac, fun bs hbs hnb => ?_⟩
    obtain ⟨hf, hl, hbal, h1, ⟨y2, hy2, hle2⟩⟩ := hok bs hbs hnb
    exact ⟨hf, hl, hbal, h1, ⟨y2, hy2, hle2 ⟨hy2.1, by have := hy2.2.1; omega⟩⟩⟩
  -- Step 2: Combine `(1,2)` and Branch 3 (`run123`)
  let run123 := masterCombineTwoFn C_t12 d_t12 C_t3 d_t3 run12 run3
  let reg123 := masterCombineTwoReg C_t12 d_t12 C_t3 d_t3 reg12 reg3
  let C_t123 := C_t12 + C_t3; let d_t123 := max d_t12 d_t3
  obtain ⟨C_c123, d_c123, hcost123⟩ := masterCombineTwo_cost_nearLinear
    C_t12 d_t12 C_t3 d_t3 C_c12 d_c12 C_c3 d_c3 reg12 reg3 hcost12 hcost3
  let Acc123 : UnifiedVertexCutInput → Output → Prop := fun x y =>
    let S := Output.cutSet (n := x.1.n) y
    y.2.2.1.length = x.1.n ∧ 3 * x.1.n ≤ 838860800 * min S.card Sᶜ.card ∧
    (∃ y1, UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y1 ∧
      min (x.1.toDigraph.outBoundary S).card (x.1.toDigraph.outBoundary Sᶜ).card ≤
      min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y1)).card
          (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y1)ᶜ).card) ∧
    (∃ y2, UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDegreeSignDual x y2 ∧
      min (x.1.toDigraph.outBoundary S).card (x.1.toDigraph.outBoundary Sᶜ).card ≤
      min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)).card
          (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card) ∧
    (∃ y3, TaCutAccepts x y3 ∧
      (y3.2.2.1.length = x.1.n ∧
        3 * x.1.n ≤ 838860800 *
          min (Output.cutSet (n := x.1.n) y3).card (Output.cutSet (n := x.1.n) y3)ᶜ.card →
        min (x.1.toDigraph.outBoundary S).card (x.1.toDigraph.outBoundary Sᶜ).card ≤
        min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)).card
            (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)ᶜ).card))
  have hrisk123 : ∀ (x : UnifiedVertexCutInput) (N : ℕ),
      C_t123 * PublicInput.size x * (logScale x) ^ d_t123 ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ (a + 1) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := run123 (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
              bs.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ Acc123 x y := by
    intro x N hN
    obtain ⟨bad, hfrac, hok⟩ := masterCombineTwo_risk (a + 1) C_t12 d_t12 C_t3 d_t3 run12 run3
      Acc12 TaCutAccepts (fun _ _ h => ⟨h.1, h.2.1⟩) hrisk12 hrisk3 x N hN
    refine ⟨bad, hfrac, fun bs hbs hnb => ?_⟩
    obtain ⟨hf, hl, hbal, ⟨y12, hy12, hle12⟩, h3⟩ := hok bs hbs hnb
    obtain ⟨_, _, ⟨y1, hy1, hle1⟩, ⟨y2, hy2, hle2⟩⟩ := hy12
    exact ⟨hf, hl, hbal, ⟨y1, hy1, hle12.trans hle1⟩, ⟨y2, hy2, hle12.trans hle2⟩, h3⟩
  -- Step 3: Combine `(1,2,3)` and Branch 4 (`run1234`)
  let run1234 := masterCombineTwoFn C_t123 d_t123 C_t4 d_t4 run123 run4
  let reg1234 := masterCombineTwoReg C_t123 d_t123 C_t4 d_t4 reg123 reg4
  let C_t1234 := C_t123 + C_t4; let d_t1234 := max d_t123 d_t4
  obtain ⟨C_c1234, d_c1234, hcost1234⟩ := masterCombineTwo_cost_nearLinear
    C_t123 d_t123 C_t4 d_t4 C_c123 d_c123 C_c4 d_c4 reg123 reg4 hcost123 hcost4
  refine ⟨run1234, reg1234, C_t1234, d_t1234, C_c1234, d_c1234, hcost1234, fun x N hN => ?_⟩
  obtain ⟨bad, hfrac, hok⟩ := masterCombineTwo_risk a C_t123 d_t123 C_t4 d_t4 run123 run4
    Acc123 FarSetsCutAccepts (fun _ _ h => ⟨h.1, h.2.1⟩) hrisk123 hrisk4 x N hN
  refine ⟨bad, hfrac, fun bs hbs hnb => ?_⟩
  obtain ⟨hf, hl, hbal, ⟨y123, hy123, hle123⟩, h4⟩ := hok bs hbs hnb
  obtain ⟨_, _, ⟨y1, hy1, hle1⟩, ⟨y2, hy2, hle2⟩, ⟨y3, hy3, hle3⟩⟩ := hy123
  exact ⟨hf, hl, hbal, ⟨y1, hy1, hle123.trans hle1⟩, ⟨y2, hy2, hle123.trans hle2⟩,
    ⟨y3, hy3, fun h => hle123.trans (hle3 h)⟩, h4⟩

/-- **ONE Single Parameter-Free Genuine `Õ(n + m)` Word-RAM Master Vertex-Cut Algorithm
(`tMasterUnifiedVertexCut`):**
composes all 4 near-linear spectral cut pipelines (`tUnifiedVertexCut`, `tSpectralDegreeSignCut`,
`tSpectralTaCut`, `tSpectralFarSetsCut`) on `UnifiedVertexCutInput` with ZERO graph-class
parameters! -/
theorem tMasterUnifiedVertexCut (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput MasterCutAccepts a := by
  obtain ⟨_, reg, C_tape, d_tape, C_cost, d_cost, hcost, hrisk⟩ := masterUnifiedCoreRegion a
  refine solvesNearLinearMC_of_region reg C_tape d_tape C_cost d_cost 20 2 1
    (fun x => by change 1 ≤ x.1.n + x.1.m + 1; omega)
    (fun x => by change 2 ≤ 2 * (2 + x.1.n + x.1.m + x.1.U); omega)
    (fun x => by
      change x.1.n + x.1.m + 1 ≤ (2 * (2 + x.1.n + x.1.m + x.1.U) + 2) ^ 1
      rw [pow_one]; omega)
    (fun x => by
      have hlen := stUnified_encode_len_eq x.1
      have hlog1 : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ (by unfold logScale; omega)
      change (Formalgo.Code.encode (Value := ℕ) x.1.sections).length ≤ _
      rw [hlen]
      calc 8 + 3 * x.1.m ≤ 20 * (PublicInput.size x + 1) * 1 := by
            change 8 + 3 * x.1.m ≤ 20 * ((x.1.n + x.1.m + 1) + 1) * 1; omega
        _ ≤ 20 * (PublicInput.size x + 1) * (logScale x) ^ 2 := Nat.mul_le_mul_left _ hlog1)
    (fun x => stUnified_encode_metric_le x)
    hcost hrisk

/-- Acceptance predicate for the single parameter-free almost-linear (`m^{1 + o(1)}`) master
algorithm `tMasterUnifiedVertexCutAlmostLinear`: simultaneously inherits ALL bounds of
`MasterCutAccepts` AND unrestricted `FarSetsAlmostLinearAccepts`! -/
def MasterAlmostLinearAccepts (x : UnifiedVertexCutInput) (y : Output) : Prop :=
  let u := x.1
  let G := u.toDigraph
  let S := Output.cutSet (n := u.n) y
  MasterCutAccepts x y ∧
  (∃ y5, FarSetsAlmostLinearAccepts x y5 ∧
    (y5.2.2.1.length = u.n ∧
      3 * u.n ≤ 838860800 *
        min (Output.cutSet (n := u.n) y5).card (Output.cutSet (n := u.n) y5)ᶜ.card →
      min (G.outBoundary S).card (G.outBoundary Sᶜ).card ≤
      min (G.outBoundary (Output.cutSet (n := u.n) y5)).card
          (G.outBoundary (Output.cutSet (n := u.n) y5)ᶜ).card))

/-- **ONE Single Parameter-Free Almost-Linear (`m^{1 + o(1)}`) Word-RAM Master Vertex-Cut
Algorithm (`tMasterUnifiedVertexCutAlmostLinear`):**
composes `masterUnifiedCoreRegion` + `spectralFarSetsAlmostLinearCoreRegion`, simultaneously
achieving ALL bounds of `tMasterUnifiedVertexCut` AND unrestricted (zero-cap!) `FarSets` bounds
for EVERY finite graph `H` and EVERY `D ≥ 1`! -/
theorem tMasterUnifiedVertexCutAlmostLinear (a : ℕ) :
    SolvesAlmostLinearMC MasterAlmostLinearAccepts a := by
  obtain ⟨runM, regM, C_tM, d_tM, C_cM, d_cM, hcostM, hriskM⟩ :=
    masterUnifiedCoreRegion (a + 1)
  obtain ⟨runAL, regAL, C_tAL, d_tAL, C_cAL, d_cAL, hcostAL, hriskAL⟩ :=
    spectralFarSetsAlmostLinearCoreRegion (a + 1)
  let regComb := masterCombineTwoReg C_tM d_tM C_tAL d_tAL regM regAL
  obtain ⟨C_cost, d_cost, hcost⟩ := masterCombineTwo_cost_almostLinear
    C_tM d_tM C_tAL d_tAL C_cM d_cM C_cAL d_cAL regM regAL hcostM hcostAL
  refine solvesAlmostLinearMC_of_region regComb (C_tM + C_tAL) (max d_tM d_tAL) C_cost d_cost
    20 2 1
    (fun x => by change 1 ≤ x.1.n + x.1.m + 1; omega)
    (fun x => by change 2 ≤ 2 * (2 + x.1.n + x.1.m + x.1.U); omega)
    (fun x => by
      change x.1.n + x.1.m + 1 ≤ (2 * (2 + x.1.n + x.1.m + x.1.U) + 2) ^ 1
      rw [pow_one]; omega)
    (fun x => by
      have hlen := stUnified_encode_len_eq x.1
      have hlog1 : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ (by unfold logScale; omega)
      change (Formalgo.Code.encode (Value := ℕ) x.1.sections).length ≤ _
      rw [hlen]
      calc 8 + 3 * x.1.m ≤ 20 * (PublicInput.size x + 1) * 1 := by
            change 8 + 3 * x.1.m ≤ 20 * ((x.1.n + x.1.m + 1) + 1) * 1; omega
        _ ≤ 20 * (PublicInput.size x + 1) * (logScale x) ^ 2 := Nat.mul_le_mul_left _ hlog1)
    (fun x => stUnified_encode_metric_le x)
    hcost (fun x N hN => ?_)
  obtain ⟨bad, hfrac, hok⟩ := masterCombineTwo_risk a C_tM d_tM C_tAL d_tAL runM runAL
    MasterCutAccepts FarSetsAlmostLinearAccepts (fun _ _ h => ⟨h.1, h.2.1⟩)
    hriskM hriskAL x N hN
  refine ⟨bad, hfrac, fun bs hbs hnb => ?_⟩
  obtain ⟨hf, hl, hbal, ⟨yM, hyM, hleM⟩, h5⟩ := hok bs hbs hnb
  obtain ⟨_, _, ⟨y1, hy1, hle1⟩, ⟨y2, hy2, hle2⟩, ⟨y3, hy3, hle3⟩, ⟨y4, hy4, hle4⟩⟩ := hyM
  exact ⟨hf, ⟨hl, hbal, ⟨y1, hy1, hleM.trans hle1⟩, ⟨y2, hy2, hleM.trans hle2⟩,
    ⟨y3, hy3, fun h => hleM.trans (hle3 h)⟩, ⟨y4, hy4, fun h => hleM.trans (hle4 h)⟩⟩, h5⟩

/-! ## Section 3: Acceptance-Level Helpers & Headline Corollaries of `tMasterUnifiedVertexCut` -/

section MasterCorollaries

/-! ### 3.1 Shared Transfer, Linearization, 2D & 3D Helpers -/

private theorem master_minOutBoundary_to_componentSep {n m : ℕ} (hn : 2 ≤ n)
    {G : DSDigraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (S : Finset (Fin n)) (hbal : 3 * n ≤ 838860800 * min S.card Sᶜ.card)
    {B : ℝ} (hbnd : min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B) :
    HasComponentSeparator Γ (unifProbMeasure n (by omega)) B (1 - 3 / 838860800) := by
  rcases le_total ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) with h | h
  · exact outBoundary_to_componentSep hn (by decide : 1 ≤ 838860800) hbi S hbal
      (by rwa [min_eq_left h] at hbnd)
  · have hbal' : 3 * n ≤ 838860800 * min (Sᶜ).card (Sᶜ)ᶜ.card := by
      simpa [compl_compl, min_comm] using hbal
    exact outBoundary_to_componentSep hn (by decide : 1 ≤ 838860800) hbi Sᶜ hbal'
      (by rwa [min_eq_right h] at hbnd)

private theorem master_cast_min_le {a b c d : ℕ} (h : min a b ≤ min c d) :
    min (a : ℝ) (b : ℝ) ≤ min (c : ℝ) (d : ℝ) := by
  rw [← Nat.cast_min, ← Nat.cast_min]; exact_mod_cast h

private theorem master_branch1_le {x : UnifiedVertexCutInput} {y : Output}
    (hacc : MasterCutAccepts x y) {B : ℝ}
    (h1 : ∀ y1, UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y1 →
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y1)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y1)ᶜ).card : ℝ) ≤ B) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤ B := by
  obtain ⟨_, _, ⟨y1, hy1, hle⟩, _⟩ := hacc
  exact (master_cast_min_le hle).trans (h1 y1 hy1)

private theorem master_branch2_le {x : UnifiedVertexCutInput} {y : Output}
    (hacc : MasterCutAccepts x y) {B : ℝ}
    (h2 : ∀ y2, UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDegreeSignDual x y2 →
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card : ℝ) ≤ B) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤ B := by
  obtain ⟨_, _, _, ⟨y2, hy2, hle⟩, _⟩ := hacc
  exact (master_cast_min_le hle).trans (h2 y2 hy2)

private theorem master_branch3_le {x : UnifiedVertexCutInput} {y : Output}
    (hacc : MasterCutAccepts x y) {B : ℝ}
    (h3 : ∀ y3, TaCutAccepts x y3 →
      y3.2.2.1.length = x.1.n ∧
      3 * x.1.n ≤ 838860800 *
        min (Output.cutSet (n := x.1.n) y3).card (Output.cutSet (n := x.1.n) y3)ᶜ.card ∧
      ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)).card : ℝ) ≤ B) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤ B := by
  obtain ⟨_, _, _, _, ⟨y3, hy3, hle⟩, _⟩ := hacc
  obtain ⟨hl, hbal, hcut⟩ := h3 y3 hy3
  exact (master_cast_min_le (hle ⟨hl, hbal⟩)).trans ((min_le_left _ _).trans hcut)

private theorem master_branch4_le {x : UnifiedVertexCutInput} {y : Output}
    (hacc : MasterCutAccepts x y) {B : ℝ}
    (h4 : ∀ y4, FarSetsCutAccepts x y4 →
      y4.2.2.1.length = x.1.n ∧
      3 * x.1.n ≤ 838860800 *
        min (Output.cutSet (n := x.1.n) y4).card (Output.cutSet (n := x.1.n) y4)ᶜ.card ∧
      ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y4)).card : ℝ) ≤ B) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤ B := by
  obtain ⟨_, _, _, _, _, ⟨y4, hy4, hle⟩⟩ := hacc
  obtain ⟨hl, hbal, hcut⟩ := h4 y4 hy4
  exact (master_cast_min_le (hle ⟨hl, hbal⟩)).trans ((min_le_left _ _).trans hcut)

private theorem master_branch5_le {x : UnifiedVertexCutInput} {y : Output}
    (hacc : MasterAlmostLinearAccepts x y) {B : ℝ}
    (h5 : ∀ y5, FarSetsAlmostLinearAccepts x y5 →
      y5.2.2.1.length = x.1.n ∧
      3 * x.1.n ≤ 838860800 *
        min (Output.cutSet (n := x.1.n) y5).card (Output.cutSet (n := x.1.n) y5)ᶜ.card ∧
      ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y5)).card : ℝ) ≤ B) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤ B := by
  obtain ⟨_, ⟨y5, hy5, hle⟩⟩ := hacc
  obtain ⟨hl, hbal, hcut⟩ := h5 y5 hy5
  exact (master_cast_min_le (hle ⟨hl, hbal⟩)).trans ((min_le_left _ _).trans hcut)

private theorem master_deltaEff_le_one (x : UnifiedVertexCutInput) :
    0 ≤ x.1.δEff ∧ x.1.δEff ≤ 1 ∧ x.toUniformCutInput.1.δ = x.1.δEff ∧
    x.toInvDegCutInput.1.δ = x.1.δEff ∧ x.toDegTwoThirdsCutInput.1.δ = x.1.δEff := by
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by
    have := x.2.n_ge_two; exact_mod_cast (by omega : 0 < x.1.n)
  have hK_pos : (0 : ℝ) < (x.1.K : ℝ) := by
    have := x.1.K_ge_three; exact_mod_cast (by omega : 0 < x.1.K)
  have hdl : (x.1.delta : ℝ) ≤ (x.1.K : ℝ) := by
    have h1 := x.2.delta_le
    have h2 : x.1.U ≤ x.1.K := le_max_right 3 x.1.U
    exact_mod_cast h1.trans h2
  refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hK_pos), (div_le_one hK_pos).mpr hdl, ?_, ?_, ?_⟩
  · unfold DirectedCutData.δ UnifiedVertexCutInput.toUniformCutInput
      UnifiedVertexCutData.toUniformCutData UnifiedVertexCutData.δEff
    dsimp only; push_cast; field_simp [ne_of_gt hn_pos, ne_of_gt hK_pos]
  · unfold DirectedCutData.δ UnifiedVertexCutInput.toInvDegCutInput
      UnifiedVertexCutData.toInvDegCutData UnifiedVertexCutData.δEff
    dsimp only; push_cast; field_simp [ne_of_gt hn_pos, ne_of_gt hK_pos]
  · unfold DirectedCutData.δ UnifiedVertexCutInput.toDegTwoThirdsCutInput
      UnifiedVertexCutData.toDegTwoThirdsCutData UnifiedVertexCutData.δEff
    dsimp only; push_cast; field_simp [ne_of_gt hn_pos, ne_of_gt hK_pos]

private theorem master_toUniform_kappa (x : UnifiedVertexCutInput) :
    x.toUniformCutInput.1.kappaNum ≠ 0 ∧ x.toUniformCutInput.1.κ = 5 / 3 := by
  refine ⟨by change (5 : ℕ) ≠ 0; decide, ?_⟩
  unfold DirectedCutData.κ UnifiedVertexCutInput.toUniformCutInput
    UnifiedVertexCutData.toUniformCutData
  norm_num

private theorem master_simpleGraph_deg_add_one_le {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) :
    deg Γ v + 1 ≤ n := by
  classical
  have hlt : deg Γ v < n := by
    unfold deg
    have hss : Finset.univ.filter (fun u : Fin n => Γ.Adj v u) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => ?_⟩
      have hmem : v ∈ Finset.univ.filter (fun u : Fin n => Γ.Adj v u) := by
        rw [heq]; exact Finset.mem_univ v
      exact Γ.ne_of_adj (Finset.mem_filter.mp hmem).2 rfl
    simpa using Finset.card_lt_card hss
  omega

private theorem master_sum_degOut_eq_m (u : UnifiedVertexCutData) :
    ∑ v : Fin u.n, u.degOut v = u.m := by
  unfold UnifiedVertexCutData.degOut
  have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin u.m)))
    (t := (Finset.univ : Finset (Fin u.n))) (g := u.tail)
  simpa using h

private theorem master_linearize_outBnd {n m : ℕ} (G : DSDigraph n m) (S : Finset (Fin n))
    (hn1 : 1 ≤ n) {K γ γ_ub δEff : ℝ}
    (hK : 0 ≤ K) (hγ_ub : 1 ≤ γ_ub) (hγ_le : γ ≤ γ_ub) (hδ_nn : 0 ≤ δEff)
    (hbnd : ((G.outBoundary S).card : ℝ) ≤
      K * (Real.sqrt (6 * (γ + δEff)) * Real.sqrt ((m : ℝ) + (n : ℝ)) + δEff)) :
    ((G.outBoundary S).card : ℝ) ≤
      5 * K * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) + (n : ℝ) * δEff := by
  have hsq1 : (1 : ℝ) ≤ Real.sqrt γ_ub := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hγ_ub
  have hsq2 : (1 : ℝ) ≤ Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith)
  have hmain_nn : 0 ≤ 5 * K * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by positivity
  by_cases hδ1 : 1 ≤ δEff
  · have hcard : ((G.outBoundary S).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
    have hmul : (n : ℝ) ≤ (n : ℝ) * δEff := le_mul_of_one_le_right (Nat.cast_nonneg n) hδ1
    linarith
  · push Not at hδ1
    have hsq_le : Real.sqrt (6 * (γ + δEff)) ≤ 4 * Real.sqrt γ_ub := by
      calc Real.sqrt (6 * (γ + δEff))
          ≤ Real.sqrt (16 * γ_ub) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt (4 ^ 2 * γ_ub) := by norm_num
        _ = 4 * Real.sqrt γ_ub := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hmn_le : Real.sqrt ((m : ℝ) + (n : ℝ)) ≤ Real.sqrt (2 * (m : ℝ) + (n : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hprod1 : Real.sqrt (6 * (γ + δEff)) * Real.sqrt ((m : ℝ) + (n : ℝ)) ≤
        4 * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by
      calc _ ≤ (4 * Real.sqrt γ_ub) * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) :=
            mul_le_mul hsq_le hmn_le (Real.sqrt_nonneg _) (by positivity)
        _ = 4 * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by ring
    have hprod2 : δEff ≤ Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by nlinarith
    have hall : K * (Real.sqrt (6 * (γ + δEff)) * Real.sqrt ((m : ℝ) + (n : ℝ)) + δEff) ≤
        5 * K * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by
      calc _ ≤ K * (4 * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) +
              Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) hK
        _ = 5 * K * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by ring
    have hnd_nn : 0 ≤ (n : ℝ) * δEff := mul_nonneg (Nat.cast_nonneg n) hδ_nn
    linarith

private theorem master_linearize_outBnd_add32 {n m : ℕ} (G : DSDigraph n m) (S : Finset (Fin n))
    (hn1 : 1 ≤ n) {K γ γ_ub δEff : ℝ}
    (hK : 0 ≤ K) (hγ_ub : 1 ≤ γ_ub) (hγ_le : γ ≤ γ_ub) (hδ_nn : 0 ≤ δEff)
    (hbnd : ((G.outBoundary S).card : ℝ) ≤
      K * (Real.sqrt (6 * (γ + δEff)) * Real.sqrt ((m : ℝ) + (n : ℝ)) + δEff) +
        32 * (n : ℝ) * δEff) :
    ((G.outBoundary S).card : ℝ) ≤
      5 * K * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) + 33 * (n : ℝ) * δEff := by
  have hsq1 : (1 : ℝ) ≤ Real.sqrt γ_ub := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hγ_ub
  have hsq2 : (1 : ℝ) ≤ Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith)
  have hmain_nn : 0 ≤ 5 * K * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by positivity
  by_cases hδ1 : 1 ≤ δEff
  · have hcard : ((G.outBoundary S).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
    have hmul : (n : ℝ) ≤ (n : ℝ) * δEff := le_mul_of_one_le_right (Nat.cast_nonneg n) hδ1
    linarith
  · push Not at hδ1
    have hsq_le : Real.sqrt (6 * (γ + δEff)) ≤ 4 * Real.sqrt γ_ub := by
      calc Real.sqrt (6 * (γ + δEff))
          ≤ Real.sqrt (16 * γ_ub) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt (4 ^ 2 * γ_ub) := by norm_num
        _ = 4 * Real.sqrt γ_ub := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hmn_le : Real.sqrt ((m : ℝ) + (n : ℝ)) ≤ Real.sqrt (2 * (m : ℝ) + (n : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hprod1 : Real.sqrt (6 * (γ + δEff)) * Real.sqrt ((m : ℝ) + (n : ℝ)) ≤
        4 * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by
      calc _ ≤ (4 * Real.sqrt γ_ub) * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) :=
            mul_le_mul hsq_le hmn_le (Real.sqrt_nonneg _) (by positivity)
        _ = 4 * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by ring
    have hprod2 : δEff ≤ Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by nlinarith
    have hall : K * (Real.sqrt (6 * (γ + δEff)) * Real.sqrt ((m : ℝ) + (n : ℝ)) + δEff) ≤
        5 * K * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by
      calc _ ≤ K * (4 * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) +
              Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) hK
        _ = 5 * K * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by ring
    have hnd_nn : 0 ≤ (n : ℝ) * δEff := mul_nonneg (Nat.cast_nonneg n) hδ_nn
    linarith

private theorem master_ta_linearize {n m : ℕ} (hn : 1 ≤ n) (hmn_sq : m + n ≤ n * n)
    {β γ γ_ub δ : ℝ} (hγ : γ ≤ γ_ub) (hγ_ub : 1 ≤ γ_ub) (hδ : 0 ≤ δ) :
    1400000 * max β 1 * Real.sqrt ((γ + δ) * ((m : ℝ) + (n : ℝ))) +
      600000 * max β 1 * δ ≤
    1400000 * max β 1 * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) +
      2000000 * max β 1 * (n : ℝ) * δ := by
  have hmb : 0 ≤ max β 1 := le_trans zero_le_one (le_max_right _ _)
  have hmn_nn : 0 ≤ (m : ℝ) + (n : ℝ) := by positivity
  have hsq_ub : Real.sqrt (γ + δ) ≤ Real.sqrt γ_ub + δ := by
    have h1 : Real.sqrt (γ + δ) ≤ Real.sqrt (γ_ub + δ) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (γ_ub + δ) ≤ Real.sqrt γ_ub + δ := by
      have hge1 : 1 ≤ Real.sqrt γ_ub := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hγ_ub
      have hsq : γ_ub + δ ≤ (Real.sqrt γ_ub + δ) ^ 2 := by
        have hsq0 : Real.sqrt γ_ub ^ 2 = γ_ub := Real.sq_sqrt (by linarith)
        nlinarith
      calc Real.sqrt (γ_ub + δ) ≤ Real.sqrt ((Real.sqrt γ_ub + δ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt γ_ub + δ := Real.sqrt_sq (by linarith)
    exact h1.trans h2
  have hsq_mn_le_2m : Real.sqrt ((m : ℝ) + (n : ℝ)) ≤ Real.sqrt (2 * (m : ℝ) + (n : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hsq_mn_le_n : Real.sqrt ((m : ℝ) + (n : ℝ)) ≤ (n : ℝ) := by
    have hR : (m : ℝ) + (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : ((m + n : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hmn_sq
      push_cast at this; linarith
    calc Real.sqrt ((m : ℝ) + (n : ℝ)) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt hR
      _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg n)
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hprod : Real.sqrt ((γ + δ) * ((m : ℝ) + (n : ℝ))) ≤
      Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) + (n : ℝ) * δ := by
    by_cases hgd : 0 ≤ γ + δ
    · rw [Real.sqrt_mul hgd]
      have h1 := mul_le_mul_of_nonneg_right hsq_ub (Real.sqrt_nonneg ((m : ℝ) + (n : ℝ)))
      have h2 := mul_le_mul_of_nonneg_left hsq_mn_le_2m (Real.sqrt_nonneg γ_ub)
      have h3 := mul_le_mul_of_nonneg_left hsq_mn_le_n hδ
      linarith
    · push Not at hgd
      have h0 : Real.sqrt ((γ + δ) * ((m : ℝ) + (n : ℝ))) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hgd) hmn_nn)
      rw [h0]
      have : 0 ≤ Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by positivity
      have : 0 ≤ (n : ℝ) * δ := by positivity
      linarith
  have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 1400000 * max β 1)
  have hdel_le : 600000 * max β 1 * δ ≤ 600000 * max β 1 * (n : ℝ) * δ := by
    have : δ ≤ (n : ℝ) * δ := le_mul_of_one_le_left hδ h1_le_n
    nlinarith
  linarith

private theorem master_log4M_gt_one {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] :
    (1 : ℝ) < Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) := by
  have hge8 : (8 : ℝ) ≤ 4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) := by
    have : (2 : ℝ) ≤ max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have he : Real.exp 1 < 8 := by have := Real.exp_one_lt_d9; linarith
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le he hge8)

private theorem master_dualSignFactor_le_sqrt_clog {n m : ℕ} (hn2 : 2 ≤ n)
    {G : DSDigraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ) :
    dualSignEdgeFactor m (10240 / 9) ≤ 76 + 2 * (Nat.sqrt (Nat.clog 2 n) : ℝ) := by
  have hm_le : m ≤ n * n := by
    have hinj : Function.Injective (fun e : Fin m => (G.tail e, G.head e)) := fun e₁ e₂ h =>
      hbi.injective e₁ e₂ (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2
    simpa [Fintype.card_fin, Fintype.card_prod] using Fintype.card_le_of_injective _ hinj
  have hn_pow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have harg_nat : 20000 * (m + 1) ≤ 2 ^ (16 + 2 * Nat.clog 2 n) := by
    have hm1 : m + 1 ≤ 2 * (n * n) := by nlinarith
    have hnn : n * n ≤ 2 ^ (2 * Nat.clog 2 n) := by
      rw [two_mul, pow_add]; exact Nat.mul_le_mul hn_pow hn_pow
    have h16 : 40000 ≤ 2 ^ 16 := by decide
    calc 20000 * (m + 1) ≤ 20000 * (2 * (n * n)) := Nat.mul_le_mul_left _ hm1
      _ = 40000 * (n * n) := by ring
      _ ≤ 2 ^ 16 * 2 ^ (2 * Nat.clog 2 n) := Nat.mul_le_mul h16 hnn
      _ = 2 ^ (16 + 2 * Nat.clog 2 n) := (pow_add 2 16 _).symm
  have harg_real : (20000 : ℝ) * ((m : ℝ) + 1) ≤ (2 : ℝ) ^ (16 + 2 * Nat.clog 2 n) := by
    exact_mod_cast harg_nat
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog_le : Real.log (20000 * ((m : ℝ) + 1)) ≤ (16 : ℝ) + 2 * (Nat.clog 2 n : ℝ) := by
    calc Real.log (20000 * ((m : ℝ) + 1))
        ≤ Real.log ((2 : ℝ) ^ (16 + 2 * Nat.clog 2 n)) := Real.log_le_log (by positivity) harg_real
      _ = ((16 + 2 * Nat.clog 2 n : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
      _ ≤ ((16 + 2 * Nat.clog 2 n : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg _)
      _ = 16 + 2 * (Nat.clog 2 n : ℝ) := by push_cast; ring
  have hcl_sq : (Nat.clog 2 n : ℝ) ≤ ((Nat.sqrt (Nat.clog 2 n) : ℝ) + 1) ^ 2 := by
    have hle : Nat.clog 2 n ≤ (Nat.sqrt (Nat.clog 2 n) + 1) ^ 2 := by
      rw [sq]; exact le_of_lt (Nat.lt_succ_sqrt (Nat.clog 2 n))
    exact_mod_cast hle
  have hsq1 : Real.sqrt (2 * Real.log (20000 * ((m : ℝ) + 1))) ≤
      8 + 2 * (Nat.sqrt (Nat.clog 2 n) : ℝ) := by
    have hs_nn : (0 : ℝ) ≤ (Nat.sqrt (Nat.clog 2 n) : ℝ) := Nat.cast_nonneg _
    have hle : 2 * Real.log (20000 * ((m : ℝ) + 1)) ≤
        (8 + 2 * (Nat.sqrt (Nat.clog 2 n) : ℝ)) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by linarith))
  have hsq2 : 2 * Real.sqrt (10240 / 9 : ℝ) ≤ 68 := by
    have h1 : Real.sqrt (10240 / 9 : ℝ) ≤ 34 :=
      (Real.sqrt_le_sqrt (by norm_num : (10240 / 9 : ℝ) ≤ 34 ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))
    linarith
  unfold dualSignEdgeFactor
  linarith

private theorem master_targetGamma_le_two_invDeg (u : UnifiedVertexCutData) (hu : u.Valid)
    (hn4 : 4 ≤ u.n) {Γ : SimpleGraph (Fin u.n)} (hbi : IsBidirectedOf u.toDigraph Γ) :
    let d := u.toInvDegCutData
    let hd := UnifiedVertexCutData.toInvDegCutData_valid hu
    let π := unifProbMeasure u.n (by have := hu.n_ge_two; omega)
    d.targetGamma hd ≤
      2 * gammaKappa u.toDigraph π
        (vertexCostCapacities u.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
          (fun _ => by positivity)) (5 / 3) := by
  intro d hd π
  rw [stInvDeg_targetGamma_eq_vertexCost u hu]
  exact stGammaKappa_vertexCost_le_mul u.toDigraph π
    (stInvDeg_cV_pos u hu) (fun _ => by positivity) (by norm_num : (0 : ℝ) < 2)
    (stInvDeg_cV_bounds u hu hbi).2.1 (stExists_balanced_five_thirds hn4 π fun _ => rfl)

/-- Acceptance-level exact 3D mixed ball–sphere bound from Branch 2 (`acceptsDegreeSignDual`):
plugs `MixedSphere3Exact.mixedBallSphere3_unconditional_gamma_exact_le` directly into the
degree-2/3 branch, achieving **EXACT `O(D^{1/3} · n^{1/3} · √(log(8 D / n)))`** with ZERO `L`,
ZERO ply, ZERO `√(log m)`, and ZERO `n · δEff`! -/
theorem master_dsUnified_mixedBallSphere3_exact (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDegreeSignDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hdeg : ∀ v : Fin x.1.n, x.1.degOut v = deg Γ v)
    (hmix : IsMixedBallSphereGraph 3 Γ) :
    let S : Finset (Fin x.1.n) := Output.cutSet y
    let D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
    min ((x.1.toDigraph.outBoundary S).card : ℝ)
        ((x.1.toDigraph.outBoundary Sᶜ).card : ℝ) ≤
      (3072 * Real.sqrt (48 * mixedSphere3ExactConst + 17)) *
        D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
        Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
  dsimp only
  set S : Finset (Fin x.1.n) := Output.cutSet y
  set D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
  obtain ⟨_, _, _, _, ⟨y3, hy3_acc, hy3_le⟩⟩ := hacc
  set xC := x.toDegTwoThirdsCutInput
  have hpi := UnifiedVertexCutData.toDegTwoThirdsCutData_toMeasure x.2
  have hn0 : 0 < x.1.n := by omega
  have hK3 : 3 ≤ x.1.K := x.1.K_ge_three
  have hK_eq : (uOfCutData xC.1).K = x.1.K := by
    change max 3 (max 3 ((x.1.n * x.1.K) / x.1.n)) = x.1.K
    rw [Nat.mul_div_cancel_left _ hn0, max_eq_right hK3, max_eq_right hK3]
  have hU_eq : (uOfCutData xC.1).toDegTwoThirdsCutData.U = xC.1.U := by
    change x.1.n * (uOfCutData xC.1).K = x.1.n * x.1.K; rw [hK_eq]
  have hcV_eq : ∀ v : Fin x.1.n,
      (uOfCutData xC.1).toDegTwoThirdsCutData.cVNum v = xC.1.cVNum v := fun v => by
    change 2 * (uOfCutData xC.1).K * UnifiedVertexCutData.degTwoThirdsQ x.1.n (x.1.degOut v) =
      2 * x.1.K * UnifiedVertexCutData.degTwoThirdsQ x.1.n (x.1.degOut v)
    rw [hK_eq]
  have huC_val : (uOfCutData xC.1).Valid :=
    { n_ge_two := xC.2.n_ge_two
      U_pos := by dsimp only [uOfCutData]; omega
      delta_pos := by dsimp only [uOfCutData]; omega
      delta_le := by dsimp only [uOfCutData]; omega }
  have hcap_eq : (uOfCutData xC.1).toDegTwoThirdsCutData.toCapacities
      (UnifiedVertexCutData.toDegTwoThirdsCutData_valid huC_val) =
      xC.1.toCapacities xC.2 := by
    have hV : ((uOfCutData xC.1).toDegTwoThirdsCutData.toCapacities
        (UnifiedVertexCutData.toDegTwoThirdsCutData_valid huC_val)).cV =
        (xC.1.toCapacities xC.2).cV := funext fun v => by
      simp only [DirectedCutData.toCapacities, DirectedSpectralData.toCapacities,
        DirectedCutData.toSpectralData, hcV_eq v, hU_eq]
    have hE : ((uOfCutData xC.1).toDegTwoThirdsCutData.toCapacities
        (UnifiedVertexCutData.toDegTwoThirdsCutData_valid huC_val)).cE =
        (xC.1.toCapacities xC.2).cE := funext fun _ => rfl
    cases h1 : (uOfCutData xC.1).toDegTwoThirdsCutData.toCapacities
      (UnifiedVertexCutData.toDegTwoThirdsCutData_valid huC_val)
    cases h2 : xC.1.toCapacities xC.2
    rw [h1, h2] at hV hE; simp only at hV hE; subst hV; subst hE; rfl
  obtain ⟨ℓ, hℓ_nn, hℓ_E, hℓ_bd⟩ := (hy3_acc.2.2.2 Γ hbi hpi).2 hcap_eq.symm
  have hdeg_lt : ∀ v : Fin x.1.n, x.1.degOut v + 1 ≤ x.1.n := fun v => by
    rw [hdeg v]; exact master_simpleGraph_deg_add_one_le Γ v
  have hcV_lo : ∀ v : Fin x.1.n,
      ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) ≤ (xC.1.cVNum v : ℝ) / (xC.1.U : ℝ) := fun v => by
    have h := (UnifiedVertexCutData.toDegTwoThirdsCutData_cV_approx x.2 v (hdeg_lt v)).1
    rw [hdeg v] at h
    exact le_trans (le_of_eq (by congr 1; push_cast; ring)) h
  have hcV_hi : ∀ v : Fin x.1.n,
      (xC.1.cVNum v : ℝ) / (xC.1.U : ℝ) ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) := fun v => by
    have h := (UnifiedVertexCutData.toDegTwoThirdsCutData_cV_approx x.2 v (hdeg_lt v)).2
    rw [hdeg v] at h
    exact le_trans h (le_of_eq (by congr 2; push_cast; ring))
  have hcV_pos : ∀ v : Fin x.1.n, 0 < xC.1.cVNum v := fun v => by
    change 0 < 2 * x.1.K * UnifiedVertexCutData.degTwoThirdsQ x.1.n (x.1.degOut v)
    have hq := (UnifiedVertexCutData.degTwoThirdsQ_bounds x.2.n_ge_two (x.1.degOut v)).1
    exact Nat.mul_pos (by omega) (by omega)
  have hcap_vc : xC.1.toCapacities xC.2 =
      vertexCostCapacities xC.1.toDigraph (fun v => (xC.1.cVNum v : ℝ) / (xC.1.U : ℝ))
        (fun v => div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast xC.2.U_pos)) := by
    have hV : (xC.1.toCapacities xC.2).cV =
        (vertexCostCapacities xC.1.toDigraph (fun v => (xC.1.cVNum v : ℝ) / (xC.1.U : ℝ))
          (fun v => div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast xC.2.U_pos))).cV := by
      funext v
      unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
        DirectedCutData.toSpectralData vertexCostCapacities
      dsimp only
      rw [if_neg (Nat.ne_of_gt (hcV_pos v))]
    have hE : (xC.1.toCapacities xC.2).cE =
        (vertexCostCapacities xC.1.toDigraph (fun v => (xC.1.cVNum v : ℝ) / (xC.1.U : ℝ))
          (fun v => div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast xC.2.U_pos))).cE := by
      funext e
      unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
        DirectedCutData.toSpectralData vertexCostCapacities
      dsimp only
      have hcE : xC.1.cENum e = 0 := rfl
      rw [if_pos hcE]
    cases h1 : xC.1.toCapacities xC.2
    cases h2 : vertexCostCapacities xC.1.toDigraph (fun v => (xC.1.cVNum v : ℝ) / (xC.1.U : ℝ))
      (fun v => div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast xC.2.U_pos))
    rw [h1, h2] at hV hE; simp only at hV hE; subst hV; subst hE; rfl
  have hgam_le : xC.1.targetGamma xC.2 ≤
      2 * mixedSphere3ExactConst * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) := by
    have htg : xC.1.targetGamma xC.2 =
        gammaKappa xC.1.toDigraph (xC.1.toMeasure xC.2) (xC.1.toCapacities xC.2) (5 / 3) := by
      unfold DirectedCutData.targetGamma
      change (if (5 : ℕ) = 0 then _ else _) = _
      simp only [Nat.reduceEqDiff, ↓reduceIte]; congr 1
    rw [htg, hcap_vc]
    have hmul := stGammaKappa_vertexCost_le_mul xC.1.toDigraph (xC.1.toMeasure xC.2)
      (fun v => div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast xC.2.U_pos))
      (fun v => Real.rpow_pos_of_pos (by positivity) (-((2 : ℝ) / 3)))
      (by norm_num : (0 : ℝ) < 2) hcV_hi (stExists_balanced_five_thirds hn4 _ hpi)
    have hmix_gam := mixedBallSphere3_unconditional_gamma_exact_le hn4 hbi hmix hpi
    dsimp only at hmix_gam
    have hcap2 :
        vertexCostCapacities xC.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)))
          (fun v => Real.rpow_pos_of_pos (by positivity) _) =
        vertexCostCapacities xC.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / 3))
          (fun v => Real.rpow_pos_of_pos (by positivity) _) := by
      simp only [vertexCostCapacities]; congr 1; funext v; congr 2; ring
    rw [hcap2] at hmul
    have hmix_gam' :
        gammaKappa xC.1.toDigraph (xC.1.toMeasure xC.2)
          (vertexCostCapacities xC.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / 3))
            (fun v => Real.rpow_pos_of_pos (by positivity) _)) (5 / 3) ≤
          mixedSphere3ExactConst * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) := hmix_gam
    linarith [hmul, hmix_gam']
  have hE_le : ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) * (ℓ v) ^ 2 ≤
      (48 * mixedSphere3ExactConst + 17) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) * (ℓ v) ^ 2 ≤
        ∑ v : Fin x.1.n, ((xC.1.cVNum v : ℝ) / (xC.1.U : ℝ)) * (ℓ v) ^ 2 :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hcV_lo v) (sq_nonneg _)
    have h2 : ∑ v : Fin x.1.n, ((xC.1.cVNum v : ℝ) / (xC.1.U : ℝ)) * (ℓ v) ^ 2 =
        ∑ v : Fin x.1.n, (((uOfCutData xC.1).toDegTwoThirdsCutData.cVNum v : ℝ) /
          ((uOfCutData xC.1).toDegTwoThirdsCutData.U : ℝ)) * (ℓ v) ^ 2 :=
      Finset.sum_congr rfl fun v _ => by rw [hcV_eq v, hU_eq]
    have hℓ_E' : ∑ v : Fin x.1.n, (((uOfCutData xC.1).toDegTwoThirdsCutData.cVNum v : ℝ) /
        ((uOfCutData xC.1).toDegTwoThirdsCutData.U : ℝ)) * (ℓ v) ^ 2 ≤
        24 * xC.1.targetGamma xC.2 + 17 * xC.1.δ := hℓ_E
    have hdel_le1 : xC.1.δ ≤ 1 := by
      rw [(master_deltaEff_le_one x).2.2.2.2]; exact (master_deltaEff_le_one x).2.1
    have hn_ge1 : (1 : ℝ) ≤ (x.1.n : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ x.1.n)) (by norm_num)
    linarith [h1, h2, hℓ_E', hgam_le, hdel_le1, hn_ge1]
  have hjensen := degreeSepPotential_le_degWeighted_jensen (by omega : 1 ≤ x.1.n) Γ hℓ_nn
    (p := 2 / 3) (by norm_num) le_rfl
  dsimp only at hjensen
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ => by positivity
  have hmc_nn : 0 ≤ 48 * mixedSphere3ExactConst + 17 := by
    linarith [mixedSphere3ExactConst_pos]
  have hsqrtE : Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) * (ℓ v) ^ 2) ≤
      Real.sqrt (48 * mixedSphere3ExactConst + 17) * (x.1.n : ℝ) ^ ((1 : ℝ) / 6) := by
    calc Real.sqrt _
        ≤ Real.sqrt ((48 * mixedSphere3ExactConst + 17) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3)) :=
          Real.sqrt_le_sqrt hE_le
      _ = Real.sqrt (48 * mixedSphere3ExactConst + 17) * (x.1.n : ℝ) ^ ((1 : ℝ) / 6) := by
          rw [Real.sqrt_mul hmc_nn]; congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn_pos)]
          congr 1; norm_num
  have hcast := master_cast_min_le hy3_le
  have hfac_nn : 0 ≤ D ^ (((2 : ℝ) / 3) / 2) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / 3) / 2) *
      Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hD_nn _) (Real.rpow_nonneg (le_of_lt hn_pos) _))
      (Real.sqrt_nonneg _)
  have hpot_le : degreeSepPotential Γ ℓ ≤
      Real.sqrt (48 * mixedSphere3ExactConst + 17) *
        D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
        Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_right hsqrtE hfac_nn
    have hpow_n : (x.1.n : ℝ) ^ ((1 : ℝ) / 6) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / 3) / 2) =
        (x.1.n : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    have hpow_D : ((2 : ℝ) / 3) / 2 = (1 : ℝ) / 3 := by norm_num
    have hrew : (Real.sqrt (48 * mixedSphere3ExactConst + 17) * (x.1.n : ℝ) ^ ((1 : ℝ) / 6)) *
        (D ^ (((2 : ℝ) / 3) / 2) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / 3) / 2) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) =
        Real.sqrt (48 * mixedSphere3ExactConst + 17) *
          D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
      rw [hpow_D]
      calc _ = Real.sqrt (48 * mixedSphere3ExactConst + 17) * D ^ ((1 : ℝ) / 3) *
            ((x.1.n : ℝ) ^ ((1 : ℝ) / 6) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / 3) / 2)) *
            Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by ring
        _ = _ := by rw [hpow_n]
    have h1 : Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) * (ℓ v) ^ 2) *
        D ^ (((2 : ℝ) / 3) / 2) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / 3) / 2) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) =
        Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) * (ℓ v) ^ 2) *
          (D ^ (((2 : ℝ) / 3) / 2) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / 3) / 2) *
            Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) := by ring
    linarith [hjensen, hmul, hrew, h1]
  have hℓ_bd' : min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)ᶜ).card : ℝ) ≤
      3072 * degreeSepPotential Γ ℓ := hℓ_bd
  have hmul3072 := mul_le_mul_of_nonneg_left hpot_le (by norm_num : (0 : ℝ) ≤ 3072)
  linarith [hcast, hℓ_bd', hmul3072]

/-- Acceptance-level `FarSetsCutAccepts` bound for arbitrary `H`-induced-minor-free graphs with
`h, |E(H)| ≤ max 4 ((Nat.clog 2 n)^2)`. -/
private theorem master_farSets_inducedMinorFree (x : UnifiedVertexCutInput) (y4 : Output)
    (hacc4 : FarSetsCutAccepts x y4)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (hfree : IsInducedMinorFree H Γ)
    (hh : h ≤ max 4 ((Nat.clog 2 x.1.n) ^ 2))
    (he : H.edgeFinset.card ≤ max 4 ((Nat.clog 2 x.1.n) ^ 2)) :
    y4.2.2.1.length = x.1.n ∧
    3 * x.1.n ≤ 838860800 *
      min (Output.cutSet (n := x.1.n) y4).card (Output.cutSet (n := x.1.n) y4)ᶜ.card ∧
    ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y4)).card : ℝ) ≤
      (6 : ℝ) * 10 ^ 14 *
        Real.sqrt ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) *
        (Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))) ^ 2 *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) + (x.1.n : ℝ) * x.1.δEff := by
  obtain ⟨hlen, hcl1, _⟩ := hacc4 Γ hbi
  obtain ⟨hbal, hcut1, _⟩ := hcl1 H hfree hh he
  have hbal' : 3 * x.1.n ≤ 838860800 *
      min (Output.cutSet (n := x.1.n) y4).card (Output.cutSet (n := x.1.n) y4)ᶜ.card := by omega
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  have hlog1 := master_log4M_gt_one H
  set logM := Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
  set M_edge := (h : ℝ) + (H.edgeFinset.card : ℝ) + 1
  have hM1 : (1 : ℝ) ≤ M_edge := by
    dsimp only [M_edge]
    have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    have he0 : (0 : ℝ) ≤ (H.edgeFinset.card : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨hlen, hbal', ?_⟩
  by_cases hn4 : 4 ≤ x.1.n
  · have hgam : x.1.toInvDegCutData.targetGamma
        (UnifiedVertexCutData.toInvDegCutData_valid x.2) ≤
        (620000 * logM * Real.sqrt M_edge) ^ 2 := by
      rw [stInvDeg_targetGamma_eq_vertexCost x.1 x.2]
      have h1 := inducedMinorFree_gamma_balanced_le hbi hfree
        (unifProbMeasure x.1.n (by omega)) (stUnif_le_quarter hn4)
        (stInvDeg_cV_pos x.1 x.2) (by norm_num : (0 : ℝ) < 2)
        (stInvDeg_cV_bounds x.1 x.2 hbi).2.2
      have h2 : 80000 * (1536 * logM) ^ 2 * M_edge * 2 ≤
          (620000 * logM * Real.sqrt M_edge) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        have : 0 ≤ logM ^ 2 * M_edge := by positivity
        nlinarith
      exact h1.trans h2
    have hγ_ub_ge1 : (1 : ℝ) ≤ (620000 * logM * Real.sqrt M_edge) ^ 2 := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt M_edge := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
      have : (1 : ℝ) ≤ 620000 * logM * Real.sqrt M_edge := by nlinarith
      nlinarith
    have hlin := master_linearize_outBnd x.1.toDigraph (Output.cutSet (n := x.1.n) y4)
      (by omega) (by positivity) hγ_ub_ge1 hgam (master_deltaEff_le_one x).1 hcut1
    rw [Real.sqrt_sq (by positivity)] at hlin
    have hcoef : 5 * (180000000 * logM) * (620000 * logM * Real.sqrt M_edge) ≤
        (6 : ℝ) * 10 ^ 14 * Real.sqrt M_edge * logM ^ 2 := by
      have hnum : (5 : ℝ) * 180000000 * 620000 ≤ (6 : ℝ) * 10 ^ 14 := by norm_num
      have hnn : 0 ≤ Real.sqrt M_edge * logM ^ 2 := by positivity
      calc 5 * (180000000 * logM) * (620000 * logM * Real.sqrt M_edge)
          = ((5 : ℝ) * 180000000 * 620000) * (Real.sqrt M_edge * logM ^ 2) := by ring
        _ ≤ ((6 : ℝ) * 10 ^ 14) * (Real.sqrt M_edge * logM ^ 2) :=
            mul_le_mul_of_nonneg_right hnum hnn
        _ = (6 : ℝ) * 10 ^ 14 * Real.sqrt M_edge * logM ^ 2 := by ring
    have hmul := mul_le_mul_of_nonneg_right hcoef
      (Real.sqrt_nonneg (2 * (x.1.m : ℝ) + (x.1.n : ℝ)))
    linarith
  · have hcard : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y4)).card : ℝ) ≤ 3 := by
      have : (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y4)).card ≤ x.1.n :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin x.1.n)
      exact_mod_cast (by omega : (x.1.toDigraph.outBoundary _).card ≤ 3)
    have hsqM : (1 : ℝ) ≤ Real.sqrt M_edge := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
    have hsqN : (1 : ℝ) ≤ Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by
        have h2 : (2 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast hn2
        have hm0 : (0 : ℝ) ≤ (x.1.m : ℝ) := Nat.cast_nonneg _
        linarith)
    have hprod : (1 : ℝ) ≤
        Real.sqrt M_edge * logM ^ 2 * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt M_edge * logM ^ 2 := by nlinarith
      nlinarith
    have hnd : 0 ≤ (x.1.n : ℝ) * x.1.δEff :=
      mul_nonneg (Nat.cast_nonneg _) (master_deltaEff_le_one x).1
    have h3 : (3 : ℝ) ≤ (6 : ℝ) * 10 ^ 14 * (Real.sqrt M_edge * logM ^ 2 *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ))) :=
      (by norm_num : (3 : ℝ) ≤ (6 : ℝ) * 10 ^ 14).trans
        (le_mul_of_one_le_right (by positivity) hprod)
    linarith

/-- Acceptance-level UNCONDITIONAL 2D mixed disk–circle bound from Branch 4 (`FarSetsCutAccepts`)
via `mixedBallSphere2_isK5SubdivInducedMinorFree`:
ZERO nesting height `L`, ZERO ply, ZERO `HasWeakDiamSeparatingDecomp`, ZERO `√(log m)`,
ZERO `Γ.Connected`, ZERO `4 ≤ n`! -/
theorem master_accepts_2D_mixedDiskCircle (x : UnifiedVertexCutInput) (y : Output)
    (hacc : MasterCutAccepts x y)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hmix : IsMixedBallSphereGraph 2 Γ) :
    let S : Finset (Fin x.1.n) := Output.cutSet y
    min ((x.1.toDigraph.outBoundary S).card : ℝ)
        ((x.1.toDigraph.outBoundary Sᶜ).card : ℝ) ≤
      (2 : ℝ) * 10 ^ 17 * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        (x.1.n : ℝ) * x.1.δEff := by
  classical
  dsimp only
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  have hnd_nn : 0 ≤ (x.1.n : ℝ) * x.1.δEff :=
    mul_nonneg (Nat.cast_nonneg _) (master_deltaEff_le_one x).1
  by_cases hn17 : 17 ≤ x.1.n
  · have hclog5 : 5 ≤ Nat.clog 2 x.1.n := by
      by_contra hlt; push Not at hlt
      have h1 : x.1.n ≤ 2 ^ Nat.clog 2 x.1.n := Nat.le_pow_clog (by decide) x.1.n
      have h2 : 2 ^ Nat.clog 2 x.1.n ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hcap25 : 25 ≤ max 4 ((Nat.clog 2 x.1.n) ^ 2) :=
      le_trans (by nlinarith : 25 ≤ (Nat.clog 2 x.1.n) ^ 2) (le_max_right _ _)
    have hfree5 : IsInducedMinorFree (subdiv1Clique 5) Γ :=
      mixedBallSphere2_isK5SubdivInducedMinorFree hmix
    have hcard5 : subdiv1Card 5 = 15 := subdiv1Card_five
    have hedge5 : (subdiv1Clique 5).edgeFinset.card = 20 := subdiv1Clique_five_edges
    refine master_branch4_le hacc fun y4 hy4 => ?_
    obtain ⟨hl, hbal, hcut⟩ := master_farSets_inducedMinorFree x y4 hy4 hbi (subdiv1Clique 5)
      hfree5 (by omega) (by omega)
    refine ⟨hl, hbal, hcut.trans ?_⟩
    rw [hedge5, hcard5]
    have hsq36 : Real.sqrt ((15 : ℝ) + (20 : ℝ) + 1) = 6 := by
      have : (15 : ℝ) + (20 : ℝ) + 1 = 6 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    have hmax : (4 : ℝ) * max (15 : ℝ) (max (20 : ℝ) 2) = 80 := by norm_num
    have hlog80_le : Real.log 80 ≤ 7 := by
      have h1 : Real.log (80 : ℝ) ≤ Real.log ((2 : ℝ) ^ (7 : ℕ)) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h1; push_cast at h1
      linarith [Real.log_two_lt_d9]
    have hlog80_nn : 0 ≤ Real.log 80 := Real.log_nonneg (by norm_num)
    have hsq_nn : 0 ≤ Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := Real.sqrt_nonneg _
    push_cast
    rw [hsq36, hmax]
    have hcoef : (6 : ℝ) * 10 ^ 14 * 6 * (Real.log 80) ^ 2 ≤ (2 : ℝ) * 10 ^ 17 := by
      have : (Real.log 80) ^ 2 ≤ 49 := by nlinarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hsq_nn
    linarith
  · have hcard : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ) ≤ 16 := by
      have : (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card ≤ x.1.n :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin x.1.n)
      exact_mod_cast (by omega : (x.1.toDigraph.outBoundary _).card ≤ 16)
    have hsqN : (1 : ℝ) ≤ Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by
        have h2 : (2 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast hn2
        have hm0 : (0 : ℝ) ≤ (x.1.m : ℝ) := Nat.cast_nonneg _
        linarith)
    have hmin_le : min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤ 16 :=
      (min_le_left _ _).trans hcard
    nlinarith

/-- Universal constant for the single unified all-dimension (`∀ d ≥ 2`) mixed ball–sphere,
ball-graph, and hollow-sphere separator theorems of `tMasterUnifiedVertexCut`. -/
noncomputable def masterMixConst : ℝ :=
  max ((4 : ℝ) * 10 ^ 17)
    (max (3072 * Real.sqrt (48 * mixedSphere3ExactConst + 17)) (4096 * cutExpansionConst))

/-- Universal `n · δEff` constant for the single unified all-dimension (`∀ d ≥ 2`) theorems. -/
noncomputable def masterMixDeltaConst : ℝ := max 1 cutExpansionConst

/-- **Acceptance-Level Unified `∀ d ≥ 2` Mixed Ball–Sphere Bound** from `MasterCutAccepts`:
combines Branch 4 (`d = 2` via `MixedSphere2K5Free`), Branch 2 (`d = 3` via `MixedSphere3Exact`),
and Branch 1 (`4 ≤ d` via `unified_accepts_mixedBallSphere_unconditional_d4`) into ONE single
dimension-uniform bound `O(D^{1/d} · n^{1 - 2/d} · √(log(8 D / n)) + n · δEff)` with ZERO `L`,
ZERO ply, ZERO `d`-dependence, and ZERO `√(log m)`! -/
theorem master_accepts_allDim_mixedBallSphere (x : UnifiedVertexCutInput) (y : Output)
    (hacc : MasterCutAccepts x y) (hn4 : 4 ≤ x.1.n) {d : ℕ} (hd2 : 2 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hdeg : ∀ v : Fin x.1.n, x.1.degOut v = deg Γ v)
    (hmix : IsMixedBallSphereGraph d Γ) :
    let S : Finset (Fin x.1.n) := Output.cutSet y
    let D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
    min ((x.1.toDigraph.outBoundary S).card : ℝ)
        ((x.1.toDigraph.outBoundary Sᶜ).card : ℝ) ≤
      masterMixConst * D ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) *
        Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) +
      masterMixDeltaConst * (x.1.n : ℝ) * x.1.δEff := by
  dsimp only
  set S : Finset (Fin x.1.n) := Output.cutSet y
  set D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hD_ge_n : (x.1.n : ℝ) ≤ D := by
    calc (x.1.n : ℝ) = ∑ _v : Fin x.1.n, (1 : ℝ) := by simp
      _ ≤ ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) :=
          Finset.sum_le_sum fun v _ => by linarith [Nat.cast_nonneg (α := ℝ) (deg Γ v)]
  have hD_pos : 0 < D := lt_of_lt_of_le hn_pos hD_ge_n
  have hlog8_gt2 : (2 : ℝ) < Real.log 8 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (8 * D / (x.1.n : ℝ)) := by
    have h8 : (8 : ℝ) ≤ 8 * D / (x.1.n : ℝ) := by rw [le_div_iff₀ hn_pos]; linarith
    linarith [hlog8_gt2, Real.log_le_log (by norm_num : (0 : ℝ) < 8) h8]
  have hsqrt_log_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog_ge1
  have hnd_nn : 0 ≤ (x.1.n : ℝ) * x.1.δEff :=
    mul_nonneg (le_of_lt hn_pos) (master_deltaEff_le_one x).1
  have hΔ_ge1 : (1 : ℝ) ≤ masterMixDeltaConst := le_max_left _ _
  have hΔ_geC : cutExpansionConst ≤ masterMixDeltaConst := le_max_right _ _
  have hterm_nn : 0 ≤ D ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) *
      Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hD_pos) _)
      (Real.rpow_nonneg (le_of_lt hn_pos) _)) (Real.sqrt_nonneg _)
  by_cases hd_eq2 : d = 2
  · subst hd_eq2
    have h2d := master_accepts_2D_mixedDiskCircle x y hacc hbi hmix
    have hm_eq : (x.1.m : ℝ) = ∑ v : Fin x.1.n, (deg Γ v : ℝ) := by
      have h1 : x.1.m = ∑ v : Fin x.1.n, deg Γ v := by
        rw [← master_sum_degOut_eq_m x.1]; exact Finset.sum_congr rfl fun v _ => hdeg v
      exact_mod_cast h1
    have h2mn_le : 2 * (x.1.m : ℝ) + (x.1.n : ℝ) ≤ 2 * D := by
      rw [hm_eq]; dsimp only [D]
      have hsum : ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) =
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) + (x.1.n : ℝ) := by
        rw [Finset.sum_add_distrib]; simp
      linarith
    have hsq_2mn : Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) ≤ 2 * Real.sqrt D := by
      calc Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ))
          ≤ Real.sqrt (4 * D) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt D := by
            rw [show (4 : ℝ) * D = 2 ^ 2 * D by ring, Real.sqrt_mul (by norm_num),
              Real.sqrt_sq (by norm_num)]
    have hpow2 : D ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / ((2 : ℕ) : ℝ)) =
        Real.sqrt D := by
      rw [show (1 : ℝ) - (2 : ℝ) / ((2 : ℕ) : ℝ) = 0 by norm_num, Real.rpow_zero, mul_one,
        show (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hC2 : (4 : ℝ) * 10 ^ 17 ≤ masterMixConst := le_max_left _ _
    have hmain : (2 : ℝ) * 10 ^ 17 * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) ≤
        masterMixConst * D ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) *
          (x.1.n : ℝ) ^ (1 - (2 : ℝ) / ((2 : ℕ) : ℝ)) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
      rw [mul_assoc masterMixConst, hpow2]
      have h1 : (2 : ℝ) * 10 ^ 17 * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) ≤
          (4 : ℝ) * 10 ^ 17 * Real.sqrt D := by linarith
      have h2 : (4 : ℝ) * 10 ^ 17 * Real.sqrt D ≤
          (4 : ℝ) * 10 ^ 17 * Real.sqrt D * Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) :=
        le_mul_of_one_le_right (by positivity) hsqrt_log_ge1
      have h3 : (4 : ℝ) * 10 ^ 17 * Real.sqrt D * Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) ≤
          masterMixConst * (Real.sqrt D * Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hC2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      nlinarith
    have hdel : (x.1.n : ℝ) * x.1.δEff ≤ masterMixDeltaConst * (x.1.n : ℝ) * x.1.δEff := by
      rw [mul_assoc]; exact le_mul_of_one_le_left hnd_nn hΔ_ge1
    linarith
  · by_cases hd_eq3 : d = 3
    · subst hd_eq3
      have h3d : min ((x.1.toDigraph.outBoundary S).card : ℝ)
            ((x.1.toDigraph.outBoundary Sᶜ).card : ℝ) ≤
          (3072 * Real.sqrt (48 * mixedSphere3ExactConst + 17)) *
            D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
            Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) :=
        master_branch2_le hacc fun y2 hy2 =>
          master_dsUnified_mixedBallSphere3_exact x y2 hy2 hn4 hbi hdeg hmix
      have hC3 : 3072 * Real.sqrt (48 * mixedSphere3ExactConst + 17) ≤ masterMixConst :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hexp3 : (1 : ℝ) - (2 : ℝ) / ((3 : ℕ) : ℝ) = (1 : ℝ) / 3 := by norm_num
      have hexp3' : (1 : ℝ) / ((3 : ℕ) : ℝ) = (1 : ℝ) / 3 := by norm_num
      rw [hexp3, hexp3']
      have hdel_nn : 0 ≤ masterMixDeltaConst * (x.1.n : ℝ) * x.1.δEff := by
        rw [mul_assoc]; exact mul_nonneg (le_trans zero_le_one hΔ_ge1) hnd_nn
      have hterm_nn3 : 0 ≤ D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
        simpa only [hexp3, hexp3'] using hterm_nn
      have hmul := mul_le_mul_of_nonneg_right hC3 hterm_nn3
      have hrew3 : (3072 * Real.sqrt (48 * mixedSphere3ExactConst + 17)) *
          (D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
            Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) =
          (3072 * Real.sqrt (48 * mixedSphere3ExactConst + 17)) *
            D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
            Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by ring
      have hrewM : masterMixConst * (D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
            Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) =
          masterMixConst * D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
            Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by ring
      linarith
    · have hd4 : 4 ≤ d := by omega
      set m_undir : ℝ := (∑ v : Fin x.1.n, (deg Γ v : ℝ)) / 2
      have hm_nn : 0 ≤ m_undir :=
        div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by norm_num)
      have hedge : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir := by
        dsimp only [m_undir]; linarith
      have h4d := master_branch1_le hacc fun y1 hy1 =>
        unified_accepts_mixedBallSphere_unconditional_d4 x y1 hy1 hn4 hd4 hbi hmix hm_nn hedge
      have hD_eq : 2 * m_undir + (x.1.n : ℝ) = D := by
        dsimp only [m_undir, D]
        rw [Finset.sum_add_distrib]; simp; ring
      have hlog_le : 2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ)) ≤
          Real.log (8 * D / (x.1.n : ℝ)) := by
        have harg : 1 + 2 * m_undir / (x.1.n : ℝ) = D / (x.1.n : ℝ) := by
          rw [← hD_eq]; field_simp [ne_of_gt hn_pos]; ring
        rw [harg, mul_div_assoc, Real.log_mul (by norm_num) (ne_of_gt (div_pos hD_pos hn_pos))]
        linarith
      have hpow_eq : ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) *
          (x.1.n : ℝ) = D ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) := by
        rw [hD_eq, Real.div_rpow (le_of_lt hD_pos) (sq_nonneg _),
          ← Real.rpow_natCast (x.1.n : ℝ) 2, ← Real.rpow_mul (le_of_lt hn_pos)]
        have he : ((2 : ℕ) : ℝ) * ((1 : ℝ) / d) = (2 : ℝ) / d := by push_cast; ring
        rw [he, Real.rpow_sub hn_pos, Real.rpow_one]
        have hne : (x.1.n : ℝ) ^ ((2 : ℝ) / d) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
        field_simp [hne]
      have hC4 : 4096 * cutExpansionConst ≤ masterMixConst :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hC4_nn : 0 ≤ 4096 * cutExpansionConst := by
        unfold cutExpansionConst; positivity
      have hmain : 4096 * cutExpansionConst *
          Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
          ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ≤
          masterMixConst * D ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) *
            Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
        have h1 : 4096 * cutExpansionConst *
            Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
            ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) =
            (4096 * cutExpansionConst) *
              (((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) * (x.1.n : ℝ)) *
              Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) := by ring
        rw [h1, hpow_eq]
        have h2 : (4096 * cutExpansionConst) *
            (D ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d)) *
            Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) ≤
            (4096 * cutExpansionConst) *
              (D ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d)) *
              Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_le)
            (mul_nonneg hC4_nn (mul_nonneg (Real.rpow_nonneg (le_of_lt hD_pos) _)
              (Real.rpow_nonneg (le_of_lt hn_pos) _)))
        have h3 := mul_le_mul_of_nonneg_right hC4 hterm_nn
        linarith
      have hdel : cutExpansionConst * (x.1.n : ℝ) * x.1.δEff ≤
          masterMixDeltaConst * (x.1.n : ℝ) * x.1.δEff := by
        rw [mul_assoc cutExpansionConst, mul_assoc masterMixDeltaConst]
        exact mul_le_mul_of_nonneg_right hΔ_geC hnd_nn
      linarith

/-! ### 3.2 Headline Geometric Corollaries of `tMasterUnifiedVertexCut` -/

/-- **Headline Corollary 1 (2D Mixed Disk–Circle Graphs — UNCONDITIONAL `O(√(2m + n) + n δ)`!):**
ZERO nesting height `L`, ZERO ply, ZERO `HasWeakDiamSeparatingDecomp`, ZERO `√(log m)`,
ZERO `Γ.Connected`, ZERO `4 ≤ n`! -/
theorem tMasterUnifiedVertexCut_2D_mixedDiskCircle (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          IsMixedBallSphereGraph 2 Γ →
          let B := (2 : ℝ) * 10 ^ 17 * Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
            (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut a).mono fun x y hacc => ?_
  dsimp only; intro Γ hbi hmix
  have hbnd := master_accepts_2D_mixedDiskCircle x y hacc hbi hmix
  exact ⟨hacc.1, hacc.2.1, hbnd,
    master_minOutBoundary_to_componentSep x.2.n_ge_two hbi _ hacc.2.1 hbnd⟩

/-- **Headline Corollary 2 (2D Disk Graphs — UNCONDITIONAL `O(√(2m + n) + n δ)`!):**
ZERO ply, ZERO `HasWeakDiamSeparatingDecomp`, ZERO `√(log m)`, ZERO `Γ.Connected`! -/
theorem tMasterUnifiedVertexCut_2D_diskGraph (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          IsBallGraph 2 Γ →
          let B := (2 : ℝ) * 10 ^ 17 * Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
            (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a :=
  (tMasterUnifiedVertexCut_2D_mixedDiskCircle a).mono fun _ _ hacc Γ hbi hball =>
    hacc Γ hbi hball.isMixedBallSphereGraph

/-- **Headline Corollary 3 (2D Hollow-Circle Graphs — UNCONDITIONAL `O(√(2m + n) + n δ)`!):**
ZERO nesting height `L`, ZERO ply, ZERO `√(log m)`, ZERO `Γ.Connected`! -/
theorem tMasterUnifiedVertexCut_2D_sphereGraph (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          IsSphereGraph 2 Γ →
          let B := (2 : ℝ) * 10 ^ 17 * Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
            (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a :=
  (tMasterUnifiedVertexCut_2D_mixedDiskCircle a).mono fun _ _ hacc Γ hbi hsph =>
    hacc Γ hbi hsph.isMixedBallSphereGraph

/-- **Headline Corollary 4 (3D Mixed Ball–Sphere Graphs — UNCONDITIONAL EXACT
`O(D^{1/3} · n^{1/3} · √(log(8 D / n)))`!):**
ZERO nesting height `L`, ZERO ply, ZERO `√(log m)`, ZERO `n · δEff`! -/
theorem tMasterUnifiedVertexCut_3D_mixedBallSphere_exact (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          (∀ v : Fin u.n, u.degOut v = deg Γ v) →
          IsMixedBallSphereGraph 3 Γ →
          let D : ℝ := ∑ v : Fin u.n, ((deg Γ v : ℝ) + 1)
          let B := (3072 * Real.sqrt (48 * mixedSphere3ExactConst + 17)) *
            D ^ ((1 : ℝ) / 3) * (u.n : ℝ) ^ ((1 : ℝ) / 3) *
            Real.sqrt (Real.log (8 * D / (u.n : ℝ)))
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut a).mono fun x y hacc => ?_
  dsimp only; intro hn4 Γ hbi hdeg hmix
  have hbnd := master_branch2_le hacc fun y2 hy2 =>
    master_dsUnified_mixedBallSphere3_exact x y2 hy2 hn4 hbi hdeg hmix
  exact ⟨hacc.1, hacc.2.1, hbnd,
    master_minOutBoundary_to_componentSep x.2.n_ge_two hbi _ hacc.2.1 hbnd⟩

/-- **Headline Corollary 5 (3D Hollow-Sphere Graphs — UNCONDITIONAL EXACT
`O(D^{1/3} · n^{1/3} · √(log(8 D / n)))`!):**
ZERO nesting height `L`, ZERO ply, ZERO `√(log m)`, ZERO `n · δEff`! -/
theorem tMasterUnifiedVertexCut_3D_sphereGraph_exact (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          (∀ v : Fin u.n, u.degOut v = deg Γ v) →
          IsSphereGraph 3 Γ →
          let D : ℝ := ∑ v : Fin u.n, ((deg Γ v : ℝ) + 1)
          let B := (3072 * Real.sqrt (48 * mixedSphere3ExactConst + 17)) *
            D ^ ((1 : ℝ) / 3) * (u.n : ℝ) ^ ((1 : ℝ) / 3) *
            Real.sqrt (Real.log (8 * D / (u.n : ℝ)))
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a :=
  (tMasterUnifiedVertexCut_3D_mixedBallSphere_exact a).mono fun _ _ hacc hn4 Γ hbi hdeg hsph =>
    hacc hn4 Γ hbi hdeg hsph.isMixedBallSphereGraph

/-- **Headline Corollary 6 (SINGLE UNIFIED `∀ d ≥ 2` Mixed Ball–Sphere Theorem!):**
ONE parameter-free genuine `Õ(n + m)` algorithm achieves
`O(D^{1/d} · n^{1 - 2/d} · √(log(8 D / n)) + n · δEff)` simultaneously for EVERY `d ≥ 2`
with ZERO `L`, ZERO ply, ZERO `d`-dependence, and ZERO `√(log m)`! -/
theorem tMasterUnifiedVertexCut_allDim_mixedBallSphere (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ {d : ℕ}, 2 ≤ d →
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          (∀ v : Fin u.n, u.degOut v = deg Γ v) →
          IsMixedBallSphereGraph d Γ →
          let D : ℝ := ∑ v : Fin u.n, ((deg Γ v : ℝ) + 1)
          let B := masterMixConst * D ^ ((1 : ℝ) / d) * (u.n : ℝ) ^ (1 - (2 : ℝ) / d) *
              Real.sqrt (Real.log (8 * D / (u.n : ℝ))) +
            masterMixDeltaConst * (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut a).mono fun x y hacc => ?_
  dsimp only; intro hn4 d hd2 Γ hbi hdeg hmix
  have hbnd := master_accepts_allDim_mixedBallSphere x y hacc hn4 hd2 hbi hdeg hmix
  exact ⟨hacc.1, hacc.2.1, hbnd,
    master_minOutBoundary_to_componentSep x.2.n_ge_two hbi _ hacc.2.1 hbnd⟩

/-- **Headline Corollary 7 (SINGLE UNIFIED `∀ d ≥ 2` Ball-Graph Theorem!):**
ZERO ply, ZERO `d`-dependence, ZERO `√(log m)` across ALL `d ≥ 2`! -/
theorem tMasterUnifiedVertexCut_allDim_ballGraph (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ {d : ℕ}, 2 ≤ d →
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          (∀ v : Fin u.n, u.degOut v = deg Γ v) →
          IsBallGraph d Γ →
          let D : ℝ := ∑ v : Fin u.n, ((deg Γ v : ℝ) + 1)
          let B := masterMixConst * D ^ ((1 : ℝ) / d) * (u.n : ℝ) ^ (1 - (2 : ℝ) / d) *
              Real.sqrt (Real.log (8 * D / (u.n : ℝ))) +
            masterMixDeltaConst * (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a :=
  (tMasterUnifiedVertexCut_allDim_mixedBallSphere a).mono fun _ _ hacc hn4 _ hd2 Γ hbi hdeg hball =>
    hacc hn4 hd2 Γ hbi hdeg hball.isMixedBallSphereGraph

/-- **Headline Corollary 8 (SINGLE UNIFIED `∀ d ≥ 2` Hollow-Sphere Theorem!):**
ZERO nesting height `L`, ZERO ply, ZERO `d`-dependence, ZERO `√(log m)` across ALL `d ≥ 2`! -/
theorem tMasterUnifiedVertexCut_allDim_sphereGraph (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ {d : ℕ}, 2 ≤ d →
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          (∀ v : Fin u.n, u.degOut v = deg Γ v) →
          IsSphereGraph d Γ →
          let D : ℝ := ∑ v : Fin u.n, ((deg Γ v : ℝ) + 1)
          let B := masterMixConst * D ^ ((1 : ℝ) / d) * (u.n : ℝ) ^ (1 - (2 : ℝ) / d) *
              Real.sqrt (Real.log (8 * D / (u.n : ℝ))) +
            masterMixDeltaConst * (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a :=
  (tMasterUnifiedVertexCut_allDim_mixedBallSphere a).mono fun _ _ hacc hn4 _ hd2 Γ hbi hdeg hsph =>
    hacc hn4 hd2 Γ hbi hdeg hsph.isMixedBallSphereGraph

/-! ### 3.3 Classical, Minor-Free, Metric & Induced-Minor Corollaries -/

/-- **Corollary 9 (Planar Graphs):** Unconditional exact `O(√n + n · δEff)`. -/
theorem tMasterUnifiedVertexCut_planar (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ → IsPlanar Γ →
          let B := 7 * cutExpansionConst * Real.sqrt (4032 * Real.pi * (u.n : ℝ)) +
            cutExpansionConst * (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut a).mono fun x y hacc => ?_
  dsimp only; intro hn4 Γ hbi hΓ
  have hbnd := master_branch1_le hacc fun y1 hy1 =>
    unified_accepts_planar_unconditional x y1 hy1 hn4 hbi hΓ
  exact ⟨hacc.1, hacc.2.1, hbnd,
    master_minOutBoundary_to_componentSep x.2.n_ge_two hbi _ hacc.2.1 hbnd⟩

/-- **Corollary 10 (Bounded Orientable Genus `g`):** Unconditional exact zero-log
`O(√((g + 1) n) + n · δEff)`. -/
theorem tMasterUnifiedVertexCut_boundedGenus (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {g : ℕ}, g ≤ u.n → OrientableGenusAtMost Γ g →
          let B := 7 * cutExpansionConst *
              Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) * (u.n : ℝ)) +
            cutExpansionConst * (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut a).mono fun x y hacc => ?_
  dsimp only; intro hn4 Γ hbi g hgn hΓ
  have hbnd := master_branch1_le hacc fun y1 hy1 =>
    unified_accepts_boundedGenus_unconditional x y1 hy1 hn4 hbi hgn hΓ
  exact ⟨hacc.1, hacc.2.1, hbnd,
    master_minOutBoundary_to_componentSep x.2.n_ge_two hbi _ hacc.2.1 hbnd⟩

/-- **Corollary 11 (`K_h`-Minor-Free Graphs):** Unconditional `O(h log h √n + n · δEff)`. -/
theorem tMasterUnifiedVertexCut_minorFree (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {h : ℕ}, 3 ≤ h → IsKhMinorFree Γ h →
          let B := 2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
              ((h : ℝ) * Real.log (h : ℝ) * Real.sqrt (u.n : ℝ)) +
            cutExpansionConst * (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut a).mono fun x y hacc => ?_
  dsimp only; intro hn4 Γ hbi h hh hΓ
  have hbnd := master_branch1_le hacc fun y1 hy1 =>
    unified_accepts_minorFree_unconditional x y1 hy1 hn4 hbi hh hΓ
  exact ⟨hacc.1, hacc.2.1, hbnd,
    master_minOutBoundary_to_componentSep x.2.n_ge_two hbi _ hacc.2.1 hbnd⟩

/-- **Corollary 12 (`k`-NN Graphs, `2 ≤ d`, ZERO `d`-dependence!):**
`O(k^{1/d} · n^{1 - 1/d} · √(log k) + n · δEff)`. -/
theorem tMasterUnifiedVertexCut_knnGraph (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ {d k : ℕ}, 2 ≤ d → ∀ (Γ : SimpleGraph (Fin u.n)),
          IsBidirectedOf G Γ → IsKNNGraph d k Γ →
          let B := 2560 * cutExpansionConst * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
              ((k : ℝ) + 1) ^ ((1 : ℝ) / d) * (u.n : ℝ) ^ (1 - (1 : ℝ) / d) +
            cutExpansionConst * (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut a).mono fun x y hacc => ?_
  dsimp only; intro d k hd2 Γ hbi hknn
  have hbnd := master_branch1_le hacc fun y1 hy1 =>
    unified_accepts_of_uniform_branch x y1 hy1 fun y1' hy1' => by
      have h := (accepts_knnGraph_separator x.toUniformCutInput y1' hy1' hd2 hbi hknn
        (UnifiedVertexCutData.toUniformCutData_toMeasure x.2)
        (UnifiedVertexCutData.toUniformCutData_toCapacities x.2)
        (master_toUniform_kappa x).1 (master_toUniform_kappa x).2).2.2
      rwa [(master_deltaEff_le_one x).2.2.1] at h
  exact ⟨hacc.1, hacc.2.1, hbnd,
    master_minOutBoundary_to_componentSep x.2.n_ge_two hbi _ hacc.2.1 hbnd⟩

/-- **Corollary 13 (`p`-Ply Ball Graphs, `2 ≤ d`):**
`O(√(2 + ln(1 + 2 p) + d ln 3) · (p / n)^{1/d} · n + n · δEff)`. -/
theorem tMasterUnifiedVertexCut_plyBallGraph (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ {d p : ℕ}, 2 ≤ d → ∀ (Γ : SimpleGraph (Fin u.n)),
          IsBidirectedOf G Γ → IsPlyBallGraph d p Γ →
          let B := 2048 * cutExpansionConst *
              Real.sqrt (2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3) *
              ((p : ℝ) / (u.n : ℝ)) ^ ((1 : ℝ) / d) * (u.n : ℝ) +
            cutExpansionConst * (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut a).mono fun x y hacc => ?_
  dsimp only; intro d p hd2 Γ hbi hply
  have hbnd : min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      2048 * cutExpansionConst *
        Real.sqrt (2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3) *
        ((p : ℝ) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) +
      cutExpansionConst * (x.1.n : ℝ) * x.1.δEff :=
    master_branch1_le hacc fun y1 hy1 =>
      unified_accepts_of_uniform_branch x y1 hy1 fun y1' hy1' => by
        obtain ⟨hbal, hexp⟩ := accepts_plyBallGraph_separator x.toUniformCutInput y1' hy1'
          hd2 hbi hply
          (UnifiedVertexCutData.toUniformCutData_toMeasure x.2)
          (UnifiedVertexCutData.toUniformCutData_toCapacities x.2)
          (master_toUniform_kappa x).1 (master_toUniform_kappa x).2
        have hbal_pos : 0 < min
            ((x.toUniformCutInput.1.toMeasure x.toUniformCutInput.2).measure
              (Output.cutSet (n := x.1.n) y1'))
            ((x.toUniformCutInput.1.toMeasure x.toUniformCutInput.2).measure
              (Output.cutSet (n := x.1.n) y1')ᶜ) :=
          lt_of_lt_of_le (by norm_num [cutBalanceConst]) hbal
        have h := min_outBoundary_card_le_of_directedVertexExpansion
          (UnifiedVertexCutData.toUniformCutData_toMeasure x.2)
          (Output.cutSet (n := x.1.n) y1') hexp hbal_pos
        rw [(master_deltaEff_le_one x).2.2.1] at h
        dsimp only [UnifiedVertexCutInput.toUniformCutInput,
          UnifiedVertexCutData.toUniformCutData] at h
        exact h.trans_eq (by ring)
  exact ⟨hacc.1, hacc.2.1, hbnd,
    master_minOutBoundary_to_componentSep x.2.n_ge_two hbi _ hacc.2.1 hbnd⟩

/-- **Corollary 14 (Kissing Sphere Graphs, `2 ≤ d`):**
`O(√(4 + d ln 3) · n^{1 - 1/d} + n · δEff)`. -/
theorem tMasterUnifiedVertexCut_kissingSphereGraph (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ {d : ℕ}, 2 ≤ d → ∀ (Γ : SimpleGraph (Fin u.n)),
          IsBidirectedOf G Γ → IsKissingSphereGraph d Γ →
          let B := 2048 * cutExpansionConst * Real.sqrt (4 + (d : ℝ) * Real.log 3) *
              (u.n : ℝ) / (u.n : ℝ) ^ ((1 : ℝ) / d) +
            cutExpansionConst * (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut a).mono fun x y hacc => ?_
  dsimp only; intro d hd2 Γ hbi hkiss
  have hbnd : min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      2048 * cutExpansionConst * Real.sqrt (4 + (d : ℝ) * Real.log 3) *
        (x.1.n : ℝ) / (x.1.n : ℝ) ^ ((1 : ℝ) / d) +
      cutExpansionConst * (x.1.n : ℝ) * x.1.δEff :=
    master_branch1_le hacc fun y1 hy1 =>
      unified_accepts_of_uniform_branch x y1 hy1 fun y1' hy1' => by
        obtain ⟨hbal, hexp⟩ := accepts_kissingSphereGraph_separator x.toUniformCutInput y1' hy1'
          hd2 hbi hkiss (UnifiedVertexCutData.toUniformCutData_toMeasure x.2)
          (UnifiedVertexCutData.toUniformCutData_toCapacities x.2)
          (master_toUniform_kappa x).1 (master_toUniform_kappa x).2
        have hbal_pos : 0 < min
            ((x.toUniformCutInput.1.toMeasure x.toUniformCutInput.2).measure
              (Output.cutSet (n := x.1.n) y1'))
            ((x.toUniformCutInput.1.toMeasure x.toUniformCutInput.2).measure
              (Output.cutSet (n := x.1.n) y1')ᶜ) :=
          lt_of_lt_of_le (by norm_num [cutBalanceConst]) hbal
        have h := min_outBoundary_card_le_of_directedVertexExpansion
          (UnifiedVertexCutData.toUniformCutData_toMeasure x.2)
          (Output.cutSet (n := x.1.n) y1') hexp hbal_pos
        rw [(master_deltaEff_le_one x).2.2.1] at h
        dsimp only [UnifiedVertexCutInput.toUniformCutInput,
          UnifiedVertexCutData.toUniformCutData] at h
        exact h.trans_eq (by ring)
  exact ⟨hacc.1, hacc.2.1, hbnd,
    master_minOutBoundary_to_componentSep x.2.n_ge_two hbi _ hacc.2.1 hbnd⟩

/-- **Corollary 15 (Weak-Diameter `β`-Separating Decompositions — ZERO `√(log m)`!):**
`O(max β 1 · √γ_ub · √(2m + n) + max β 1 · n · δEff)`. -/
theorem tMasterUnifiedVertexCut_separatingDecomp (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let d := u.toInvDegCutData
        let hd := UnifiedVertexCutData.toInvDegCutData_valid x.2
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ (β γ_ub : ℝ), 0 < β → 1 ≤ γ_ub → d.targetGamma hd ≤ γ_ub →
            (∀ (ℓ : Fin u.n → ℝ), (∀ v, 0 ≤ ℓ v) →
              HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) →
            let B := 1400000 * max β 1 * Real.sqrt γ_ub * Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              2000000 * max β 1 * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut a).mono fun x y hacc => ?_
  dsimp only; intro Γ hbi β γ_ub hβ hγ_ub hγ hsep
  have hbnd := master_branch3_le hacc fun y3 hy3 => by
    obtain ⟨hl, hbal, hcut, _⟩ := hy3 Γ hbi β hβ hsep
    exact ⟨hl, hbal, hcut.trans (master_ta_linearize (by have := x.2.n_ge_two; omega)
      (stSimpleGraph_m_add_n_le_sq hbi) hγ hγ_ub (master_deltaEff_le_one x).1)⟩
  exact ⟨hacc.1, hacc.2.1, hbnd,
    master_minOutBoundary_to_componentSep x.2.n_ge_two hbi _ hacc.2.1 hbnd⟩

/-- **Corollary 16 (Generic `(σ, τ)`-Sparse Covers — ZERO `√(log m)`!):**
`O(σ log(4τ) · √γ_ub · √(2m + n) + σ log(4τ) · n · δEff)`. -/
theorem tMasterUnifiedVertexCut_sparseCover (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let d := u.toInvDegCutData
        let hd := UnifiedVertexCutData.toInvDegCutData_valid x.2
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ (σ γ_ub : ℝ) (τ : ℕ), 1 ≤ σ → 1 ≤ τ → 1 ≤ γ_ub → d.targetGamma hd ≤ γ_ub →
            (∀ (ℓ : Fin u.n → ℝ), (∀ v, 0 ≤ ℓ v) → HasSparseCover Γ ℓ (1 / 10) σ τ) →
            let α := 28 * σ * Real.log (4 * (τ : ℝ))
            let B := 1400000 * α * Real.sqrt γ_ub * Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              2000000 * α * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut_separatingDecomp a).mono fun x y hacc => ?_
  dsimp only; intro Γ hbi σ γ_ub τ hσ hτ hγ_ub hγ hcov
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hlog4 : (1 : ℝ) < Real.log 4 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  have hlog_gt1 : (1 : ℝ) < Real.log (4 * (τ : ℝ)) :=
    lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num) (by linarith))
  have hα_ge1 : (1 : ℝ) ≤ 28 * σ * Real.log (4 * (τ : ℝ)) := by nlinarith
  have hsep : ∀ (ℓ : Fin x.1.n → ℝ), (∀ v, 0 ≤ ℓ v) →
      HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) (28 * σ * Real.log (4 * (τ : ℝ))) :=
    fun ℓ hℓ => sparseCover_to_separatingDecomp_general hℓ (by norm_num) hσ hτ (hcov ℓ hℓ)
  simpa only [max_eq_left hα_ge1] using
    hacc Γ hbi (28 * σ * Real.log (4 * (τ : ℝ))) γ_ub (by linarith) hγ_ub hγ hsep

/-- **Corollary 17 (Generic `(α, δ_pad)`-Padded Decompositions — ZERO `√(log m)`!):**
`O(max α 1 · √γ_ub · √(2m + n) + max α 1 · n · δEff)`. -/
theorem tMasterUnifiedVertexCut_paddedDecomp (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let d := u.toInvDegCutData
        let hd := UnifiedVertexCutData.toInvDegCutData_valid x.2
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ (α δ_pad γ_ub : ℝ), 0 < α → 1 ≤ γ_ub → d.targetGamma hd ≤ γ_ub →
            (∀ (ℓ : Fin u.n → ℝ), (∀ v, 0 ≤ ℓ v) →
              HasPaddedDecompDist Γ ℓ (1 / 10) α δ_pad) →
            let B := 2800000 * max α 1 * Real.sqrt γ_ub * Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              4000000 * max α 1 * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut_separatingDecomp a).mono fun x y hacc => ?_
  dsimp only; intro Γ hbi α δ_pad γ_ub hα hγ_ub hγ hpad
  have hsep : ∀ (ℓ : Fin x.1.n → ℝ), (∀ v, 0 ≤ ℓ v) →
      HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) (2 * α) :=
    fun ℓ hℓ => paddedDecomp_to_separatingDecomp hℓ (by norm_num) hα (hpad ℓ hℓ)
  obtain ⟨hl, hbal, hcut, hcomp⟩ := hacc Γ hbi (2 * α) γ_ub (by linarith) hγ_ub hγ hsep
  have hmax : max (2 * α) 1 ≤ 2 * max α 1 :=
    max_le (by linarith [le_max_left α 1]) (by linarith [le_max_right α 1])
  have hB : 1400000 * max (2 * α) 1 * Real.sqrt γ_ub * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        2000000 * max (2 * α) 1 * (x.1.n : ℝ) * x.1.δEff ≤
      2800000 * max α 1 * Real.sqrt γ_ub * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        4000000 * max α 1 * (x.1.n : ℝ) * x.1.δEff := by
    have h1 : 0 ≤ Real.sqrt γ_ub * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by positivity
    have h2 : 0 ≤ (x.1.n : ℝ) * x.1.δEff :=
      mul_nonneg (Nat.cast_nonneg _) (master_deltaEff_le_one x).1
    nlinarith
  obtain ⟨W, hW_card, hW_comp⟩ := hcomp
  exact ⟨hl, hbal, hcut.trans hB, ⟨W, hW_card.trans hB, hW_comp⟩⟩

/-- **Corollary 18 (`K_h`-Minor-Free Region-Intersection Graphs, `β = h²` — ZERO `√(log m)`!):**
`O(h³ · log(4 h²) · √(2m + n) + h² · n · δEff)`. -/
theorem tMasterUnifiedVertexCut_regionIntersection_h2 (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ (N h : ℕ), 2 ≤ h →
        ∀ (H_host : SimpleGraph (Fin N)) (Γ : SimpleGraph (Fin u.n)),
          IsBidirectedOf G Γ →
          IsKhMinorFree H_host h →
          IsRegionIntersectionGraph H_host Γ →
          (∀ (ℓ : Fin u.n → ℝ), (∀ v, 0 ≤ ℓ v) →
            HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) ((h : ℝ) ^ 2)) →
          let B := (13 : ℝ) * 10 ^ 11 * (h : ℝ) ^ 3 * Real.log (4 * (h : ℝ) ^ 2) *
              Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
            2000000 * (h : ℝ) ^ 2 * (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut_separatingDecomp a).mono fun x y hacc => ?_
  dsimp only; intro hn4 N h hh H_host Γ hbi hfree hreg hsep
  have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh2_ge1 : (1 : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith
  have hlog4 : (1 : ℝ) < Real.log 4 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (4 * (h : ℝ) ^ 2) :=
    le_of_lt (lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num) (by nlinarith)))
  set d := x.1.toInvDegCutData
  set hd := UnifiedVertexCutData.toInvDegCutData_valid x.2
  have hgam : d.targetGamma hd ≤
      320000 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2)) ^ 2 := by
    rw [stInvDeg_targetGamma_eq_vertexCost x.1 x.2]
    have h1 := kSubdivInducedMinorFree_gamma_balanced_le hh hbi
      (regionIntersection_isKSubdivInducedMinorFree hfree hreg)
      (unifProbMeasure x.1.n (by omega)) (stUnif_le_quarter hn4)
      (stInvDeg_cV_pos x.1 x.2) (by norm_num : (0 : ℝ) < 2)
      (stInvDeg_cV_bounds x.1 x.2 hbi).2.2
    linarith
  have hγ_ub_ge1 : (1 : ℝ) ≤ 320000 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2)) ^ 2 := by
    have : (1 : ℝ) ≤ 1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2) := by nlinarith
    nlinarith
  obtain ⟨hl, hbal, hcut, hcomp⟩ := hacc Γ hbi ((h : ℝ) ^ 2)
    (320000 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2)) ^ 2) (by nlinarith) hγ_ub_ge1 hgam hsep
  rw [max_eq_left hh2_ge1] at hcut hcomp
  have hsq : Real.sqrt (320000 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2)) ^ 2) ≤
      566 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 320000), Real.sqrt_sq (by nlinarith)]
    have h1 : Real.sqrt 320000 ≤ 566 :=
      (Real.sqrt_le_sqrt (by norm_num : (320000 : ℝ) ≤ 566 ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))
    exact mul_le_mul_of_nonneg_right h1 (by nlinarith)
  have hB : 1400000 * (h : ℝ) ^ 2 *
        Real.sqrt (320000 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2)) ^ 2) *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
      2000000 * (h : ℝ) ^ 2 * (x.1.n : ℝ) * x.1.δEff ≤
    (13 : ℝ) * 10 ^ 11 * (h : ℝ) ^ 3 * Real.log (4 * (h : ℝ) ^ 2) *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
      2000000 * (h : ℝ) ^ 2 * (x.1.n : ℝ) * x.1.δEff := by
    have h1 : 0 ≤ Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by positivity
    have h2 : 1400000 * (h : ℝ) ^ 2 *
          Real.sqrt (320000 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2)) ^ 2) ≤
        1400000 * (h : ℝ) ^ 2 * (566 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h3 : 1400000 * (h : ℝ) ^ 2 * (566 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2))) ≤
        (13 : ℝ) * 10 ^ 11 * (h : ℝ) ^ 3 * Real.log (4 * (h : ℝ) ^ 2) := by
      have hp : 0 ≤ (h : ℝ) ^ 3 * Real.log (4 * (h : ℝ) ^ 2) := by positivity
      linarith
    have h4 := mul_le_mul_of_nonneg_right (h2.trans h3) h1
    linarith
  obtain ⟨W, hW_card, hW_comp⟩ := hcomp
  exact ⟨hl, hbal, hcut.trans hB, ⟨W, hW_card.trans hB, hW_comp⟩⟩

/-- **Corollary 19 (Arbitrary `H`-Induced-Minor-Free, Polylog-Sized `H` — ZERO `Γ.Connected`,
ZERO `√(log m)`!):**
for EVERY `H` with `h, |E(H)| ≤ max 4 ((Nat.clog 2 n)^2)`, achieves
`O(√(h + |E(H)| + 1) · log²(4 max(h, |E(H)|, 2)) · √(2m + n) + n · δEff)`. -/
theorem tMasterUnifiedVertexCut_inducedMinorFree_polylog (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj],
            IsInducedMinorFree H Γ →
            h ≤ max 4 ((Nat.clog 2 u.n) ^ 2) →
            H.edgeFinset.card ≤ max 4 ((Nat.clog 2 u.n) ^ 2) →
            let B := (6 : ℝ) * 10 ^ 14 *
                Real.sqrt ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) *
                (Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))) ^ 2 *
                Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut a).mono fun x y hacc => ?_
  dsimp only; intro Γ hbi h H _ hfree hh he
  have hbnd := master_branch4_le hacc fun y4 hy4 =>
    master_farSets_inducedMinorFree x y4 hy4 hbi H hfree hh he
  exact ⟨hacc.1, hacc.2.1, hbnd,
    master_minOutBoundary_to_componentSep x.2.n_ge_two hbi _ hacc.2.1 hbnd⟩

/-- **Corollary 20 (Arbitrary `H`-Induced-Minor-Free, Degree-Sensitive — ALL `H`, ZERO `√(log m)`
on Bounded-Degree Graphs!):**
`O(√(h + |E(H)| + 1) · log(4 max(h, |E(H)|, 2)) · √(log(2 Δ + 2)) · √D)`. -/
theorem tMasterUnifiedVertexCut_inducedMinorFree_degSens (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          (∀ v : Fin u.n, u.degOut v = deg Γ v) →
          ∀ {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj],
            IsInducedMinorFree H Γ →
            ∀ {Δ : ℕ}, (∀ v : Fin u.n, deg Γ v ≤ Δ) →
            let D : ℝ := ∑ v : Fin u.n, ((deg Γ v : ℝ) + 1)
            let logM : ℝ := Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
            let B := 9437184000 * Real.sqrt ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) * logM *
              Real.sqrt (Real.log (2 * (Δ : ℝ) + 2)) * Real.sqrt D
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut a).mono fun x y hacc => ?_
  dsimp only; intro hn4 Γ hbi hdeg h H _ hfree Δ hΔ
  have hbnd := master_branch2_le hacc fun y2 hy2 =>
    dsUnified_accepts_inducedMinorFree_degSens x y2 hy2 hn4 hbi hdeg hfree hΔ
  exact ⟨hacc.1, hacc.2.1, hbnd,
    master_minOutBoundary_to_componentSep x.2.n_ge_two hbi _ hacc.2.1 hbnd⟩

/-- **Corollary 21 (Generic Hereditary `L₁` Average Distortion — ZERO `Γ.Connected`,
ZERO `√(log m)`!):**
for EVERY `D ≥ 1` with `2 exp(2065 D) < max 4 ((clog 2 n)^2) / 32`, achieves
`O(D · √(max γ_{5/3} 1 · (2m + n)) + n · δEff)`. -/
theorem tMasterUnifiedVertexCut_L1AvgDistortion (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {D : ℝ}, 1 ≤ D → HasHereditaryL1AvgDistortion Γ D →
            2 * Real.exp (2065 * D) < (max 4 ((Nat.clog 2 u.n) ^ 2) : ℝ) / 32 →
            let γ := gammaKappa G π
              (vertexCostCapacities G (fun v => ((deg Γ v : ℝ) + 1)⁻¹) (fun _ => by positivity))
              (5 / 3)
            let B := (3 : ℝ) * 10 ^ 12 * D * Real.sqrt (max γ 1) *
                Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut a).mono fun x y hacc => ?_
  dsimp only; intro Γ hbi D hD hL1 hD_cap
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  set π := unifProbMeasure x.1.n (by omega)
  set γ := gammaKappa x.1.toDigraph π
    (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
      (fun _ => by positivity)) (5 / 3)
  have hbnd : min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      (3 : ℝ) * 10 ^ 12 * D * Real.sqrt (max γ 1) *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) + (x.1.n : ℝ) * x.1.δEff :=
    master_branch4_le hacc fun y4 hy4 => by
    obtain ⟨hl, _, hcl2⟩ := hy4 Γ hbi
    obtain ⟨hbal, hcut2, _⟩ := hcl2 hD hL1 hD_cap
    refine ⟨hl, by omega, ?_⟩
    by_cases hn4 : 4 ≤ x.1.n
    · have hgam : x.1.toInvDegCutData.targetGamma
          (UnifiedVertexCutData.toInvDegCutData_valid x.2) ≤ 2 * max γ 1 :=
        (master_targetGamma_le_two_invDeg x.1 x.2 hn4 hbi).trans
          (mul_le_mul_of_nonneg_left (le_max_left γ 1) (by norm_num))
      have hγ_ub_ge1 : (1 : ℝ) ≤ 2 * max γ 1 := by linarith [le_max_right γ 1]
      have hlin := master_linearize_outBnd x.1.toDigraph (Output.cutSet (n := x.1.n) y4)
        (by omega) (by positivity) hγ_ub_ge1 hgam (master_deltaEff_le_one x).1 hcut2
      have hsq2 : Real.sqrt (2 * max γ 1) ≤ (3 / 2 : ℝ) * Real.sqrt (max γ 1) := by
        rw [Real.sqrt_mul (by norm_num)]
        have h2 : Real.sqrt 2 ≤ 3 / 2 :=
          (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq
            (Real.sqrt_sq (by norm_num))
        exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      have hcoef : 5 * (400000000000 * D) * Real.sqrt (2 * max γ 1) ≤
          (3 : ℝ) * 10 ^ 12 * D * Real.sqrt (max γ 1) := by
        have h1 := mul_le_mul_of_nonneg_left hsq2 (by positivity : (0 : ℝ) ≤ 5 * (400000000000 * D))
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef
        (Real.sqrt_nonneg (2 * (x.1.m : ℝ) + (x.1.n : ℝ)))
      linarith
    · have hcard : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y4)).card : ℝ) ≤ 3 := by
        have : (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y4)).card ≤ x.1.n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin x.1.n)
        exact_mod_cast (by omega : (x.1.toDigraph.outBoundary _).card ≤ 3)
      have hsqG : (1 : ℝ) ≤ Real.sqrt (max γ 1) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_max_right γ 1))
      have hsqN : (1 : ℝ) ≤ Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by
          have h2 : (2 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast hn2
          have hm0 : (0 : ℝ) ≤ (x.1.m : ℝ) := Nat.cast_nonneg _
          linarith)
      have hprod : (1 : ℝ) ≤
          D * Real.sqrt (max γ 1) * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
        have h1 : (1 : ℝ) ≤ D * Real.sqrt (max γ 1) := by nlinarith
        nlinarith
      have hnd : 0 ≤ (x.1.n : ℝ) * x.1.δEff :=
        mul_nonneg (Nat.cast_nonneg _) (master_deltaEff_le_one x).1
      have h3 : (3 : ℝ) ≤ (3 : ℝ) * 10 ^ 12 * (D * Real.sqrt (max γ 1) *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ))) :=
        (by norm_num : (3 : ℝ) ≤ (3 : ℝ) * 10 ^ 12).trans
          (le_mul_of_one_le_right (by positivity) hprod)
      linarith
  exact ⟨hacc.1, hacc.2.1, hbnd,
    master_minOutBoundary_to_componentSep x.2.n_ge_two hbi _ hacc.2.1 hbnd⟩

/-- **Corollary 22 (Hereditary Line Average Distortion + Spread `Δ₀` — ZERO `Γ.Connected`,
ZERO `√(log m)`!):**
`O(D · max (D / Δ₀) 1 · √(2m + n) + n · δEff)`. -/
theorem tMasterUnifiedVertexCut_lineAvgDistortion_spread (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {D Δ₀ : ℝ}, 1 ≤ D → 0 < Δ₀ → HasHereditaryLineAvgDistortion Γ D →
            2 * Real.exp (2065 * D) < (max 4 ((Nat.clog 2 u.n) ^ 2) : ℝ) / 32 →
            (∀ (k : ℕ) (ι : Fin k ↪ Fin u.n) (μ : ProbMeasure k),
              (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
              (Γ.comap ι).Connected →
              let c' : Fin k → ℝ := fun i => ((deg Γ (ι i) : ℝ) + 1)⁻¹ * μ i / π (ι i)
              ∃ ℓ : Fin k → ℝ, (∀ i, 0 ≤ ℓ i) ∧
                (∑ i : Fin k, c' i * (ℓ i) ^ 2 ≤ 1) ∧
                Δ₀ ≤ avgVertexDist (Γ.comap ι) μ ℓ) →
            let B := (6 : ℝ) * 10 ^ 12 * D * max (D / Δ₀) 1 *
                Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut_L1AvgDistortion a).mono fun x y hacc => ?_
  dsimp only; intro Γ hbi D Δ₀ hD hΔ₀ hline hD_cap hspread
  obtain ⟨hl, hbal, hcut, _⟩ := hacc Γ hbi hD hline.toL1 hD_cap
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  set π := unifProbMeasure x.1.n (by omega)
  have hpi2 : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := fun v => by
    unfold π unifProbMeasure; dsimp only
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
  have hγ_le : gammaKappa x.1.toDigraph π
      (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
        (fun _ => by positivity)) (5 / 3) ≤ 4 * D ^ 2 / Δ₀ ^ 2 := by
    refine gamma_balanced_le_of_lineAvgDistortion hbi π hpi2 (fun _ => by positivity)
      hΔ₀ (by linarith) fun k ι μ hμ hconn => ?_
    obtain ⟨ℓ, hℓ, hbud, havg⟩ := hspread k ι μ hμ hconn
    obtain ⟨g, hLip, hspr⟩ := hline k ι μ ℓ hconn hℓ
    exact ⟨ℓ, g, hℓ, hbud, havg, hLip, hspr⟩
  have hmax_le : max (gammaKappa x.1.toDigraph π
      (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
        (fun _ => by positivity)) (5 / 3)) 1 ≤ (2 * max (D / Δ₀) 1) ^ 2 := by
    refine max_le (hγ_le.trans ?_) ?_
    · rw [show 4 * D ^ 2 / Δ₀ ^ 2 = (2 * (D / Δ₀)) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) 2
    · have : (1 : ℝ) ≤ 2 * max (D / Δ₀) 1 := by linarith [le_max_right (D / Δ₀) 1]
      nlinarith
  have hsq_le : Real.sqrt (max (gammaKappa x.1.toDigraph π
      (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
        (fun _ => by positivity)) (5 / 3)) 1) ≤ 2 * max (D / Δ₀) 1 :=
    (Real.sqrt_le_sqrt hmax_le).trans_eq (Real.sqrt_sq (by linarith [le_max_right (D / Δ₀) 1]))
  have hB : min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      (6 : ℝ) * 10 ^ 12 * D * max (D / Δ₀) 1 *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) + (x.1.n : ℝ) * x.1.δEff := by
    have hmul : (3 : ℝ) * 10 ^ 12 * D *
        Real.sqrt (max (gammaKappa x.1.toDigraph π
          (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
            (fun _ => by positivity)) (5 / 3)) 1) *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) ≤
        (6 : ℝ) * 10 ^ 12 * D * max (D / Δ₀) 1 *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ (3 : ℝ) * 10 ^ 12 * D))
        (Real.sqrt_nonneg (2 * (x.1.m : ℝ) + (x.1.n : ℝ)))
      exact h1.trans_eq (by ring)
    linarith
  exact ⟨hl, hbal, hB, master_minOutBoundary_to_componentSep hn2 hbi _ hbal hB⟩

/-! ## Section 4: Unrestricted Corollaries of `tMasterUnifiedVertexCutAlmostLinear` -/

/-- **(UNRESTRICTED Almost-Linear `m^{1 + o(1)}` Corollary 1 — ALL Finite Graphs `H`!):**
for **EVERY** finite simple graph `H : SimpleGraph (Fin h)` with `IsInducedMinorFree H Γ`
(**ZERO size cap on `H`, ZERO `Γ.Connected`, ZERO `4 ≤ n`, ZERO `√(log m)`!**),
`tMasterUnifiedVertexCutAlmostLinear` returns a `(3 / 838860800)`-balanced separator of size
`O(√(h + |E(H)| + 1) · log²(4 max(h, |E(H)|, 2)) · √(2m + n) + n · δEff)`. -/
theorem tMasterUnifiedVertexCutAlmostLinear_inducedMinorFree (a : ℕ) :
    SolvesAlmostLinearMC
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj],
            IsInducedMinorFree H Γ →
            let B := (6 : ℝ) * 10 ^ 14 *
                Real.sqrt ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) *
                (Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))) ^ 2 *
                Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              33 * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCutAlmostLinear a).mono fun x y hacc => ?_
  dsimp only; intro Γ hbi h H _ hfree
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  have hlog1 := master_log4M_gt_one H
  set logM := Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
  set M_edge := (h : ℝ) + (H.edgeFinset.card : ℝ) + 1
  have hM1 : (1 : ℝ) ≤ M_edge := by
    dsimp only [M_edge]
    have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    have he0 : (0 : ℝ) ≤ (H.edgeFinset.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hδ_nn : 0 ≤ x.1.δEff := (master_deltaEff_le_one x).1
  set L_ub := Real.sqrt (6 * (x.1.toInvDegCutData.targetGamma
      (UnifiedVertexCutData.toInvDegCutData_valid x.2) + x.1.δEff)) *
    Real.sqrt ((x.1.m : ℝ) + (x.1.n : ℝ)) + x.1.δEff
  have hL_ub_nn : 0 ≤ L_ub := by dsimp only [L_ub]; positivity
  have hbnd : min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      (6 : ℝ) * 10 ^ 14 * Real.sqrt M_edge * logM ^ 2 *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) + 33 * (x.1.n : ℝ) * x.1.δEff :=
    master_branch5_le hacc fun y5 hy5 => by
    obtain ⟨hl, hbal5, hB_branch, hcl1, _⟩ := hy5 Γ hbi
    refine ⟨hl, by omega, ?_⟩
    have hcut_unr : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y5)).card : ℝ) ≤
        180000000 * logM * L_ub + 32 * (x.1.n : ℝ) * x.1.δEff := by
      by_cases hcap : h ≤ 2 ^ Nat.sqrt (Nat.clog 2 x.1.n) ∧
          H.edgeFinset.card ≤ 2 ^ Nat.sqrt (Nat.clog 2 x.1.n)
      · have h1 := hcl1 H hfree hcap.1 hcap.2
        have hnd : 0 ≤ 32 * (x.1.n : ℝ) * x.1.δEff := by positivity
        linarith
      · have hbig : 2 ^ Nat.sqrt (Nat.clog 2 x.1.n) < max h H.edgeFinset.card := by
          by_contra hle; push Not at hle
          exact hcap ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩
        have hbig_r : (2 : ℝ) ^ Nat.sqrt (Nat.clog 2 x.1.n) ≤
            4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) := by
          have h1 : (2 : ℝ) ^ Nat.sqrt (Nat.clog 2 x.1.n) ≤
              max (h : ℝ) (H.edgeFinset.card : ℝ) := by
            have h' : ((2 ^ Nat.sqrt (Nat.clog 2 x.1.n) : ℕ) : ℝ) ≤
                ((max h H.edgeFinset.card : ℕ) : ℝ) := by exact_mod_cast le_of_lt hbig
            simpa [Nat.cast_max] using h'
          have h2 : max (h : ℝ) (H.edgeFinset.card : ℝ) ≤
              max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) :=
            max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
          have hge2 : (2 : ℝ) ≤ max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) :=
            le_trans (le_max_right (H.edgeFinset.card : ℝ) (2 : ℝ)) (le_max_right (h : ℝ) _)
          linarith
        have hlog_le : (Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) * Real.log 2 ≤ logM := by
          have h1 := Real.log_le_log (by positivity) hbig_r
          rwa [Real.log_pow] at h1
        have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hsq_le : (Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) ≤ 2 * logM := by
          have hsnn : (0 : ℝ) ≤ (Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hfac := (master_dualSignFactor_le_sqrt_clog hn2 hbi).trans (by linarith :
          76 + 2 * (Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) ≤ 80 * logM)
        have h64 : 64 * dualSignEdgeFactor x.1.m (10240 / 9) ≤ 180000000 * logM := by linarith
        linarith [mul_le_mul_of_nonneg_right h64 hL_ub_nn]
    by_cases hn4 : 4 ≤ x.1.n
    · have hgam : x.1.toInvDegCutData.targetGamma
          (UnifiedVertexCutData.toInvDegCutData_valid x.2) ≤
          (620000 * logM * Real.sqrt M_edge) ^ 2 := by
        rw [stInvDeg_targetGamma_eq_vertexCost x.1 x.2]
        have h1 := inducedMinorFree_gamma_balanced_le hbi hfree
          (unifProbMeasure x.1.n (by omega)) (stUnif_le_quarter hn4)
          (stInvDeg_cV_pos x.1 x.2) (by norm_num : (0 : ℝ) < 2)
          (stInvDeg_cV_bounds x.1 x.2 hbi).2.2
        have h2 : 80000 * (1536 * logM) ^ 2 * M_edge * 2 ≤
            (620000 * logM * Real.sqrt M_edge) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
          have : 0 ≤ logM ^ 2 * M_edge := by positivity
          nlinarith
        exact h1.trans h2
      have hγ_ub_ge1 : (1 : ℝ) ≤ (620000 * logM * Real.sqrt M_edge) ^ 2 := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt M_edge := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
        have : (1 : ℝ) ≤ 620000 * logM * Real.sqrt M_edge := by nlinarith
        nlinarith
      have hlin := master_linearize_outBnd_add32 x.1.toDigraph (Output.cutSet (n := x.1.n) y5)
        (by omega) (by positivity) hγ_ub_ge1 hgam hδ_nn hcut_unr
      rw [Real.sqrt_sq (by positivity)] at hlin
      have hcoef : 5 * (180000000 * logM) * (620000 * logM * Real.sqrt M_edge) ≤
          (6 : ℝ) * 10 ^ 14 * Real.sqrt M_edge * logM ^ 2 := by
        have hnum : (5 : ℝ) * 180000000 * 620000 ≤ (6 : ℝ) * 10 ^ 14 := by norm_num
        have hnn : 0 ≤ Real.sqrt M_edge * logM ^ 2 := by positivity
        calc 5 * (180000000 * logM) * (620000 * logM * Real.sqrt M_edge)
            = ((5 : ℝ) * 180000000 * 620000) * (Real.sqrt M_edge * logM ^ 2) := by ring
          _ ≤ ((6 : ℝ) * 10 ^ 14) * (Real.sqrt M_edge * logM ^ 2) :=
              mul_le_mul_of_nonneg_right hnum hnn
          _ = (6 : ℝ) * 10 ^ 14 * Real.sqrt M_edge * logM ^ 2 := by ring
      have hmul := mul_le_mul_of_nonneg_right hcoef
        (Real.sqrt_nonneg (2 * (x.1.m : ℝ) + (x.1.n : ℝ)))
      linarith
    · have hcard : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y5)).card : ℝ) ≤ 3 := by
        have : (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y5)).card ≤ x.1.n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin x.1.n)
        exact_mod_cast (by omega : (x.1.toDigraph.outBoundary _).card ≤ 3)
      have hsqM : (1 : ℝ) ≤ Real.sqrt M_edge := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
      have hsqN : (1 : ℝ) ≤ Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by
          have h2 : (2 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast hn2
          have hm0 : (0 : ℝ) ≤ (x.1.m : ℝ) := Nat.cast_nonneg _
          linarith)
      have hprod : (1 : ℝ) ≤
          Real.sqrt M_edge * logM ^ 2 * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt M_edge * logM ^ 2 := by nlinarith
        nlinarith
      have hnd : 0 ≤ 33 * (x.1.n : ℝ) * x.1.δEff := by positivity
      have h3 : (3 : ℝ) ≤ (6 : ℝ) * 10 ^ 14 * (Real.sqrt M_edge * logM ^ 2 *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ))) :=
        (by norm_num : (3 : ℝ) ≤ (6 : ℝ) * 10 ^ 14).trans
          (le_mul_of_one_le_right (by positivity) hprod)
      linarith
  exact ⟨hacc.1.1, hacc.1.2.1, hbnd,
    master_minOutBoundary_to_componentSep hn2 hbi _ hacc.1.2.1 hbnd⟩

/-- **(UNRESTRICTED Almost-Linear `m^{1 + o(1)}` Corollary 2 — Generic Hereditary `L₁` Average
Distortion, ALL `D ≥ 1`!):**
ZERO cap on `D`, ZERO `Γ.Connected`, ZERO `4 ≤ n`, ZERO `√(log m)`! -/
theorem tMasterUnifiedVertexCutAlmostLinear_L1AvgDistortion (a : ℕ) :
    SolvesAlmostLinearMC
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {D : ℝ}, 1 ≤ D → HasHereditaryL1AvgDistortion Γ D →
            let γ := gammaKappa G π
              (vertexCostCapacities G (fun v => ((deg Γ v : ℝ) + 1)⁻¹) (fun _ => by positivity))
              (5 / 3)
            let B := (3 : ℝ) * 10 ^ 12 * D * Real.sqrt (max γ 1) *
                Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              33 * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCutAlmostLinear a).mono fun x y hacc => ?_
  dsimp only; intro Γ hbi D hD hL1
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  set π := unifProbMeasure x.1.n (by omega)
  set γ := gammaKappa x.1.toDigraph π
    (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
      (fun _ => by positivity)) (5 / 3)
  have hδ_nn : 0 ≤ x.1.δEff := (master_deltaEff_le_one x).1
  set L_ub := Real.sqrt (6 * (x.1.toInvDegCutData.targetGamma
      (UnifiedVertexCutData.toInvDegCutData_valid x.2) + x.1.δEff)) *
    Real.sqrt ((x.1.m : ℝ) + (x.1.n : ℝ)) + x.1.δEff
  have hL_ub_nn : 0 ≤ L_ub := by dsimp only [L_ub]; positivity
  have hbnd : min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      (3 : ℝ) * 10 ^ 12 * D * Real.sqrt (max γ 1) *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) + 33 * (x.1.n : ℝ) * x.1.δEff :=
    master_branch5_le hacc fun y5 hy5 => by
    obtain ⟨hl, hbal5, hB_branch, _, hcl2⟩ := hy5 Γ hbi
    refine ⟨hl, by omega, ?_⟩
    have hcut_unr : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y5)).card : ℝ) ≤
        400000000000 * D * L_ub + 32 * (x.1.n : ℝ) * x.1.δEff := by
      by_cases hD_cap : 2 * Real.exp (2065 * D) < (2 ^ Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) / 32
      · have h1 := hcl2 hD hL1 hD_cap
        have hnd : 0 ≤ 32 * (x.1.n : ℝ) * x.1.δEff := by positivity
        linarith
      · push Not at hD_cap
        have hpow_le : (2 : ℝ) ^ Nat.sqrt (Nat.clog 2 x.1.n) ≤ 64 * Real.exp (2065 * D) := by
          have hcast : ((2 ^ Nat.sqrt (Nat.clog 2 x.1.n) : ℕ) : ℝ) =
              (2 : ℝ) ^ Nat.sqrt (Nat.clog 2 x.1.n) := by push_cast; rfl
          linarith
        have hlog_le : (Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) * Real.log 2 ≤
            6 * Real.log 2 + 2065 * D := by
          have h1 := Real.log_le_log (by positivity) hpow_le
          rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)),
            Real.log_exp] at h1
          have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
            rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
          linarith
        have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hlog2_lt : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hsq_le : (Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) ≤ 4142 * D := by
          have hsnn : (0 : ℝ) ≤ (Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hfac := (master_dualSignFactor_le_sqrt_clog hn2 hbi).trans (by linarith :
          76 + 2 * (Nat.sqrt (Nat.clog 2 x.1.n) : ℝ) ≤ 8360 * D)
        have h64 : 64 * dualSignEdgeFactor x.1.m (10240 / 9) ≤ 400000000000 * D := by linarith
        linarith [mul_le_mul_of_nonneg_right h64 hL_ub_nn]
    by_cases hn4 : 4 ≤ x.1.n
    · have hgam : x.1.toInvDegCutData.targetGamma
          (UnifiedVertexCutData.toInvDegCutData_valid x.2) ≤ 2 * max γ 1 :=
        (master_targetGamma_le_two_invDeg x.1 x.2 hn4 hbi).trans
          (mul_le_mul_of_nonneg_left (le_max_left γ 1) (by norm_num))
      have hγ_ub_ge1 : (1 : ℝ) ≤ 2 * max γ 1 := by linarith [le_max_right γ 1]
      have hlin := master_linearize_outBnd_add32 x.1.toDigraph (Output.cutSet (n := x.1.n) y5)
        (by omega) (by positivity) hγ_ub_ge1 hgam hδ_nn hcut_unr
      have hsq2 : Real.sqrt (2 * max γ 1) ≤ (3 / 2 : ℝ) * Real.sqrt (max γ 1) := by
        rw [Real.sqrt_mul (by norm_num)]
        have h2 : Real.sqrt 2 ≤ 3 / 2 :=
          (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq
            (Real.sqrt_sq (by norm_num))
        exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      have hcoef : 5 * (400000000000 * D) * Real.sqrt (2 * max γ 1) ≤
          (3 : ℝ) * 10 ^ 12 * D * Real.sqrt (max γ 1) := by
        have h1 := mul_le_mul_of_nonneg_left hsq2 (by positivity : (0 : ℝ) ≤ 5 * (400000000000 * D))
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef
        (Real.sqrt_nonneg (2 * (x.1.m : ℝ) + (x.1.n : ℝ)))
      linarith
    · have hcard : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y5)).card : ℝ) ≤ 3 := by
        have : (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y5)).card ≤ x.1.n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin x.1.n)
        exact_mod_cast (by omega : (x.1.toDigraph.outBoundary _).card ≤ 3)
      have hsqG : (1 : ℝ) ≤ Real.sqrt (max γ 1) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_max_right γ 1))
      have hsqN : (1 : ℝ) ≤ Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by
          have h2 : (2 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast hn2
          have hm0 : (0 : ℝ) ≤ (x.1.m : ℝ) := Nat.cast_nonneg _
          linarith)
      have hprod : (1 : ℝ) ≤
          D * Real.sqrt (max γ 1) * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
        have h1 : (1 : ℝ) ≤ D * Real.sqrt (max γ 1) := by nlinarith
        nlinarith
      have hnd : 0 ≤ 33 * (x.1.n : ℝ) * x.1.δEff := by positivity
      have h3 : (3 : ℝ) ≤ (3 : ℝ) * 10 ^ 12 * (D * Real.sqrt (max γ 1) *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ))) :=
        (by norm_num : (3 : ℝ) ≤ (3 : ℝ) * 10 ^ 12).trans
          (le_mul_of_one_le_right (by positivity) hprod)
      linarith
  exact ⟨hacc.1.1, hacc.1.2.1, hbnd,
    master_minOutBoundary_to_componentSep hn2 hbi _ hacc.1.2.1 hbnd⟩

/-- **(UNRESTRICTED Almost-Linear `m^{1 + o(1)}` Corollary 3 — Hereditary Line Average Distortion
+ Spread `Δ₀`, ALL `D ≥ 1`!):**
ZERO cap on `D`, ZERO `Γ.Connected`, ZERO `4 ≤ n`, ZERO `√(log m)`! -/
theorem tMasterUnifiedVertexCutAlmostLinear_lineAvgDistortion_spread (a : ℕ) :
    SolvesAlmostLinearMC
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {D Δ₀ : ℝ}, 1 ≤ D → 0 < Δ₀ → HasHereditaryLineAvgDistortion Γ D →
            (∀ (k : ℕ) (ι : Fin k ↪ Fin u.n) (μ : ProbMeasure k),
              (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
              (Γ.comap ι).Connected →
              let c' : Fin k → ℝ := fun i => ((deg Γ (ι i) : ℝ) + 1)⁻¹ * μ i / π (ι i)
              ∃ ℓ : Fin k → ℝ, (∀ i, 0 ≤ ℓ i) ∧
                (∑ i : Fin k, c' i * (ℓ i) ^ 2 ≤ 1) ∧
                Δ₀ ≤ avgVertexDist (Γ.comap ι) μ ℓ) →
            let B := (6 : ℝ) * 10 ^ 12 * D * max (D / Δ₀) 1 *
                Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              33 * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCutAlmostLinear_L1AvgDistortion a).mono fun x y hacc => ?_
  dsimp only; intro Γ hbi D Δ₀ hD hΔ₀ hline hspread
  obtain ⟨hl, hbal, hcut, _⟩ := hacc Γ hbi hD hline.toL1
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  set π := unifProbMeasure x.1.n (by omega)
  have hpi2 : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := fun v => by
    unfold π unifProbMeasure; dsimp only
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
  have hγ_le : gammaKappa x.1.toDigraph π
      (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
        (fun _ => by positivity)) (5 / 3) ≤ 4 * D ^ 2 / Δ₀ ^ 2 := by
    refine gamma_balanced_le_of_lineAvgDistortion hbi π hpi2 (fun _ => by positivity)
      hΔ₀ (by linarith) fun k ι μ hμ hconn => ?_
    obtain ⟨ℓ, hℓ, hbud, havg⟩ := hspread k ι μ hμ hconn
    obtain ⟨g, hLip, hspr⟩ := hline k ι μ ℓ hconn hℓ
    exact ⟨ℓ, g, hℓ, hbud, havg, hLip, hspr⟩
  have hmax_le : max (gammaKappa x.1.toDigraph π
      (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
        (fun _ => by positivity)) (5 / 3)) 1 ≤ (2 * max (D / Δ₀) 1) ^ 2 := by
    refine max_le (hγ_le.trans ?_) ?_
    · rw [show 4 * D ^ 2 / Δ₀ ^ 2 = (2 * (D / Δ₀)) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) 2
    · have : (1 : ℝ) ≤ 2 * max (D / Δ₀) 1 := by linarith [le_max_right (D / Δ₀) 1]
      nlinarith
  have hsq_le : Real.sqrt (max (gammaKappa x.1.toDigraph π
      (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
        (fun _ => by positivity)) (5 / 3)) 1) ≤ 2 * max (D / Δ₀) 1 :=
    (Real.sqrt_le_sqrt hmax_le).trans_eq (Real.sqrt_sq (by linarith [le_max_right (D / Δ₀) 1]))
  have hB : min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      (6 : ℝ) * 10 ^ 12 * D * max (D / Δ₀) 1 *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) + 33 * (x.1.n : ℝ) * x.1.δEff := by
    have hmul : (3 : ℝ) * 10 ^ 12 * D *
        Real.sqrt (max (gammaKappa x.1.toDigraph π
          (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
            (fun _ => by positivity)) (5 / 3)) 1) *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) ≤
        (6 : ℝ) * 10 ^ 12 * D * max (D / Δ₀) 1 *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ (3 : ℝ) * 10 ^ 12 * D))
        (Real.sqrt_nonneg (2 * (x.1.m : ℝ) + (x.1.n : ℝ)))
      exact h1.trans_eq (by ring)
    linarith
  exact ⟨hl, hbal, hB, master_minOutBoundary_to_componentSep hn2 hbi _ hbal hB⟩

/-- **(Almost-Linear `m^{1 + o(1)}` Corollary 4 — SINGLE UNIFIED `∀ d ≥ 2` Mixed Ball–Sphere!):**
inheriting directly from `MasterCutAccepts`! -/
theorem tMasterUnifiedVertexCutAlmostLinear_allDim_mixedBallSphere (a : ℕ) :
    SolvesAlmostLinearMC
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ {d : ℕ}, 2 ≤ d →
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          (∀ v : Fin u.n, u.degOut v = deg Γ v) →
          IsMixedBallSphereGraph d Γ →
          let D : ℝ := ∑ v : Fin u.n, ((deg Γ v : ℝ) + 1)
          let B := masterMixConst * D ^ ((1 : ℝ) / d) * (u.n : ℝ) ^ (1 - (2 : ℝ) / d) *
              Real.sqrt (Real.log (8 * D / (u.n : ℝ))) +
            masterMixDeltaConst * (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCutAlmostLinear a).mono fun x y hacc => ?_
  dsimp only; intro hn4 d hd2 Γ hbi hdeg hmix
  have hbnd := master_accepts_allDim_mixedBallSphere x y hacc.1 hn4 hd2 hbi hdeg hmix
  exact ⟨hacc.1.1, hacc.1.2.1, hbnd,
    master_minOutBoundary_to_componentSep x.2.n_ge_two hbi _ hacc.1.2.1 hbnd⟩

/-- **(Almost-Linear `m^{1 + o(1)}` Corollary 5 — SINGLE UNIFIED `∀ d ≥ 2` Ball Graphs!):**
inheriting directly from `MasterCutAccepts`! -/
theorem tMasterUnifiedVertexCutAlmostLinear_allDim_ballGraph (a : ℕ) :
    SolvesAlmostLinearMC
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ {d : ℕ}, 2 ≤ d →
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          (∀ v : Fin u.n, u.degOut v = deg Γ v) →
          IsBallGraph d Γ →
          let D : ℝ := ∑ v : Fin u.n, ((deg Γ v : ℝ) + 1)
          let B := masterMixConst * D ^ ((1 : ℝ) / d) * (u.n : ℝ) ^ (1 - (2 : ℝ) / d) *
              Real.sqrt (Real.log (8 * D / (u.n : ℝ))) +
            masterMixDeltaConst * (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a :=
  (tMasterUnifiedVertexCutAlmostLinear_allDim_mixedBallSphere a).mono
    fun _ _ hacc hn4 _ hd2 Γ hbi hdeg hball =>
      hacc hn4 hd2 Γ hbi hdeg hball.isMixedBallSphereGraph

end MasterCorollaries

end BlockFlow.Word.DirectedSpectral
