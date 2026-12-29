import BlockFlow.Word.Program.RefineRegion.ExtraCfg
import BlockFlow.Word.Params
import BlockFlow.Word.Setup

/-!
# Compiled linear-time primitives for `compiledRefine`

Store-free `VerifiedRegion`s for:
- `rangeGuardOK` (linear in `primal.length`)
- `splitNumerators` (linear in `m`)
- `sliceNat` and `sliceParts` (linear in slice length)
- `concat3Parts` (linear in total length)
- `extractPriceWords` (linear in `L + J`)
- `mkParamsInput` (`O(1)`)
- `mkSetupWords` (linear in `n + m + J + setupStaticLen + cutsLen + stageLen`)
-/

set_option autoImplicit false
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.RefineRegion.Primitives

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio Engine.FlagRetry.Glue
open MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Word BlockFlow.Word.Setup BlockFlow.Word.StageRegion
open BlockFlow.Word.Trial.HeadCopy BlockFlow.Word.Trial.ContextLoop
open BlockFlow.Word.Program
open BlockFlow.Word.Program.RefineRegion.CopyFullCtx
open BlockFlow.Word.Program.RefineRegion.ExtraCfg

/-! ## 1. Range guard (`rangeGuardOK`) -/

private def guardStep (acc : (ℕ × ℕ × ℕ) × ℕ) (v : ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  (acc.1, if acc.1.1 ≤ acc.1.2.1 * v ∧ v ≤ acc.1.2.2 * acc.1.1 then acc.2 else 0)

private theorem foldl_guardStep (S B25 B10 : ℕ) (xs : List ℕ) (f : ℕ) :
    xs.foldl guardStep ((S, B25, B10), f) =
      ((S, B25, B10),
        if xs.all (fun v => decide (S ≤ B25 * v ∧ v ≤ B10 * S)) then f else 0) := by
  induction xs generalizing f with
  | nil => simp
  | cons v xs ih =>
    rw [List.foldl_cons, List.all_cons]
    have hstep : guardStep ((S, B25, B10), f) v =
        ((S, B25, B10), if S ≤ B25 * v ∧ v ≤ B10 * S then f else 0) := rfl
    rw [hstep]
    by_cases hv : S ≤ B25 * v ∧ v ≤ B10 * S
    · simp only [hv, and_self, ite_true, decide_true, Bool.true_and]
      exact ih f
    · simp only [hv, ite_false, decide_false, Bool.false_and, Bool.false_eq_true]
      rw [ih 0]
      split_ifs <;> rfl

private def guardPlan :
    Algorithm (fun x : (ℕ × ℕ × ℕ) × List ℕ =>
      (x, if x.2.all (fun v => decide (x.1.1 ≤ x.1.2.1 * v ∧ v ≤ x.1.2.2 * x.1.1)) then 1 else 0)) :=
  let p : Algorithm (fun z : List ℕ × ((ℕ × ℕ × ℕ) × ℕ) =>
      (z.1, z.1.foldl guardStep z.2)) :=
    ⟨Kernel.fold _, (fun z => z.1.length + 1),
      (Kernel.fold_correct _).refine (fun _ _ h => Prod.ext h.1 h.2)⟩
  ((p.prepare (fun x : (ℕ × ℕ × ℕ) × List ℕ => (x.2, (x.1, 1)))).map
    (fun z => ((z.2.1, z.1), z.2.2))).congr (fun x => by
      dsimp only
      rw [foldl_guardStep])

private def guardWork (x : (ℕ × ℕ × ℕ) × List ℕ) : ℕ := x.2.length + 3
private instance : Growth guardWork := by unfold guardWork; infer_instance

private theorem guardPlan_cost (x : (ℕ × ℕ × ℕ) × List ℕ) : guardPlan.cost x ≤ guardWork x := by
  change 1 + (x.2.length + 1) + 1 ≤ x.2.length + 3
  omega

noncomputable def rangeGuardRegion :
    VerifiedRegion (fun x : (ℕ × ℕ × ℕ) × List ℕ =>
      (x, if x.2.all (fun v => decide (x.1.1 ≤ x.1.2.1 * v ∧ v ≤ x.1.2.2 * x.1.1))
          then (1 : ℕ) else 0)) :=
  verified_bounded(guardPlan, guardWork, guardPlan_cost)

theorem rangeGuardRegion_cost (x : (ℕ × ℕ × ℕ) × List ℕ) :
    rangeGuardRegion.plan.cost x = x.2.length + 3 := rfl

/-! ## 2. Split numerators (`splitNumerators`) -/

private def splitNumPlan :
    Algorithm (fun x : (ℕ × ℕ × ℕ) × List ℕ =>
      (x, (List.range (2 * x.1.1)).map fun i => x.1.2.2 * Coordinates.read x.2 i / x.1.2.1)) :=
  Algorithm.fillRows (fun x : (ℕ × ℕ × ℕ) × List ℕ => 2 * x.1.1)
    (fun x i => x.1.2.2 * Coordinates.read x.2 i / x.1.2.1)

private def splitNumWork (x : (ℕ × ℕ × ℕ) × List ℕ) : ℕ := 6 * x.1.1 + 4
private instance : Growth splitNumWork := by unfold splitNumWork; infer_instance

private theorem splitNumPlan_cost (x : (ℕ × ℕ × ℕ) × List ℕ) :
    splitNumPlan.cost x ≤ splitNumWork x := by
  change 2 * x.1.1 + 1 + (2 * (2 * x.1.1) + 3) ≤ 6 * x.1.1 + 4
  omega

noncomputable def splitNumeratorsRegion :
    VerifiedRegion (fun x : (ℕ × ℕ × ℕ) × List ℕ =>
      (x, (List.range (2 * x.1.1)).map fun i => x.1.2.2 * Coordinates.read x.2 i / x.1.2.1)) :=
  verified_bounded(splitNumPlan, splitNumWork, splitNumPlan_cost)

theorem splitNumeratorsRegion_cost (x : (ℕ × ℕ × ℕ) × List ℕ) :
    splitNumeratorsRegion.plan.cost x = 6 * x.1.1 + 4 := rfl

/-! ## 3. Indexed slices and 3-way list concatenation -/

private def sliceNatPlan :
    Algorithm (fun x : (ℕ × ℕ) × List ℕ =>
      (x, (List.range x.1.2).map fun i => Coordinates.read x.2 (x.1.1 + i))) :=
  Algorithm.fillRows (fun x : (ℕ × ℕ) × List ℕ => x.1.2)
    (fun x i => Coordinates.read x.2 (x.1.1 + i))

private def sliceNatWork (x : (ℕ × ℕ) × List ℕ) : ℕ := 3 * x.1.2 + 4
private instance : Growth sliceNatWork := by unfold sliceNatWork; infer_instance

private theorem sliceNatPlan_cost (x : (ℕ × ℕ) × List ℕ) :
    sliceNatPlan.cost x ≤ sliceNatWork x := by
  change x.1.2 + 1 + (2 * x.1.2 + 3) ≤ 3 * x.1.2 + 4
  omega

noncomputable def sliceNatRegion :
    VerifiedRegion (fun x : (ℕ × ℕ) × List ℕ =>
      (x, (List.range x.1.2).map fun i => Coordinates.read x.2 (x.1.1 + i))) :=
  verified_bounded(sliceNatPlan, sliceNatWork, sliceNatPlan_cost)

theorem sliceNatRegion_cost (x : (ℕ × ℕ) × List ℕ) :
    sliceNatRegion.plan.cost x = 3 * x.1.2 + 4 := rfl

private def slicePartsPlan :
    Algorithm (fun x : (ℕ × ℕ) × List Parts =>
      (x, (List.range x.1.2).map fun i => Coordinates.read x.2 (x.1.1 + i))) :=
  Algorithm.fillRows (fun x : (ℕ × ℕ) × List Parts => x.1.2)
    (fun x i => Coordinates.read x.2 (x.1.1 + i))

private def slicePartsWork (x : (ℕ × ℕ) × List Parts) : ℕ := 3 * x.1.2 + 4
private instance : Growth slicePartsWork := by unfold slicePartsWork; infer_instance

private theorem slicePartsPlan_cost (x : (ℕ × ℕ) × List Parts) :
    slicePartsPlan.cost x ≤ slicePartsWork x := by
  change x.1.2 + 1 + (2 * x.1.2 + 3) ≤ 3 * x.1.2 + 4
  omega

noncomputable def slicePartsRegion :
    VerifiedRegion (fun x : (ℕ × ℕ) × List Parts =>
      (x, (List.range x.1.2).map fun i => Coordinates.read x.2 (x.1.1 + i))) :=
  verified_bounded(slicePartsPlan, slicePartsWork, slicePartsPlan_cost)

theorem slicePartsRegion_cost (x : (ℕ × ℕ) × List Parts) :
    slicePartsRegion.plan.cost x = 3 * x.1.2 + 4 := rfl

private def concat3Entry (x : List Parts × List Parts × List Parts) (i : ℕ) : Parts :=
  if i < x.1.length then Coordinates.read x.1 i
  else if i < x.1.length + x.2.1.length then Coordinates.read x.2.1 (i - x.1.length)
  else Coordinates.read x.2.2 (i - x.1.length - x.2.1.length)

private theorem concat3_eq (x : List Parts × List Parts × List Parts) :
    (List.range (x.1.length + x.2.1.length + x.2.2.length)).map (concat3Entry x) =
      x.1 ++ x.2.1 ++ x.2.2 := by
  apply List.ext_getElem
  · simp [Nat.add_assoc]
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range, concat3Entry]
    by_cases h1 : i < x.1.length
    · rw [if_pos h1, List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
      simp [Coordinates.read, List.getElem?_eq_getElem h1]
    · rw [if_neg h1]
      by_cases h2 : i < x.1.length + x.2.1.length
      · rw [if_pos h2, List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        simp [Coordinates.read, List.getElem?_eq_getElem (by omega : i - x.1.length < x.2.1.length)]
      · rw [if_neg h2, List.getElem_append_right (by simp; omega)]
        have h3 : i - x.1.length - x.2.1.length < x.2.2.length := by simp at hj; omega
        have hsub : i - (x.1 ++ x.2.1).length = i - x.1.length - x.2.1.length := by
          simp; omega
        simp only [Coordinates.read, List.getElem?_eq_getElem h3, Option.getD_some]
        congr 1
        exact hsub.symm

private def concat3Plan :
    Algorithm (fun x : List Parts × List Parts × List Parts => (x, x.1 ++ x.2.1 ++ x.2.2)) :=
  (Algorithm.fillRows (fun x : List Parts × List Parts × List Parts =>
      x.1.length + x.2.1.length + x.2.2.length) concat3Entry).congr
    (fun x => Prod.ext rfl (concat3_eq x))

private def concat3Work (x : List Parts × List Parts × List Parts) : ℕ :=
  3 * (x.1.length + x.2.1.length + x.2.2.length) + 4
private instance : Growth concat3Work := by unfold concat3Work; infer_instance

private theorem concat3Plan_cost (x : List Parts × List Parts × List Parts) :
    concat3Plan.cost x ≤ concat3Work x := by
  change x.1.length + x.2.1.length + x.2.2.length + 1 +
      (2 * (x.1.length + x.2.1.length + x.2.2.length) + 3) ≤ _
  unfold concat3Work
  omega

noncomputable def concat3PartsRegion :
    VerifiedRegion (fun x : List Parts × List Parts × List Parts =>
      (x, x.1 ++ x.2.1 ++ x.2.2)) :=
  verified_bounded(concat3Plan, concat3Work, concat3Plan_cost)

theorem concat3PartsRegion_cost (x : List Parts × List Parts × List Parts) :
    concat3PartsRegion.plan.cost x = 3 * (x.1.length + x.2.1.length + x.2.2.length) + 4 := rfl

/-! ## 4. Extracting normalized price words from `List ColumnState` -/

private def extractPricePlan :
    Algorithm (fun x : (ℕ × ℕ) × List ColumnState =>
      (x, (List.range (x.1.1 + x.1.2)).map fun i =>
        FixedGrid.normalize (Storage.read x.2 i).1)) :=
  Algorithm.fillRows (fun x : (ℕ × ℕ) × List ColumnState => x.1.1 + x.1.2)
    (fun x i => FixedGrid.normalize (Storage.read x.2 i).1)

private def extractPriceWork (x : (ℕ × ℕ) × List ColumnState) : ℕ :=
  3 * (x.1.1 + x.1.2) + 4
private instance : Growth extractPriceWork := by unfold extractPriceWork; infer_instance

private theorem extractPricePlan_cost (x : (ℕ × ℕ) × List ColumnState) :
    extractPricePlan.cost x ≤ extractPriceWork x := by
  change x.1.1 + x.1.2 + 1 + (2 * (x.1.1 + x.1.2) + 3) ≤ 3 * (x.1.1 + x.1.2) + 4
  omega

set_option maxHeartbeats 1000000 in
noncomputable def extractPriceWordsRegion :
    VerifiedRegion (fun x : (ℕ × ℕ) × List ColumnState =>
      (x, (List.range (x.1.1 + x.1.2)).map fun i =>
        FixedGrid.normalize (Storage.read x.2 i).1)) :=
  verified_bounded(extractPricePlan, extractPriceWork, extractPricePlan_cost)

theorem extractPriceWordsRegion_cost (x : (ℕ × ℕ) × List ColumnState) :
    extractPriceWordsRegion.plan.cost x = 3 * (x.1.1 + x.1.2) + 4 := rfl

/-! ## 5. Building `Setup.PointWords` and `Setup.Words` without duplicating `Store` -/

/-- Input needed to construct `Setup.Words` while retaining all borrowed fields. -/
abbrev SetupPrepIn :=
  Setup.StaticWords × StageRegion.PointWords × StageRegion.BlockStageWords ×
  Setup.CutWords × ℕ × Params.Output × StepScaleWords × ResScaleWords × FineScaleWords

def setupPrepFn (x : SetupPrepIn) : Setup.Words :=
  let st := x.1
  let n := st.1.1
  let m := st.1.2.1
  let J := st.1.2.2.1
  let primal := x.2.1.1
  let prices := x.2.1.2
  let stage := x.2.2.1
  let cuts := x.2.2.2.1
  let S := x.2.2.2.2.1
  let y := x.2.2.2.2.2.1
  let ss := x.2.2.2.2.2.2.1
  let rs := x.2.2.2.2.2.2.2.1
  let fs := x.2.2.2.2.2.2.2.2
  let pt : Setup.PointWords :=
    (S,
     ((List.range m).map (Coordinates.read primal),
      (List.range m).map (fun i => Coordinates.read primal (m + i)),
      (List.range J).map (fun j => Coordinates.read primal (2 * m + j))),
     ((List.range n).map (Coordinates.read prices),
      (List.range m).map (fun i => Coordinates.read prices (n + i)),
      (List.range J).map (fun j => Coordinates.read prices (n + m + j))))
  let sw : Setup.StageWords := (stage.1, stage.2.1 ++ stage.2.2.1 ++ stage.2.2.2)
  let tauRatio : Ratio := ((stage.1.1, 0), stage.1.2)
  let ctxSc : BlockStep.CtxScalars :=
    (ss.1, ss.2.1, ss.2.2.1, (y.h, y.alpha, tauRatio), (y.radius, y.omega, y.rho))
  let resW : Setup.ResWords :=
    ((y.n, rs.1.1, rs.1.2), (rs.2.1.1, rs.2.1.2.1, y.n * rs.2.1.2.2), rs.2.2)
  let fineW : Setup.FineWords := (fs.1, ((1, 0), 4 * y.n), fs.2)
  let scales : Setup.ScaleWords :=
    (y.n, ctxSc, (ss.2.2.2, y.mu), (y.stepH, y.stepAlpha), y.head, fineW)
  (st, pt, sw, cuts, scales, resW)

/-- Split `primal : List ℕ` into `(flow, slack, load)` while retaining `primal`. -/
noncomputable def splitPrimalRegion :
    VerifiedRegion (fun x : (ℕ × ℕ) × List ℕ =>
      (x,
        ((List.range x.1.1).map (Coordinates.read x.2),
         (List.range x.1.1).map (fun i => Coordinates.read x.2 (x.1.1 + i)),
         (List.range x.1.2).map (fun j => Coordinates.read x.2 (2 * x.1.1 + j))))) :=
  let a1 : VerifiedRegion (fun x : (ℕ × ℕ) × List ℕ => (((0, x.1.1), x.2), x.1)) :=
    verified_action(fun x : (ℕ × ℕ) × List ℕ => (((0, x.1.1), x.2), x.1))
  let a2 : VerifiedRegion (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) × (ℕ × ℕ) =>
      (((z.2.1, z.2.1), z.1.1.2), (z.2, z.1.2))) :=
    verified_action(fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) × (ℕ × ℕ) =>
      (((z.2.1, z.2.1), z.1.1.2), (z.2, z.1.2)))
  let a3 : VerifiedRegion (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) × ((ℕ × ℕ) × List ℕ) =>
      (((2 * z.2.1.1, z.2.1.2), z.1.1.2), (z.2.1, z.2.2, z.1.2))) :=
    verified_action(fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) × ((ℕ × ℕ) × List ℕ) =>
      (((2 * z.2.1.1, z.2.1.2), z.1.1.2), (z.2.1, z.2.2, z.1.2)))
  let a4 : VerifiedRegion (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) × ((ℕ × ℕ) × List ℕ × List ℕ) =>
      ((z.2.1, z.1.1.2), (z.2.2.1, z.2.2.2, z.1.2))) :=
    verified_action(fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) × ((ℕ × ℕ) × List ℕ × List ℕ) =>
      ((z.2.1, z.1.1.2), (z.2.2.1, z.2.2.2, z.1.2)))
  ((((((a1.thenDo (sliceNatRegion.first (ℕ × ℕ))).thenDo a2).thenDo
    (sliceNatRegion.first ((ℕ × ℕ) × List ℕ))).thenDo a3).thenDo
    (sliceNatRegion.first ((ℕ × ℕ) × List ℕ × List ℕ))).thenDo a4).congr (fun x => by
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))
      simp only [Nat.zero_add])

theorem splitPrimalRegion_cost (x : (ℕ × ℕ) × List ℕ) :
    splitPrimalRegion.plan.cost x ≤ 6 * x.1.1 + 3 * x.1.2 + 20 := by
  change 1 + sliceNatWork ((0, x.1.1), x.2) + 1 +
      sliceNatWork ((x.1.1, x.1.1), x.2) + 1 +
      sliceNatWork ((2 * x.1.1, x.1.2), x.2) + 1 ≤ _
  unfold sliceNatWork
  dsimp only
  omega

/-- Split `prices : List Parts` into `(yBal, yCap, yLoad)` while retaining `prices`. -/
noncomputable def splitPricesRegion :
    VerifiedRegion (fun x : (ℕ × ℕ × ℕ) × List Parts =>
      (x,
        ((List.range x.1.1).map (Coordinates.read x.2),
         (List.range x.1.2.1).map (fun i => Coordinates.read x.2 (x.1.1 + i)),
         (List.range x.1.2.2).map (fun j => Coordinates.read x.2 (x.1.1 + x.1.2.1 + j))))) :=
  let a1 : VerifiedRegion (fun x : (ℕ × ℕ × ℕ) × List Parts => (((0, x.1.1), x.2), x.1)) :=
    verified_action(fun x : (ℕ × ℕ × ℕ) × List Parts => (((0, x.1.1), x.2), x.1))
  let a2 : VerifiedRegion (fun z : (((ℕ × ℕ) × List Parts) × List Parts) × (ℕ × ℕ × ℕ) =>
      (((z.2.1, z.2.2.1), z.1.1.2), (z.2, z.1.2))) :=
    verified_action(fun z : (((ℕ × ℕ) × List Parts) × List Parts) × (ℕ × ℕ × ℕ) =>
      (((z.2.1, z.2.2.1), z.1.1.2), (z.2, z.1.2)))
  let a3 : VerifiedRegion (fun z : (((ℕ × ℕ) × List Parts) × List Parts) × ((ℕ × ℕ × ℕ) × List Parts) =>
      (((z.2.1.1 + z.2.1.2.1, z.2.1.2.2), z.1.1.2), (z.2.1, z.2.2, z.1.2))) :=
    verified_action(fun z : (((ℕ × ℕ) × List Parts) × List Parts) × ((ℕ × ℕ × ℕ) × List Parts) =>
      (((z.2.1.1 + z.2.1.2.1, z.2.1.2.2), z.1.1.2), (z.2.1, z.2.2, z.1.2)))
  let a4 : VerifiedRegion (fun z :
        (((ℕ × ℕ) × List Parts) × List Parts) × ((ℕ × ℕ × ℕ) × List Parts × List Parts) =>
      ((z.2.1, z.1.1.2), (z.2.2.1, z.2.2.2, z.1.2))) :=
    verified_action(fun z :
        (((ℕ × ℕ) × List Parts) × List Parts) × ((ℕ × ℕ × ℕ) × List Parts × List Parts) =>
      ((z.2.1, z.1.1.2), (z.2.2.1, z.2.2.2, z.1.2)))
  ((((((a1.thenDo (slicePartsRegion.first (ℕ × ℕ × ℕ))).thenDo a2).thenDo
    (slicePartsRegion.first ((ℕ × ℕ × ℕ) × List Parts))).thenDo a3).thenDo
    (slicePartsRegion.first ((ℕ × ℕ × ℕ) × List Parts × List Parts))).thenDo a4).congr (fun x => by
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))
      simp only [Nat.zero_add])

theorem splitPricesRegion_cost (x : (ℕ × ℕ × ℕ) × List Parts) :
    splitPricesRegion.plan.cost x ≤ 3 * (x.1.1 + x.1.2.1 + x.1.2.2) + 20 := by
  change 1 + slicePartsWork ((0, x.1.1), x.2) + 1 +
      slicePartsWork ((x.1.1, x.1.2.1), x.2) + 1 +
      slicePartsWork ((x.1.1 + x.1.2.1, x.1.2.2), x.2) + 1 ≤ _
  unfold slicePartsWork
  dsimp only
  omega

/-- Pure scalar assembly of `(ScaleWords × Setup.ResWords)`. -/
private abbrev ScaleIn :=
  (ℕ × ℕ) × Params.Output × StepScaleWords × ResScaleWords × FineScaleWords

private def mkScalesRes (z : ScaleIn) : Setup.ScaleWords × Setup.ResWords :=
  let tau := z.1
  let y := z.2.1
  let ss := z.2.2.1
  let rs := z.2.2.2.1
  let fs := z.2.2.2.2
  let tauRatio : Ratio := ((tau.1, 0), tau.2)
  let ctxSc : BlockStep.CtxScalars :=
    (ss.1, ss.2.1, ss.2.2.1, (y.h, y.alpha, tauRatio), (y.radius, y.omega, y.rho))
  let resW : Setup.ResWords :=
    ((y.n, rs.1.1, rs.1.2), (rs.2.1.1, rs.2.1.2.1, y.n * rs.2.1.2.2), rs.2.2)
  let fineW : Setup.FineWords := (fs.1, ((1, 0), 4 * y.n), fs.2)
  let scales : Setup.ScaleWords :=
    (y.n, ctxSc, (ss.2.2.2, y.mu), (y.stepH, y.stepAlpha), y.head, fineW)
  (scales, resW)

set_option maxHeartbeats 2000000 in
private noncomputable def mkScalesResRegion :
    VerifiedRegion (fun z : ScaleIn => (z, mkScalesRes z)) :=
  verified_action(fun z : ScaleIn => (z, mkScalesRes z))

private theorem count_rows {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] :
    Layout.count (A := List (A × B)) = 1 := rfl

private theorem take_left_range (s a b : ℕ) : (List.range' s (a + b)).take a = List.range' s a := by
  rw [← List.range'_append_1]
  exact List.take_left' (by simp)

private theorem drop_left_range (s a b : ℕ) :
    (List.range' s (a + b)).drop a = List.range' (s + a) b := by
  rw [← List.range'_append_1]
  exact List.drop_left' (by simp)

private theorem nodup_range1 (s n : ℕ) : (List.range' s n).Nodup := List.nodup_range'

macro "lwires" : tactic => `(tactic|
  (try simp (config := {zetaDelta := true}) only [Wire.pair, Wire.fst, Wire.snd, Wire.id,
      Wire.zero, count_pair, count_nat, count_list, count_rows, List.range_eq_range',
      take_range'_min, List.drop_range', List.take_append, List.drop_append,
      List.length_range', take_left_range, drop_left_range, Nat.add_zero, Nat.zero_add,
      List.append_nil, List.nil_append]
   try simp only [List.nodup_append, nodup_range1, List.mem_append, List.mem_range'_1,
      List.nodup_nil, true_and, and_true]
   repeat' (first | exact nodup_range1 _ _ | apply And.intro | intro _)
   all_goals omega))

/-! ## 5b. Polymorphic O(1)-compile-time routing combinators -/

noncomputable def swapRegion (A B : Type) [Layout A] [Layout B] [Formalgo.Code A ℕ]
    [Formalgo.Code B ℕ] : VerifiedRegion (fun x : A × B => (x.2, x.1)) :=
  let w : Wire (fun x : A × B => (x.2, x.1)) := (Wire.id (A × B)).snd.pair (Wire.id (A × B)).fst
  wired w (by unfold w; lwires)

theorem swapRegion_cost (A B : Type) [Layout A] [Layout B] [Formalgo.Code A ℕ]
    [Formalgo.Code B ℕ] (x : A × B) : (swapRegion A B).plan.cost x = 1 := rfl

noncomputable def assocLR (A B C : Type) [Layout A] [Layout B] [Layout C]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Formalgo.Code C ℕ] :
    VerifiedRegion (fun x : (A × B) × C => (x.1.1, x.1.2, x.2)) :=
  let w : Wire (fun x : (A × B) × C => (x.1.1, x.1.2, x.2)) :=
    let id := Wire.id ((A × B) × C)
    id.fst.fst.pair (id.fst.snd.pair id.snd)
  wired w (by unfold w; lwires)

theorem assocLR_cost (A B C : Type) [Layout A] [Layout B] [Layout C]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Formalgo.Code C ℕ] (x : (A × B) × C) :
    (assocLR A B C).plan.cost x = 1 := rfl

noncomputable def assocRL (A B C : Type) [Layout A] [Layout B] [Layout C]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Formalgo.Code C ℕ] :
    VerifiedRegion (fun x : A × B × C => ((x.1, x.2.1), x.2.2)) :=
  let w : Wire (fun x : A × B × C => ((x.1, x.2.1), x.2.2)) :=
    let id := Wire.id (A × B × C)
    (id.fst.pair id.snd.fst).pair id.snd.snd
  wired w (by unfold w; lwires)

theorem assocRL_cost (A B C : Type) [Layout A] [Layout B] [Layout C]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Formalgo.Code C ℕ] (x : A × B × C) :
    (assocRL A B C).plan.cost x = 1 := rfl

noncomputable def secondRegion {A B : Type} (C : Type) [Layout A] [Layout B] [Layout C]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Formalgo.Code C ℕ]
    [Loader A] [Loader C] [Layout.MetricBound A] [Layout.MetricBound B] [Layout.MetricBound C]
    {f : A → B} (r : VerifiedRegion f) :
    VerifiedRegion (fun x : C × A => (x.1, f x.2)) :=
  (((swapRegion C A).thenDo (r.first C)).thenDo (swapRegion B C)).congr (fun _ => rfl)

theorem secondRegion_cost {A B : Type} (C : Type) [Layout A] [Layout B] [Layout C]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Formalgo.Code C ℕ]
    [Loader A] [Loader C] [Layout.MetricBound A] [Layout.MetricBound B] [Layout.MetricBound C]
    {f : A → B} (r : VerifiedRegion f) (x : C × A) :
    (secondRegion C r).plan.cost x = 1 + r.plan.cost x.2 + 1 := rfl

noncomputable def parRegion {A B C D : Type} [Layout A] [Layout B] [Layout C] [Layout D]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Formalgo.Code C ℕ] [Formalgo.Code D ℕ]
    [Loader A] [Loader B] [Loader C] [Layout.MetricBound A] [Layout.MetricBound B]
    [Layout.MetricBound C] [Layout.MetricBound D]
    {f : A → B} {g : C → D} (r1 : VerifiedRegion f) (r2 : VerifiedRegion g) :
    VerifiedRegion (fun x : A × C => (f x.1, g x.2)) :=
  ((r1.first C).thenDo (secondRegion B r2)).congr (fun _ => rfl)

theorem parRegion_cost {A B C D : Type} [Layout A] [Layout B] [Layout C] [Layout D]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Formalgo.Code C ℕ] [Formalgo.Code D ℕ]
    [Loader A] [Loader B] [Loader C] [Layout.MetricBound A] [Layout.MetricBound B]
    [Layout.MetricBound C] [Layout.MetricBound D]
    {f : A → B} {g : C → D} (r1 : VerifiedRegion f) (r2 : VerifiedRegion g) (x : A × C) :
    (parRegion r1 r2).plan.cost x = r1.plan.cost x.1 + (1 + r2.plan.cost x.2 + 1) := rfl

noncomputable def zipPairsRegion (A B C D : Type) [Layout A] [Layout B] [Layout C] [Layout D]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Formalgo.Code C ℕ] [Formalgo.Code D ℕ] :
    VerifiedRegion (fun x : (A × B) × (C × D) => ((x.1.1, x.2.1), (x.1.2, x.2.2))) :=
  let w : Wire (fun x : (A × B) × (C × D) => ((x.1.1, x.2.1), (x.1.2, x.2.2))) :=
    let id := Wire.id ((A × B) × (C × D))
    (id.fst.fst.pair id.snd.fst).pair (id.fst.snd.pair id.snd.snd)
  wired w (by unfold w; lwires)

theorem zipPairsRegion_cost (A B C D : Type) [Layout A] [Layout B] [Layout C] [Layout D]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Formalgo.Code C ℕ] [Formalgo.Code D ℕ]
    (x : (A × B) × (C × D)) : (zipPairsRegion A B C D).plan.cost x = 1 := rfl

/-! ## 5c. Factored `setupPrepRegion` -/

private noncomputable def copyDims3Region :
    VerifiedRegion (fun d : ℕ × ℕ × ℕ × ℕ => (d, (d.2.1, d.2.2.1), (d.1, d.2.1, d.2.2.1))) :=
  verified_action(fun d : ℕ × ℕ × ℕ × ℕ => (d, (d.2.1, d.2.2.1), (d.1, d.2.1, d.2.2.1)))

private noncomputable def copyTauSRegion :
    VerifiedRegion (fun z : (ℕ × ℕ) × ℕ => (z, z)) :=
  verified_action(fun z : (ℕ × ℕ) × ℕ => (z, z))

/-- Copy `Setup.StaticWords` and split `StageRegion.PointWords` into `(flow, slack, load)` and
`(yBal, yCap, yLoad)`, retaining the inputs. -/
private noncomputable def prepStaticPointRegion :
    VerifiedRegion (fun x : Setup.StaticWords × StageRegion.PointWords =>
      (x,
        (x.1,
         ((List.range x.1.1.2.1).map (Coordinates.read x.2.1),
          (List.range x.1.1.2.1).map (fun i => Coordinates.read x.2.1 (x.1.1.2.1 + i)),
          (List.range x.1.1.2.2.1).map (fun j => Coordinates.read x.2.1 (2 * x.1.1.2.1 + j))),
         ((List.range x.1.1.1).map (Coordinates.read x.2.2),
          (List.range x.1.1.2.1).map (fun i => Coordinates.read x.2.2 (x.1.1.1 + i)),
          (List.range x.1.1.2.2.1).map (fun j => Coordinates.read x.2.2 (x.1.1.1 + x.1.1.2.1 + j)))))) :=
  let s1 := setupStaticCopy.first StageRegion.PointWords
  -- ((st1, st2), (primal, prices)) -> (st1.1, (st1.2, st2, primal, prices))
  let w2 : Wire (fun z : (Setup.StaticWords × Setup.StaticWords) × StageRegion.PointWords =>
      (z.1.1.1, (z.1.1.2, z.1.2, z.2))) :=
    let w := Wire.id _
    w.fst.fst.fst.pair (w.fst.fst.snd.pair (w.fst.snd.pair w.snd))
  let s2 := (s1.thenDo (wired w2 (by unfold w2; lwires))).thenDo (copyDims3Region.first _)
  -- ((dims, d2, d3), (st1rest, st2, (primal, prices))) ->
  --   ((d2, primal), (d3, prices), ((dims, st1rest), st2))
  let w3 : Wire (fun z : ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ)) ×
      ((List (ℕ × ℕ × ℕ) × List ℕ × (List ℕ × List ℕ) ×
        (ℕ × List Parts × List Parts × List Parts)) ×
        Setup.StaticWords × StageRegion.PointWords) =>
      (((z.1.2.1, z.2.2.2.1), (z.1.2.2, z.2.2.2.2)), ((z.1.1, z.2.1), z.2.2.1))) :=
    let w := Wire.id _
    ((w.fst.snd.fst.pair w.snd.snd.snd.fst).pair (w.fst.snd.snd.pair w.snd.snd.snd.snd)).pair
      ((w.fst.fst.pair w.snd.fst).pair w.snd.snd.fst)
  let s3 := (s2.thenDo (wired w3 (by unfold w3; lwires))).thenDo
    ((parRegion splitPrimalRegion splitPricesRegion).first _)
  -- ((((d2, primal), pSplit), ((d3, prices), qSplit)), (st1, st2)) ->
  --   ((st1, (primal, prices)), (st2, pSplit, qSplit))
  let w4 : Wire (fun z :
      ((((ℕ × ℕ) × List ℕ) × (List ℕ × List ℕ × List ℕ)) ×
       (((ℕ × ℕ × ℕ) × List Parts) × (List Parts × List Parts × List Parts))) ×
      (Setup.StaticWords × Setup.StaticWords) =>
      ((z.2.1, (z.1.1.1.2, z.1.2.1.2)), (z.2.2, z.1.1.2, z.1.2.2))) :=
    let w := Wire.id _
    (w.snd.fst.pair (w.fst.fst.fst.snd.pair w.fst.snd.fst.snd)).pair
      (w.snd.snd.pair (w.fst.fst.snd.pair w.fst.snd.snd))
  (s3.thenDo (wired w4 (by unfold w4; lwires))).congr (fun _ => rfl)

private theorem prepStaticPointRegion_cost (x : Setup.StaticWords × StageRegion.PointWords) :
    prepStaticPointRegion.plan.cost x ≤
      100 * setupStaticLen x.1 + 3 * x.1.1.1 + 9 * x.1.1.2.1 + 6 * x.1.1.2.2.1 + 60 := by
  have h1 := setupStaticCopy_cost x.1
  have h2 := splitPrimalRegion_cost ((x.1.1.2.1, x.1.1.2.2.1), x.2.1)
  have h3 := splitPricesRegion_cost ((x.1.1.1, x.1.1.2.1, x.1.1.2.2.1), x.2.2)
  dsimp only at h2 h3
  change setupStaticCopy.plan.cost x.1 + 1 + 1 + 1 +
      (splitPrimalRegion.plan.cost ((x.1.1.2.1, x.1.1.2.2.1), x.2.1) +
        (1 + splitPricesRegion.plan.cost ((x.1.1.1, x.1.1.2.1, x.1.1.2.2.1), x.2.2) + 1)) +
      1 ≤ _
  omega

/-- Concatenate stage penalties and copy cuts, retaining both. -/
private noncomputable def prepStageCutsRegion :
    VerifiedRegion (fun x : StageRegion.BlockStageWords × Setup.CutWords =>
      (x, ((x.1.1, x.1.2.1 ++ x.1.2.2.1 ++ x.1.2.2.2), x.2))) :=
  let s1 := parRegion (secondRegion (ℕ × ℕ) concat3PartsRegion) cutWordsCopy
  -- ((tau, (pen, penCat)), (cuts1, cuts2)) -> (tau, (pen, penCat, cuts1, cuts2))
  let copyTau : VerifiedRegion (fun t : ℕ × ℕ => (t, t)) :=
    verified_action(fun t : ℕ × ℕ => (t, t))
  let w2 : Wire (fun z : ((ℕ × ℕ) × ((List Parts × List Parts × List Parts) × List Parts)) ×
      (Setup.CutWords × Setup.CutWords) =>
      (z.1.1, (z.1.2, z.2))) :=
    let w := Wire.id _
    w.fst.fst.pair (w.fst.snd.pair w.snd)
  let s2 := (s1.thenDo (wired w2 (by unfold w2; lwires))).thenDo (copyTau.first _)
  let w3 : Wire (fun z : ((ℕ × ℕ) × (ℕ × ℕ)) ×
      (((List Parts × List Parts × List Parts) × List Parts) ×
        (Setup.CutWords × Setup.CutWords)) =>
      (((z.1.1, z.2.1.1), z.2.2.1), ((z.1.2, z.2.1.2), z.2.2.2))) :=
    let w := Wire.id _
    ((w.fst.fst.pair w.snd.fst.fst).pair w.snd.snd.fst).pair
      ((w.fst.snd.pair w.snd.fst.snd).pair w.snd.snd.snd)
  (s2.thenDo (wired w3 (by unfold w3; lwires))).congr (fun _ => rfl)

private theorem prepStageCutsRegion_cost (x : StageRegion.BlockStageWords × Setup.CutWords) :
    prepStageCutsRegion.plan.cost x ≤
      3 * (x.1.2.1.length + x.1.2.2.1.length + x.1.2.2.2.length) +
      3 * (x.2.1.length + x.2.2.length) + 40 := by
  have h1 := concat3PartsRegion_cost x.1.2
  have h2 := cutWordsCopy_cost x.2
  change (1 + concat3PartsRegion.plan.cost x.1.2 + 1 + (1 + cutWordsCopy.plan.cost x.2 + 1)) +
      1 + 1 + 1 ≤ _
  omega

/-- Compiled `VerifiedRegion` assembling `Setup.Words` while retaining `SetupPrepIn`. -/
noncomputable def setupPrepRegion :
    VerifiedRegion (fun x : SetupPrepIn => (x, setupPrepFn x)) :=
  -- Step 1: group into ((st, pt), (stage, cuts), (S, rest))
  let w1 : Wire (fun x : SetupPrepIn =>
      (((x.1, x.2.1), (x.2.2.1, x.2.2.2.1)), x.2.2.2.2)) :=
    let w := Wire.id _
    ((w.fst.pair w.snd.fst).pair (w.snd.snd.fst.pair w.snd.snd.snd.fst)).pair w.snd.snd.snd.snd
  let s1 := (wired w1 (by unfold w1; lwires)).thenDo
    ((parRegion prepStaticPointRegion prepStageCutsRegion).first _)
  -- Step 2: extract `(tau, S)` to duplicate them for `mkScalesResRegion` & `PointWords`
  let w2 : Wire (fun z :
      (((Setup.StaticWords × StageRegion.PointWords) ×
        (Setup.StaticWords × (List ℕ × List ℕ × List ℕ) × (List Parts × List Parts × List Parts))) ×
       ((StageRegion.BlockStageWords × Setup.CutWords) ×
        (Setup.StageWords × Setup.CutWords))) ×
      (ℕ × Params.Output × StepScaleWords × ResScaleWords × FineScaleWords) =>
      ((z.1.2.1.1.1, z.2.1), (z.1.1, (z.1.2.1.1.2, z.1.2.1.2), z.1.2.2, z.2.2))) :=
    let w := Wire.id _
    (w.fst.snd.fst.fst.fst.pair w.snd.fst).pair
      (w.fst.fst.pair ((w.fst.snd.fst.fst.snd.pair w.fst.snd.fst.snd).pair
        (w.fst.snd.snd.pair w.snd.snd)))
  let s2 := (s1.thenDo (wired w2 (by unfold w2; lwires))).thenDo (copyTauSRegion.first _)
  -- Step 3: run `mkScalesResRegion` on `(tau1, rest)`
  let w3 : Wire (fun z : (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
      (((Setup.StaticWords × StageRegion.PointWords) ×
        (Setup.StaticWords × (List ℕ × List ℕ × List ℕ) × (List Parts × List Parts × List Parts))) ×
       ((List Parts × List Parts × List Parts) × Setup.CutWords) ×
       (Setup.StageWords × Setup.CutWords) ×
       (Params.Output × StepScaleWords × ResScaleWords × FineScaleWords)) =>
      ((z.1.1.1, z.2.2.2.2), (z.1.1.2, z.1.2.2, z.2.1, (z.1.2.1, z.2.2.1), z.2.2.2.1))) :=
    let w := Wire.id _
    (w.fst.fst.fst.pair w.snd.snd.snd.snd).pair
      (w.fst.fst.snd.pair (w.fst.snd.snd.pair (w.snd.fst.pair
        ((w.fst.snd.fst.pair w.snd.snd.fst).pair w.snd.snd.snd.fst))))
  let s3 := (s2.thenDo (wired w3 (by unfold w3; lwires))).thenDo (mkScalesResRegion.first _)
  -- Step 4: assemble `(x, setupPrepFn x)`
  let w4 : Wire (fun z : (ScaleIn × (Setup.ScaleWords × Setup.ResWords)) ×
      (ℕ × ℕ ×
       ((Setup.StaticWords × StageRegion.PointWords) ×
        (Setup.StaticWords × (List ℕ × List ℕ × List ℕ) × (List Parts × List Parts × List Parts))) ×
       ((ℕ × ℕ) × (List Parts × List Parts × List Parts) × Setup.CutWords) ×
       (Setup.StageWords × Setup.CutWords)) =>
      ((z.2.2.2.1.1.1, z.2.2.2.1.1.2, (z.1.1.1, z.2.2.2.2.1.2.1), z.2.2.2.2.1.2.2, z.2.1, z.1.1.2),
       (z.2.2.2.1.2.1, (z.2.2.1, z.2.2.2.1.2.2), z.2.2.2.2.2.1, z.2.2.2.2.2.2,
        z.1.2.1, z.1.2.2))) :=
    let w := Wire.id _
    let tau1 := w.fst.fst.fst
    let rest := w.fst.fst.snd
    let sc := w.fst.snd.fst
    let resW := w.fst.snd.snd
    let S1 := w.snd.fst
    let S2 := w.snd.snd.fst
    let st1 := w.snd.snd.snd.fst.fst.fst
    let pt1 := w.snd.snd.snd.fst.fst.snd
    let st2 := w.snd.snd.snd.fst.snd.fst
    let ptSplit := w.snd.snd.snd.fst.snd.snd
    let penOrig := w.snd.snd.snd.snd.fst.snd.fst
    let cuts1 := w.snd.snd.snd.snd.fst.snd.snd
    let stageOut := w.snd.snd.snd.snd.snd.fst
    let cuts2 := w.snd.snd.snd.snd.snd.snd
    (st1.pair (pt1.pair ((tau1.pair penOrig).pair (cuts1.pair (S1.pair rest))))).pair
      (st2.pair ((S2.pair ptSplit).pair (stageOut.pair (cuts2.pair (sc.pair resW)))))
  (s3.thenDo (wired w4 (by unfold w4; lwires))).congr (fun _ => rfl)

theorem setupPrepRegion_cost (x : SetupPrepIn) :
    setupPrepRegion.plan.cost x ≤
      100 * setupStaticLen x.1 +
      3 * (x.2.2.2.1.1.length + x.2.2.2.1.2.length) +
      3 * x.1.1.1 + 9 * x.1.1.2.1 + 6 * x.1.1.2.2.1 +
      3 * (x.2.2.1.2.1.length + x.2.2.1.2.2.1.length + x.2.2.1.2.2.2.length) + 120 := by
  have h1 := prepStaticPointRegion_cost (x.1, x.2.1)
  have h2 := prepStageCutsRegion_cost (x.2.2.1, x.2.2.2.1)
  dsimp only at h1 h2
  change 1 + (prepStaticPointRegion.plan.cost (x.1, x.2.1) +
      (1 + prepStageCutsRegion.plan.cost (x.2.2.1, x.2.2.2.1) + 1)) +
      1 + 1 + 1 + 1 + 1 ≤ _
  omega

end BlockFlow.Word.Program.RefineRegion.Primitives
