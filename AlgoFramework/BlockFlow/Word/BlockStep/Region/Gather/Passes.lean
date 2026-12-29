import BlockFlow.Word.BlockStep.Region.Gather.Plans
import MachineKit.VerifiedRegion
import MachineKit.VerifiedRegionWork
import MachineKit.MobileRecode
import MachineKit.RowAccess
import Engine.RationalReductionWord

/-! # Compiled store-free passes of the gather

Every pass is compiled once as a `VerifiedRegion` with an explicit source cost.
Complex scalar steps are split into tiny actions so expressions stay shallow
and no inner region is re-compiled. -/

namespace BlockFlow.Word.BlockStep.Region.Gather

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode reduce reducePlan reduceCode reduceWork reducePlan_cost)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Word.BlockStep
open BlockFlow.Word.Exit.Pass (foldPlan foldPlan_cost)

set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

/-! ## Scalar helpers: `clogW`, `capPow`, `reduce` -/

def clogWork (k : ℕ) : ℕ := 2 * Nat.log2 k + 6
instance : Growth clogWork := by unfold clogWork; infer_instance

theorem clogPlan_cost (k : ℕ) : clogPlan.cost k ≤ clogWork k := by
  have h1 : (k - 1).log2 ≤ k.log2 := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) (Nat.sub_le k 1)
  change 1 + max 1 (1 + (2 * (k - 1).log2 + 3) + 1) ≤ 2 * k.log2 + 6
  omega

noncomputable def clogRegion : VerifiedRegion clogW :=
  verified_bounded(clogPlan, clogWork, clogPlan_cost)

def powWork (x : ℕ × ℕ) : ℕ := 4 * x.2 + 5
instance : Growth powWork := by unfold powWork; infer_instance

theorem powPlan_cost (x : ℕ × ℕ) : powPlan.cost x ≤ powWork x := by
  have h := foldPlan_cost (fun p : ℕ × ℕ => p.2) (fun p s _ => dbl p.1 s) (x, 1)
  dsimp only at h
  change 1 + (foldPlan (fun p : ℕ × ℕ => p.2) (fun p s _ => dbl p.1 s)).cost (x, 1) + 1 ≤
    4 * x.2 + 5
  omega

noncomputable def powRegion : VerifiedRegion capPow :=
  verified_bounded(powPlan, powWork, powPlan_cost)

/-- Reuses the pre-compiled rational reduction kernel directly. -/
noncomputable def reduceRegion : VerifiedRegion reduce :=
  VerifiedRegion.ofBound reducePlan reduceCode reduceWork reducePlan_cost

/-! ## The regularizer `hqFull` -/

private noncomputable def hStep1 : VerifiedRegion (fun x : HIn => (hK x.2.1 x.2.2, x)) :=
  verified_action(fun x : HIn => (hK x.2.1 x.2.2, x))

private noncomputable def hStep2 : VerifiedRegion (fun y : HA => (y.1, y)) :=
  verified_action(fun y : HA => (y.1, y))

private noncomputable def hStep3 : VerifiedRegion (fun y : HB => (hArg y, y)) :=
  verified_action(fun y : HB => (hArg y, y))

private noncomputable def hStep4 : VerifiedRegion hFinish :=
  verified_action(hFinish)

noncomputable def hRegion : VerifiedRegion hqFull :=
  ((((((hStep1.thenDo (clogRegion.first HIn)).thenDo hStep2).thenDo
    (clogRegion.first HA)).thenDo hStep3).thenDo (powRegion.first HB)).thenDo hStep4).congr
    hChain_eq

theorem hRegion_cost (x : HIn) :
    hRegion.plan.cost x =
      clogWork (hK x.2.1 x.2.2) + clogWork (clogW (hK x.2.1 x.2.2)) +
        powWork (hArg (clogW (clogW (hK x.2.1 x.2.2)), clogW (hK x.2.1 x.2.2), x)) + 4 := by
  unfold hRegion
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost]
  change 1 + clogWork (hK x.2.1 x.2.2) + 1 + clogWork (clogW (hK x.2.1 x.2.2)) + 1 +
    powWork (hArg (clogW (clogW (hK x.2.1 x.2.2)), clogW (hK x.2.1 x.2.2), x)) + 1 = _
  omega

/-! ## The predicted price `pricePred` -/

private noncomputable def qStep0 :
    VerifiedRegion (fun x : QIn => ((x.1, x.2.2.1, x.2.2.2.2.2.1), x)) :=
  verified_action(fun x : QIn => ((x.1, x.2.2.1, x.2.2.2.2.2.1), x))

private noncomputable def qStepA0 : VerifiedRegion qArg0 := verified_action(qArg0)
private noncomputable def qStepA1 : VerifiedRegion qArg1 := verified_action(qArg1)
private noncomputable def qStepA2 : VerifiedRegion qArg2 := verified_action(qArg2)
private noncomputable def qStepA3 : VerifiedRegion qArg3 := verified_action(qArg3)
private noncomputable def qStepA4 : VerifiedRegion qArg4 := verified_action(qArg4)
private noncomputable def qStepA5 : VerifiedRegion qArg5 := verified_action(qArg5)

private noncomputable def qStepK : VerifiedRegion (fun q : QB => (qK q, q)) :=
  verified_action(fun q : QB => (qK q, q))

private noncomputable def qStepP : VerifiedRegion (fun y : QC => (qPow y, y)) :=
  verified_action(fun y : QC => (qPow y, y))

private noncomputable def qStepF : VerifiedRegion qFinish :=
  verified_action(qFinish)

private noncomputable def qMidRegion : VerifiedRegion qMid :=
  (((((((qStep0.thenDo (hRegion.first QIn)).thenDo qStepA0).thenDo qStepA1).thenDo
    qStepA2).thenDo qStepA3).thenDo qStepA4).thenDo qStepA5).congr (fun _ => rfl)

noncomputable def qRegion : VerifiedRegion pricePred :=
  ((((qMidRegion.thenDo qStepK).thenDo (clogRegion.first QB)).thenDo qStepP).thenDo
    (powRegion.first QC)).thenDo qStepF |>.congr qChain_eq

theorem qRegion_cost (x : QIn) :
    qRegion.plan.cost x =
      hRegion.plan.cost (x.1, x.2.2.1, x.2.2.2.2.2.1) +
        clogWork (qK (qMid x)) + powWork (qPow (clogW (qK (qMid x)), qMid x)) + 10 := by
  unfold qRegion qMidRegion
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost]
  change 1 + hRegion.plan.cost (x.1, x.2.2.1, x.2.2.2.2.2.1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
    clogWork (qK (qMid x)) + 1 + powWork (qPow (clogW (qK (qMid x)), qMid x)) + 1 = _
  omega

/-! ## Environment, primal sum, bank allocation and row scatter -/

noncomputable def envRegion : VerifiedRegion wk :=
  verified_action(wk)

def primalWork (w : Wk) : ℕ := 4 * w.1.len + 4
instance : Growth primalWork := by unfold primalWork Env.len; infer_instance

theorem primalPlan_cost (w : Wk) : primalPlan.cost w ≤ primalWork w := by
  have h := foldPlan_cost (fun w : Wk => w.1.len) primalStep (w, 0)
  dsimp only at h
  change 1 + (foldPlan (fun w : Wk => w.1.len) primalStep).cost (w, 0) ≤ 4 * w.1.len + 4
  omega

noncomputable def primalRegion :
    VerifiedRegion (fun w : Wk => (w, (List.range w.1.len).foldl (primalStep w) 0)) :=
  verified_bounded(primalPlan, primalWork, primalPlan_cost)

def bankWork (y : R0) : ℕ := y.1.1.len + 1
instance : Growth bankWork := by unfold bankWork Env.len; infer_instance

theorem bankPlan_cost (y : R0) : bankPlan.cost y ≤ bankWork y := Nat.le_refl _

noncomputable def bankRegion :
    VerifiedRegion (fun y : R0 => (y, List.replicate y.1.1.len ((0, 0) : Parts))) :=
  verified_bounded(bankPlan, bankWork, bankPlan_cost)

def rowsWork (z : RowEnv × List Parts) : ℕ := 4 * z.1.2.1.2 + 3
instance : Growth rowsWork := by unfold rowsWork; infer_instance

theorem rowsPlan_cost (z : RowEnv × List Parts) : rowsPlan.cost z ≤ rowsWork z :=
  foldPlan_cost (fun e : RowEnv => e.2.1.2) rowStep z

noncomputable def rowsRegion : VerifiedRegion rowsF :=
  verified_bounded(rowsPlan, rowsWork, rowsPlan_cost)

/-! ## One column step (retaining `Wk`) -/

def colEndRet (z : RowEnv × List Parts) : Wk × (ℕ × List Parts) := (z.1.1, (z.1.2.2.2, z.2))

private noncomputable def colStep1 : VerifiedRegion (fun y : ColIn => (qOf y, y)) :=
  verified_action(fun y : ColIn => (qOf y, y))

private noncomputable def colStep2 : VerifiedRegion rowStart :=
  verified_action(rowStart)

private noncomputable def colStep3 : VerifiedRegion colEndRet :=
  verified_action(colEndRet)

noncomputable def colRetRegion : VerifiedRegion (fun y : ColIn => (y.1, colBody y)) :=
  ((((colStep1.thenDo (qRegion.first ColIn)).thenDo colStep2).thenDo rowsRegion).thenDo
    colStep3).congr (fun _ => rfl)

theorem colRetRegion_cost (y : ColIn) :
    colRetRegion.plan.cost y = qRegion.plan.cost (qOf y) + 4 * y.1.colCount y.2.2 + 6 := by
  unfold colRetRegion
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost]
  change 1 + qRegion.plan.cost (qOf y) + 1 + (4 * y.1.colCount y.2.2 + 3) + 1 = _
  omega

/-! ## Block rate reduction and member allocation -/

private noncomputable def rateStep1 : VerifiedRegion rateArg :=
  verified_action(rateArg)

noncomputable def rateRegion : VerifiedRegion rateF :=
  (rateStep1.thenDo (reduceRegion.first Mid)).congr (fun _ => rfl)

theorem rateRegion_cost (y : Wk × (ℕ × List Parts) × ℕ) :
    rateRegion.plan.cost y = reduceWork (rateArg y).1 + 1 := by
  unfold rateRegion
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost]
  change 1 + reduceWork (rateArg y).1 = _
  omega

def allocWork (y : Mid × Ratio) : ℕ := y.1.1.1.len + 1
instance : Growth allocWork := by unfold allocWork Env.len; infer_instance

theorem allocPlan_cost (y : Mid × Ratio) : allocPlan.cost y ≤ allocWork y := Nat.le_refl _

noncomputable def allocRegion :
    VerifiedRegion (fun y : Mid × Ratio =>
      ((y.1, List.replicate y.1.1.1.len (default : Member)), y.2)) :=
  verified_bounded(allocPlan, allocWork, allocPlan_cost)

/-! ## One member step (retaining `Mid`) -/

def fetchMember (y : Ratio × MemIn) : CtxMember × Ratio × MemIn :=
  (y.2.1.1.member y.2.2.2, y)

def packMember (z : CtxMember × Ratio × MemIn) : (List Member × ℕ × Member) × Mid :=
  ((z.2.2.2.1, z.2.2.2.2, (z.1.2.1, z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2, z.2.1)), z.2.2.1)

def setMember (z : List Member × ℕ × Member) : List Member :=
  z.1.set z.2.1 z.2.2

def swapMid (z : List Member × Mid) : Mid × List Member := (z.2, z.1)

private noncomputable def memStep1 : VerifiedRegion (fun y : MemIn => (hOf y, y)) :=
  verified_action(fun y : MemIn => (hOf y, y))

private noncomputable def memStep2 : VerifiedRegion ratioOf1 :=
  verified_action(ratioOf1)

private noncomputable def memStep3 : VerifiedRegion ratioOf2 :=
  verified_action(ratioOf2)

private noncomputable def memStep4a : VerifiedRegion fetchMember :=
  verified_action(fetchMember)

private noncomputable def memStep4b : VerifiedRegion packMember :=
  verified_action(packMember)

private def writeRatioAct (z : List ℕ × ℕ × Ratio) : List ℕ :=
  ((z.1.set z.2.1 z.2.2.1.1).set (z.2.1 + 1) z.2.2.1.2).set (z.2.1 + 2) z.2.2.2

private noncomputable def writeRatioRegion : VerifiedRegion writeRatioAct :=
  verified_action(writeRatioAct)

private abbrev RawSetIn := (ℕ × List ℕ) × ℕ × Member

private def rawSetFun (z : RawSetIn) : ℕ × List ℕ :=
  (z.1.1, Row.write z.1.2 (z.2.1 * Layout.width (A := Member)) z.2.2)

private abbrev RSet1 := ℕ × ℕ × Ratio × Ratio × Ratio × Ratio
private abbrev RSet2 := ℕ × ℕ × Ratio × Ratio × Ratio
private abbrev RSet3 := ℕ × ℕ × Ratio × Ratio
private abbrev RSet4 := ℕ × ℕ × Ratio
private abbrev RSet5 := ℕ

private noncomputable def rs1 : VerifiedRegion (fun z : RawSetIn =>
    ((z.1.2, z.2.1 * 15, z.2.2.1),
      (z.1.1, z.2.1 * 15, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2))) :=
  verified_action(fun z : RawSetIn =>
    ((z.1.2, z.2.1 * 15, z.2.2.1),
      (z.1.1, z.2.1 * 15, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2)))

private noncomputable def rs2 : VerifiedRegion (fun z : List ℕ × RSet1 =>
    ((z.1, z.2.2.1 + 3, z.2.2.2.1),
      (z.2.1, z.2.2.1 + 3, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2))) :=
  verified_action(fun z : List ℕ × RSet1 =>
    ((z.1, z.2.2.1 + 3, z.2.2.2.1),
      (z.2.1, z.2.2.1 + 3, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2)))

private noncomputable def rs3 : VerifiedRegion (fun z : List ℕ × RSet2 =>
    ((z.1, z.2.2.1 + 3, z.2.2.2.1),
      (z.2.1, z.2.2.1 + 3, z.2.2.2.2.1, z.2.2.2.2.2))) :=
  verified_action(fun z : List ℕ × RSet2 =>
    ((z.1, z.2.2.1 + 3, z.2.2.2.1),
      (z.2.1, z.2.2.1 + 3, z.2.2.2.2.1, z.2.2.2.2.2)))

private noncomputable def rs4 : VerifiedRegion (fun z : List ℕ × RSet3 =>
    ((z.1, z.2.2.1 + 3, z.2.2.2.1), (z.2.1, z.2.2.1 + 3, z.2.2.2.2))) :=
  verified_action(fun z : List ℕ × RSet3 =>
    ((z.1, z.2.2.1 + 3, z.2.2.2.1), (z.2.1, z.2.2.1 + 3, z.2.2.2.2)))

private noncomputable def rs5 : VerifiedRegion (fun z : List ℕ × RSet4 =>
    ((z.1, z.2.2.1 + 3, z.2.2.2), z.2.1)) :=
  verified_action(fun z : List ℕ × RSet4 =>
    ((z.1, z.2.2.1 + 3, z.2.2.2), z.2.1))

private noncomputable def rs6 : VerifiedRegion (fun z : List ℕ × RSet5 => (z.2, z.1)) :=
  verified_action(fun z : List ℕ × RSet5 => (z.2, z.1))

private theorem rowWrite_ratio (xs : List ℕ) (off : ℕ) (r : Ratio) :
    Row.write xs off r = writeRatioAct (xs, off, r) := rfl

private theorem rawSet_eq (z : RawSetIn) :
    (z.1.1,
      writeRatioAct
        (writeRatioAct
          (writeRatioAct
            (writeRatioAct
              (writeRatioAct (z.1.2, z.2.1 * 15, z.2.2.1), z.2.1 * 15 + 3, z.2.2.2.1),
              z.2.1 * 15 + 3 + 3, z.2.2.2.2.1),
            z.2.1 * 15 + 3 + 3 + 3, z.2.2.2.2.2.1),
          z.2.1 * 15 + 3 + 3 + 3 + 3, z.2.2.2.2.2.2)) = rawSetFun z := by
  unfold rawSetFun
  change (z.1.1, _) = (z.1.1,
    Row.write (Row.write (Row.write (Row.write (Row.write z.1.2 (z.2.1 * 15) z.2.2.1)
      (z.2.1 * 15 + 3) z.2.2.2.1) (z.2.1 * 15 + 3 + 3) z.2.2.2.2.1)
      (z.2.1 * 15 + 3 + 3 + 3) z.2.2.2.2.2.1) (z.2.1 * 15 + 3 + 3 + 3 + 3) z.2.2.2.2.2.2)
  rfl

private noncomputable def rawSetRegion : VerifiedRegion rawSetFun :=
  ((((((((((rs1.thenDo (writeRatioRegion.first RSet1)).thenDo rs2).thenDo
    (writeRatioRegion.first RSet2)).thenDo rs3).thenDo
    (writeRatioRegion.first RSet3)).thenDo rs4).thenDo
    (writeRatioRegion.first RSet4)).thenDo rs5).thenDo
    (writeRatioRegion.first RSet5)).thenDo rs6).congr rawSet_eq

private theorem rawSetRegion_cost (z : RawSetIn) : rawSetRegion.plan.cost z = 11 := rfl

private noncomputable def memStep4c : VerifiedRegion setMember := by
  have hexp : Kernel.Expansion (Kernel.act rawSetFun) rawSetRegion.plan.kernel 11 := by
    refine ⟨fun x y k h => ?_⟩
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨y', k', hrun, hy', hk'⟩ := rawSetRegion.plan.correct x
    rw [rawSetRegion_cost] at hk'
    exact ⟨k', hy' ▸ hrun, by omega⟩
  have hrec : Kernel.Recode (fun z : List Member × ℕ × Member => (rows z.1, z.2)) rows
      (Algorithm.act setMember).kernel (Kernel.act rawSetFun) := by
    refine ⟨fun {x y k} h => ?_⟩
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, rfl⟩
    exact Row.replace x.1 x.2.1 x.2.2
  exact VerifiedRegion.action setMember
    ((rawSetRegion.code.expandSource hexp).recodeLayout hrec ⟨fun _ => rfl, fun _ => rfl⟩
      ⟨fun _ => rfl, fun _ => rfl⟩)

private noncomputable def memStep4d : VerifiedRegion swapMid :=
  verified_action(swapMid)

noncomputable def memberRetRegion : VerifiedRegion (fun y : MemIn => (y.1, memberBody y)) :=
  ((((((((memStep1.thenDo (hRegion.first MemIn)).thenDo memStep2).thenDo memStep3).thenDo
    (reduceRegion.first MemIn)).thenDo memStep4a).thenDo memStep4b).thenDo
    (memStep4c.first Mid)).thenDo memStep4d).congr (fun _ => rfl)

theorem memberRetRegion_cost (y : MemIn) :
    memberRetRegion.plan.cost y =
      hRegion.plan.cost (hOf y) + reduceWork (ratioOf (hqFull (hOf y), y)).1 + 7 := by
  unfold memberRetRegion
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost]
  change 1 + hRegion.plan.cost (hOf y) + 1 + 1 +
    reduceWork (ratioOf (hqFull (hOf y), y)).1 + 1 + 1 + 1 + 1 = _
  omega

/-! ## Final packet assembly -/

noncomputable def finishRegion : VerifiedRegion finish :=
  verified_action(finish)

@[simp] theorem envRegion_cost (x : In) : envRegion.plan.cost x = 1 := rfl
@[simp] theorem primalRegion_cost (w : Wk) : primalRegion.plan.cost w = primalWork w := rfl
@[simp] theorem bankRegion_cost (y : R0) : bankRegion.plan.cost y = bankWork y := rfl
@[simp] theorem allocRegion_cost (y : Mid × Ratio) : allocRegion.plan.cost y = allocWork y := rfl
@[simp] theorem finishRegion_cost (y : (Mid × List Member) × Ratio) :
    finishRegion.plan.cost y = 1 := rfl

end BlockFlow.Word.BlockStep.Region.Gather
