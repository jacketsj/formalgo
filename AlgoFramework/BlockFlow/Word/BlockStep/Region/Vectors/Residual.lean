import BlockFlow.Word.BlockStep.Region.Vectors.ResidualReply
import BlockFlow.Word.BlockStep.Region.Vectors.ResidualH

/-! The rounded residual vector and its acceptance test from the evaluator
reply. -/

namespace BlockFlow.Word.BlockStep.Region.Vectors

open Engine Engine.FixedGrid Engine.SignedRatio Engine.Library MachineKit.Control Finset
open Engine.RationalWords (encode decode)
open BlockFlow.Applications.Circuit.Precision BlockFlow.Applications.Circuit.Precision.FloatWords
open Formalgo Formalgo.Lib.IR

set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

/-! ## Residual passes -/

abbrev ResIn := Packet × IVec × Physical.Answer
/-- `(l, n, hR, tauR, denInv, rateInv, omHalf)` (or `aR` before `resPack2`). -/
abbrev ResScal := ℕ × ℕ × Rat2 × Rat2 × Rat2 × Rat2 × Rat2
abbrev ResRepOut := ℕ × Rat2 × List Rat2
/-- Input, precomputed scalars, reply output `(pM, σR, costR)`, and `hList`. -/
abbrev ResBase := ResIn × ResScal × ResRepOut × List Rat2
abbrev ResMS := ResBase × List Rat2
abbrev ResZ := ResMS × List Rat2
abbrev ResZInv := ResZ × List Rat2
abbrev ResPP := ResZInv × List Rat2
abbrev ResNM := ResPP × List Rat2
abbrev ResNP := ResNM × List Rat2
abbrev ResBP := ResNP × List Rat2
abbrev ResT := ResBP × List Rat2
abbrev ResSH := ResT × List Rat2
abbrev ResAx := ResSH × List Rat2
abbrev ResG := ResAx × List Parts

def resSplit1 (z : ResIn) : ReplyIn × IVec := ((z.1, z.2.2), z.2.1)

def resSplit2 (z : (ReplyIn × ResRepOut) × IVec) : HIn × (ReplyIn × ResRepOut) :=
  ((z.1.1.1.1.2.2.1.2.1, z.1.1.1.2.length + 2, z.2), z.1)

def resPack1 (z : (HIn × List Rat2) × (ReplyIn × ResRepOut)) : ResBase :=
  let x := z.2.1.1
  let y := z.1.1.2.2
  let reply := z.2.1.2
  let scal : ResScal :=
    (x.2.length, x.2.length + 2,
     normR x.1.2.2.2.2.1.1,
     normR x.1.2.2.2.2.1.2.2.1,
     normR x.1.2.2.2.2.1.2.1,
     rInv x.1.2.2.2.2.1.2.2.2,
     rMul (normR x.1.2.2.2.2.2.2.1) ((1, 0), 2))
  ((x, y, reply), scal, z.2.2, z.1.2)

def resPack2 (b : ResBase) : ResBase :=
  let s := b.2.1
  (b.1, (s.1, s.2.1, s.2.2.1, s.2.2.2.1, rInv (rMul s.2.2.2.2.1 s.2.2.1),
    s.2.2.2.2.2.1, s.2.2.2.2.2.2), b.2.2)

def resScaleAt (b : ResBase) (j : ℕ) : Rat2 :=
  rAdd ((1, 0), 1) (rMul b.2.1.2.2.1 (normR (b.1.2.1.2.getD (j + 2) (0, 0), b.1.2.1.1)))

def resMovedAt (s : ResMS) (j : ℕ) : Rat2 :=
  movedFromScale (normR (s.1.1.1.2.getD j default).1) (s.2.getD j ((0, 0), 1))

def resZInvAt (s : ResZ) (j : ℕ) : Rat2 :=
  rInv (s.2.getD j ((0, 0), 1))

def resPosAt (s : ResZInv) (j : ℕ) : Rat2 :=
  let b := s.1.1.1
  rAdd (rMul b.2.1.2.2.2.1 (b.2.2.1.2.2.getD j ((0, 0), 1)))
    (rMul b.2.2.1.2.1 (normR (b.1.1.2.getD j default).2.1))

def resNegMultAt (s : ResPP) (j : ℕ) : Rat2 :=
  let b := s.1.1.1.1
  let m := b.1.1.2.getD j default
  rMul (rMul b.2.2.1.2.1 (normR m.2.2.2.1)) (s.1.2.getD j ((0, 0), 1))

def resNegAt (s : ResNM) (j : ℕ) : Rat2 :=
  let b := s.1.1.1.1.1
  let m := b.1.1.2.getD j default
  rAdd (s.2.getD j ((0, 0), 1)) (rMul b.2.2.1.2.1 (normR m.2.2.1))

def resBlockAt (s : ResNP) (j : ℕ) : Rat2 :=
  let b := s.1.1.1.1.1.1
  rMul (rMul (normR (b.1.1.2.getD j default).1) b.2.1.2.2.2.2.1)
    (rAdd (s.1.1.2.getD j ((0, 0), 1)) (rNeg (s.2.getD j ((0, 0), 1))))

def resTermAt (s : ResBP) (j : ℕ) : Rat2 :=
  let b := s.1.1.1.1.1.1.1
  rAdd (rMul (s.2.getD j ((0, 0), 1)) b.2.1.2.2.2.2.2.1)
    (rNeg (rMul b.2.2.1.2.1 (normR (b.1.1.2.getD j default).2.2.2.2)))

def resSHAt (s : ResT) (a : ℕ) : Rat2 :=
  let b := s.1.1.1.1.1.1.1.1
  rMul b.2.2.1.2.1 (b.2.2.2.getD a ((0, 0), 1))

def resAxisAt (s : ResSH) (a : ℕ) : Rat2 :=
  let sh := s.2.getD a ((0, 0), 1)
  let sm := rAdd sh (s.1.2.getD (a - 2) ((0, 0), 1))
  ((if 2 ≤ a then sm.1.1 else sh.1.1,
    if 2 ≤ a then sm.1.2 else sh.1.2),
   if 2 ≤ a then sm.2 else sh.2)

def resGridAt (s : ResAx) (a : ℕ) : Parts :=
  floorDiv s.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2.2.1.1 (s.2.getD a ((0, 0), 1))

def resNormStep (s : ResG) (acc : ℕ) (a : ℕ) : ℕ :=
  acc + absP (s.2.getD a (0, 0)) * absP (s.2.getD a (0, 0))

def seedResNorm (s : ResG) : ResG × ℕ := (s, 0)

def resOut (z : ResG × ℕ) : ResIn × (ℕ × IVec) :=
  let b := z.1.1.1.1.1.1.1.1.1.1.1.1
  let x := b.1.1
  let pM := b.2.2.1.1
  let σ := b.2.2.1.2.1
  let omR := rMul σ b.2.1.2.2.2.2.2.2
  let P := x.1.2.2.2.1.1
  let M := x.1.2.2.2.1.2.1
  let ok := pM ≤ M ∧ (P = 0 ∨ z.2 * (omR.2 * omR.2) ≤ (absP omR.1 * absP omR.1) * (P * P))
  (b.1, (if ok then 0 else 1, (P, z.1.2)))

def resBase (z : ResIn) : ResBase :=
  resPack2 (resPack1 (((z.1.fuelH, z.1.size + 2, z.2.1), hRun (z.1.fuelH, z.1.size + 2, z.2.1)),
    ((z.1, z.2.2), replyRun (z.1, z.2.2))))

def resMS (z : ResIn) : ResMS :=
  let b := resBase z
  (b, (List.range b.2.1.1).map (resScaleAt b))

def resZ (z : ResIn) : ResZ :=
  let s := resMS z
  (s, (List.range s.1.2.1.1).map (resMovedAt s))

def resZInv (z : ResIn) : ResZInv :=
  let s := resZ z
  (s, (List.range s.1.1.2.1.1).map (resZInvAt s))

def resPP (z : ResIn) : ResPP :=
  let s := resZInv z
  (s, (List.range s.1.1.1.2.1.1).map (resPosAt s))

def resNM (z : ResIn) : ResNM :=
  let s := resPP z
  (s, (List.range s.1.1.1.1.2.1.1).map (resNegMultAt s))

def resNP (z : ResIn) : ResNP :=
  let s := resNM z
  (s, (List.range s.1.1.1.1.1.2.1.1).map (resNegAt s))

def resBP (z : ResIn) : ResBP :=
  let s := resNP z
  (s, (List.range s.1.1.1.1.1.1.2.1.1).map (resBlockAt s))

def resT (z : ResIn) : ResT :=
  let s := resBP z
  (s, (List.range s.1.1.1.1.1.1.1.2.1.1).map (resTermAt s))

def resSH (z : ResIn) : ResSH :=
  let s := resT z
  (s, (List.range s.1.1.1.1.1.1.1.1.2.1.2.1).map (resSHAt s))

def resAx (z : ResIn) : ResAx :=
  let s := resSH z
  (s, (List.range s.1.1.1.1.1.1.1.1.1.2.1.2.1).map (resAxisAt s))

def resG (z : ResIn) : ResG :=
  let s := resAx z
  (s, (List.range s.1.1.1.1.1.1.1.1.1.1.2.1.2.1).map (resGridAt s))

def resRun (z : ResIn) : ResIn × (ℕ × IVec) :=
  let g := resG z
  resOut (g, (List.range g.1.1.1.1.1.1.1.1.1.1.1.2.1.2.1).foldl (resNormStep g) 0)

def resScaleWork (b : ResBase) := 3 * b.2.1.1 + 4
instance : Growth resScaleWork := by unfold resScaleWork; infer_instance
noncomputable def resScalePass :
    VerifiedRegion (fun b : ResBase => (b, (List.range b.2.1.1).map (resScaleAt b))) :=
  verified_bounded(Algorithm.fillRows (fun b : ResBase => b.2.1.1) resScaleAt, resScaleWork,
    fill_cost (fun b : ResBase => b.2.1.1) resScaleAt)

def resMovedWork (s : ResMS) := 3 * s.1.2.1.1 + 4
instance : Growth resMovedWork := by unfold resMovedWork; infer_instance
noncomputable def resMovedPass :
    VerifiedRegion (fun s : ResMS => (s, (List.range s.1.2.1.1).map (resMovedAt s))) :=
  verified_bounded(Algorithm.fillRows (fun s : ResMS => s.1.2.1.1) resMovedAt, resMovedWork,
    fill_cost (fun s : ResMS => s.1.2.1.1) resMovedAt)

def resZInvWork (s : ResZ) := 3 * s.1.1.2.1.1 + 4
instance : Growth resZInvWork := by unfold resZInvWork; infer_instance
noncomputable def resZInvPass :
    VerifiedRegion (fun s : ResZ => (s, (List.range s.1.1.2.1.1).map (resZInvAt s))) :=
  verified_bounded(Algorithm.fillRows (fun s : ResZ => s.1.1.2.1.1) resZInvAt, resZInvWork,
    fill_cost (fun s : ResZ => s.1.1.2.1.1) resZInvAt)

def resPosWork (s : ResZInv) := 3 * s.1.1.1.2.1.1 + 4
instance : Growth resPosWork := by unfold resPosWork; infer_instance
noncomputable def resPosPass :
    VerifiedRegion (fun s : ResZInv => (s, (List.range s.1.1.1.2.1.1).map (resPosAt s))) :=
  verified_bounded(Algorithm.fillRows (fun s : ResZInv => s.1.1.1.2.1.1) resPosAt, resPosWork,
    fill_cost (fun s : ResZInv => s.1.1.1.2.1.1) resPosAt)

def resNegMultWork (s : ResPP) := 3 * s.1.1.1.1.2.1.1 + 4
instance : Growth resNegMultWork := by unfold resNegMultWork; infer_instance
noncomputable def resNegMultPass :
    VerifiedRegion (fun s : ResPP => (s, (List.range s.1.1.1.1.2.1.1).map (resNegMultAt s))) :=
  verified_bounded(Algorithm.fillRows (fun s : ResPP => s.1.1.1.1.2.1.1) resNegMultAt,
    resNegMultWork, fill_cost (fun s : ResPP => s.1.1.1.1.2.1.1) resNegMultAt)

def resNegWork (s : ResNM) := 3 * s.1.1.1.1.1.2.1.1 + 4
instance : Growth resNegWork := by unfold resNegWork; infer_instance
noncomputable def resNegPass :
    VerifiedRegion (fun s : ResNM => (s, (List.range s.1.1.1.1.1.2.1.1).map (resNegAt s))) :=
  verified_bounded(Algorithm.fillRows (fun s : ResNM => s.1.1.1.1.1.2.1.1) resNegAt, resNegWork,
    fill_cost (fun s : ResNM => s.1.1.1.1.1.2.1.1) resNegAt)

def resBlockWork (s : ResNP) := 3 * s.1.1.1.1.1.1.2.1.1 + 4
instance : Growth resBlockWork := by unfold resBlockWork; infer_instance
noncomputable def resBlockPass :
    VerifiedRegion (fun s : ResNP => (s, (List.range s.1.1.1.1.1.1.2.1.1).map (resBlockAt s))) :=
  verified_bounded(Algorithm.fillRows (fun s : ResNP => s.1.1.1.1.1.1.2.1.1) resBlockAt,
    resBlockWork, fill_cost (fun s : ResNP => s.1.1.1.1.1.1.2.1.1) resBlockAt)

def resTermWork (s : ResBP) := 3 * s.1.1.1.1.1.1.1.2.1.1 + 4
instance : Growth resTermWork := by unfold resTermWork; infer_instance
noncomputable def resTermPass :
    VerifiedRegion (fun s : ResBP => (s, (List.range s.1.1.1.1.1.1.1.2.1.1).map (resTermAt s))) :=
  verified_bounded(Algorithm.fillRows (fun s : ResBP => s.1.1.1.1.1.1.1.2.1.1) resTermAt,
    resTermWork, fill_cost (fun s : ResBP => s.1.1.1.1.1.1.1.2.1.1) resTermAt)

def resSHWork (s : ResT) := 3 * s.1.1.1.1.1.1.1.1.2.1.2.1 + 4
instance : Growth resSHWork := by unfold resSHWork; infer_instance
noncomputable def resSHPass :
    VerifiedRegion (fun s : ResT =>
      (s, (List.range s.1.1.1.1.1.1.1.1.2.1.2.1).map (resSHAt s))) :=
  verified_bounded(Algorithm.fillRows (fun s : ResT => s.1.1.1.1.1.1.1.1.2.1.2.1) resSHAt,
    resSHWork, fill_cost (fun s : ResT => s.1.1.1.1.1.1.1.1.2.1.2.1) resSHAt)

def resAxisWork (s : ResSH) := 3 * s.1.1.1.1.1.1.1.1.1.2.1.2.1 + 4
instance : Growth resAxisWork := by unfold resAxisWork; infer_instance
noncomputable def resAxisPass :
    VerifiedRegion (fun s : ResSH =>
      (s, (List.range s.1.1.1.1.1.1.1.1.1.2.1.2.1).map (resAxisAt s))) :=
  verified_bounded(Algorithm.fillRows (fun s : ResSH => s.1.1.1.1.1.1.1.1.1.2.1.2.1) resAxisAt,
    resAxisWork, fill_cost (fun s : ResSH => s.1.1.1.1.1.1.1.1.1.2.1.2.1) resAxisAt)

def resGridWork (s : ResAx) := 3 * s.1.1.1.1.1.1.1.1.1.1.2.1.2.1 + 4
instance : Growth resGridWork := by unfold resGridWork; infer_instance
noncomputable def resGridPass :
    VerifiedRegion (fun s : ResAx =>
      (s, (List.range s.1.1.1.1.1.1.1.1.1.1.2.1.2.1).map (resGridAt s))) :=
  verified_bounded(Algorithm.fillRows (fun s : ResAx => s.1.1.1.1.1.1.1.1.1.1.2.1.2.1) resGridAt,
    resGridWork, fill_cost (fun s : ResAx => s.1.1.1.1.1.1.1.1.1.1.2.1.2.1) resGridAt)

def resNormWork (x : ResG × ℕ) := 4 * x.1.1.1.1.1.1.1.1.1.1.1.1.2.1.2.1 + 3
instance : Growth resNormWork := by unfold resNormWork; infer_instance
noncomputable def resNormPass :
    VerifiedRegion (fun x : ResG × ℕ =>
      (x.1, (List.range x.1.1.1.1.1.1.1.1.1.1.1.1.2.1.2.1).foldl (resNormStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun s : ResG => s.1.1.1.1.1.1.1.1.1.1.1.2.1.2.1) resNormStep,
    resNormWork, foldPlan_cost (fun s : ResG => s.1.1.1.1.1.1.1.1.1.1.1.2.1.2.1) resNormStep)

noncomputable def resBaseRegion : VerifiedRegion resBase :=
  ((((((verified_action(resSplit1)).thenDo (replyRegion.first IVec)).thenDo
    (verified_action(resSplit2))).thenDo (hRegion.first (ReplyIn × ResRepOut))).thenDo
    (verified_action(resPack1))).thenDo (verified_action(resPack2))).congr (fun _ => rfl)

noncomputable def resPPRegion : VerifiedRegion resPP :=
  ((((resBaseRegion.thenDo resScalePass).thenDo resMovedPass).thenDo resZInvPass).thenDo
    resPosPass).congr (fun _ => rfl)

noncomputable def resTRegion : VerifiedRegion resT :=
  ((((resPPRegion.thenDo resNegMultPass).thenDo resNegPass).thenDo resBlockPass).thenDo
    resTermPass).congr (fun _ => rfl)

noncomputable def resRegion : VerifiedRegion resRun :=
  ((((((resTRegion.thenDo resSHPass).thenDo resAxisPass).thenDo resGridPass).thenDo
    (verified_action(seedResNorm))).thenDo resNormPass).thenDo
    (verified_action(resOut))).congr (fun _ => rfl)

theorem resRegion_cost (z : ResIn) :
    resRegion.plan.cost z =
      1 + replyRegion.plan.cost (z.1, z.2.2) + 1 +
        hRegion.plan.cost (z.1.fuelH, z.1.size + 2, z.2.1) + 1 + 1 +
        (3 * z.1.size + 4) + (3 * z.1.size + 4) + (3 * z.1.size + 4) +
        (3 * z.1.size + 4) + (3 * z.1.size + 4) + (3 * z.1.size + 4) +
        (3 * z.1.size + 4) + (3 * z.1.size + 4) + (3 * (z.1.size + 2) + 4) +
        (3 * (z.1.size + 2) + 4) + (3 * (z.1.size + 2) + 4) + 1 +
        (4 * (z.1.size + 2) + 3) + 1 := rfl

/-! ## Correctness and bounds -/

private theorem member_getD (x : Packet) (j : Fin x.size) :
    x.2.getD j.val default = x.2.get j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
  rfl

theorem res_value (x : Packet) (y : IVec) (reply : Physical.Answer) :
    match residualOf x (y.vec (x.size + 2)) reply with
    | none => (resRun (x, y, reply)).2.1 = 0
    | some g => (resRun (x, y, reply)).2.1 = 1 ∧
        (resRun (x, y, reply)).2.2.2.length = x.size + 2 ∧
        (resRun (x, y, reply)).2.2.vec (x.size + 2) = g := by
  set z : ResIn := (x, y, reply) with hz
  set l := x.size with hl
  set n := x.size + 2 with hn
  set b := resBase z with hb
  obtain ⟨hsig_ne, hsig_pos, hsig_dec, -, hcost_val⟩ := reply_value x reply
  obtain ⟨-, hh_val⟩ := h_value x.fuelH n y
  set r := replyOf x reply with hr_def
  set σ := blockScale x.M r.1 with hσ_def
  set d := scaleData σ x.oracleData with hd_def
  have hσ_pos : 0 < b.2.2.1.2.1.2 := hsig_pos
  have hσ_dec : decode b.2.2.1.2.1 = σ := hsig_dec
  have hhR_pos : 0 < b.2.1.2.2.1.2 := normR_pos _
  have hhR_dec : decode b.2.1.2.2.1 = x.h := decode_normR _
  have htau_pos : 0 < b.2.1.2.2.2.1.2 := normR_pos _
  have htau_dec : decode b.2.1.2.2.2.1 = x.tau := decode_normR _
  have hdenInv_pos : 0 < b.2.1.2.2.2.2.1.2 := rInv_pos _
  have hdenInv_dec : decode b.2.1.2.2.2.2.1 = (x.alpha * x.h)⁻¹ := by
    change decode (rInv (rMul (normR x.1.2.2.2.2.1.2.1) (normR x.1.2.2.2.2.1.1))) = _
    rw [decode_rInv, decode_rMul, decode_normR, decode_normR]
    rfl
  have hrateInv_pos : 0 < b.2.1.2.2.2.2.2.1.2 := rInv_pos _
  have hrateInv_dec : decode b.2.1.2.2.2.2.2.1 = x.rate⁻¹ := decode_rInv _
  have homHalf_pos : 0 < b.2.1.2.2.2.2.2.2.2 := rMul_pos (normR_pos _) (by decide)
  have homHalf_dec : decode b.2.1.2.2.2.2.2.2 = x.omega / 2 := by
    change decode (rMul (normR x.1.2.2.2.2.2.2.1) ((1, 0), 2)) = _
    rw [decode_rMul, decode_normR, decode_q' ((1, 0), 2), q_nat]
    change x.omega * (1 / 2) = x.omega / 2
    ring
  have hcost_eq : ∀ j : Fin l, (if d.loads then r.2 j else 0) = r.2 j := by
    intro j
    by_cases hld : x.loads ≠ 0
    · have hdl : d.loads = true := by simp [hd_def, scaleData, Packet.oracleData, hld]
      rw [if_pos hdl]
    · have hdl : d.loads = false := by simp [hd_def, scaleData, Packet.oracleData, hld]
      rw [if_neg (by simp [hdl])]
      rw [hr_def]; unfold replyOf
      rw [if_neg (by omega)]
  have hz_val : ∀ j : Fin l,
      0 < ((resZ z).2.getD j.val ((0, 0), 1)).2 ∧
      decode ((resZ z).2.getD j.val ((0, 0), 1)) =
        movedCell x.h (x.base j) (y.vec n ⟨j.val + 2, by omega⟩) := by
    intro j
    have hms : (resMS z).2.getD j.val ((0, 0), 1) = resScaleAt b j.val := by
      dsimp only [resMS]; rw [show b.2.1.1 = l from rfl, getD_range, if_pos j.isLt]
    have hm : (resZ z).2.getD j.val ((0, 0), 1) = resMovedAt (resMS z) j.val := by
      dsimp only [resZ]; rw [show (resMS z).1.2.1.1 = l from rfl, getD_range, if_pos j.isLt]
    rw [hm]; dsimp only [resMovedAt]
    rw [hms]; dsimp only [resScaleAt]
    rw [show (resMS z).1 = b from rfl, show b.1 = (x, y, reply) from rfl]
    refine ⟨movedFromScale_pos (normR_pos _)
      (rAdd_pos Nat.one_pos (rMul_pos hhR_pos (normR_pos _))), ?_⟩
    rw [decode_movedFromScale hhR_pos (normR_pos _), hhR_dec, decode_normR, decode_normR,
      member_getD x j]
    rfl
  have hzi_val : ∀ j : Fin l,
      0 < ((resZInv z).2.getD j.val ((0, 0), 1)).2 ∧
      decode ((resZInv z).2.getD j.val ((0, 0), 1)) =
        (movedCell x.h (x.base j) (y.vec n ⟨j.val + 2, by omega⟩))⁻¹ := by
    intro j
    have hget : (resZInv z).2.getD j.val ((0, 0), 1) = resZInvAt (resZ z) j.val := by
      dsimp only [resZInv]; rw [show (resZ z).1.1.2.1.1 = l from rfl, getD_range, if_pos j.isLt]
    rw [hget]; dsimp only [resZInvAt]
    exact ⟨rInv_pos _, by rw [decode_rInv, (hz_val j).2]⟩
  have hpp_val : ∀ j : Fin l,
      0 < ((resPP z).2.getD j.val ((0, 0), 1)).2 ∧
      decode ((resPP z).2.getD j.val ((0, 0), 1)) =
        x.tau * (if d.loads then r.2 j else 0) + σ * x.linear j := by
    intro j
    have hget : (resPP z).2.getD j.val ((0, 0), 1) = resPosAt (resZInv z) j.val := by
      dsimp only [resPP]; rw [show (resZInv z).1.1.1.2.1.1 = l from rfl, getD_range, if_pos j.isLt]
    rw [hget]; dsimp only [resPosAt]
    rw [show (resZInv z).1.1.1 = b from rfl, show b.1 = (x, y, reply) from rfl,
      show b.2.2.1.2.2 = (replyRun (x, reply)).2.2 from rfl]
    refine ⟨rAdd_pos (rMul_pos htau_pos (hcost_val j).1) (rMul_pos hσ_pos (normR_pos _)), ?_⟩
    rw [decode_rAdd (rMul_pos htau_pos (hcost_val j).1) (rMul_pos hσ_pos (normR_pos _)),
      decode_rMul, decode_rMul, htau_dec, (hcost_val j).2, hcost_eq j, hσ_dec, decode_normR,
      member_getD x j]
    rfl
  have hnm_val : ∀ j : Fin l,
      0 < ((resNM z).2.getD j.val ((0, 0), 1)).2 ∧
      decode ((resNM z).2.getD j.val ((0, 0), 1)) =
        (σ * x.mult j) / movedCell x.h (x.base j) (y.vec n ⟨j.val + 2, by omega⟩) := by
    intro j
    have hget : (resNM z).2.getD j.val ((0, 0), 1) = resNegMultAt (resPP z) j.val := by
      dsimp only [resNM]; rw [show (resPP z).1.1.1.1.2.1.1 = l from rfl, getD_range, if_pos j.isLt]
    rw [hget]; dsimp only [resNegMultAt]
    rw [show (resPP z).1 = resZInv z from rfl, show (resZInv z).1.1.1 = b from rfl,
      show b.1 = (x, y, reply) from rfl]
    refine ⟨rMul_pos (rMul_pos hσ_pos (normR_pos _)) (hzi_val j).1, ?_⟩
    rw [decode_rMul, decode_rMul, hσ_dec, decode_normR, (hzi_val j).2, member_getD x j,
      ← div_eq_mul_inv]
    rfl
  have hnp_val : ∀ j : Fin l,
      0 < ((resNP z).2.getD j.val ((0, 0), 1)).2 ∧
      decode ((resNP z).2.getD j.val ((0, 0), 1)) =
        (σ * x.mult j) / movedCell x.h (x.base j) (y.vec n ⟨j.val + 2, by omega⟩) +
          σ * x.price j := by
    intro j
    have hget : (resNP z).2.getD j.val ((0, 0), 1) = resNegAt (resNM z) j.val := by
      dsimp only [resNP]
      rw [show (resNM z).1.1.1.1.1.2.1.1 = l from rfl, getD_range, if_pos j.isLt]
    rw [hget]; dsimp only [resNegAt]
    rw [show (resNM z).1.1.1.1.1 = b from rfl, show b.1 = (x, y, reply) from rfl]
    have h2 := rMul_pos hσ_pos (normR_pos (x.2.getD j.val default).2.2.1)
    refine ⟨rAdd_pos (hnm_val j).1 h2, ?_⟩
    rw [decode_rAdd (hnm_val j).1 h2, (hnm_val j).2, decode_rMul, hσ_dec, decode_normR,
      member_getD x j]
    rfl
  have hbp_val : ∀ j : Fin l,
      0 < ((resBP z).2.getD j.val ((0, 0), 1)).2 ∧
      decode ((resBP z).2.getD j.val ((0, 0), 1)) = blockPart d r.2 (y.vec n) j := by
    intro j
    have hget : (resBP z).2.getD j.val ((0, 0), 1) = resBlockAt (resNP z) j.val := by
      dsimp only [resBP]
      rw [show (resNP z).1.1.1.1.1.1.2.1.1 = l from rfl, getD_range, if_pos j.isLt]
    rw [hget]; dsimp only [resBlockAt]
    rw [show (resNP z).1.1 = resPP z from rfl, show (resPP z).1.1.1.1 = b from rfl,
      show b.1 = (x, y, reply) from rfl]
    have h1 := rMul_pos (normR_pos (x.2.getD j.val default).1) hdenInv_pos
    have h2 := rAdd_pos (hpp_val j).1 (rNeg_pos (hnp_val j).1)
    refine ⟨rMul_pos h1 h2, ?_⟩
    rw [decode_rMul, decode_rMul, decode_rAdd (hpp_val j).1 (rNeg_pos (hnp_val j).1),
      decode_rNeg, decode_normR, hdenInv_dec, (hpp_val j).2, (hnp_val j).2, member_getD x j]
    unfold blockPart residualCell
    change x.base j * (x.alpha * x.h)⁻¹ *
      (x.tau * (if d.loads then r.2 j else 0) + σ * x.linear j +
        -((σ * x.mult j) / movedCell x.h (x.base j) (y.vec n ⟨j.val + 2, by omega⟩) +
          σ * x.price j)) = _
    simp only [hd_def, scaleData, Packet.oracleData]
    rw [← div_eq_mul_inv]
    ring
  have ht_val : ∀ j : Fin l,
      0 < ((resT z).2.getD j.val ((0, 0), 1)).2 ∧
      decode ((resT z).2.getD j.val ((0, 0), 1)) =
        blockPart d r.2 (y.vec n) j / x.rate - σ * x.rhs j := by
    intro j
    have hget : (resT z).2.getD j.val ((0, 0), 1) = resTermAt (resBP z) j.val := by
      dsimp only [resT]
      rw [show (resBP z).1.1.1.1.1.1.1.2.1.1 = l from rfl, getD_range, if_pos j.isLt]
    rw [hget]; dsimp only [resTermAt]
    rw [show (resBP z).1.1.1.1.1.1.1 = b from rfl, show b.1 = (x, y, reply) from rfl]
    have h1 := rMul_pos (hbp_val j).1 hrateInv_pos
    have h2 := rNeg_pos (rMul_pos hσ_pos (normR_pos (x.2.getD j.val default).2.2.2.2))
    refine ⟨rAdd_pos h1 h2, ?_⟩
    rw [decode_rAdd h1 h2, decode_rNeg, decode_rMul, decode_rMul, (hbp_val j).2, hrateInv_dec,
      hσ_dec, decode_normR, member_getD x j, ← div_eq_mul_inv, ← sub_eq_add_neg]
    rfl
  have hsh_val : ∀ a : Fin n,
      0 < ((resSH z).2.getD a.val ((0, 0), 1)).2 ∧
      decode ((resSH z).2.getD a.val ((0, 0), 1)) = σ * hClosed x.fuelH (y.vec n a) := by
    intro a
    have hget : (resSH z).2.getD a.val ((0, 0), 1) = resSHAt (resT z) a.val := by
      dsimp only [resSH]
      rw [show (resT z).1.1.1.1.1.1.1.1.2.1.2.1 = n from rfl, getD_range, if_pos a.isLt]
    rw [hget]; dsimp only [resSHAt]
    rw [show (resT z).1.1.1.1.1.1.1.1 = b from rfl, show b.2.2.2 = hRun (x.fuelH, n, y) from rfl]
    refine ⟨rMul_pos hσ_pos (hh_val a).1, ?_⟩
    rw [decode_rMul, hσ_dec, (hh_val a).2]
  have hax_val : ∀ a : Fin n,
      0 < ((resAx z).2.getD a.val ((0, 0), 1)).2 ∧
      decode ((resAx z).2.getD a.val ((0, 0), 1)) =
        axisValue x.fuelH σ x.rate (blockPart d r.2 (y.vec n)) (fun j => σ * x.rhs j)
          (y.vec n) a := by
    intro a
    have hget : (resAx z).2.getD a.val ((0, 0), 1) = resAxisAt (resSH z) a.val := by
      dsimp only [resAx]
      rw [show (resSH z).1.1.1.1.1.1.1.1.1.2.1.2.1 = n from rfl, getD_range, if_pos a.isLt]
    rw [hget]; dsimp only [resAxisAt]
    rw [show (resSH z).1 = resT z from rfl]
    unfold axisValue
    by_cases ha : 2 ≤ a.val
    · rw [dif_pos ha, if_pos ha, if_pos ha, if_pos ha]
      set j : Fin l := ⟨a.val - 2, by have := a.isLt; omega⟩
      refine ⟨rAdd_pos (hsh_val a).1 (ht_val j).1, ?_⟩
      rw [decode_rAdd (hsh_val a).1 (ht_val j).1, (hsh_val a).2, (ht_val j).2]
    · rw [dif_neg ha, if_neg ha, if_neg ha, if_neg ha]
      exact hsh_val a
  set gVec : IVec := (x.P, (resG z).2) with hgVec
  have hg_len : gVec.2.length = n := by
    rw [hgVec]; dsimp only [resG]
    rw [List.length_map, List.length_range]
    rfl
  have hg_eq : gVec.vec n = fun a => gridQ x.P
      (axisValue x.fuelH σ x.rate (blockPart d r.2 (y.vec n)) (fun j => σ * x.rhs j)
        (y.vec n) a) := by
    funext a
    rw [hgVec]; dsimp only [IVec.vec, resG]
    rw [show (resAx z).1.1.1.1.1.1.1.1.1.1.2.1.2.1 = n from rfl, get_range _ _ _ _ a.isLt]
    dsimp only [resGridAt]
    rw [show (resAx z).1.1.1.1.1.1.1.1.1.1.1.1.1.2.2.2.1.1 = x.P from rfl,
      decode_floorDiv x.P (hax_val a).1, (hax_val a).2]
  have hnsq : (List.range n).foldl (resNormStep (resG z)) 0 =
      ∑ i ∈ range n, absP (gVec.2.getD i (0, 0)) * absP (gVec.2.getD i (0, 0)) :=
    sum_sq_foldl (fun i => absP (gVec.2.getD i (0, 0))) n
  have hom_pos : 0 < (rMul b.2.2.1.2.1 b.2.1.2.2.2.2.2.2).2 := rMul_pos hσ_pos homHalf_pos
  have hom_dec : decode (rMul b.2.2.1.2.1 b.2.1.2.2.2.2.2.2) = σ * (x.omega / 2) := by
    rw [decode_rMul, hσ_dec, homHalf_dec]
  have hacc_iff :
      (b.2.2.1.1 ≤ x.M ∧ (x.P = 0 ∨
        (List.range n).foldl (resNormStep (resG z)) 0 *
          ((rMul b.2.2.1.2.1 b.2.1.2.2.2.2.2.2).2 * (rMul b.2.2.1.2.1 b.2.1.2.2.2.2.2.2).2) ≤
          (absP (rMul b.2.2.1.2.1 b.2.1.2.2.2.2.2.2).1 *
            absP (rMul b.2.2.1.2.1 b.2.1.2.2.2.2.2.2).1) * (x.P * x.P))) ↔
      (σ ≠ 0 ∧ ∑ a : Fin n, gVec.vec n a * gVec.vec n a ≤ (σ * (x.omega / 2)) ^ 2) := by
    rw [hnsq]
    have hiff := normSq_le_iff gVec n (rMul b.2.2.1.2.1 b.2.1.2.2.2.2.2.2) hom_pos
    rw [hom_dec] at hiff
    exact and_congr hsig_ne hiff
  have hres_eq : residualOf x (y.vec (x.size + 2)) reply =
      if σ ≠ 0 ∧ ∑ a : Fin n, gVec.vec n a * gVec.vec n a ≤ (σ * (x.omega / 2)) ^ 2
      then none else some (gVec.vec n) := by
    unfold residualOf
    dsimp only
    change (if σ ≠ 0 ∧ ∑ a : Fin n,
        (fun a : Fin n => gridQ x.P (axisValue x.fuelH σ x.rate (blockPart d r.2 (y.vec n))
          (fun j => σ * x.rhs j) (y.vec n) a)) a *
        (fun a : Fin n => gridQ x.P (axisValue x.fuelH σ x.rate (blockPart d r.2 (y.vec n))
          (fun j => σ * x.rhs j) (y.vec n) a)) a ≤ (σ * (x.omega / 2)) ^ 2
      then none else some (fun a : Fin n => gridQ x.P (axisValue x.fuelH σ x.rate
          (blockPart d r.2 (y.vec n)) (fun j => σ * x.rhs j) (y.vec n) a))) = _
    rw [← hg_eq]
  rw [hres_eq]
  dsimp only [resRun, resOut]
  rw [show (resG z).1.1.1.1.1.1.1.1.1.1.1 = b from rfl,
      show b.2.1.2.1 = n from rfl,
      show b.1 = (x, y, reply) from rfl]
  dsimp only
  rw [show x.1.2.2.2.1.2.1 = x.M from rfl, show x.1.2.2.2.1.1 = x.P from rfl]
  by_cases hacc : σ ≠ 0 ∧ ∑ a : Fin n, gVec.vec n a * gVec.vec n a ≤ (σ * (x.omega / 2)) ^ 2
  · rw [if_pos hacc]
    dsimp only
    rw [if_pos (hacc_iff.2 hacc)]
  · rw [if_neg hacc]
    dsimp only
    rw [if_neg (fun h' => hacc (hacc_iff.1 h'))]
    exact ⟨rfl, hg_len, rfl⟩

theorem res_bound (x : Packet) (y : IVec) (reply : Physical.Answer) (w L : ℕ)
    (hx : x.Bounded w) (hy : y.Le L) (hr : ReplyLe L reply) :
    resRegion.plan.cost (x, y, reply) ≤ kernelWork 220 1 1 x w L ∧
    (resRun (x, y, reply)).2.2.Le (20 * widthAt x w L) := by
  set z : ResIn := (x, y, reply) with hz
  set l := x.size with hl
  set n := x.size + 2 with hn
  set W := widthAt x w L with hW
  set b := resBase z with hb
  have hW1 : w + L + 1 ≤ W := by
    have := Nat.zero_le (2 ^ x.fuelH); rw [hW]; unfold widthAt; omega
  have hP : x.P ≤ 2 ^ w := hx.nat x.P (by simp)
  have hrep_cost := reply_cost x reply w L hx hr
  obtain ⟨hh_cost, hh_fits⟩ := h_fits_and_cost x.fuelH n y L hy
  obtain ⟨hσ_fits, hcost_fits⟩ := reply_fits x reply w hx
  have hhR : Fits b.2.1.2.2.1 w := fits_normR (hx.scalar _ (by simp [hz]))
  have haR : Fits (normR x.1.2.2.2.2.1.2.1) w := fits_normR (hx.scalar _ (by simp))
  have htauR : Fits b.2.1.2.2.2.1 w := fits_normR (hx.scalar _ (by simp [hz]))
  have hdenInv : Fits b.2.1.2.2.2.2.1 (2 * w) :=
    (fits_rInv (fits_rMul haR hhR)).mono (by omega)
  have hrateInv : Fits b.2.1.2.2.2.2.2.1 w := fits_rInv (hx.scalar _ (by simp [hz]))
  have hmem : ∀ j < l,
      Fits (normR (x.2.getD j default).1) w ∧
      Fits (normR (x.2.getD j default).2.1) w ∧
      Fits (normR (x.2.getD j default).2.2.1) w ∧
      Fits (normR (x.2.getD j default).2.2.2.1) w ∧
      Fits (normR (x.2.getD j default).2.2.2.2) w := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have hm := hx.member x.2[j] (List.getElem_mem hj)
    exact ⟨fits_normR hm.1, fits_normR hm.2.1, fits_normR hm.2.2.1,
      fits_normR hm.2.2.2.1, fits_normR hm.2.2.2.2⟩
  have hms_fits : ∀ j < l, Fits ((resMS z).2.getD j ((0, 0), 1)) (w + L + 1) := by
    intro j hj
    dsimp only [resMS]; rw [show b.2.1.1 = l from rfl, getD_range, if_pos hj]
    have hyr : Fits (normR (y.2.getD (j + 2) (0, 0), y.1)) L :=
      fits_normR ⟨getD_bound (fun p => magnitude p ≤ 2 ^ L) _ _ _ hy.2 (by simp [magnitude]), hy.1⟩
    exact (fits_rAdd (fits_nat (w := 0) (by simp) (by simp)) (fits_rMul hhR hyr)).mono (by omega)
  have hz_fits : ∀ j < l, Fits ((resZ z).2.getD j ((0, 0), 1)) (2 * w + L + 1) := by
    intro j hj
    dsimp only [resZ]; rw [show (resMS z).1.2.1.1 = l from rfl, getD_range, if_pos hj]
    exact (fits_movedFromScale (hmem j hj).1 (hms_fits j hj)).mono (by omega)
  have hzi_fits : ∀ j < l, Fits ((resZInv z).2.getD j ((0, 0), 1)) (2 * w + L + 1) := by
    intro j hj
    dsimp only [resZInv]; rw [show (resZ z).1.1.2.1.1 = l from rfl, getD_range, if_pos hj]
    exact fits_rInv (hz_fits j hj)
  have hpp_fits : ∀ j < l, Fits ((resPP z).2.getD j ((0, 0), 1)) (4 * w + 3) := by
    intro j hj
    dsimp only [resPP]; rw [show (resZInv z).1.1.1.2.1.1 = l from rfl, getD_range, if_pos hj]
    have hc : Fits (b.2.2.1.2.2.getD j ((0, 0), 1)) (w + 2) :=
      getD_bound (fun a => Fits a (w + 2)) _ _ _ hcost_fits
        (fits_nat (w := w + 2) (by simp) Nat.one_le_two_pow)
    exact (fits_rAdd (fits_rMul htauR hc) (fits_rMul hσ_fits (hmem j hj).2.1)).mono (by omega)
  have hnm_fits : ∀ j < l, Fits ((resNM z).2.getD j ((0, 0), 1)) (4 * w + L + 1) := by
    intro j hj
    dsimp only [resNM]; rw [show (resPP z).1.1.1.1.2.1.1 = l from rfl, getD_range, if_pos hj]
    exact (fits_rMul (fits_rMul hσ_fits (hmem j hj).2.2.2.1) (hzi_fits j hj)).mono (by omega)
  have hnp_fits : ∀ j < l, Fits ((resNP z).2.getD j ((0, 0), 1)) (6 * w + L + 2) := by
    intro j hj
    dsimp only [resNP]; rw [show (resNM z).1.1.1.1.1.2.1.1 = l from rfl, getD_range, if_pos hj]
    exact (fits_rAdd (hnm_fits j hj) (fits_rMul hσ_fits (hmem j hj).2.2.1)).mono (by omega)
  have hbp_fits : ∀ j < l, Fits ((resBP z).2.getD j ((0, 0), 1)) (13 * w + L + 6) := by
    intro j hj
    dsimp only [resBP]; rw [show (resNP z).1.1.1.1.1.1.2.1.1 = l from rfl, getD_range, if_pos hj]
    exact (fits_rMul (fits_rMul (hmem j hj).1 hdenInv)
      (fits_rAdd (hpp_fits j hj) (fits_rNeg (hnp_fits j hj)))).mono (by omega)
  have ht_fits : ∀ j < l, Fits ((resT z).2.getD j ((0, 0), 1)) (16 * w + L + 7) := by
    intro j hj
    dsimp only [resT]; rw [show (resBP z).1.1.1.1.1.1.1.2.1.1 = l from rfl, getD_range, if_pos hj]
    exact (fits_rAdd (fits_rMul (hbp_fits j hj) hrateInv)
      (fits_rNeg (fits_rMul hσ_fits (hmem j hj).2.2.2.2))).mono (by omega)
  have hsh_fits : ∀ a < n, Fits ((resSH z).2.getD a ((0, 0), 1)) (w + 3 * L + 6) := by
    intro a ha
    dsimp only [resSH]
    rw [show (resT z).1.1.1.1.1.1.1.1.2.1.2.1 = n from rfl, getD_range, if_pos ha]
    have hh : Fits (b.2.2.2.getD a ((0, 0), 1)) (3 * L + 6) :=
      getD_bound (fun r => Fits r (3 * L + 6)) _ _ _ hh_fits
        (fits_nat (w := 3 * L + 6) (by simp) Nat.one_le_two_pow)
    exact (fits_rMul hσ_fits hh).mono (by omega)
  have hax_fits : ∀ a < n, Fits ((resAx z).2.getD a ((0, 0), 1)) (17 * W) := by
    intro a ha
    dsimp only [resAx]
    rw [show (resSH z).1.1.1.1.1.1.1.1.1.2.1.2.1 = n from rfl, getD_range, if_pos ha]
    dsimp only [resAxisAt]
    by_cases h2 : 2 ≤ a
    · rw [if_pos h2, if_pos h2, if_pos h2]
      exact (fits_rAdd (hsh_fits a ha) (ht_fits (a - 2) (by omega))).mono (by omega)
    · rw [if_neg h2, if_neg h2, if_neg h2]
      exact (hsh_fits a ha).mono (by omega)
  have hax_pos : ∀ a < n, 0 < ((resAx z).2.getD a ((0, 0), 1)).2 := by
    intro a ha
    obtain ⟨-, hsig_pos, -, -, hcost_val⟩ := reply_value x reply
    obtain ⟨-, hh_val⟩ := h_value x.fuelH n y
    dsimp only [resAx]
    rw [show (resSH z).1.1.1.1.1.1.1.1.1.2.1.2.1 = n from rfl, getD_range, if_pos ha]
    have hsh_p : 0 < ((resSH z).2.getD a ((0, 0), 1)).2 := by
      dsimp only [resSH]
      rw [show (resT z).1.1.1.1.1.1.1.1.2.1.2.1 = n from rfl, getD_range, if_pos ha]
      exact rMul_pos hsig_pos (hh_val ⟨a, ha⟩).1
    dsimp only [resAxisAt]
    by_cases h2 : 2 ≤ a
    · rw [if_pos h2]
      have hj : a - 2 < l := by omega
      have ht_p : 0 < ((resT z).2.getD (a - 2) ((0, 0), 1)).2 := by
        dsimp only [resT]
        rw [show (resBP z).1.1.1.1.1.1.1.2.1.1 = l from rfl, getD_range, if_pos hj]
        have hbp_p : 0 < ((resBP z).2.getD (a - 2) ((0, 0), 1)).2 := by
          dsimp only [resBP]
          rw [show (resNP z).1.1.1.1.1.1.2.1.1 = l from rfl, getD_range, if_pos hj]
          have hpp_p : 0 < ((resPP z).2.getD (a - 2) ((0, 0), 1)).2 := by
            dsimp only [resPP]
            rw [show (resZInv z).1.1.1.2.1.1 = l from rfl, getD_range, if_pos hj]
            exact rAdd_pos (rMul_pos (normR_pos _) (hcost_val ⟨a - 2, hj⟩).1)
              (rMul_pos hsig_pos (normR_pos _))
          have hnp_p : 0 < ((resNP z).2.getD (a - 2) ((0, 0), 1)).2 := by
            dsimp only [resNP]
            rw [show (resNM z).1.1.1.1.1.2.1.1 = l from rfl, getD_range, if_pos hj]
            have hnm_p : 0 < ((resNM z).2.getD (a - 2) ((0, 0), 1)).2 := by
              dsimp only [resNM]
              rw [show (resPP z).1.1.1.1.2.1.1 = l from rfl, getD_range, if_pos hj]
              have hzi_p : 0 < ((resZInv z).2.getD (a - 2) ((0, 0), 1)).2 := by
                dsimp only [resZInv]
                rw [show (resZ z).1.1.2.1.1 = l from rfl, getD_range, if_pos hj]
                exact rInv_pos _
              exact rMul_pos (rMul_pos hsig_pos (normR_pos _)) hzi_p
            exact rAdd_pos hnm_p (rMul_pos hsig_pos (normR_pos _))
          exact rMul_pos (rMul_pos (normR_pos _) (rInv_pos _)) (rAdd_pos hpp_p (rNeg_pos hnp_p))
        exact rAdd_pos (rMul_pos hbp_p (rInv_pos _)) (rNeg_pos (rMul_pos hsig_pos (normR_pos _)))
      exact rAdd_pos hsh_p ht_p
    · rw [if_neg h2]
      exact hsh_p
  refine ⟨?_, ?_⟩
  · rw [resRegion_cost]
    unfold kernelWork
    simp only [pow_one]
    have h1 : 1 ≤ W := by omega
    have hL : L ≤ W := by omega
    have hh_c : hRegion.plan.cost (x.fuelH, x.size + 2, y) ≤ (x.size + 2) * (6 * W + 90) + 80 := by
      rw [hn] at hh_cost
      refine hh_cost.trans ?_
      have : (x.size + 2) * (6 * L + 90) ≤ (x.size + 2) * (6 * W + 90) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    nlinarith
  · dsimp only [resRun, resOut]
    rw [show (resG z).1.1.1.1.1.1.1.1.1.1.1 = b from rfl, show b.1 = (x, y, reply) from rfl]
    refine ⟨hP.trans (Nat.pow_le_pow_right (by omega) (by omega)), fun p hp => ?_⟩
    dsimp only [resG] at hp
    rw [show (resAx z).1.1.1.1.1.1.1.1.1.1.2.1.2.1 = n from rfl] at hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    rw [List.mem_range] at ha
    dsimp only [resGridAt]
    rw [show (resAx z).1.1.1.1.1.1.1.1.1.1.1.1.1.2.2.2.1.1 = x.P from rfl]
    have hfl := magnitude_floorDiv x.P (hax_pos a ha)
    have hnum := (hax_fits a ha).num
    refine hfl.trans ?_
    have hmul : x.P * magnitude ((resAx z).2.getD a ((0, 0), 1)).1 ≤ 2 ^ (w + 17 * W) := by
      rw [pow_add]; exact Nat.mul_le_mul hP hnum
    have h1 : 1 ≤ 2 ^ (w + 17 * W) := Nat.one_le_two_pow
    have h2 : 2 ^ (w + 17 * W) + 1 ≤ 2 ^ (w + 17 * W + 1) := by rw [pow_succ]; omega
    exact (Nat.add_le_add_right hmul 1).trans
      (h2.trans (Nat.pow_le_pow_right (by omega) (by omega)))

noncomputable def residualKernel : ResidualKernel where
  run := resRun
  region := resRegion
  A := 220
  e := 1
  c := 20
  keeps z := by
    dsimp only [resRun, resOut]
    rfl
  value x y reply _ := res_value x y reply
  bound x y reply w L hx hy hr _ := res_bound x y reply w L hx hy hr

end BlockFlow.Word.BlockStep.Region.Vectors
