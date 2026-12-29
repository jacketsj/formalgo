import BlockFlow.Word.BlockStep.Region.Vectors.Passes

/-! The answer words of an accepted center. -/

namespace BlockFlow.Word.BlockStep.Region.Vectors

open Engine Engine.FixedGrid Engine.SignedRatio MachineKit.Control
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR

set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

theorem convert_congr (S : ℕ) (a b : Rat2) (h : decode a = decode b) :
    SignedRatio.convert S a = SignedRatio.convert S b := by
  have hm : ∀ c : Rat2, SignedRatio.model c = ((decode c : ℚ) : ℝ) := by
    intro c
    rw [decode_q']
    simp [SignedRatio.model, FixedGrid.raw, q]
  rw [SignedRatio.convert_eq, SignedRatio.convert_eq, hm, hm, h]

abbrev ReadIn := Packet × IVec
abbrev ReadEnv := ReadIn × ℕ

def readEnv (z : ReadIn) : ReadEnv := (z, z.1.2.length)

def readAt (e : ReadEnv) (j : ℕ) : Parts :=
  SignedRatio.convert e.1.1.1.2.2.2.1.2.2 (e.1.2.2.getD (j + 2) (0, 0), e.1.2.1)

def readOut (z : ReadEnv × List Parts) : ReadIn × List Parts := (z.1.1, z.2)

def readRun (z : ReadIn) : ReadIn × List Parts :=
  readOut (readEnv z, (List.range (readEnv z).2).map (readAt (readEnv z)))

def readWork (e : ReadEnv) := 3 * e.2 + 4
instance : Growth readWork := by unfold readWork; infer_instance

noncomputable def readPass :
    VerifiedRegion (fun e : ReadEnv => (e, (List.range e.2).map (readAt e))) :=
  verified_bounded(Algorithm.fillRows (fun e : ReadEnv => e.2) readAt, readWork,
    fill_cost (fun e : ReadEnv => e.2) readAt)

noncomputable def readRegion : VerifiedRegion readRun :=
  (((verified_action(readEnv)).thenDo readPass).thenDo (verified_action(readOut))).congr
    (fun _ => rfl)

theorem readRegion_cost (z : ReadIn) :
    readRegion.plan.cost z = 1 + readWork (readEnv z) + 1 := rfl

noncomputable def readoutKernel : ReadoutKernel where
  run := readRun
  region := readRegion
  A := 20
  e := 1
  keeps _ := rfl
  value x y hy := by
    change (List.range x.size).map (readAt (readEnv (x, y))) = _
    apply List.ext_getElem
    · simp
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    refine convert_congr _ _ _ ?_
    have h : ∀ r : ℚ, decode (encode r) = r := RationalWords.domain.left
    rw [h]
    rfl
  bound x y w L _ _ _ := by
    rw [readRegion_cost]
    change 1 + (3 * x.size + 4) + 1 ≤ 20 * (x.size + 3) ^ 1 * widthAt x w L ^ 1
    have h1 : 1 ≤ widthAt x w L := Nat.le_add_left _ _
    have h := Nat.mul_le_mul_left (20 * (x.size + 3)) h1
    simp only [pow_one]
    omega

end BlockFlow.Word.BlockStep.Region.Vectors
