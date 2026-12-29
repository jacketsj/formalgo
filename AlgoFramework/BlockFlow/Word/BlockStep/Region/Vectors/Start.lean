import BlockFlow.Word.BlockStep.Region.Vectors.Passes

/-! The initial ball as words. -/

namespace BlockFlow.Word.BlockStep.Region.Vectors

open Engine Engine.FixedGrid Engine.SignedRatio MachineKit.Control
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR

set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

/-- The radius ratio of the packet. -/
abbrev radius (x : Packet) : Rat2 := x.1.2.2.2.2.2.1

/-- Packet, dimension, its square, denominator and diagonal numerator. -/
abbrev StartEnv := Packet × ℕ × ℕ × ℕ × Parts

def startEnv (x : Packet) : StartEnv :=
  (x, x.2.length + 2, (x.2.length + 2) * (x.2.length + 2),
    (normR (radius x)).2 * (normR (radius x)).2,
    rawMul (normR (radius x)).1 (normR (radius x)).1)

def zeroAt (_ : StartEnv) (_ : ℕ) : Parts := (0, 0)

abbrev StartMid := StartEnv × List Parts

def diagAt (e : StartMid) (k : ℕ) : Parts :=
  if k / e.1.2.1 = k % e.1.2.1 then e.1.2.2.2.2 else (0, 0)

def startOut (z : StartMid × List Parts) : Packet × IFrame :=
  (z.1.1.1, z.1.1.2.2.2.1, z.1.2, z.2)

def startRun (x : Packet) : Packet × IFrame :=
  let e := startEnv x
  let c := (List.range e.2.1).map (zeroAt e)
  startOut ((e, c), (List.range e.2.2.1).map (diagAt (e, c)))

def zeroWork (e : StartEnv) := 3 * e.2.1 + 4
instance : Growth zeroWork := by unfold zeroWork; infer_instance
def diagWork (e : StartMid) := 3 * e.1.2.2.1 + 4
instance : Growth diagWork := by unfold diagWork; infer_instance

noncomputable def zeroRegion :
    VerifiedRegion (fun e : StartEnv => (e, (List.range e.2.1).map (zeroAt e))) :=
  verified_bounded(Algorithm.fillRows (fun e : StartEnv => e.2.1) zeroAt, zeroWork,
    fill_cost (fun e : StartEnv => e.2.1) zeroAt)

noncomputable def diagRegion :
    VerifiedRegion (fun e : StartMid => (e, (List.range e.1.2.2.1).map (diagAt e))) :=
  verified_bounded(Algorithm.fillRows (fun e : StartMid => e.1.2.2.1) diagAt, diagWork,
    fill_cost (fun e : StartMid => e.1.2.2.1) diagAt)

noncomputable def startRegion : VerifiedRegion startRun :=
  ((((verified_action(startEnv)).thenDo zeroRegion).thenDo diagRegion).thenDo
    (verified_action(startOut))).congr (fun _ => rfl)

theorem startRegion_cost (x : Packet) :
    startRegion.plan.cost x =
      1 + zeroWork (startEnv x) +
        diagWork (startEnv x, (List.range (startEnv x).2.1).map (zeroAt (startEnv x))) + 1 := rfl

theorem decode_radius (x : Packet) :
    decode (rawMul (normR (radius x)).1 (normR (radius x)).1,
      (normR (radius x)).2 * (normR (radius x)).2) = x.R * x.R := by
  change decode (rMul (normR (radius x)) (normR (radius x))) = _
  rw [decode_rMul, decode_normR]
  rfl

noncomputable def startKernel : StartKernel where
  run := startRun
  region := startRegion
  A := 20
  e := 1
  c := 2
  keeps _ := rfl
  value x := by
    refine ⟨⟨by simp [startRun, startOut, startEnv, Packet.size], by simp [startRun, startOut, startEnv, Packet.size]⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · funext i
      simp only [IFrame.val, IFrame.center, IVec.vec, startRun, startOut, startFrame]
      rw [get_range _ _ _ _ (by exact i.isLt)]
      simp [zeroAt, decode_q]
    · funext i j
      have hk : i.val * (x.size + 2) + j.val < (x.size + 2) * (x.size + 2) := by
        have h1 := i.isLt
        have h2 := j.isLt
        calc i.val * (x.size + 2) + j.val < (i.val + 1) * (x.size + 2) := by
              rw [Nat.succ_mul]; omega
          _ ≤ _ := Nat.mul_le_mul_right _ h1
      have hd : (i.val * (x.size + 2) + j.val) / (x.size + 2) = i.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt,
          Nat.zero_add]
      have hm : (i.val * (x.size + 2) + j.val) % (x.size + 2) = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      simp only [IFrame.val, startRun, startOut, startFrame]
      rw [get_range _ _ _ _ (by exact hk)]
      simp only [diagAt, startEnv]
      rw [show x.2.length = x.size from rfl, hd, hm]
      by_cases h : i = j
      · subst h
        rw [if_pos rfl, if_pos rfl]
        exact decode_radius x
      · rw [if_neg (fun h' => h (Fin.ext h')), if_neg h]
        simp [decode_q]
  bound x w hx := by
    have hW : w + 1 ≤ widthAt x w 0 := by unfold widthAt; have := Nat.zero_le (2 ^ x.fuelH); omega
    constructor
    · rw [startRegion_cost]
      unfold zeroWork diagWork kernelWork startEnv
      dsimp only
      rw [show x.2.length = x.size from rfl]
      have h1 : (x.size + 2) * (x.size + 2) ≤ (x.size + 3) ^ 2 := by nlinarith
      have h2 : x.size + 3 ≤ (x.size + 3) ^ 2 := Nat.le_self_pow (by omega) _
      have h3 : 1 ≤ widthAt x w 0 ^ 1 := by rw [pow_one]; omega
      have h4 := Nat.mul_le_mul_left (20 * (x.size + 3) ^ 2) h3
      omega
    · have hR : Fits (normR (radius x)) w := fits_normR (hx.scalar _ (by simp [radius]))
      have h := fits_rMul hR hR
      have hle : 2 ^ (w + w) ≤ 2 ^ (2 * widthAt x w 0) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨h.den.trans hle, ?_, ?_⟩
      · intro p hp
        simp only [startRun, startOut, List.mem_map] at hp
        obtain ⟨k, -, rfl⟩ := hp
        simp [zeroAt, magnitude]
      · intro p hp
        simp only [startRun, startOut, List.mem_map] at hp
        obtain ⟨k, -, rfl⟩ := hp
        unfold diagAt
        split
        · exact h.num.trans hle
        · simp [magnitude]

end BlockFlow.Word.BlockStep.Region.Vectors
