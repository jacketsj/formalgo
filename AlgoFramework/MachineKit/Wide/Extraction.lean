import MachineKit.Wide.Initial
import MachineKit.Wide.ExtractionBounds
import MachineKit.Certificate

/-! # Extract the natural execution of a certified program

Both compiler passes are reused before choosing any machine-word
representation. This exposes their uniform allocation and step bounds
as well as the precise input and output packets.
-/
namespace MachineKit.Wide

open Formalgo Formalgo.Lib.IR

variable {I O : Type} [Code I ℕ] [Code O ℕ]

/-- The separated natural run of a portable certificate, with a linear
space/step estimate and a polynomial value cap. The output occupies the
prefix immediately after the input. -/
-- Sketch: Apply the frame compiler to the source execution and the arena
-- compiler to the resulting block execution. Their affine estimates are
-- in source steps, while the cap also dominates the maximum input word.
theorem extract {p : Prog} {spec : IOSpec I O} {budget : I → ℕ}
    (c : Portable.Certificate p spec budget) :
    ∃ K C d : ℕ, ∀ x : I,
      ∃ (y : O) (stf : NatState) (k W maxMem maxTape : ℕ),
        spec.valid x y ∧
        NatRun (Portable.flat p) W maxMem maxTape
          (initial (Code.encode (Value := ℕ) x)) stf k ∧
        k + maxMem + maxTape + (Code.encode (Value := ℕ) y).length ≤ K * (budget x + 1) ∧
        W ≤ C * (inputMetric x + 2) ^ d ∧
        1 < W ∧ maxMem ≤ W ∧ maxTape ≤ W ∧
        (∀ i, (initial (Code.encode (Value := ℕ) x)).tape i < W) ∧
        3 + 3 * ((Code.encode (Value := ℕ) x).length + (Code.encode (Value := ℕ) y).length) ≤ maxTape ∧
        (∀ i < 3 + 3 * (Code.encode (Value := ℕ) x).length,
          stf.tape i = (initial (Code.encode (Value := ℕ) x)).tape i) ∧
        (∀ j (hj : j < (Code.encode (Value := ℕ) y).length),
          let base := 3 + 3 * (Code.encode (Value := ℕ) x).length
          stf.tape (base + 3 * j) = 1 ∧
            stf.tape (base + 3 * j + 1) = (Code.encode (Value := ℕ) y)[j] ∧
            stf.tape (base + 3 * j + 2) = 0) := by
  obtain ⟨W, T, factor, pos, ⟨C, d, growth⟩, run, time⟩ := c.proof
  let bp := compileBlock p
  let A := compileBlockStepFactor p
  let B := compileNatStepFactor bp
  let slope := compileNatMemSlope bp
  let offset := compileNatMemConst bp
  let literals := natProgMaxConst (Portable.flat p)
  let K := (B + slope + 3) * (A + 1) + offset + 114
  refine ⟨K * (factor + 1), C + K * (C + 1) + literals + 1, d + 1, fun x => ?_⟩
  obtain ⟨y, st, k, hex, hk, hi, ho, hy⟩ := run x
  obtain ⟨bf, kb, br, hkb, _, hbi, hbo⟩ := compileBlock_sound c.formed hex
  let xs := Code.encode (Value := ℕ) x
  let ys := Code.encode (Value := ℕ) y
  let maxMem := compileNatMaxMem bp kb
  let maxTape := 3 + 3 * xs.length + 3 * kb + 3 * k + 4
  let cap := W x + maxMem + maxTape + literals + inputMetric x + 1
  have hin : xs.length ≤ k := by
    have h := hex.inputCost
    rw [hi, List.length_nil, Nat.zero_add] at h
    exact h
  have hout : ys.length ≤ k := by
    have h := hex.outStream_le
    rw [ho, List.length_nil, Nat.zero_add] at h
    exact h
  have htape : 3 + 3 * (xs.length + ys.length) ≤ maxTape := by
    dsimp only [maxTape]; omega
  have htapeIn : 3 + 3 * xs.length ≤ maxTape := by omega
  obtain ⟨_, hf, frame⟩ := compileBlock_wfFrame p c.formed
  obtain ⟨stf, kn, nr, hkn, _, hpre, hpost, _⟩ :=
    compileNat_sound bp hf frame (compileBlock_targets_lt p c.formed)
      (compileBlock_retTable_lt p) (pos x) br (initial xs).tape (initial_packet xs)
      (show W x ≤ cap by unfold cap; omega)
      (show maxMem ≤ cap by unfold cap; omega)
      (show maxTape ≤ cap by unfold cap; omega)
      (show literals < cap by unfold cap; omega)
      (show compileNatMaxMem bp kb ≤ maxMem from le_rfl)
      (show 3 + 3 * xs.length + 3 * kb + 4 ≤ maxTape by unfold maxTape; omega)
  rw [initial_truncate xs htapeIn] at nr
  rw [hbi, hi, List.length_nil, Nat.sub_zero] at hpre hpost
  rw [hbo, ho] at hpost
  have hcost : kn + maxMem + maxTape + ys.length ≤ K * (k + 1) := by
    exact extraction_charge A B slope offset k kb kn xs.length ys.length hkb hkn hin hout
  have hcost' : kn + maxMem + maxTape + ys.length ≤ K * (factor + 1) * (budget x + 1) := by
    refine hcost.trans ?_
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have h := hk.trans (time x)
    rw [Nat.add_mul, Nat.mul_add factor, Nat.mul_one, Nat.one_mul]
    omega
  have hcap : cap ≤ (C + K * (C + 1) + literals + 1) * (inputMetric x + 2) ^ (d + 1) := by
    apply extraction_value_bound (inputMetric x) (W x) k cap K literals C d
    · exact (Nat.add_le_add_left hk _).trans (growth x)
    · unfold cap
      omega
  have hpos : 1 < cap := by unfold cap maxTape; omega
  have hinit (i : ℕ) : (initial xs).tape i < cap := by
    apply initial_tape_lt xs hpos
    intro v hv
    have hle : v ≤ inputMetric x := le_inputMetric x hv
    unfold cap
    omega
  exact ⟨y, stf, kn, cap, maxMem, maxTape, hy, nr, hcost', hcap, hpos,
    by unfold cap; omega, by unfold cap; omega, hinit, htape, hpre, hpost⟩

end MachineKit.Wide
