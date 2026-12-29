import BlockFlow.MaxFlow.Bridge.WideSizing

/-! # Natural run with an explicit public reserve

The reserve exponent W may be chosen larger than the minimal
graph-dependent envelope. The binary block width L and clock T
remain separate from that exponent and from the actual run cap.
-/
namespace BlockFlow.MaxFlow.Public.Size

open Formalgo Formalgo.Lib.IR WordFlow

/-- An extracted run of the installed program with the explicit public
reserve, preserving the input and returning the exact output packets. -/
def SizedRun (p : Prog) (P : Input) (a W L T : ℕ) (xs : List (Fin 2)) : Prop :=
  let z := WordFlow.input P a (2 ^ W) xs
  let x := Code.encode (Value := ℕ) z
  let y := Code.encode (Value := ℕ) (output Installed.call z)
  ∃ (stf : NatState) (k cap maxMem maxTape : ℕ),
    NatRun (MachineKit.Portable.flat p) cap maxMem maxTape (MachineKit.Wide.initial x) stf k ∧
    k + maxMem + maxTape + y.length ≤ T ∧
    1 < cap ∧ cap ≤ 2 ^ L ∧ maxMem ≤ cap ∧ maxTape ≤ cap ∧
    (∀ i, (MachineKit.Wide.initial x).tape i < cap) ∧
    3 + 3 * (x.length + y.length) ≤ maxTape ∧
    (∀ i < 3 + 3 * x.length, stf.tape i = (MachineKit.Wide.initial x).tape i) ∧
    (∀ j (hj : j < y.length),
      let base := 3 + 3 * x.length
      stf.tape (base + 3 * j) = 1 ∧
        stf.tape (base + 3 * j + 1) = y[j] ∧
        stf.tape (base + 3 * j + 2) = 0)

end BlockFlow.MaxFlow.Public.Size
