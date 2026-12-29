import MachineKit.Wide.Simulator
import MachineKit.Wide.Output

/-! # Exercise the compiled interpreter on a fixed instruction table

Add two registers, store and reload the result indirectly, and
branch around an overwrite. One last halt must leave the whole
bank unchanged even when the public budget has spare fuel.
-/
namespace MachineTests.WideInterpreter
open Engine.Wide Formalgo.Lib.IR MachineKit.Wide

private def program : NatProg :=
  [.const 1 3, .const 2 2, .bin .add 3 1 2, .storeMem 2 3,
    .loadMem 4 2, .branchEq 3 4 7 6, .const 4 0, .halt]

private def input (n : Nat) : VM.State :=
  VM.frame n 0 0 3 8 (VM.table program) (List.replicate (32*3) 0)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

example : bankRead 3 (simulate (input 4)) (16+8+2) = 5 := by decide
example : bankRead 3 (simulate (input 4)) 4 = 0 := by decide
example : bankRead 3 (simulate (input 9)) 4 = 5 := by decide
example : simulate (input 7) = simulate (input 9) := by decide

end MachineTests.WideInterpreter
