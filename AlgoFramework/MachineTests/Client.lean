import MachineKit.Reify
open Formalgo MachineKit
namespace Client
def f (_ x old : ℕ) := if old < x then x else old
theorem f_checked : ∃ C : ℕ, (tdWordRAM [.less,.add,.sub]).SolvableWithin (spec f) (fun p => C * length p) := by machine_store
example : run f (3, [(1,3),(1,2),(1,6),(5,10)]) = [3,3,6,0] := by decide
def g (i x old : ℕ) := old + x * i
theorem g_checked : ∃ C : ℕ, (tdWordRAM [.less,.add,.sub,.mul]).SolvableWithin (spec g) (fun p => C * length p) := by machine_store
end Client
