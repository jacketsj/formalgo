import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! A runtime range can depend on the length of a represented list, and
projections of its indexed pair-valued reads remain represented. -/
namespace IndexedRangeTest
open Engine

def firstColumn (xs : List (Nat × Nat)) : List Nat :=
  (List.range xs.length).map (fun i => (xs.getD i (0,0)).1)

theorem correct : Method.FunctionSolves firstColumn (fun x r => r = x.map Prod.fst) := by
  intro x
  apply List.ext_getElem
  · simp [firstColumn]
  · intro i _ hi
    have h : i < x.length := by simpa using hi
    simp [firstColumn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

build_word compiled from correct
#machine_check compiled

example : firstColumn [(3,2),(7,5)] = [3,7] := rfl
example : firstColumn [] = [] := rfl

end IndexedRangeTest
