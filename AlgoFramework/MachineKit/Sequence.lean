import MachineKit.QuoteValue

/-! Express observations of sequences by their length and indexed access.
The same identities apply to stored input sequences and growable values. -/
namespace MachineKit.Control.Quote
open Lean Meta

namespace Sequence
variable {A : Type}

private theorem head (xs : List A) (z : A) : xs.headD z = (xs[0]?).getD z := by
  rw [List.headD_eq_getD, List.getD_eq_getElem?_getD]

private theorem last (xs : List A) (z : A) :
    xs.getLastD z = (xs[xs.length - 1]?).getD z := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]

private theorem headOpt (xs : List A) (z : A) : xs.head?.getD z = (xs[0]?).getD z :=
  congrArg (fun v => v.getD z) List.head?_eq_getElem?

private theorem lastOpt (xs : List A) (z : A) :
    xs.getLast?.getD z = (xs[xs.length - 1]?).getD z :=
  congrArg (fun v => v.getD z) List.getLast?_eq_getElem?

private theorem empty (xs : List A) : (xs = []) = (xs.length = 0) :=
  propext List.length_eq_zero_iff.symm

private theorem nonempty (xs : List A) : (xs ≠ []) = (xs.length ≠ 0) := by
  simp

private theorem boolEmpty (xs : List A) : (xs.isEmpty = true) = (xs.length = 0) := by
  simp

private theorem boolNonempty (xs : List A) : (xs.isEmpty = false) = (xs.length ≠ 0) := by
  cases xs <;> simp

def heads : List Name := [``List.headD, ``List.getLastD, ``List.head?, ``List.getLast?,
  ``List.isEmpty]

def observation? (e : Expr) : MetaM (Option Expr) := do
  if e.isAppOf ``List.headD || e.isAppOf ``List.getLastD then
    let op := if e.isAppOf ``List.headD then ``head else ``last
    return some (← mkAppM op #[e.appFn!.appArg!, e.appArg!])
  if e.isAppOf ``Option.getD then
    let opt ← expose e.appFn!.appArg! (``GetElem?.getElem? :: heads)
    if opt.isAppOf ``List.head? || opt.isAppOf ``List.getLast? then
      let op := if opt.isAppOf ``List.head? then ``headOpt else ``lastOpt
      return some (← mkAppM op #[opt.appArg!, e.appArg!])
  if e.isAppOf ``Eq || e.isAppOf ``Ne then
    if e.appArg!.isAppOf ``List.nil then
      let op := if e.isAppOf ``Eq then ``empty else ``nonempty
      return some (← mkAppM op #[e.appFn!.appArg!])
    if e.isAppOf ``Eq && (e.appArg!.isConstOf ``Bool.true || e.appArg!.isConstOf ``Bool.false) then
      let test ← expose e.appFn!.appArg! heads
      if test.isAppOf ``List.isEmpty then
        let op := if e.appArg!.isConstOf ``Bool.true then ``boolEmpty else ``boolNonempty
        return some (← mkAppM op #[test.appArg!])
  return none

end Sequence
end MachineKit.Control.Quote
