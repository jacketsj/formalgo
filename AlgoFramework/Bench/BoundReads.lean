import MachineKit.QuoteView

/-! A representation change must commute with decisions that bind a
proof and maps whose indices are supplied under a lambda. Their default
rows are observable on empty input and on out-of-range reads. -/
namespace Bench.BoundReads
open Lean Meta Elab MachineKit.Control MachineKit.Control.Quote

abbrev Input := List (Nat × Nat) × Nat

def collect (x : Input) : List (List Nat) :=
  (List.range x.2).map fun i =>
    (List.range x.2).map fun j => (x.1.getD (i+j) (i,j)).2

def guarded (x : Input) : Nat :=
  if h : x.2 < 3 then ((x.1[x.2]?).getD default).1 + (Fin.mk x.2 h).val else 0

-- Seal the generated commuting equation in an ordinary theorem. Its
-- left-hand side must be a function of the represented input alone.
elab "row_equation " fn:ident : term => do
  let f ← resolveGlobalConstNoOverload fn
  let v ← View.ofType (mkConst ``Input)
  let (_, h) ← View.transport v (mkConst f) pure
  return h

theorem collect_eq (x : Input) :
    (List.range x.2).map (fun i =>
      (List.range x.2).map fun j =>
        if i + j < (rows x.1).1 then
          (Row.read (A := Nat × Nat) (rows x.1).2 ((i+j) * Layout.width (Nat × Nat))).2
        else j) = collect x :=
  (row_equation collect) x

theorem guarded_eq (x : Input) :
    (if h : x.2 < 3 then
      (Row.read (A := Nat × Nat) (rows x.1).2 (x.2 * Layout.width (Nat × Nat))).1 +
        (Fin.mk x.2 h).val
    else 0) = guarded x :=
  (row_equation guarded) x

end Bench.BoundReads
