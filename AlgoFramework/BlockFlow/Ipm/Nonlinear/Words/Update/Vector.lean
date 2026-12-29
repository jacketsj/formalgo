import Engine.FixedGridStateUpdate
import Engine.FixedGridScatterRep

/-! # Variable-width primal writes with the shared max-flow heap -/
namespace BlockFlow.Ipm.Nonlinear.Words.Update
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.NaturalMassTree

abbrev Entry := ℕ × Parts
abbrev Input := Shape × ℕ × List Entry × Updates.BlockOutput × Mutable

def put (t : Storage.Dynamic) (u : Entry) := setPrimal t u.1 u.2

def primals (us : List Entry) (t : Storage.Dynamic) := us.foldl put t

def start (x : Input) : Mutable :=
  (primals x.2.2.1 x.2.2.2.2.1,
    writeLeaf x.1 x.2.2.2.2.2 (x.1.1+x.2.1) x.2.2.2.1.2)

def apply (x : Input) : Mutable :=
  x.2.2.2.1.1.foldl (applyPrice x.1) (start x)

def work (x : Input) :=
  x.2.2.1.length + 2*(x.1.2.2.1+1) + 20 + x.2.2.2.1.1.length*(priceWriteWork x.1+4)

-- Sketch: the existing singleton write is recovered by a one-entry list.
theorem singleton (x : BlockWrite) :
    apply (x.1,x.2.2.1,[(x.2.1,x.2.2.2.1.1)],x.2.2.2.1.2,x.2.2.2.2) =
      applyBlock x := by
  rfl

end BlockFlow.Ipm.Nonlinear.Words.Update
