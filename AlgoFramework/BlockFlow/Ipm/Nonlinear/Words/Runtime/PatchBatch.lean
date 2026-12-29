import BlockFlow.Ipm.Nonlinear.Words.Runtime.BlockCorrection
import Engine.FixedGridLeaves

/-! # Sparse correction batch
Each item carries a column key, an ordinary-grid incidence mass, a
squared-grid signed change and a price. Compute the old rate once,
before updating any prices. Retain the keys and changes for the cache.
-/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.PatchBatch
open Engine.FixedGrid Engine.FixedGrid.Price

abbrev Item := Nat × Nat × Parts × Parts
abbrev Input := Nat × Nat × Nat × List Item

def rate (n base : Nat) (xs : List Item) :=
  base + (xs.map (fun u => columnLeaf n u.2.2.2 u.2.1)).sum

def patch (n cap R : Nat) (u : Item) : Item :=
  (u.1,u.2.1,u.2.2.1,aggregateCorrection n cap u.2.2.2 u.2.2.1 R)

def output (x : Input) :=
  x.2.2.2.map (patch x.1 x.2.1 (rate x.1 x.2.2.1 x.2.2.2))

theorem output_keys (x : Input) : (output x).map Prod.fst = x.2.2.2.map Prod.fst := by
  rw [output,List.map_map]
  rfl

end BlockFlow.Ipm.Nonlinear.Words.Runtime.PatchBatch
