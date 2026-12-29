import Engine.RationalIndexFoldWord
import Engine.Coordinates

/-! A sparse balance-row view over shared graph storage. The immutable
edge table stores endpoint indices and the canonical rational flow.
The incidence segment is traversed in reverse order, as in the original
tail-first residual scan. Self-loops and irrelevant incidences contribute
the canonical zero. -/

namespace BlockFlow.Impl.BuildWords.Balance
open Engine.RationalWords

abbrev Edge := Nat × Nat × Words
/-- Vertex, segment start, segment length, edge records, incidence keys. -/
abbrev View := Nat × Nat × Nat × List Edge × List Nat
abbrev Input := IndexFold.Input View

def size (v : View) : Nat := min v.2.2.1 (v.2.2.2.2.length-v.2.1)

def edgeAt (v : View) (i : Nat) : Edge :=
  Engine.Coordinates.read v.2.2.2.1
    (Engine.Coordinates.read v.2.2.2.2 (v.2.1 + (size v - 1 - i)))

def term (v : View) (i : Nat) : Nat × Words :=
  let e := edgeAt v i
  if e.2.1 = v.1 then
    if e.1 = v.1 then (1, zero) else (1, e.2.2)
  else if e.1 = v.1 then (2, e.2.2) else (1, zero)

def inflow (x : Input) : IndexFold.Acc := IndexFold.output size term x

def work (x : Input) : Nat := IndexFold.work size x

end BlockFlow.Impl.BuildWords.Balance
