import BlockFlow.Impl.Finite.StageWords.Data
import BlockFlow.Impl.Finite.ReadoutWords.PhysicalExit

/-! Primitive completed-stage interface. The original reduced
static integer data and the common persistent scale remain
retained across boundaries. The flat point arrays are gathered
into the exact physical exit input only on objective stages. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Boundary
open Engine Engine.FixedGrid

/-- Static reduced grid data, scale-bit count, common point
grid, anchor index and original edge count. -/
abbrev Env := PhysicalExit.Static × (ℕ × ℕ × ℕ × ℕ)
abbrev Input := Env × Cursor

/-- Continuation tag: 0 live, 1 exhausted, 2 negative, 3 positive.
Terminal replies may retain the old cursor, unused by the
stopped driver. -/
abbrev Result := Env × ℕ × Cursor × List ℕ

def ell (x : Input) := x.1.2.1
def S (x : Input) := x.1.2.2.1
def root (x : Input) := x.1.2.2.2.1
def originalEdges (x : Input) := x.1.2.2.2.2

def n (x : Input) := x.1.1.1.1
def m (x : Input) := x.1.1.1.2.1

/-- Actual flat slices for the old flow/slack and balance
words, with no source function over an implicit domain. -/
def flowSlice (x : Input) := (List.range (m x)).map (Coordinates.read x.2.2.1.1)
def slackSlice (x : Input) := (List.range (m x)).map
  (fun i => Coordinates.read x.2.2.1.1 (m x+i))
def balanceSlice (x : Input) := (List.range (n x)).map (Coordinates.read x.2.2.1.2)

def exitInput (x : Input) : PhysicalExit.Input :=
  (x.1.1,(S x,x.2.2.2.1.1,x.2.2.2.1.2,root x,100*ell x,originalEdges x),
    flowSlice x,slackSlice x,balanceSlice x)

end BlockFlow.Impl.Finite.Outer.StageWords.Boundary
