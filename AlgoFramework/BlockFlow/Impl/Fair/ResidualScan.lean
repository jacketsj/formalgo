import Engine.RationalIndexFoldWord
import Engine.RationalOrientedBox
import MachineKit.Retain

/-! # Sum directed residuals across a cut

The accumulator reads the original directed box and both endpoint
bits. It retains these arrays for a subsequent routing or uncrossing
call. A loop contributes zero because its endpoints have equal marks.
-/

namespace BlockFlow.Impl.Fair.ResidualScan
open Engine Engine.RationalWords MachineKit.Control

abbrev Frame := Nat × List OrientedBox.Edge × List Nat
abbrev Input := IndexFold.Env Frame
abbrev Output := IndexFold.Input Frame

def size (x : Frame) := x.1

def contribution (s t : Nat) (a b : Words) :=
  if s = t then zero else if s = 0 then b else a

def term (x : Frame) (i : Nat) : Nat × Words :=
  let e := Coordinates.read x.2.1 i
  (1,contribution (Coordinates.read x.2.2 e.1) (Coordinates.read x.2.2 e.2.1) e.2.2.1 e.2.2.2)

def start (x : Input) : Output := (x,1,zero)

def output (x : Input) : Output := (x,IndexFold.output size term (start x))

def plan : Algorithm output :=
  (⟨IndexFold.keepController size term,IndexFold.work size,
    IndexFold.keepSolves size term⟩ : Algorithm _).prepare start

def work (x : Input) := 1 + IndexFold.work size (start x)

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := plan.correct

end BlockFlow.Impl.Fair.ResidualScan
