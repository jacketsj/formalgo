import BlockFlow.Impl.Hierarchy.LayerExact
import BlockFlow.Impl.Hierarchy.LayerBudget
import Engine.Library.JoinSegments
import MachineKit.SizeLaws

/-! # One physical backward suffix step

The prefix stores consecutive frames of N labels each, oldest
first. A step reads just the next frame, ranks the paired keys,
and prepends the resulting row table. Clipping both inputs keeps
even malformed states within the declared key space.
-/

namespace BlockFlow.Impl.Hierarchy.SuffixWords
open Engine Engine.Library MachineKit.Control

abbrev Table := JoinSegments.Table
abbrev Head := Nat × Nat × Nat × List Nat
abbrev Keep := Head × Table
abbrev State := List Nat × Keep

def fuel (s : State) := s.2.1.1
def width (s : State) := s.2.1.2.1
def cap (s : State) := s.2.1.2.2.1
def frames (s : State) := s.2.1.2.2.2
def table (s : State) := s.2.2
def radix (n c : Nat) := (n+c+1)*(n+c+1)

def labelAt (s : State) (i : Nat) :=
  min (cap s) (Coordinates.read (frames s) ((fuel s - 1)*width s+i))

def rankAt (s : State) (i : Nat) :=
  min (width s) (Coordinates.read s.1 i)

def request (s : State) : LayerWords.Input :=
  (width s,radix (width s) (cap s),
    (List.range (width s)).map (labelAt s),(List.range (width s)).map (rankAt s))

def keep (s : State) : Keep := ((fuel s-1,s.2.1.2),table s)

def prepare : Algorithm (fun s : State => (request s,keep s)) :=
  ((Algorithm.fillRows width labelAt).thenDo
    (Algorithm.fillRows (fun z : State × List Nat => width z.1)
      (fun z => rankAt z.1))).map
    (fun z => ((width z.1.1,radix (width z.1.1) (cap z.1.1),z.1.2,z.2),keep z.1.1))

abbrev Middle := LayerWords.Output × Keep
def arrange (z : Middle) : JoinSegments.Input × List Nat × Head :=
  ((z.1.2,z.2.2),z.1.1,z.2.1)

def collect (z : Middle) : State :=
  (z.1.1,z.2.1,JoinSegments.output (z.1.2,z.2.2))

def layer : Algorithm LayerWords.output :=
  ⟨LayerWords.plan.kernel,LayerWords.work,LayerWords.solves⟩
def join : Algorithm JoinSegments.output :=
  ⟨JoinSegments.plan.kernel,JoinSegments.work,JoinSegments.solves⟩
def finish : Algorithm collect :=
  ((join.first (List Nat × Head)).prepare arrange).map (fun z => (z.2.1,z.2.2,z.1))

def step (s : State) := collect (LayerWords.output (request s),keep s)
def plan : Algorithm step := (prepare.thenDo (layer.first Keep)).thenDo finish

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

noncomputable def baseTree : InvariantProgram prepare.kernel := .infer _
noncomputable def finishTree : InvariantProgram finish.kernel :=
  .thenDo (.thenDo (.infer _) (.retain JoinSegments.code JoinSegments.tree (List Nat × Head)))
    (.infer _)

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo baseTree (.retain LayerWords.code LayerWords.tree Keep)) finishTree

noncomputable def code := compile_invariant_region(tree)

end BlockFlow.Impl.Hierarchy.SuffixWords
