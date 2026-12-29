import BlockFlow.Ipm.Nonlinear.Words.Runtime.ColumnPatch
import Engine.PlanAllocation
import MachineKit.VerifiedWord

/-! # Executable sparse column cache and leaf patches
Each addressed row reads its selected column's old cache and
immutable static metadata. The result is allocated once. The
original tables and mutable state remain shared and unchanged. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.ColumnWords
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

/-- Static price table, grid, old and new block norm numerators,
retained mutable state, and compact corrected column records. -/
abbrev Input := PriceTable × Nat × Nat × Nat × Mutable × List ColumnPatch

def count (x : Input) : Nat := x.2.2.2.2.2.length

def cell (x : Input) (j : Nat) : Updates.ColumnUpdate :=
  columnPatch x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 (Storage.read x.2.2.2.2.2 j)

def output (x : Input) : List Updates.ColumnUpdate :=
  columnPatches x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

theorem cells_eq (x : Input) : (List.range (count x)).map (cell x)=output x := by
  apply List.ext_getElem
  · simp [count,output,columnPatches]
  · intro i hi hj
    have h : i<x.2.2.2.2.2.length := by simpa [output,columnPatches] using hj
    simp [count,cell,output,columnPatches,Storage.read,Coordinates.read,h]

def plan : Algorithm (fun x : Input => (x,output x)) :=
  (Algorithm.fillRows count cell).congr (fun x => Prod.ext rfl (cells_eq x))

def work (x : Input) : Nat := 3*count x+4

theorem plan_cost (x : Input) : plan.cost x=work x := by
  change count x+1+(2*count x+3)=_
  unfold work
  omega

instance : Growth count := by unfold count; exact Growth.projectedLength _
instance : Growth work := by unfold work; infer_instance

set_option maxHeartbeats 3000000 in
-- Lower fixed-width arithmetic and both gathers in the fill loop.
noncomputable def region : VerifiedRegion (fun x : Input => (x,output x)) :=
  verified_bounded(plan,work,fun x => (plan_cost x).le)

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Input) (y : Input × List Updates.ColumnUpdate) => y=(x,output x)⟩ (fun x => C*total work x) := region.word
#machine_check word

theorem output_length (x : Input) : (output x).length=count x := by
  simp [output,columnPatches,count]

end BlockFlow.Ipm.Nonlinear.Words.Runtime.ColumnWords
