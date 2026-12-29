import Engine.NaturalGridInflow
import Engine.RationalGridLift
import Engine.RationalGuardWord
import Engine.MethodFunctionCompiler

/-! # Shared-grid raw matching input

Restrict the fair answer at the blocked endpoint mask, lift
its reduced rational values to the supplied common denominator,
and multiply the integer numerators by the prepared scale's
signed numerator. The output grid is the fair grid times the
scale denominator. A clipped signed incidence pass supplies the
source/sink imbalance parts on that same grid.
-/

namespace Engine.NaturalRawFlow

open Engine Engine.FixedGrid Engine.RationalWords MachineKit.Control

abbrev Input := Nat × Nat × Nat × Nat × List (Nat × Nat) × List Nat × List Words × Words
abbrev Output := Input × Nat × List Parts × List Parts
abbrev Selected := Input × List Words
abbrev Lifted := Input × List Parts

def grid (x : Input) : Nat := x.1
def cap (x : Input) : Nat := x.2.1
def n (x : Input) : Nat := x.2.2.1
def m (x : Input) : Nat := x.2.2.2.1
def ends (x : Input) : List (Nat × Nat) := x.2.2.2.2.1
def blocked (x : Input) : List Nat := x.2.2.2.2.2.1
def fair (x : Input) : List Words := x.2.2.2.2.2.2.1
def scaleWord (x : Input) : Words := x.2.2.2.2.2.2.2

def outputGrid (x : Input) : Nat := (scaleWord x).2*grid x

def edge (x : Input) (i : Nat) : Words :=
  let uv := Coordinates.read (ends x) i
  if Coordinates.read (blocked x) uv.1 = 0 then
    if Coordinates.read (blocked x) uv.2 = 0 then (fair x)[i]?.getD zero else zero
  else zero

/-- A single immutable edge read and natural arithmetic formula.
The word backend implements its quotient and signed products
as primitive natural instructions. The common-grid exactness
proof uses the existing GridLift interpretation. -/
def rawCell (x : Input) (i : Nat) : Parts := rawMul (scaleWord x).1 (GridLift.lift (grid x) (edge x i))

def rawCells (x : Input) : Lifted := (x,(List.range (m x)).map (rawCell x))
def rawPlan : Algorithm rawCells := Algorithm.fillRows m rawCell

def inflowInput (z : Lifted) : NaturalGridInflow.Input := (cap z.1,n z.1,m z.1,ends z.1,z.2)
abbrev Saved := Nat × List Nat × List Words × Words

def inflowPrepare (z : Lifted) : NaturalGridInflow.Input × Saved :=
  (inflowInput z,grid z.1,blocked z.1,fair z.1,scaleWord z.1)

def inflowFinish (z : NaturalGridInflow.Output × Saved) : Output :=
  let x := z.1.1
  ((z.2.1,NaturalGridInflow.cap x,NaturalGridInflow.n x,NaturalGridInflow.m x,NaturalGridInflow.ends x,
    z.2.2.1,z.2.2.2.1,z.2.2.2.2),z.2.2.2.2.2*z.2.1,NaturalGridInflow.flow x,z.1.2)

def balanced (z : Lifted) : Output := (z.1,outputGrid z.1,z.2,(NaturalGridInflow.output (inflowInput z)).2)
def inflowPlan : Algorithm balanced :=
  ((NaturalGridInflow.plan.first Saved).prepare inflowPrepare).map inflowFinish

def output (x : Input) : Output := balanced (rawCells x)
def plan : Algorithm output := rawPlan.thenDo inflowPlan

def work (x : Input) : Nat := 5*m x+n x+13

-- Sketch: One indexed immutable edge gather with the fixed
-- integer numerator formula, then two endpoint writes per
-- actual edge and one zero allocation per local vertex.
theorem solves : plan.kernel.Solves (fun x y => y = output x) work := by
  apply plan.correct.bound
  intro x
  change (m x+1+(2*m x+3))+(1+(n x+1+(1+(2*m x+3+1)))+1) ≤ _
  unfold work
  omega

instance : Growth work := by unfold work m n; infer_instance
attribute [charge_atom] work

noncomputable def rawTree : InvariantProgram rawPlan.kernel := .infer _
noncomputable def inflowTree : InvariantProgram inflowPlan.kernel :=
  .thenDo (.thenDo (.infer _) (NaturalGridInflow.tree.first Saved)) (.infer _)
noncomputable def tree : InvariantProgram plan.kernel := .thenDo rawTree inflowTree

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 2000000 in
-- The raw numerator and incidence passes retain the shared graph.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.NaturalRawFlow
