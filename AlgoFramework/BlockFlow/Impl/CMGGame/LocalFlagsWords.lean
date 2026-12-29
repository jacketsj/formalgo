import Engine.Library.IndexFilter
import Engine.PlanAllocation
import Engine.RetainedFold
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! The physical local masks and balance observation use
only vertex-width arrays. The active list is compacted in
source order. A selected right-cut cursor is painted by one
write per entry; matching targets use exact integer degrees. -/

namespace BlockFlow.Impl.CMGGame.LocalFlagsWords

open Engine Engine.Library MachineKit.Control

abbrev Input := Nat × List Nat × List Nat × List Nat
abbrev Active := Input × List Nat × List Nat

def n (x : Input) := x.1
def weight (x : Input) := x.2.1
def parent (x : Input) := x.2.2.1
def removed (x : Input) := x.2.2.2

def isActive (x : Input) (v : Nat) : Prop :=
  Coordinates.read (parent x) v ≠ 0 ∧ Coordinates.read (removed x) v=0 ∧ 0 < Coordinates.read (weight x) v
instance (x : Input) (v : Nat) : Decidable (isActive x v) := inferInstanceAs (Decidable (_ ∧ _))
def flag (x : Input) (v : Nat) := if isActive x v then 0 else 1
def bit (x : Input) (v : Nat) := if isActive x v then 1 else 0

def active (x : Input) : Active := (x,(List.range (n x)).map (bit x),IndexFilter.selected n flag x)
def activePlan : Algorithm active :=
  ((IndexFilter.plan n flag).thenDo (Algorithm.fillRows (fun z : Input × List Nat => n z.1) (fun z => bit z.1))).map
    (fun z => (z.1.1,z.2,z.1.2))
def activeWork (x : Input) := 15*n x+25

-- Sketch: Stable selected-index compaction and one local
-- bit-table fill pay the complete active observation.
theorem active_solves : activePlan.kernel.Solves (fun x y => y=active x) activeWork := by
  apply activePlan.correct.bound
  intro x
  have h := IndexFilter.plan_cost n flag x
  change (IndexFilter.plan n flag).cost x+((n x+1)+(2*n x+3))+1≤_
  unfold activeWork IndexFilter.work at *
  omega

abbrev MarkInput := Nat × Nat × List Nat

def markStep (x : MarkInput) (s : List Nat) (i : Nat) := s.set (Coordinates.read x.2.2 i) 1

def marks (x : MarkInput) := (List.range x.2.1).foldl (markStep x) (List.replicate x.1 0)
def markPlan : Algorithm (fun x : MarkInput => (x,marks x)) :=
  (Algorithm.appendRowsDefault Nat (fun x : MarkInput => x.1)).thenDo
    ((Algorithm.rangeFoldKeeping markStep).prepare (fun z : MarkInput × List Nat => (z.1.2.1,z.1,z.2)))
def markWork (x : MarkInput) := x.1+2*x.2.1+6

-- Sketch: Initialize n zero bits and visit each right
-- cursor index exactly once.
theorem marks_solves : markPlan.kernel.Solves (fun x y => y=(x,marks x)) markWork := by
  apply markPlan.correct.bound
  intro x
  change x.1+1+(1+(2*x.2.1+3+1))≤_
  unfold markWork
  omega

abbrev CommitInput := Input × List Nat

def blocked (x : CommitInput) (i : Nat) : Prop := Coordinates.read (parent x.1) i ≠ 0 ∧ Coordinates.read x.2 i ≠ 0
instance (x : CommitInput) (i : Nat) : Decidable (blocked x i) := inferInstanceAs (Decidable (_ ∧ _))
def removedNext (x : CommitInput) (i : Nat) := if Coordinates.read (removed x.1) i ≠ 0 ∨ blocked x i then 1 else 0

def removedTable (x : CommitInput) := (List.range (n x.1)).map (removedNext x)
def removePlan : Algorithm (fun x : CommitInput => (x,removedTable x)) := Algorithm.fillRows (fun x : CommitInput => n x.1) removedNext

def massStep (x : Input) (s i : Nat) := s+if Coordinates.read (removed x) i ≠ 0 then Coordinates.read (weight x) i else 0

def mass (x : Input) := (List.range (n x)).foldl (massStep x) 0

def massPlan : Algorithm (fun x : Input => (x,mass x)) :=
  (Algorithm.rangeFoldKeeping massStep).prepare (fun x => (n x,x,0))

def massWork (x : Input) := 2*n x+5

-- Sketch: Sum one masked natural degree per local vertex.
theorem mass_solves : massPlan.kernel.Solves (fun x y => y=(x,mass x)) massWork := by
  apply massPlan.correct.bound
  intro x; change 1+(2*n x+3+1)≤_; unfold massWork; omega

def balanced (T total mass : Nat) : Prop := T=0 ∨ total ≤ 6*T*mass
instance (T total mass : Nat) : Decidable (balanced T total mass) := inferInstanceAs (Decidable (_ ∨ _))

abbrev TargetInput := CommitInput × List Nat × List Nat

def targetCell (x : TargetInput) (i : Nat) :=
  if Coordinates.read x.2.1 i≠0 ∧ Coordinates.read x.2.2 i=0 ∧ ¬ blocked x.1 i then Coordinates.read (weight x.1.1) i else 0

def targets (x : TargetInput) := (List.range (n x.1.1)).map (targetCell x)
def targetPlan : Algorithm (fun x : TargetInput => (x,targets x)) := Algorithm.fillRows (fun x : TargetInput => n x.1.1) targetCell

instance : Growth activeWork := by unfold activeWork n; infer_instance
instance : Growth markWork := by unfold markWork; infer_instance
instance : Growth massWork := by unfold massWork n; infer_instance

noncomputable def activeTree : InvariantProgram activePlan.kernel := .infer _
noncomputable def markTree : InvariantProgram markPlan.kernel := .infer _
noncomputable def massTree : InvariantProgram massPlan.kernel := .infer _
noncomputable def removeTree : InvariantProgram removePlan.kernel := .infer _
noncomputable def targetTree : InvariantProgram targetPlan.kernel := .infer _

noncomputable def activeCode := compile_invariant_region(activeTree)
noncomputable def markCode := compile_invariant_region(markTree)
noncomputable def massCode := compile_invariant_region(massTree)
noncomputable def removeCode := compile_invariant_region(removeTree)
noncomputable def targetCode := compile_invariant_region(targetTree)

build_word activeCompiled from (Mobile.certificate activeCode active_solves)
build_word markCompiled from (Mobile.certificate markCode marks_solves)
build_word massCompiled from (Mobile.certificate massCode mass_solves)

end BlockFlow.Impl.CMGGame.LocalFlagsWords
