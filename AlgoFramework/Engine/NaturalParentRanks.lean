import Engine.Algorithm
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! # Reusable parent membership and rank scratch

Only the vertices listed by the current parent are written.
Marking assigns the current list position as rank and sets its
membership flag. Clearing resets precisely those flags while
retaining the rank table, whose stale entries are guarded.
-/

namespace Engine.NaturalParentRanks

abbrev Scratch := List Nat × List Nat
abbrev Input := List Nat × Scratch
abbrev State := Nat × Scratch

def markStep (s : State) (v : Nat) : State :=
  (s.1+1,s.2.1.set v 1,s.2.2.set v s.1)

def clearStep (s : Scratch) (v : Nat) : Scratch := (s.1.set v 0,s.2)

def mark (x : Input) : Input :=
  (x.1,(x.1.foldl markStep (0,x.2)).2)

def clear (x : Input) : Input :=
  (x.1,x.1.foldl clearStep x.2)

private def keepFold {A S : Type} (step : S → A → S) :
    Algorithm (fun z : List A × S => (z.1,z.1.foldl step z.2)) where
  kernel := Kernel.fold step
  cost z := z.1.length+1
  correct := (Kernel.fold_correct step).refine (fun _ _ h => Prod.ext h.1 h.2)

def markPlan : Algorithm mark :=
  ((keepFold markStep).prepare (fun x : Input => (x.1,0,x.2))).map
    (fun x => (x.1,x.2.2))

def clearPlan : Algorithm clear := keepFold clearStep

-- Sketch: Every listed vertex performs one indexed mark/rank
-- action. Initialization and the final frame projection add
-- one action each. The global scratch size does not enter.
theorem markPlan_cost (x : Input) : markPlan.cost x = x.1.length+3 := by
  change 1+(x.1.length+1)+1 = _
  omega

theorem clearPlan_cost (x : Input) : clearPlan.cost x = x.1.length+1 := rfl

theorem markSolves : markPlan.kernel.Solves (fun x y => y = mark x)
    (fun x => x.1.length+3) :=
  markPlan.correct.bound (fun x => (markPlan_cost x).le)

theorem clearSolves : clearPlan.kernel.Solves (fun x y => y = clear x)
    (fun x => x.1.length+1) := clearPlan.correct

open MachineKit.Control

instance : Growth (fun x : Input => x.1.length+3) := by infer_instance
instance : Growth (fun x : Input => x.1.length+1) := by infer_instance

noncomputable def markTree : InvariantProgram markPlan.kernel := .infer _
noncomputable def clearTree : InvariantProgram clearPlan.kernel := .infer _

noncomputable def markCode := compile_invariant_region(markTree)
noncomputable def clearCode := compile_invariant_region(clearTree)

build_word markCompiled from (Mobile.certificate markCode markSolves)
build_word clearCompiled from (Mobile.certificate clearCode clearSolves)

end Engine.NaturalParentRanks
