import Engine.ClonePlan
import MachineKit.QuoteProgram
import MachineKit.WordDispatch

/-! A copied header contains a packed row array and a natural-word
array. Mutating the copy must not modify either original array. -/

namespace ClonePlanTest
open Engine MachineKit.Control

abbrev Header := List (Nat × Nat) × List Nat × Nat

def update (x : Header × Header) : Header × Header :=
  (x.1,x.2.1.set 0 (9,8),x.2.2.1.set 0 7,x.2.2.2)

def result (x : Header) : Header × Header := update (x,x)

def plan : Algorithm result := ((ClonePlan.plan Header).map update)

def work (x : Header) : Nat := ClonePlan.work x+1

theorem solves : plan.kernel.Solves (fun x y => y=result x) work := plan.correct

instance : Growth work := by unfold work; infer_instance
attribute [charge_atom] work

build_word compiled from solves
#machine_check compiled

example : result ([(1,2),(3,4)],[5,6],99) =
    (([(1,2),(3,4)],[5,6],99), ([(9,8),(3,4)],[7,6],99)) := by rfl

example : result ([],[],3) = (([],[],3),([],[],3)) := by rfl

end ClonePlanTest
