import Engine.GridBracketFlagPlan
import MachineKit.QuoteProgram
import MachineKit.WordDispatch

/-! The bisection acceptance payload stays in a natural word.
Both the early accepted lower endpoint and a nontrivial interior
search exercise the same generic flag plan. -/

namespace GridBracketFlagTest
open Engine Engine.GridBracket MachineKit.Control

abbrev Input := Nat × Nat × Nat

def test (x : Input) (i : Nat) : Bool := decide (x.1 ≤ i)
def hi (x : Input) := x.2.1
def depth (x : Input) := x.2.2

def eval : Algorithm (fun z : Input × Nat => testFlag (test z.1 z.2)) :=
  (Algorithm.branch (fun z : Input × Nat => z.1.1 ≤ z.2)
    (Algorithm.act (fun _ => 1)) (Algorithm.act (fun _ => 0))).congr
      (fun z => by unfold testFlag test; split <;> simp_all)

def plan := searchFlagPlan test hi depth (fun _ => 2) eval (fun _ => by rfl)

def work (x : Input) := (depth x+1)*8+5

theorem solves : plan.kernel.Solves (fun x y => y=search (test x) (hi x) (depth x)) work :=
  plan.correct

instance : Growth work := by unfold work depth; infer_instance
attribute [charge_atom] work

build_word compiled from solves
#machine_check compiled

example : search (test (0,31,5)) 31 5=0 := by rfl
example : search (test (7,31,6)) 31 6=7 := by rfl

end GridBracketFlagTest
