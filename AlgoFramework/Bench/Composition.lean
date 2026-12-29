import Applications.PortfolioBuild
import Applications.Records
import Applications.Signals
import Bench.LayerReplay

namespace Bench.Composition
open Engine LayerReplay

-- Changing the number of retained fields preserves the entire source claim.
example : ((Stage.history Records.answer).pipe (Stage.scan Records.maximum)).LinearRows :=
  Records.oneMachine.linear
example : ((Stage.history Records.answer).pipe (Stage.scan Records.maximum)).LinearRows :=
  Records.twoMachine.linear

private def update (_ x acc : Nat) := max x acc
private def clip (x y : Nat) := min x y
compile_keyed named from ((Stage.fold update id).fork (Stage.direct Records.one) clip)

private def physical (w : Nat) (p : MachineKit.Input) :=
  let q := Stage.keyedInput w p
  Access.outputs (fun _ => keyedPack (Records.two.pipe Records.maximum)) q.1
    (Cells.empty q.1) q.2

#guard physical 3 (2, [(0,9),(1,7),(0,2),(2,11),(1,0),(0,3)]) == [0,0,9,0,7,9]
#guard physical 3 (0, [(0,2),(0,3)]) == [0,0]
#guard Access.outputs (fun _ => keyedPack (Records.two.pipe Records.maximum)) 5
  (Cells.empty 5) [(0,9),(1,3),(3,7),(4,8),(2,9),(2,0)] == [0,0,0,0,0,9]

def measured := Portfolio.table systems 1 destinations (fun _ => 2) (.fin 2) (.fin 2)

-- In this instance the first draw eliminates one obligation, and the next
-- eliminates the last. Unused suffixes cost nothing.
#guard measured.value.check 0 0 && !(measured.value.check 0 1)
#guard (measured.sample [0,1,1] Finset.univ).spent == measured.spent + 6
#guard (measured.sample [0,1,1] Finset.univ).value == ∅
#guard (measured.greedy (.fin 2) 0 Finset.univ).spent == measured.spent
#guard (measured.greedy (.fin 2) 1 Finset.univ).spent == measured.spent + 12
#guard (measured.greedy (.fin 2) 3 Finset.univ).spent == measured.spent + 18
#guard (measured.greedy (.fin 2) 3 Finset.univ).value == remaining 3
#guard (measured.greedy (.fin 2) 3 Finset.univ).budget == measured.budget + 60
#guard (measured.sample [0,1,1] Finset.univ).budget == measured.budget + 12

-- Vary only the observable. Each of two enumerated rows is built once,
-- independently of the number of columns and the number of later rounds.
private def oneBuild (a : Fin 2) : Prepared (fun b : Fin 2 => fun v => v = a.val + b.val) id :=
  ⟨Plan.event 1 fun b => Plan.event 0 (some (a.val+b.val)), by
    intro k
    exact ⟨rfl,fun w e => le_of_eq e.symm⟩⟩

private def once := (Decisions.thresholds oneBuild (fun _ => 2) 0).cache (.fin 2) (.fin 2) 0

#guard once.spent == 2 && once.budget == 2
#guard (once.greedy (.fin 2) 10 Finset.univ 0).spent == 2
#guard (once.sample [0,1,1,0] Finset.univ 0).spent == 2

end Bench.Composition
