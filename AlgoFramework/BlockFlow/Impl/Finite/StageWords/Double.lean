import BlockFlow.Impl.Finite.StageWords.Data
import Engine.Tabulate
import MachineKit.FunctionPlans
import MachineKit.WordDispatch

/-! Physical objective retry boundary. The original finite
primal words and exact penalty arrays stay retained. The
unreduced objective scale numerator and every old signed
price word are doubled by exact constant-size arithmetic. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Double
open Engine Engine.FixedGrid MachineKit.Control

abbrev Input := ℕ × Cursor

def prices (x : Input) := x.2.2.1.2

def priceEntry (xs : List Parts) (i : ℕ) : Parts := FixedGrid.scale 2 (Coordinates.read xs i)
def priceOutput (xs : List Parts) := (List.range xs.length).map (priceEntry xs)
def pricePlan : Algorithm priceOutput :=
  (Algorithm.tabulateAction List.length priceEntry).congr (fun _ => rfl)

-- Sketch: Exactly one indexed signed doubling per old price word.
theorem pricePlan_cost (xs : List Parts) : pricePlan.cost xs=3*xs.length+5 := by
  change (xs.length+1)+(2*xs.length+3)+1=_
  omega

def output (x : Input) : Cursor :=
  ((1,x.2.1.2.1+1,169*x.1),(x.2.2.1.1,priceOutput (prices x)),
    ((2*x.2.2.2.1.1,x.2.2.2.1.2),x.2.2.2.2.1,x.2.2.2.2.2))

/-- Retain the original primal and stage arrays while replacing
the one actual price array. -/
def plan : Algorithm output :=
  ((pricePlan.first (ℕ × ℕ × List ℕ × StagePairs)).prepare
    (fun x : Input => (prices x,(x.1,x.2.1.2.1,x.2.2.1.1,x.2.2.2)))).map (fun z =>
      ((1,z.2.2.1+1,169*z.2.1),(z.2.2.2.1,z.1),
        ((2*z.2.2.2.2.1.1,z.2.2.2.2.1.2),z.2.2.2.2.2.1,z.2.2.2.2.2.2)))

-- Sketch: Two fixed frames surround the actual indexed price
-- array tabulation.
theorem plan_cost (x : Input) : plan.cost x=3*(prices x).length+7 := by
  change 1+pricePlan.cost (prices x)+1=_
  rw [pricePlan_cost]
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) (fun x => 3*(prices x).length+7) := by
  apply plan.correct.bound
  intro x
  rw [plan_cost]

build_word compiled from solves

end BlockFlow.Impl.Finite.Outer.StageWords.Double
