import BlockFlow.MaxFlow.Check.Spec
import BlockFlow.MaxFlow.Driver.Scale
import BlockFlow.MaxFlow.Locate.Method
import Engine.Library.CappedPower
import MachineKit.WordDispatch

/-! Deterministic shared initial scalar preparation on a packed
original graph. The capacity sum and peak are computed in one
retained edge traversal. Two logarithm loops give the stage
scale and binary search fuel. The common outer and exit grids
are built under a public magnitude cap. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Public
open Engine Engine.Library MachineKit.Control BlockFlow.MaxFlow

/-- Original graph, grid degree and public word power cap. -/
abbrev Input := Check.Graph × ℕ × ℕ
/-- Scale bits, half-grid, exit denominator, capacity total and
binary search fuel. -/
abbrev Scalars := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Output := Check.Graph × Scalars

def sumPeakStep (z : ℕ × ℕ) (e : Check.Edge) := (z.1+e.2.2,max z.2 e.2.2)
def sumPeak (x : Input) := x.1.2.2.2.foldl sumPeakStep (0,0)
def scale (x : Input) (peak : ℕ) := 16*(x.1.1+x.1.2.2.2.length+2)^3*(peak+2)
def ell (x : Input) := (scale x (sumPeak x).2-1).log2+1
def H (x : Input) := Library.cappedPower (x.2.1*ell x-1) x.2.2
def denom (x : Input) := Library.cappedPower (100*ell x) x.2.2
def fuel (x : Input) := BlockFlow.MaxFlow.Input.queryLimit (sumPeak x).1
def output (x : Input) : Output := (x.1,ell x,H x,denom x,(sumPeak x).1,fuel x)

def foldPlan : Algorithm (fun z : List Check.Edge × (ℕ × ℕ) =>
    (z.1,z.1.foldl sumPeakStep z.2)) where
  kernel := Kernel.fold sumPeakStep
  cost z := z.1.length+1
  correct := (Kernel.fold_correct sumPeakStep).refine (fun _ _ h => Prod.ext h.1 h.2)

abbrev Meta := ℕ × ℕ × ℕ × ℕ × ℕ
def statsPlan : Algorithm (fun x : Input => (x,sumPeak x)) :=
  ((foldPlan.first Meta).prepare (fun x : Input => ((x.1.2.2.2,(0,0)),
    x.1.1,x.1.2.1,x.1.2.2.1,x.2.1,x.2.2))).map
    (fun z => (((z.2.1,z.2.2.1,z.2.2.2.1,z.1.1),z.2.2.2.2.1,z.2.2.2.2.2),z.1.2))

abbrev StatsFrame := Input × (ℕ × ℕ)
def ellPlan : Algorithm (fun z : StatsFrame => ((scale z.1 z.2.2-1).log2+1,z)) :=
  ((Library.log2.first StatsFrame).prepare (fun z : StatsFrame => (scale z.1 z.2.2-1,z))).map
    (fun z => (z.1+1,z.2))
abbrev EllFrame := ℕ × StatsFrame
def HPlan : Algorithm (fun z : EllFrame => (Library.cappedPower (z.2.1.2.1*z.1-1) z.2.1.2.2,z)) :=
  (Library.cappedPowerPlan.first EllFrame).prepare (fun z : EllFrame =>
    ((z.2.1.2.1*z.1-1,z.2.1.2.2),z))
abbrev HFrame := ℕ × EllFrame
def denomPlan : Algorithm (fun z : HFrame => (Library.cappedPower (100*z.2.1) z.2.2.1.2.2,z)) :=
  (Library.cappedPowerPlan.first HFrame).prepare (fun z : HFrame =>
    ((100*z.2.1,z.2.2.1.2.2),z))
abbrev DenomFrame := ℕ × HFrame
def fuelPlan : Algorithm (fun z : DenomFrame => (BlockFlow.MaxFlow.Input.queryLimit z.2.2.2.2.1,z)) :=
  (Algorithm.branch (fun z : DenomFrame => z.2.2.2.2.1=0)
    (Algorithm.act (fun z => (1,z)))
    (((Library.log2.first DenomFrame).prepare (fun z : DenomFrame => (z.2.2.2.2.1,z))).map
      (fun z => (z.1+2,z.2)))).congr (fun z => by
        unfold BlockFlow.MaxFlow.Input.queryLimit
        split_ifs <;> rfl)

def plan : Algorithm output :=
  ((((statsPlan.thenDo ellPlan).thenDo HPlan).thenDo denomPlan).thenDo fuelPlan).map
    (fun z => (z.2.2.2.2.1.1,z.2.2.2.1,z.2.2.1,z.2.1,z.2.2.2.2.2.1,z.1))

-- Sketch: The only scan covers the original edge count.
-- The two logarithms and two capped-power loops have their
-- already verified linear-in-exponent allowances.
def work (x : Input) :=
  x.1.2.2.2.length+2*ell x+2*(x.2.1*ell x)+200*ell x+
    2*(sumPeak x).1.log2+25

set_option maxRecDepth 4096 in
-- The nested retained scalar frames are reduced only in this work proof.
theorem plan_cost (x : Input) : plan.cost x≤work x := by
  let z := (((denom x,H x,ell x,x,sumPeak x)) : DenomFrame)
  change (1+(x.1.2.2.2.length+1)+1)+(1+Library.log2.cost (scale x (sumPeak x).2-1)+1)+
    (1+Library.cappedPowerPlan.cost (x.2.1*ell x-1,x.2.2))+
    (1+Library.cappedPowerPlan.cost (100*ell x,x.2.2))+fuelPlan.cost z+1 ≤ _
  rw [Library.cappedPowerPlan_cost,Library.cappedPowerPlan_cost]
  have hf : fuelPlan.cost z≤2*(sumPeak x).1.log2+6 := by
    change 1+max 1 (1+(2*(sumPeak x).1.log2+3)+1)≤_
    omega
  change _ + (1+(2*(scale x (sumPeak x).2-1).log2+3)+1)+
    (1+(2*(x.2.1*ell x-1)+3))+(1+(2*(100*ell x)+3))+fuelPlan.cost z+1≤_
  unfold work ell
  omega

end BlockFlow.Impl.Finite.Outer.StageWords.Public
