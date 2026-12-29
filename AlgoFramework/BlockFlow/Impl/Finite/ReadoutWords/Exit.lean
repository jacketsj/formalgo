import BlockFlow.Impl.Finite.OuterExitWords
import Engine.FixedGridFloor
import Engine.Tabulate
import Engine.Coordinates
import MachineKit.FunctionPlans
import MachineKit.WordDispatch

/-! Physical directed quotient arrays immediately before the
finite-grid exit. The scalar floor primitive operates on natural
sign parts, including the exact negative-floor correction. No
opaque prices or real rounding requests remain. -/

namespace BlockFlow.Impl.Finite.Outer.ExitWords
open Engine Engine.FixedGrid MachineKit.Control

/-- Public exit scale, actual integral capacity parts and the
two old primal word arrays. -/
abbrev BlendInput := ℕ × List Parts × List ℕ × List ℕ

/-- Common grid, exit scale, stage fraction fields, actual
anchor index and the stored balance prices. -/
abbrev PriceInput := (ℕ × ℕ × ℕ × ℕ × ℕ) × List Parts

def blendEntry (x : BlendInput) (e : ℕ) : Parts :=
  let f := Coordinates.read x.2.2.1 e
  let s := Coordinates.read x.2.2.2 e
  floorParts (scale (x.1*f) (Coordinates.read x.2.1 e)) (f+s)

def priceEntry (x : PriceInput) (u : ℕ) : Parts :=
  let y := Coordinates.read x.2 u
  let root := Coordinates.read x.2 x.1.2.2.2.2
  floorParts (scale (x.1.2.1*x.1.2.2.2.1) (sub y root)) (x.1.1*x.1.2.2.1)

-- Sketch: Natural signed floor is exact after multiplying by
-- the public scale and old primal word.
theorem blendEntry_eq (μ : ℕ) (U : Parts) (f s : ℕ) :
    integer (floorParts (scale (μ*f) U) (f+s))=blendWord μ (integer U) f s := by
  rw [integer_floorParts,integer_scale]
  unfold blendWord
  congr 1
  simp only [Int.natCast_mul]
  ring

-- Sketch: Form the old anchored-price difference exactly before
-- the common denominator and signed floor.
theorem priceEntry_eq (S μ : ℕ) (tau : BlockFlow.Impl.Settings.Fraction) (y root : Parts) :
    integer (floorParts (scale (μ*tau.den) (sub y root)) (S*tau.num))=
      priceWord μ S tau y root := by
  rw [integer_floorParts,integer_scale,integer_sub]
  rfl

def blendOutput (x : BlendInput) : List Parts :=
  (List.range x.2.1.length).map (blendEntry x)

def priceOutput (x : PriceInput) : List Parts :=
  (List.range x.2.length).map (priceEntry x)

def blendPlan : Algorithm blendOutput :=
  (Algorithm.tabulateAction (fun x : BlendInput => x.2.1.length) blendEntry).congr (fun _ => rfl)

def pricePlan : Algorithm priceOutput :=
  (Algorithm.tabulateAction (fun x : PriceInput => x.2.length) priceEntry).congr (fun _ => rfl)

-- Sketch: One constant-size quotient callback per actual edge.
theorem blendPlan_cost (x : BlendInput) : blendPlan.cost x=3*x.2.1.length+5 := by
  change (x.2.1.length+1)+(2*x.2.1.length+3)+1=_
  omega

-- Sketch: One constant-size quotient callback per actual vertex.
theorem pricePlan_cost (x : PriceInput) : pricePlan.cost x=3*x.2.length+5 := by
  change (x.2.length+1)+(2*x.2.length+3)+1=_
  omega

theorem blendSolves : blendPlan.kernel.Solves (fun x y => y=blendOutput x)
    (fun x => 3*x.2.1.length+5) := by
  apply blendPlan.correct.bound
  intro x
  rw [blendPlan_cost]

theorem priceSolves : pricePlan.kernel.Solves (fun x y => y=priceOutput x)
    (fun x => 3*x.2.length+5) := by
  apply pricePlan.correct.bound
  intro x
  rw [pricePlan_cost]

build_word blendCompiled from blendSolves

build_word priceCompiled from priceSolves

end BlockFlow.Impl.Finite.Outer.ExitWords
