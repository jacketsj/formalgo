import BlockFlow.Impl.Fair.ForestWords.Maximum
import BlockFlow.Impl.Finite.ReadoutWords.Exit
import BlockFlow.Applications.Circuit.Precision.Physical.Contract
import Engine.Library.BitLength
import Engine.Library.ForestWords.Add
import Engine.Library.ForestWords.Cap
import Engine.Library.ForestWords.Residual
import Engine.Library.ForestWords.RouteRetained
import MachineKit.KernelRegion

/-! # The store-free passes of the exit region

Every pass is one indexed fill or one indexed fold that returns its input
beside the result, so later passes reuse the arrays without copies. The forest
passes are the existing library plans. -/

namespace BlockFlow.Word.Exit.Pass
open Engine Engine.Library Engine.FixedGrid Engine.Coordinates MachineKit.Control
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Fair
open BlockFlow.Applications.Circuit.Precision.FloatWords

set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

/-- A fold over an index range whose body is one action. -/
def foldPlan {X S : Type} (len : X → ℕ) (step : X → S → ℕ → S) :
    Algorithm (fun x : X × S => (x.1, (List.range (len x.1)).foldl (step x.1) x.2)) :=
  Algorithm.rangeCalls len step
    (Algorithm.act (fun z : X × S × ℕ => step z.1 z.2.1 z.2.2))

theorem foldPlan_cost {X S : Type} (len : X → ℕ) (step : X → S → ℕ → S) (x : X × S) :
    (foldPlan len step).cost x ≤ 4 * len x.1 + 3 := by
  have h := Algorithm.rangeCalls_cost_le len step
    (Algorithm.act (fun z : X × S × ℕ => step z.1 z.2.1 z.2.2))
    (fun _ _ => 1) (fun _ => by rfl) x
  simp only [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul,
    Nat.cast_id] at h
  unfold foldPlan
  omega

theorem fill_cost {X V : Type} [Inhabited V] (len : X → ℕ) (value : X → ℕ → V) (x : X) :
    (Algorithm.fillRows len value).cost x ≤ 3 * len x + 4 := by
  change len x + 1 + (2 * len x + 3) ≤ _
  omega

/-! ## Capacities, weights and the price gather -/

def capEntry (c : List ℕ) (e : ℕ) : Parts := (read c e, 0)
def capWork (c : List ℕ) := 3 * c.length + 4
instance : Growth capWork := by unfold capWork; infer_instance
noncomputable def capRegion :
    VerifiedRegion (fun c : List ℕ => (c, (List.range c.length).map (capEntry c))) :=
  verified_bounded(Algorithm.fillRows (fun c : List ℕ => c.length) capEntry, capWork,
    fill_cost (fun c : List ℕ => c.length) capEntry)

/-- Edge count, flow numerators and slack numerators. -/
abbrev WeightIn := ℕ × List ℕ × List ℕ

def weightEntry (x : WeightIn) (e : ℕ) : Parts × ℕ :=
  ((min (read x.2.1 e) (read x.2.2 e), 0), 1)
def weightWork (x : WeightIn) := 3 * x.1 + 4
instance : Growth weightWork := by unfold weightWork; infer_instance
noncomputable def weightRegion :
    VerifiedRegion (fun x : WeightIn => (x, (List.range x.1).map (weightEntry x))) :=
  verified_bounded(Algorithm.fillRows (fun x : WeightIn => x.1) weightEntry, weightWork,
    fill_cost (fun x : WeightIn => x.1) weightEntry)

/-- Vertex of each original vertex and the price numerators. -/
abbrev GatherIn := List ℕ × List Parts

def gatherEntry (x : GatherIn) (i : ℕ) : Parts := read x.2 (read x.1 i)
def gatherWork (x : GatherIn) := 3 * x.1.length + 4
instance : Growth gatherWork := by unfold gatherWork; infer_instance
noncomputable def gatherRegion :
    VerifiedRegion (fun x : GatherIn => (x, (List.range x.1.length).map (gatherEntry x))) :=
  verified_bounded(Algorithm.fillRows (fun x : GatherIn => x.1.length) gatherEntry, gatherWork,
    fill_cost (fun x : GatherIn => x.1.length) gatherEntry)

def copyEntry (c : List Parts) (e : ℕ) : Parts := read c e
def copyWork (c : List Parts) := 3 * c.length + 4
instance : Growth copyWork := by unfold copyWork; infer_instance
noncomputable def copyRegion :
    VerifiedRegion (fun c : List Parts => (c, (List.range c.length).map (copyEntry c))) :=
  verified_bounded(Algorithm.fillRows (fun c : List Parts => c.length) copyEntry, copyWork,
    fill_cost (fun c : List Parts => c.length) copyEntry)

def zeroEntry (_ : ℕ) (_ : ℕ) : Parts := (0, 0)
def zeroWork (n : ℕ) := 3 * n + 4
instance : Growth zeroWork := by unfold zeroWork; infer_instance
noncomputable def zeroRegion :
    VerifiedRegion (fun n : ℕ => (n, (List.range n).map (zeroEntry n))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) zeroEntry, zeroWork,
    fill_cost (fun n : ℕ => n) zeroEntry)

/-! ## The reused plans -/

def priceWork (x : ExitWords.PriceInput) := 3 * x.2.length + 5
instance : Growth priceWork := by unfold priceWork; infer_instance
noncomputable def priceRegion : VerifiedRegion ExitWords.priceOutput :=
  verified_bounded(ExitWords.pricePlan, priceWork, fun x => le_of_eq (ExitWords.pricePlan_cost x))

def blendWork (x : ExitWords.BlendInput) := 3 * x.2.1.length + 5
instance : Growth blendWork := by unfold blendWork; infer_instance
noncomputable def blendRegion : VerifiedRegion ExitWords.blendOutput :=
  verified_bounded(ExitWords.blendPlan, blendWork, fun x => le_of_eq (ExitWords.blendPlan_cost x))

noncomputable def forestRegion : VerifiedRegion ForestWords.Maximum.output :=
  VerifiedRegion.ofBound ForestWords.Maximum.plan ForestWords.Maximum.code
    ForestWords.Maximum.work ForestWords.Maximum.plan_cost

def routeCapWork (x : ForestWords.Cap.Input) := 4 * x.1.length + 4 * x.2.length + 9
instance : Growth routeCapWork := by unfold routeCapWork; infer_instance
noncomputable def routeCapRegion :
    VerifiedRegion (fun x : Engine.Library.ForestWords.Cap.Input =>
      (x, Engine.Library.ForestWords.Cap.output x)) :=
  verified_bounded(Engine.Library.ForestWords.Cap.plan, routeCapWork,
    Engine.Library.ForestWords.Cap.plan_cost)

noncomputable def residualRegion :
    VerifiedRegion (fun x : Engine.Library.ForestWords.Residual.Input =>
      (x.1, Engine.Library.ForestWords.Residual.output x)) :=
  verified_bounded(Engine.Library.ForestWords.Residual.retainedPlan,
    Engine.Library.ForestWords.Residual.work, Engine.Library.ForestWords.Residual.plan_cost)

noncomputable def routeRegion :
    VerifiedRegion (fun x : Engine.Library.ForestWords.Route.Input =>
      (x.2.1.1, Engine.Library.ForestWords.Route.output x)) :=
  verified_bounded(Engine.Library.ForestWords.Route.retainedPlan,
    Engine.Library.ForestWords.Route.work, Engine.Library.ForestWords.Route.retainedPlan_cost)

def addWork (x : Engine.Library.ForestWords.Add.Input) := 3 * x.1.length + 5
instance : Growth addWork := by unfold addWork; infer_instance
noncomputable def addRegion : VerifiedRegion Engine.Library.ForestWords.Add.output :=
  verified_bounded(Engine.Library.ForestWords.Add.plan, addWork,
    fun x => le_of_eq (Engine.Library.ForestWords.Add.plan_cost x))

/-! ## The check before the evaluator pass

The flag is `0` while no violation was seen. -/

/-- Edge count, capacities, shifted flow and margin. -/
abbrev MarginIn := ℕ × List ℕ × List Parts × ℕ

def marginStep (x : MarginIn) (bad e : ℕ) : ℕ :=
  let f := read x.2.2.1 e
  if x.2.2.2 + f.2 ≤ f.1 ∧ f.1 + x.2.2.2 ≤ read x.2.1 e + f.2 then bad else 1

def marginWork (x : MarginIn × ℕ) := 4 * x.1.1 + 3
instance : Growth marginWork := by unfold marginWork; infer_instance
noncomputable def marginRegion :
    VerifiedRegion (fun x : MarginIn × ℕ =>
      (x.1, (List.range x.1.1).foldl (marginStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : MarginIn => x.1) marginStep, marginWork,
    foldPlan_cost (fun x : MarginIn => x.1) marginStep)

/-- Endpoint table and shifted flow. -/
abbrev BalanceIn := ArcRowsWords.Input × List Parts

def balanceStep (x : BalanceIn) (acc : List Parts) (e : ℕ) : List Parts :=
  let ends := read x.1.2.2 e
  let f := read x.2 e
  let acc' := acc.set ends.2 (add (read acc ends.2) f)
  acc'.set ends.1 (FixedGrid.sub (read acc' ends.1) f)

def balanceWork (x : BalanceIn × List Parts) := 4 * x.1.1.2.1 + 3
instance : Growth balanceWork := by unfold balanceWork; infer_instance
noncomputable def balanceRegion :
    VerifiedRegion (fun x : BalanceIn × List Parts =>
      (x.1, (List.range x.1.1.2.1).foldl (balanceStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : BalanceIn => x.1.2.1) balanceStep, balanceWork,
    foldPlan_cost (fun x : BalanceIn => x.1.2.1) balanceStep)

/-- Vertex count, computed balance and demand. -/
abbrev CompareIn := ℕ × List Parts × List Parts

def compareStep (x : CompareIn) (bad v : ℕ) : ℕ :=
  let a := read x.2.1 v
  let d := read x.2.2 v
  if a.1 + d.2 = d.1 + a.2 then bad else 1

def compareWork (x : CompareIn × ℕ) := 4 * x.1.1 + 3
instance : Growth compareWork := by unfold compareWork; infer_instance
noncomputable def compareRegion :
    VerifiedRegion (fun x : CompareIn × ℕ =>
      (x.1, (List.range x.1.1).foldl (compareStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : CompareIn => x.1) compareStep, compareWork,
    foldPlan_cost (fun x : CompareIn => x.1) compareStep)

/-! ## Loads -/

/-- Edge count, groups, coefficients and shifted flow. -/
abbrev LoadIn := ℕ × List ℕ × List ℕ × List Parts

def loadStep (x : LoadIn) (acc : List Parts) (e : ℕ) : List Parts :=
  let g := read x.2.1 e
  acc.set g (add (read acc g) (scale (read x.2.2.1 e) (read x.2.2.2 e)))

def loadWork (x : LoadIn × List Parts) := 4 * x.1.1 + 3
instance : Growth loadWork := by unfold loadWork; infer_instance
noncomputable def loadRegion :
    VerifiedRegion (fun x : LoadIn × List Parts =>
      (x.1, (List.range x.1.1).foldl (loadStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : LoadIn => x.1) loadStep, loadWork,
    foldPlan_cost (fun x : LoadIn => x.1) loadStep)

/-! ## The clipped power table

`table[i] = min (2 ^ i) Z` for `i ≤ log2 Z + 1`, so one conversion of a float
reply to the grid is one action. -/

def logWork (n : ℕ) := 2 * Nat.log2 n + 3
instance : Growth logWork := by unfold logWork; infer_instance
theorem log_cost (n : ℕ) : Engine.Library.log2.cost n ≤ logWork n := le_rfl
noncomputable def logRegion : VerifiedRegion Nat.log2 :=
  verified_bounded(Engine.Library.log2, logWork, log_cost)

/-- Table size and shift cap. -/
abbrev TableIn := ℕ × ℕ

def tableEntry (x : TableIn) (_ : ℕ) : ℕ := min 1 x.2
def tableFillWork (x : TableIn) := 3 * x.1 + 4
instance : Growth tableFillWork := by unfold tableFillWork; infer_instance
noncomputable def tableFillRegion :
    VerifiedRegion (fun x : TableIn => (x, (List.range x.1).map (tableEntry x))) :=
  verified_bounded(Algorithm.fillRows (fun x : TableIn => x.1) tableEntry, tableFillWork,
    fill_cost (fun x : TableIn => x.1) tableEntry)

def tableStep (x : TableIn) (t : List ℕ) (i : ℕ) : List ℕ :=
  t.set (i + 1) (min (2 * read t i) x.2)

def tableWork (x : TableIn × List ℕ) := 4 * x.1.1 + 3
instance : Growth tableWork := by unfold tableWork; infer_instance
noncomputable def tableRegion :
    VerifiedRegion (fun x : TableIn × List ℕ =>
      (x.1, (List.range x.1.1).foldl (tableStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : TableIn => x.1) tableStep, tableWork,
    foldPlan_cost (fun x : TableIn => x.1) tableStep)

/-- The grid numerator of a float magnitude, using the table. -/
def fixW (S μ : ℕ) (table : List ℕ) (w : Words) : ℕ :=
  let d := (w.1.1 - w.1.2) + (w.1.2 - w.1.1)
  let p := read table (min d (table.length - 1))
  if w.1.2 ≤ w.1.1 then μ * w.2 * p / S else μ * w.2 / (S * p)

/-! ## One block of the evaluator pass -/

/-- Block and directory. -/
abbrev HeadIn := ℕ × List (ℕ × ℕ)

def headAct (x : HeadIn) : List (ℕ × ℕ) × (ℕ × ℕ) := (x.2, Coordinates.read x.2 x.1)
noncomputable def headRegion : VerifiedRegion headAct := verified_action(headAct)

/-- Offset, count, members, loads and the load denominator. -/
abbrev PointIn := ℕ × ℕ × List ℕ × List Parts × ℕ

def pointEntry (x : PointIn) (k : ℕ) : Parts × ℕ :=
  (Coordinates.read x.2.2.2.1 (Coordinates.read x.2.2.1 (x.1 + k)), x.2.2.2.2)
def pointWork (x : PointIn) := 3 * x.2.1 + 4
instance : Growth pointWork := by unfold pointWork; infer_instance
noncomputable def pointRegion :
    VerifiedRegion (fun x : PointIn => (x, (List.range x.2.1).map (pointEntry x))) :=
  verified_bounded(Algorithm.fillRows (fun x : PointIn => x.2.1) pointEntry, pointWork,
    fill_cost (fun x : PointIn => x.2.1) pointEntry)

/-- Cost so far, the value reply, `S`, `μ` and the power table. -/
abbrev CostIn := ℕ × Words × ℕ × ℕ × List ℕ

def costAct (x : CostIn) : ℕ × List ℕ :=
  (x.1 + fixW x.2.2.1 x.2.2.2.1 x.2.2.2.2 x.2.1, x.2.2.2.2)
noncomputable def costRegion : VerifiedRegion costAct := verified_action(costAct)

/-- Offset, count, members, gradient reply, table, `S` and `μ`. -/
abbrev ScatterIn := ℕ × ℕ × List ℕ × List (ℕ × Words) × List ℕ × ℕ × ℕ

def scatterStep (x : ScatterIn) (bank : List Parts) (k : ℕ) : List Parts :=
  let w := Coordinates.read x.2.2.2.1 k
  let v := fixW x.2.2.2.2.2.1 x.2.2.2.2.2.2 x.2.2.2.2.1 w.2
  bank.set (Coordinates.read x.2.2.1 (x.1 + k)) (if w.1 = 0 then (v, 0) else (0, v))
def scatterWork (x : ScatterIn × List Parts) := 4 * x.1.2.1 + 3
instance : Growth scatterWork := by unfold scatterWork; infer_instance
noncomputable def scatterRegion :
    VerifiedRegion (fun x : ScatterIn × List Parts =>
      (x.1, (List.range x.1.2.1).foldl (scatterStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : ScatterIn => x.2.1) scatterStep, scatterWork,
    foldPlan_cost (fun x : ScatterIn => x.2.1) scatterStep)

def tick (x : ℕ × ℕ) : ℕ × ℕ := (x.1 - 1, x.2 + 1)
noncomputable def tickRegion : VerifiedRegion tick := verified_action(tick)

/-! ## Small scalar actions -/

def one (_ : ℕ) : ℕ := 1
noncomputable def oneRegion : VerifiedRegion one := verified_action(one)
def add2 (n : ℕ) : ℕ := n + 2
noncomputable def add2Region : VerifiedRegion add2 := verified_action(add2)
def mulAct (x : ℕ × ℕ) : ℕ := x.1 * x.2
noncomputable def mulRegion : VerifiedRegion mulAct := verified_action(mulAct)
def lengthAct (x : List (ℕ × ℕ)) : List (ℕ × ℕ) × ℕ := (x, x.length)
noncomputable def lengthRegion : VerifiedRegion lengthAct := verified_action(lengthAct)

/-! ## Gap corrections and the test -/

/-- Edge count, endpoints, groups, coefficients, capacities, shifted flow,
prices, gradient bank and `α`. -/
abbrev GapIn := ℕ × ArcRowsWords.Input × List ℕ × List ℕ × List ℕ × List Parts × List Parts ×
  List Parts × ℕ

def larger (a b : Parts) : Parts := if a.1 + b.2 ≤ b.1 + a.2 then b else a

def gapStep (x : GapIn) (acc : Parts) (e : ℕ) : Parts :=
  let ends := read x.2.1.2.2 e
  let r := FixedGrid.sub
    (scale (read x.2.2.2.1 e) (read x.2.2.2.2.2.2.2.1 (read x.2.2.1 e)))
    (scale x.2.2.2.2.2.2.2.2
      (FixedGrid.sub (read x.2.2.2.2.2.2.1 ends.2) (read x.2.2.2.2.2.2.1 ends.1)))
  let f := read x.2.2.2.2.2.1 e
  let s := FixedGrid.sub (read x.2.2.2.2.1 e, 0) f
  add acc (larger (rawMul r f) (rawMul (r.2, r.1) s))

def gapWork (x : GapIn × Parts) := 4 * x.1.1 + 3
instance : Growth gapWork := by unfold gapWork; infer_instance
set_option maxHeartbeats 4000000 in
-- The gap action reads eight arrays.
noncomputable def gapRegion :
    VerifiedRegion (fun x : GapIn × Parts =>
      (x.1, (List.range x.1.1).foldl (gapStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : GapIn => x.1) gapStep, gapWork,
    foldPlan_cost (fun x : GapIn => x.1) gapStep)

/-- `gap, cost, costCap, α, μ, E, m, K, U, εNum, δNum`. -/
abbrev TestIn := Parts × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def testAct (x : TestIn) : ℕ :=
  let g := x.1
  let cost := x.2.1
  let costCap := x.2.2.1
  let α := x.2.2.2.1
  let μ := x.2.2.2.2.1
  let E := x.2.2.2.2.2.1
  let m := x.2.2.2.2.2.2.1
  let K := x.2.2.2.2.2.2.2.1
  let U := x.2.2.2.2.2.2.2.2.1
  let ε := x.2.2.2.2.2.2.2.2.2.1
  let δ := x.2.2.2.2.2.2.2.2.2.2
  let D := α * μ * μ
  if cost ≤ costCap then
    if (U + ε) * (2 * E * g.1 + m * D) + ε * (K * D) ≤
        (U + ε) * (2 * E * g.2) + ε * (2 * E * α * μ * cost) + 2 * δ * E * D
    then 1 else 0
  else 0

noncomputable def testRegion : VerifiedRegion testAct := verified_action(testAct)

/-! ## Source charges -/

@[simp] theorem capRegion_cost (x) : capRegion.plan.cost x = capWork x := rfl
@[simp] theorem weightRegion_cost (x) : weightRegion.plan.cost x = weightWork x := rfl
@[simp] theorem gatherRegion_cost (x) : gatherRegion.plan.cost x = gatherWork x := rfl
@[simp] theorem copyRegion_cost (x) : copyRegion.plan.cost x = copyWork x := rfl
@[simp] theorem zeroRegion_cost (x) : zeroRegion.plan.cost x = zeroWork x := rfl
@[simp] theorem priceRegion_cost (x) : priceRegion.plan.cost x = priceWork x := rfl
@[simp] theorem blendRegion_cost (x) : blendRegion.plan.cost x = blendWork x := rfl
@[simp] theorem forestRegion_cost (x) :
    forestRegion.plan.cost x = ForestWords.Maximum.work x := rfl
@[simp] theorem routeCapRegion_cost (x) : routeCapRegion.plan.cost x = routeCapWork x := rfl
@[simp] theorem residualRegion_cost (x) : residualRegion.plan.cost x =
    Engine.Library.ForestWords.Residual.work x := rfl
@[simp] theorem routeRegion_cost (x) : routeRegion.plan.cost x =
    Engine.Library.ForestWords.Route.work x := rfl
@[simp] theorem addRegion_cost (x) : addRegion.plan.cost x = addWork x := rfl
@[simp] theorem marginRegion_cost (x) : marginRegion.plan.cost x = marginWork x := rfl
@[simp] theorem balanceRegion_cost (x) : balanceRegion.plan.cost x = balanceWork x := rfl
@[simp] theorem compareRegion_cost (x) : compareRegion.plan.cost x = compareWork x := rfl
@[simp] theorem loadRegion_cost (x) : loadRegion.plan.cost x = loadWork x := rfl
@[simp] theorem logRegion_cost (x) : logRegion.plan.cost x = logWork x := rfl
@[simp] theorem tableFillRegion_cost (x) : tableFillRegion.plan.cost x = tableFillWork x := rfl
@[simp] theorem tableRegion_cost (x) : tableRegion.plan.cost x = tableWork x := rfl
@[simp] theorem headRegion_cost (x) : headRegion.plan.cost x = 1 := rfl
@[simp] theorem pointRegion_cost (x) : pointRegion.plan.cost x = pointWork x := rfl
@[simp] theorem costRegion_cost (x) : costRegion.plan.cost x = 1 := rfl
@[simp] theorem scatterRegion_cost (x) : scatterRegion.plan.cost x = scatterWork x := rfl
@[simp] theorem tickRegion_cost (x) : tickRegion.plan.cost x = 1 := rfl
@[simp] theorem oneRegion_cost (x) : oneRegion.plan.cost x = 1 := rfl
@[simp] theorem add2Region_cost (x) : add2Region.plan.cost x = 1 := rfl
@[simp] theorem mulRegion_cost (x) : mulRegion.plan.cost x = 1 := rfl
@[simp] theorem lengthRegion_cost (x) : lengthRegion.plan.cost x = 1 := rfl
@[simp] theorem gapRegion_cost (x) : gapRegion.plan.cost x = gapWork x := rfl
@[simp] theorem testRegion_cost (x) : testRegion.plan.cost x = 1 := rfl

end BlockFlow.Word.Exit.Pass
