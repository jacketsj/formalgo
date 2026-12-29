import BlockFlow.Impl.Finite.ReadoutWords.Exit
import BlockFlow.MaxFlow.GridWords.Decision
import Engine.Library.ForestWords.Cap

/-! Complete physical integer objective-stage exit. The two actual
directed quotient arrays are materialized from the persistent
finite point, and an actual magnitude scan supplies a safe
routing cap. The resulting integer attempt has an executable
positive integral-recovery branch. -/

namespace BlockFlow.Impl.Finite.Outer.PhysicalExit
open Engine Engine.Library Engine.FixedGrid MachineKit.Control
open BlockFlow.MaxFlow.GridWords

/-- Reduced endpoint records, common exit denominator, exact
demand/lower numerators and unscaled upper/cost arrays. -/
abbrev Static := ArcRowsWords.Input × ℕ × List Parts × List Parts × List Parts × List Parts

/-- Common persistent grid, tau numerator and denominator,
anchor vertex, exit bit count and original edge count. -/
abbrev Params := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Retained exact static data, public parameters, old primal
flow/slack words and signed balance price words. -/
abbrev Input := Static × Params × List ℕ × List ℕ × List Parts

def graph (x : Input) := x.1.1
def μ (x : Input) := x.1.2.1
def demand (x : Input) := x.1.2.2.1
def lower (x : Input) := x.1.2.2.2.1
def upper (x : Input) := x.1.2.2.2.2.1
def cost (x : Input) := x.1.2.2.2.2.2
def S (x : Input) := x.2.1.1
def τn (x : Input) := x.2.1.2.1
def τd (x : Input) := x.2.1.2.2.1
def root (x : Input) := x.2.1.2.2.2.1
def bits (x : Input) := x.2.1.2.2.2.2.1
def originalEdges (x : Input) := x.2.1.2.2.2.2.2
def primalFlow (x : Input) := x.2.2.1
def primalSlack (x : Input) := x.2.2.2.1
def balancePrices (x : Input) := x.2.2.2.2

def blendInput (x : Input) : ExitWords.BlendInput := (μ x,upper x,primalFlow x,primalSlack x)
def priceInput (x : Input) : ExitWords.PriceInput :=
  ((S x,μ x,τn x,τd x,root x),balancePrices x)

def blend (x : Input) := ExitWords.blendOutput (blendInput x)
def price (x : Input) := ExitWords.priceOutput (priceInput x)
def routeCap (x : Input) := ForestWords.Cap.output (blend x,demand x)
def attemptInput (x : Input) : BlockFlow.MaxFlow.GridWords.Input :=
  (graph x,μ x,demand x,lower x,upper x,cost x,blend x,price x,routeCap x)

def decisionInput (x : Input) : Decision.Input := (attemptInput x,(bits x,originalEdges x))
def output (x : Input) := Decision.output (decisionInput x)

/-- One actual directed quotient per upper-capacity cell. The
original static arrays stay retained for the later certificate. -/
def blendPlan : Algorithm (fun x : Input => (x,blend x)) :=
  Algorithm.fillRows (fun x : Input => (upper x).length)
    (fun x i => ExitWords.blendEntry (blendInput x) i)

/-- One actual anchored-price quotient per old price cell. -/
def pricePlan : Algorithm (fun z : Input × List Parts => (z,price z.1)) :=
  Algorithm.fillRows (fun z : Input × List Parts => (balancePrices z.1).length)
    (fun z i => ExitWords.priceEntry (priceInput z.1) i)

abbrev ExitState := (Input × List Parts) × List Parts
abbrev CapTail := ArcRowsWords.Input × ℕ × List Parts × List Parts × List Parts × List Parts × (ℕ × ℕ)

/-- Scan actual blend/demand arrays to compute the safe
common-denominator routing cap, retaining the original arrays
and the already materialized price quotients. -/
def capPlan : Algorithm (fun z : ExitState =>
    ((graph z.1.1,μ z.1.1,demand z.1.1,lower z.1.1,upper z.1.1,cost z.1.1,z.1.2,z.2,
      ForestWords.Cap.output (z.1.2,demand z.1.1)),(bits z.1.1,originalEdges z.1.1))) :=
  ((ForestWords.Cap.plan.first CapTail).prepare (fun z : ExitState =>
    ((z.1.2,demand z.1.1),(graph z.1.1,μ z.1.1,lower z.1.1,upper z.1.1,cost z.1.1,z.2,
      (bits z.1.1,originalEdges z.1.1))))).map (fun z =>
      ((z.2.1,z.2.2.1,z.1.1.2,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,z.1.1.1,
        z.2.2.2.2.2.2.1,z.1.2),z.2.2.2.2.2.2.2))

/-- Complete actual finite objective-stage exit, with no scalar
rounding or graph traversal requests outside the physical program. -/
def plan : Algorithm output :=
  (((blendPlan.thenDo pricePlan).thenDo capPlan).thenDo Decision.plan).congr (fun _ => rfl)

def work (x : Input) :=
  Decision.work (decisionInput x)+7*(upper x).length+3*(balancePrices x).length+4*(demand x).length+19

-- Sketch: Both directed quotient scans, the two safe-cap scans
-- and the complete decision/optional recovery region are paid.
theorem plan_cost (x : Input) : plan.cost x≤work x := by
  have hc := ForestWords.Cap.plan_cost (blend x,demand x)
  have hd := Decision.plan_cost (decisionInput x)
  have hl : (blend x).length=(upper x).length := by simp [blend,ExitWords.blendOutput,blendInput]
  change ForestWords.Cap.plan.cost (blend x,demand x)≤4*(blend x).length+4*(demand x).length+9 at hc
  rw [hl] at hc
  change ((upper x).length+1+(2*(upper x).length+3))+
    ((balancePrices x).length+1+(2*(balancePrices x).length+3))+
    (1+ForestWords.Cap.plan.cost (blend x,demand x)+1)+Decision.plan.cost (decisionInput x)≤_
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

end BlockFlow.Impl.Finite.Outer.PhysicalExit

namespace BlockFlow.Impl.Finite.Outer.PhysicalExit
open Engine Engine.Library Engine.FixedGrid MachineKit.Control
open BlockFlow.MaxFlow.GridWords

/-- Explicit input-shape expression for the complete physical
exit allowance, independent of any computed intermediate data.
The bit loop is charged even when it is not selected. -/
-- Sketch: The shifted flow has the actual lower-array length;
-- every blend quotient has one upper-array output cell.
theorem work_formula (x : Input) :
    work x=2*ArcRowsWords.work (graph x)+17*(graph x).1+18*(graph x).2.1+
      10*(upper x).length+3*(lower x).length+3*(balancePrices x).length+4*(demand x).length+
      bits x*(6*(lower x).length+5*(graph x).1+13*(graph x).2.1+30)+3*originalEdges x+83 := by
  have hb : (blend x).length=(upper x).length := by simp [blend,ExitWords.blendOutput,blendInput]
  unfold work Decision.work BlockFlow.MaxFlow.GridWords.work ForestWords.Repair.work ForestWords.graphWork
    decisionInput attemptInput BlockFlow.MaxFlow.GridWords.repairInput BlockFlow.MaxFlow.GridWords.graph BlockFlow.MaxFlow.GridWords.lower BlockFlow.MaxFlow.GridWords.blend
    ForestWords.Repair.oldFlow
  simp only [Prod.fst,Prod.snd,hb]
  ring

attribute [charge_atom] work

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 3000000 in
instance : Growth work := by
  letI : Growth (fun x : Input => ArcRowsWords.work x.1.1) :=
    Growth.comp ArcRowsWords.work (fun x : Input => x.1.1)
      (fun x => Growth.MetricPath.le (u:=fun x : Input => x.1.1) x)
  let f := fun x : Input =>
    2*ArcRowsWords.work (graph x)+17*(graph x).1+18*(graph x).2.1+
      10*(upper x).length+3*(lower x).length+3*(balancePrices x).length+4*(demand x).length+
      bits x*(6*(lower x).length+5*(graph x).1+13*(graph x).2.1+30)+3*originalEdges x+83
  haveI : Growth f := by
    unfold f graph upper lower balancePrices demand bits originalEdges
    infer_instance
  exact Growth.of_le (g := f) (fun x => (work_formula x).le)

/-- The actual encoded decision tree is reused inside the
complete quotient/cap/exit physical region. -/
noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.infer blendPlan.kernel) (.infer pricePlan.kernel))
    (.infer capPlan.kernel)) (.cached Decision.code Decision.tree)

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 3000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Finite.Outer.PhysicalExit
