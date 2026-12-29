import BlockFlow.Impl.Finite.ReadoutWords.PhysicalExit
import BlockFlow.Impl.Finite.ReadoutWords.ExitCanonical
import BlockFlow.Impl.Finite.OuterExit
import BlockFlow.MaxFlow.GridWords.DecisionCorrect
import BlockFlow.Gen.ForestRoute.Words.CapCorrect

/-! Exact complete physical finite objective-stage exit.
The directed quotient arrays are the canonical source words,
the actual measured cap is sufficient on every represented
integer input, and the physical decision implements exactly
the source finite exit/retry plan. -/

namespace BlockFlow.Impl.Finite.Outer.PhysicalExit
open Engine Engine.Library Engine.FixedGrid BlockFlow.Impl.Settings
open BlockFlow.Gen.ForestRoute BlockFlow.Gen.BinaryRounding
open BlockFlow.MaxFlow.GridWords

variable (P : BlockFlow.MaxFlow.Input)

/-- Physical input interface retaining the actual reduced
static integer arrays, common point grid and old persistent
primal and balance-price words. -/
def sourceInput (data : P.ExactGridData) (ell S : ℕ)
    (p : PointData P.n P.redEdges P.redEdges) (tau : Fraction) : Input :=
  ((ArcRowsWords.sourceInput data.graph,data.denom,
    List.ofFn (fun v : Fin P.n => integerParts data.demand[v.val]),
    List.ofFn (fun e : Fin P.redEdges => integerParts data.lower[e.val]),
    List.ofFn (fun e : Fin P.redEdges => integerParts data.upper[e.val]),
    List.ofFn (fun e : Fin P.redEdges => integerParts data.cost[e.val])),
    (S,tau.num,tau.den,P.s.val,100*ell,P.m),
    List.ofFn (fun e : Fin P.redEdges => p.flow[e.val]),
    List.ofFn (fun e : Fin P.redEdges => p.slack[e.val]),
    List.ofFn (fun v : Fin P.n => p.yBal[v.val]))

-- Sketch: Both physical quotient passes read exactly the raw
-- represented source capacity, primal and price arrays.
theorem source_blend (data : P.ExactGridData) (ell S : ℕ)
    (p : PointData P.n P.redEdges P.redEdges) (tau : Fraction) :
    blend (sourceInput P data ell S p tau)=List.ofFn
      (fun e : Fin P.redEdges => integerParts (exitWordsPlan p data.denom S tau P.s data.upper).value.blend[e.val]) :=
  exitBlend_canonical p data.denom S tau P.s data.upper

-- Sketch: Same anchor and exact stored stage fraction determine
-- the canonical source anchored price words.
theorem source_price (data : P.ExactGridData) (ell S : ℕ)
    (p : PointData P.n P.redEdges P.redEdges) (tau : Fraction) :
    price (sourceInput P data ell S p tau)=List.ofFn
      (fun v : Fin P.n => integerParts (exitWordsPlan p data.denom S tau P.s data.upper).value.price[v.val]) :=
  exitPrice_canonical p data.denom S tau P.s data.upper

/-- The complete physical exit is exactly the existing
represented finite exit, including every retry, negative
decision and positive integral vector. -/
-- Sketch: Feed the two exact physical quotient arrays into
-- the actual cap scan. Its source mass theorem pays the
-- physical route guard. The complete grid decision then
-- agrees with the source's exact exit/recovery computation.
theorem source_output (F : ℕ) (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (data : P.ExactGridData) (ell S : ℕ) (hd : BlockFlow.MaxFlow.Input.ExactGridData.Rep P F (100*ell) data)
    (p : PointData P.n P.redEdges P.redEdges) (tau : Fraction) :
    output (sourceInput P data ell S p tau)=Decision.replyWords P
      (P.finiteExitPlan orig data ell S p tau).value := by
  let w := (exitWordsPlan p data.denom S tau P.s data.upper).value
  let x := sourceInput P data ell S p tau
  let c := routeCap x
  have hm := source_blend P data ell S p tau
  have hq := source_price P data ell S p tau
  have hcap : 2*absMass (residualPlan data.graph w.blend data.demand).value≤(c:ℤ) := by
    unfold c routeCap x
    rw [hm]
    exact Words.actual_cap data.graph (IntVectorRep.ofVector w.blend) (IntVectorRep.ofVector data.demand)
  have hinput : decisionInput x=Decision.sourceInput P data w.blend w.price c (100*ell) := by
    unfold decisionInput attemptInput x Decision.sourceInput BlockFlow.MaxFlow.GridWords.source
    rw [hm,hq]
    rfl
  change Decision.output (decisionInput x)=_
  rw [hinput,Decision.source_output P F (100*ell) orig ho data hd w.blend w.price c hcap]
  rfl

end BlockFlow.Impl.Finite.Outer.PhysicalExit
