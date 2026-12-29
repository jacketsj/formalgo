import BlockFlow.Impl.Finite.ReadoutWords.PhysicalData
import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.Plan

/-! Actual deterministic composition of the finite readout word
regions. The two member-query consumers share the same retained
unique query table. Each primitive region receives its original
array arguments through constant-size retained frames. -/

namespace BlockFlow.Impl.Finite.Outer.ReadoutWords
open Engine Engine.Library Engine.Library.FlatRuns Engine.FixedGrid

abbrev Queries := List (ℕ × ℕ)
abbrev QueryState := Input × Queries
abbrev KeyState := QueryState × List ℕ
abbrev CoeffState := QueryState × List Parts
abbrev PotentialState := Input × List Parts

/-- Compute and retain the unique (cut,vertex) queries once. -/
def queryPlan : Algorithm (fun x : Input => (x,uniqueQueries x)) :=
  ((CutEventsWords.queriesPlan.first Input).prepare (fun x : Input => (events x,x))).map
    (fun z => (z.2,z.1.2))

/-- Expand, sort and compact actual crossing candidates while
retaining the query array for the signed potential scatter. -/
def crossings (z : QueryState) : List ℕ :=
  FlatRuns.singles (FlatRuns.output (CutEventsWords.cutCount (events z.1)*
    CutEventsWords.edgeBase (events z.1),
    Expand.output (CutEventsWords.edgeBase (events z.1),(events z.1).2.2,z.2)))

def crossingPlan : Algorithm (fun z : QueryState => (z,crossings z)) :=
  let c := (CutEventsWords.candidateExpandPlan.thenDo CutEventsWords.candidateSortPlan).thenDo
    CutEventsWords.crossingPlan
  ((c.first QueryState).prepare (fun z : QueryState => ((events z.1,z.2),z))).map
    (fun z => (z.2,z.1.2))

/-- Weighted boundary scatter on the actual crossing array. -/
def boundaryPlan : Algorithm (fun z : KeyState => (z.1,WeightedRows.output (boundaryInput z.1.1 z.2))) :=
  ((WeightedRows.plan.first QueryState).prepare
    (fun z : KeyState => (boundaryInput z.1.1 z.2,z.1))).map Prod.swap

/-- Divide each actual cut boundary once at the retained stage. -/
def coefficientPlan : Algorithm (fun z : KeyState => (z.1,PriceWords.output (cutInput z.1.1 z.2))) :=
  ((PriceWords.plan.first QueryState).prepare
    (fun z : KeyState => (cutInput z.1.1 z.2,z.1))).map Prod.swap

/-- Signed potential scatter from the original retained queries
and the actual newly computed cut coefficients. -/
def potentialPlan : Algorithm (fun z : CoeffState =>
    (z.1.1,PotentialWords.output (potentialInput z.1.1 z.1.2 z.2))) :=
  ((PotentialWords.plan.first Input).prepare
    (fun z : CoeffState => (potentialInput z.1.1 z.1.2 z.2,z.1.1))).map Prod.swap

/-- Compute the independent load coefficients and add all
signed increments to the persistent price array. -/
def priceFinishPlan : Algorithm (fun z : PotentialState =>
    (z.1,FinishPrices.output (finishInput z.1 z.2 (loadCoeffs z.1)))) :=
  let loads := (PriceWords.plan.first PotentialState).prepare
    (fun z : PotentialState => (loadInput z.1,z))
  let finish := (FinishPrices.plan.first Input).prepare
    (fun z : List Parts × PotentialState => (finishInput z.2.1 z.2.2 z.1,z.2.1))
  (loads.thenDo finish).map Prod.swap

/-- Independent primal quotient pass, retaining the new prices. -/
def primalFinishPlan : Algorithm (fun z : Input × List Parts =>
    (PrimalWords.output (primal z.1),z.2)) :=
  (PrimalWords.plan.first (List Parts)).prepare (fun z : Input × List Parts => (primal z.1,z.2))

-- Sketch: Each separately composed region exposes its indexed
-- source output while retaining all other actual array references.
set_option maxHeartbeats 2000000 in
def keysPlan : Algorithm (fun x : Input => ((x,uniqueQueries x),crossKeys x)) :=
  (queryPlan.thenDo crossingPlan).congr (fun x => by
    simp only [crossings,crossKeys,uniqueQueries,CutEventsWords.crossingKeys,CutEventsWords.candidateRuns,
      CutEventsWords.candidateRunInput,CutEventsWords.candidateKeys,CutEventsWords.candidateInput])

set_option maxHeartbeats 2000000 in
def boundariesPlan : Algorithm (fun x : Input => ((x,uniqueQueries x),boundary x)) :=
  (keysPlan.thenDo boundaryPlan).congr (fun x => by simp only [boundary])

set_option maxHeartbeats 2000000 in
def cutsPlan : Algorithm (fun x : Input => ((x,uniqueQueries x),cutCoeffs x)) :=
  (boundariesPlan.thenDo coefficientPlan).congr (fun x => by simp only [cutCoeffs])

set_option maxHeartbeats 2000000 in
def potentialsPlan : Algorithm (fun x : Input => (x,potentials x)) :=
  (cutsPlan.thenDo potentialPlan).congr (fun x => by simp only [potentials])

set_option maxHeartbeats 2000000 in
def pricesPlan : Algorithm (fun x : Input => (x,FinishPrices.output
    (finishInput x (potentials x) (loadCoeffs x)))) :=
  (potentialsPlan.thenDo priceFinishPlan).congr (fun x => by rfl)

set_option maxHeartbeats 2000000 in
/-- Complete primitive array readout, with no variable-size
work hidden in the constant-size frame transformations. -/
def plan : Algorithm output :=
  (pricesPlan.thenDo primalFinishPlan).congr (fun x => by simp only [output])

theorem solves : plan.kernel.Solves (fun x y => y=output x) plan.cost := plan.correct

end BlockFlow.Impl.Finite.Outer.ReadoutWords
