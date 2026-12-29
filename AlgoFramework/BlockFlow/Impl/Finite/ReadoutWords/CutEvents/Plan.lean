import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.Data
import Engine.Library.FlatRuns.CSRCorrect

/-! Actual physical cut-event plan. Every intermediate table
is allocated and filled by the already checked primitive sparse
region at its actual count; the immutable original cut rows and
incidence rows are retained throughout. -/

namespace BlockFlow.Impl.Finite.Outer.CutEventsWords
open Engine Engine.Library Engine.Library.FlatRuns

/-- Enumerate original row queries and expand them on the actual
packed member table. -/
def memberExpandPlan : Algorithm (fun x : Input => (x,memberKeys x)) :=
  let qs := Algorithm.fillRows cutCount (fun _ i => (i,i))
  let expanded := (Expand.plan.first Input).prepare
    (fun z : Input × List (ℕ × ℕ) => ((memberBase z.1,z.1.2.1,z.2),z.1))
  (qs.thenDo expanded).map Prod.swap

/-- Sort labeled keys into their actual run table, retaining the
original packed tables for the next expansion. -/
def memberSortPlan : Algorithm (fun x : Input × List ℕ =>
    (x.1,FlatRuns.output (cutCount x.1*memberBase x.1,x.2))) :=
  ((FlatRuns.plan.first Input).prepare
    (fun z : Input × List ℕ => ((cutCount z.1*memberBase z.1,z.2),z.1))).map Prod.swap

/-- Decode the distinct labeled member records as row queries. -/
def decodePlan : Algorithm (fun z : Input × List (ℕ × ℕ) =>
    (z.1,z.2.map (fun r => (r.1/memberBase z.1,r.1%memberBase z.1)))) :=
  (Algorithm.fillRows (fun z : Input × List (ℕ × ℕ) => z.2.length)
    (fun z i =>
      let k := (Coordinates.read z.2 i).1
      (k/memberBase z.1,k%memberBase z.1))).map (fun z => (z.1.1,z.2)) |>.congr (fun z => by
        congr 1
        change (List.range z.2.length).map ((fun r : ℕ × ℕ =>
          (r.1/memberBase z.1,r.1%memberBase z.1)) ∘ Coordinates.read z.2)=_
        rw [←List.map_map,read_range])

/-- Expand every actual distinct member through its retained
split incidence row. -/
def candidateExpandPlan : Algorithm (fun z : Input × List (ℕ × ℕ) =>
    (z.1,Expand.output (edgeBase z.1,z.1.2.2,z.2))) :=
  ((Expand.plan.first Input).prepare
    (fun z : Input × List (ℕ × ℕ) => ((edgeBase z.1,z.1.2.2,z.2),z.1))).map Prod.swap

/-- Sort and count the actual expanded half-edge records. -/
def candidateSortPlan : Algorithm (fun x : Input × List ℕ =>
    (x.1,FlatRuns.output (cutCount x.1*edgeBase x.1,x.2))) :=
  ((FlatRuns.plan.first Input).prepare
    (fun z : Input × List ℕ => ((cutCount z.1*edgeBase z.1,z.2),z.1))).map Prod.swap

/-- Keep precisely singleton-frequency crossing keys. -/
def crossingPlan : Algorithm (fun z : Input × List (ℕ × ℕ) =>
    (z.1,FlatRuns.singles z.2)) := FlatRuns.singlePlan.second Input

/-- Form the physical ordered crossing-row lengths and offsets. -/
def outputPlan : Algorithm (fun z : Input × List ℕ =>
    FlatRuns.CSR.output (edgeBase z.1,cutCount z.1,z.2)) :=
  FlatRuns.CSR.plan.prepare (fun z : Input × List ℕ => (edgeBase z.1,cutCount z.1,z.2))

/-- Compose the first expansion and radix dictionary with the
source input still retained. -/
def memberRunsPlan : Algorithm (fun x : Input => (x,memberRuns x)) :=
  memberExpandPlan.thenDo memberSortPlan

/-- Decode the actual sparse distinct member table. -/
def queriesPlan : Algorithm (fun x : Input => (x,eventQueries x)) :=
  memberRunsPlan.thenDo decodePlan

/-- Expand the decoded member table through the source incidence. -/
def candidatesPlan : Algorithm (fun x : Input => (x,candidateKeys x)) :=
  queriesPlan.thenDo candidateExpandPlan

/-- Sort the actual emitted candidate records by their key. -/
def candidateRunsPlan : Algorithm (fun x : Input => (x,candidateRuns x)) :=
  (candidatesPlan.thenDo candidateSortPlan).congr (fun x => by
    simp only [candidateRuns,candidateRunInput])

/-- Compact the singleton candidate runs. -/
def crossingKeysPlan : Algorithm (fun x : Input => (x,crossingKeys x)) :=
  (candidateRunsPlan.thenDo crossingPlan).congr (fun x => by
    simp only [crossingKeys])

/-- Complete source kernel, composed of the actual bounded
sparse transformations. -/
def plan : Algorithm output :=
  (crossingKeysPlan.thenDo outputPlan).congr (fun x => by
    simp only [output,crossingInput])

-- Sketch: One query fill and one retained expansion.
theorem memberExpandPlan_cost (x : Input) : memberExpandPlan.cost x =
    3*cutCount x+6+Expand.plan.cost (memberInput x) := by
  change (cutCount x+1+(2*cutCount x+3))+(1+Expand.plan.cost (memberInput x))+1=_
  omega

-- Sketch: Frame the actual run input and retain the returned table.
theorem memberSortPlan_cost (z : Input × List ℕ) : memberSortPlan.cost z =
    FlatRuns.plan.cost (cutCount z.1*memberBase z.1,z.2)+2 := by
  change 1+FlatRuns.plan.cost (cutCount z.1*memberBase z.1,z.2)+1=_
  omega

-- Sketch: One entry for each actual distinct member.
theorem decodePlan_cost (z : Input × List (ℕ × ℕ)) : decodePlan.cost z=3*z.2.length+5 := by
  change z.2.length+1+(2*z.2.length+3)+1=_
  omega

-- Sketch: Frame the retained source and actual query array.
theorem candidateExpandPlan_cost (z : Input × List (ℕ × ℕ)) : candidateExpandPlan.cost z =
    Expand.plan.cost (edgeBase z.1,z.1.2.2,z.2)+2 := by
  change 1+Expand.plan.cost (edgeBase z.1,z.1.2.2,z.2)+1=_
  omega

-- Sketch: Frame the actual candidate-run call.
theorem candidateSortPlan_cost (z : Input × List ℕ) : candidateSortPlan.cost z =
    FlatRuns.plan.cost (cutCount z.1*edgeBase z.1,z.2)+2 := by
  change 1+FlatRuns.plan.cost (cutCount z.1*edgeBase z.1,z.2)+1=_
  omega

-- Sketch: The already compiled singleton scan sees just the run table.
theorem crossingPlan_cost (z : Input × List (ℕ × ℕ)) : crossingPlan.cost z =
    FlatRuns.singlePlan.cost z.2 := rfl

-- Sketch: One fixed frame precedes the actual sparse CSR pack.
theorem outputPlan_cost (z : Input × List ℕ) : outputPlan.cost z =
    1+FlatRuns.CSR.plan.cost (edgeBase z.1,cutCount z.1,z.2) := rfl

/-- Local expansion and sorting bills with their exact retained
query and key arguments. -/
def memberExpandBill (x : Input) := 3*cutCount x+6+Expand.work (memberInput x)
def memberSortBill (z : Input × List ℕ) := FlatRuns.work (cutCount z.1*memberBase z.1,z.2)+2
def decodeBill (z : Input × List (ℕ × ℕ)) := 3*z.2.length+5
def candidateExpandBill (z : Input × List (ℕ × ℕ)) := Expand.work (edgeBase z.1,z.1.2.2,z.2)+2
def candidateSortBill (z : Input × List ℕ) := FlatRuns.work (cutCount z.1*edgeBase z.1,z.2)+2
def crossingBill (z : Input × List (ℕ × ℕ)) := 5*z.2.length+9
def outputBill (z : Input × List ℕ) := 7*z.2.length+2*cutCount z.1+19

/-- Complete explicit work over the actual intermediate
sparse data tables. -/
def work (x : Input) : ℕ :=
  memberExpandBill x+memberSortBill (x,memberKeys x)+decodeBill (x,memberRuns x)+
    candidateExpandBill (x,eventQueries x)+candidateSortBill (x,candidateKeys x)+
    crossingBill (x,candidateRuns x)+outputBill (x,crossingKeys x)

-- Sketch: Fund the fixed member query fill and actual expansion.
theorem memberExpandPlan_work (x : Input) : memberExpandPlan.cost x≤ memberExpandBill x := by
  rw [memberExpandPlan_cost]
  exact Nat.add_le_add_left (Expand.plan_cost _) _

-- Sketch: The sparse run bound is independent of the concrete key values.
theorem memberSortPlan_work (z : Input × List ℕ) : memberSortPlan.cost z≤ memberSortBill z := by
  rw [memberSortPlan_cost]
  exact Nat.add_le_add_right (FlatRuns.plan_cost_le _) _

-- Sketch: The exact query decode cost equals its bill.
theorem decodePlan_work (z : Input × List (ℕ × ℕ)) : decodePlan.cost z≤ decodeBill z :=
  (decodePlan_cost z).le

-- Sketch: Apply the actual clipped row volume expansion bound.
theorem candidateExpandPlan_work (z : Input × List (ℕ × ℕ)) :
    candidateExpandPlan.cost z≤ candidateExpandBill z := by
  rw [candidateExpandPlan_cost]
  exact Nat.add_le_add_right (Expand.plan_cost _) _

-- Sketch: Instantiate the generic sparse run bound without
-- introducing any concrete expanded candidate array.
theorem candidateSortPlan_work (z : Input × List ℕ) :
    candidateSortPlan.cost z≤ candidateSortBill z := by
  rw [candidateSortPlan_cost]
  exact Nat.add_le_add_right (FlatRuns.plan_cost_le _) _

-- Sketch: Compact just the actual run table.
theorem crossingPlan_work (z : Input × List (ℕ × ℕ)) : crossingPlan.cost z≤ crossingBill z :=
  FlatRuns.singlePlan_cost z.2

-- Sketch: The CSR pack allowance applies independently of the
-- actual input crossing-key expression.
theorem outputPlan_work (z : Input × List ℕ) :
    outputPlan.cost z≤ outputBill z := by
  rw [outputPlan_cost]
  have h := Nat.add_le_add_left (FlatRuns.CSR.plan_cost_le (edgeBase z.1,cutCount z.1,z.2)) 1
  change 1+FlatRuns.CSR.plan.cost (edgeBase z.1,cutCount z.1,z.2) ≤
    1+(7*z.2.length+2*cutCount z.1+18) at h
  exact h.trans_eq (by unfold outputBill; omega)

-- Sketch: Erase the successive framing of the seven source
-- algorithm calls without expanding any underlying sparse function.
theorem plan_fee_parts (x : Input) : plan.cost x =
    memberExpandPlan.cost x + memberSortPlan.cost (x,memberKeys x) +
      decodePlan.cost (x,memberRuns x)+candidateExpandPlan.cost (x,eventQueries x)+
      candidateSortPlan.cost (x,candidateKeys x)+crossingPlan.cost (x,candidateRuns x)+
      outputPlan.cost (x,crossingKeys x) := by
  simp only [plan,crossingKeysPlan,candidateRunsPlan,candidatesPlan,queriesPlan,
    memberRunsPlan,Algorithm.congr,Algorithm.thenDo]

-- Sketch: Sum the exact source region bounds at each actual
-- successively retained input. The work statement has precisely
-- the same grouping as these independent bills.
theorem plan_cost_le (x : Input) : plan.cost x≤ work x := by
  rw [plan_fee_parts]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (memberExpandPlan_work x)
      (memberSortPlan_work (x,memberKeys x))) (decodePlan_work (x,memberRuns x)))
      (candidateExpandPlan_work (x,eventQueries x))) (candidateSortPlan_work (x,candidateKeys x)))
      (crossingPlan_work (x,candidateRuns x))) (outputPlan_work (x,crossingKeys x))

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost_le

end BlockFlow.Impl.Finite.Outer.CutEventsWords
