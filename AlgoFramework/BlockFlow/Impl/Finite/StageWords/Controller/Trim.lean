import BlockFlow.Impl.Finite.StageWords.Data
import BlockFlow.Impl.Finite.OuterTrimInput
import Engine.Tabulate
import MachineKit.WordDispatch

/-! Actual singleton lower trim on the flat controller point.
All temporary singleton rows are emitted through six indexed
fills. In particular the member and group index arrays occupy
independent storage. The resulting primal words are assembled
by one indexed fill while the old price array stays retained. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Trim
open Engine Engine.FixedGrid Engine.FixedGridTrim MachineKit.Control

abbrev Input := (ℕ × ℕ × ℕ) × PointWords
abbrev Output := ℕ × PointWords

def m (x : Input) := x.1.1
def loadRows (x : Input) := (List.range (m x)).map
  (fun i => Coordinates.read x.2.1 (2*m x+i))
def flowRows (x : Input) := (List.range (m x)).map
  (fun i => (x.1.2.1,Coordinates.read x.2.1 i))
def sizes (x : Input) := (List.range (m x)).map (fun _ => (1 : ℕ))
def ids (x : Input) := List.range (m x)
def slacks (x : Input) := (List.range (m x)).map
  (fun i => Coordinates.read x.2.1 (m x+i))

def lowerInput (x : Input) : LowerComplete.Input :=
  (((x.1.2.1,x.1.2.2,loadRows x,flowRows x,sizes x,ids x),ids x),slacks x)

abbrev LoadFrame := Input × List ℕ
abbrev FlowFrame := LoadFrame × List (ℕ × ℕ)
abbrev SizeFrame := FlowFrame × List ℕ
abbrev MemberFrame := SizeFrame × List ℕ
abbrev GroupFrame := MemberFrame × List ℕ

def loadPlan : Algorithm (fun x : Input => (x,loadRows x)) :=
  Algorithm.fillRows m (fun x i => Coordinates.read x.2.1 (2*m x+i))
def flowPlan : Algorithm (fun z : LoadFrame => (z,flowRows z.1)) :=
  Algorithm.fillRows (fun z : LoadFrame => m z.1) (fun z i => (z.1.1.2.1,Coordinates.read z.1.2.1 i))
def sizePlan : Algorithm (fun z : FlowFrame => (z,sizes z.1.1)) :=
  Algorithm.fillRows (fun z : FlowFrame => m z.1.1) (fun _ _ => 1)
def memberPlan : Algorithm (fun z : SizeFrame => (z,ids z.1.1.1)) :=
  (Algorithm.fillRows (fun z : SizeFrame => m z.1.1.1) (fun _ i => i)).congr
    (fun _ => by simp [ids])
def groupPlan : Algorithm (fun z : MemberFrame => (z,ids z.1.1.1.1)) :=
  (Algorithm.fillRows (fun z : MemberFrame => m z.1.1.1.1) (fun _ i => i)).congr
    (fun _ => by simp [ids])
def slackPlan : Algorithm (fun z : GroupFrame => (z,slacks z.1.1.1.1.1)) :=
  Algorithm.fillRows (fun z : GroupFrame => m z.1.1.1.1.1)
    (fun z i => Coordinates.read z.1.1.1.1.1.2.1 (m z.1.1.1.1.1+i))

def preparePlan : Algorithm (fun x : Input => (lowerInput x,(m x,x.2.2))) :=
  (((((loadPlan.thenDo flowPlan).thenDo sizePlan).thenDo memberPlan).thenDo groupPlan).thenDo
    slackPlan).map (fun z : GroupFrame × List ℕ =>
      let x := z.1.1.1.1.1.1
      ((((x.1.2.1,x.1.2.2,z.1.1.1.1.1.2,z.1.1.1.1.2,z.1.1.1.2,z.1.1.2),z.1.2),z.2),
        (m x,x.2.2)))

abbrev Finish := LowerComplete.Output × ℕ × List Parts
def valid (z : Finish) : Prop :=
  z.1.2.1.length=z.2.1 ∧ z.1.2.2.1.length=z.2.1 ∧ z.1.2.2.2.length=z.2.1
instance (z : Finish) : Decidable (valid z) := inferInstanceAs
  (Decidable (z.1.2.1.length=z.2.1 ∧ z.1.2.2.1.length=z.2.1 ∧ z.1.2.2.2.length=z.2.1))

def finishEntry (z : Finish) (i : ℕ) : ℕ :=
  if i < z.2.1 then Coordinates.read z.1.2.1 i
  else if i < 2*z.2.1 then Coordinates.read z.1.2.2.1 (i-z.2.1)
  else Coordinates.read z.1.2.2.2 (i-2*z.2.1)
def finishPrimal (z : Finish) := (List.range (3*z.2.1)).map (finishEntry z)
def finish (z : Finish) : Output :=
  if valid z then (1,finishPrimal z,z.2.2) else (0,[],z.2.2)

def finishGood : Algorithm (fun z : Finish => (1,finishPrimal z,z.2.2)) :=
  (Algorithm.fillRows (fun z : Finish => 3*z.2.1) finishEntry).map
    (fun z => (1,z.2,z.1.2.2))
def finishBad : Algorithm (fun z : Finish => (0,([] : List ℕ),z.2.2)) :=
  (Algorithm.appendRowsNat (fun _ : Finish => 0) (fun _ => 0)).map
    (fun z => (0,z.2,z.1.2.2))
def finishPlan : Algorithm finish :=
  Algorithm.branch valid finishGood finishBad

def output (x : Input) : Output := finish (LowerComplete.trim (lowerInput x),m x,x.2.2)

/-- Complete primitive lower-trim and shape guard, preserving
the actual prices without a reassignment to the returned primal. -/
def plan : Algorithm output :=
  (preparePlan.thenDo (LowerComplete.plan.first (ℕ × List Parts))).thenDo finishPlan

-- Sketch: Six real row fills precede the complete lower-trim
-- program, and the finish guard performs at most 3m indexed writes.
theorem prepare_cost (x : Input) : preparePlan.cost x = 18*m x+25 := by
  change ((m x+1)+(2*m x+3))+((m x+1)+(2*m x+3))+
    ((m x+1)+(2*m x+3))+((m x+1)+(2*m x+3))+
    ((m x+1)+(2*m x+3))+((m x+1)+(2*m x+3))+1 = _
  omega

theorem finish_cost (z : Finish) : finishPlan.cost z ≤ 9*z.2.1+6 := by
  change 1+max ((3*z.2.1+1)+(2*(3*z.2.1)+3)+1) (0+1+1)≤_
  omega

def work (x : Input) := LowerComplete.work (lowerInput x)+27*m x+33

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  change preparePlan.cost x+LowerComplete.plan.cost (lowerInput x)+
    finishPlan.cost (LowerComplete.trim (lowerInput x),m x,x.2.2) ≤ _
  rw [prepare_cost]
  have h := LowerComplete.plan_cost_le (lowerInput x)
  have h' := finish_cost (LowerComplete.trim (lowerInput x),m x,x.2.2)
  unfold work
  dsimp only at h'
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work :=
  plan.correct.bound plan_cost

-- Sketch: Every generated singleton table has exactly m
-- entries. Expand the complete packed-trim allowance.
theorem work_formula (x : Input) :
    work x=(x.1.2.2+1)*(15*m x)+44*m x+56 := by
  unfold work LowerComplete.work Batch.packedWork lowerInput loadRows flowRows sizes ids slacks
  simp only [List.length_map,List.length_range]
  ring

attribute [charge_atom] work
instance : Growth work := by
  refine ⟨⟨100,2,fun x => ?_⟩⟩
  let t := Formalgo.Lib.IR.inputMetric x
  have hm : m x ≤ t := by
    have h := Growth.MetricPath.le (u:=fun x : Input => x.1.1) x
    have hv := Formalgo.Lib.IR.le_inputMetric x.1.1 (n:=x.1.1) (by change x.1.1∈[x.1.1]; simp)
    exact hv.trans h
  have hn : x.1.2.2 ≤ t := by
    have h := Growth.MetricPath.le (u:=fun x : Input => x.1.2.2) x
    have hv := Formalgo.Lib.IR.le_inputMetric x.1.2.2 (n:=x.1.2.2) (by change x.1.2.2∈[x.1.2.2]; simp)
    exact hv.trans h
  rw [work_formula]
  calc
    _ ≤ (t+1)*(15*t)+44*t+56 := by gcongr
    _ ≤ 100*(t+2)^2 := by nlinarith

end BlockFlow.Impl.Finite.Outer.StageWords.Trim
