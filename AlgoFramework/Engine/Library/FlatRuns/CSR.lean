import Engine.Library.FlatRuns.Correct
import Engine.SegmentPacking
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! Decode sorted labeled integer keys into a packed sparse
row table. One dense histogram counts the actual row labels;
one prefix scan constructs offsets. The payload is a single
indexed remainder pass over the same sorted keys. -/

namespace Engine.Library.FlatRuns.CSR
open Engine Engine.Library.FlatRuns MachineKit.Control

/-- Common positive radix, row count, sorted encoded keys. -/
abbrev Input := ℕ × ℕ × List ℕ

def labels (x : Input) := x.2.2.map (fun k => k/x.1)
def payload (x : Input) := x.2.2.map (fun k => k%x.1)

/-- Length table and payload, without hidden offsets. -/
def counted (x : Input) : List ℕ × List ℕ :=
  (counts (x.2.1,labels x),payload x)

/-- The complete physical offset/payload table. -/
def output (x : Input) := Segments.pack (counted x)

/-- Use one actual indexed tabulation for each key projection. -/
def labelsPlan : Algorithm (fun x : Input => (x,labels x)) :=
  (Algorithm.fillRows (fun x : Input => x.2.2.length)
    (fun x i => Coordinates.read x.2.2 i/x.1)).congr (fun x => by
      congr 1
      change (List.range x.2.2.length).map ((fun k : ℕ => k/x.1) ∘ Coordinates.read x.2.2)=_
      rw [←List.map_map,read_range]; rfl)

def payloadPlan : Algorithm (fun x : Input => payload x) :=
  (Algorithm.tabulateAction (fun x : Input => x.2.2.length)
    (fun x i => Coordinates.read x.2.2 i%x.1)).congr (fun x => by
      change (List.range x.2.2.length).map ((fun k : ℕ => k%x.1) ∘ Coordinates.read x.2.2)=_
      rw [←List.map_map,read_range]; rfl)

/-- Keep the immutable key array during its count-table scatter;
then the actual payload is materialized once. -/
def countedPlan : Algorithm counted :=
  let first := labelsPlan.map (fun z => ((z.1.2.1,z.2),z.1))
  let second := (countsPlan.first Input).thenDo (payloadPlan.second (List ℕ))
  (first.thenDo second).congr (fun _ => rfl)

def plan : Algorithm output := countedPlan.thenDo (Segments.packPlan ℕ)

-- Sketch: The two key scans, count update and complete offset
-- construction have work linear in keys and destination rows.
theorem plan_cost_le (x : Input) : plan.cost x ≤ 7*x.2.2.length+2*x.2.1+18 := by
  unfold plan countedPlan
  simp only [Algorithm.thenDo,Algorithm.map,Algorithm.first,Algorithm.second,Algorithm.act,Algorithm.congr,Segments.packPlan_cost]
  rw [countsPlan_cost]
  have hc : (counted x).1.length=x.2.1 := counts_length _
  rw [hc]
  change (x.2.2.length+1+(2*x.2.2.length+3)+1)+
    ((x.2.1+(labels x).length+4)+((x.2.2.length+1)+(2*x.2.2.length+3)+1))+
    x.2.1+3≤_
  simp only [labels,List.length_map]
  omega

/-- The canonical labeled encoding of a nested row list at a
known positive radix. Successive row labels are explicit. -/
def encodeRows (B start : ℕ) : List (List ℕ) → List ℕ
  | [] => []
  | r::rs => r.map (fun j => start*B+j) ++ encodeRows B (start+1) rs

theorem solves : plan.kernel.Solves (fun x y => y=output x)
    (fun x => 7*x.2.2.length+2*x.2.1+18) := plan.correct.bound plan_cost_le

build_word compiled from solves

end Engine.Library.FlatRuns.CSR
