import Engine.FixedGridStateUpdate
import Engine.NaturalMassTreeLoad

/-!
# Initialize the finite numerical state at zero

The exact column cache at zero is a zero signed dot numerator and the
grid times the column's summed rounded coefficient magnitudes.
This uses the primitive static column sum already stored for
the second-level sampler. The initial leaf array is built by one
indexed fill and loaded into the shared top heap.
-/

namespace Engine.FixedGrid.Storage
open Engine.FixedGrid.Price Engine.NaturalMassTree

/-- Static arithmetic data, public controls, fixed shape and original
primal dimension. -/
abbrev InitInput := Static × Params × Shape × Nat

def zeroColumn (n : Nat) (c : Column) : ColumnState :=
  ((0,0),((0,0),n*c.2))

def initialColumn (x : InitInput) (j : Nat) : ColumnState :=
  zeroColumn x.2.1.1 (Storage.read x.1.2.2 j)

def initialDynamic (x : InitInput) : Dynamic :=
  (List.replicate x.2.2.2 (0,0),(List.range x.2.2.1.1).map (initialColumn x),0)

def initDynamicFramePlan : Algorithm (fun x : InitInput => (x,initialDynamic x)) :=
  ((Algorithm.appendRowsDefault Parts (fun x : InitInput => x.2.2.2)).thenDo
    (Algorithm.fillRows (fun z : InitInput × List Parts => z.1.2.2.1.1)
      (fun z j => initialColumn z.1 j))).map
        (fun z => (z.1.1,(z.1.2,z.2,0)))

def leafCount (x : InitInput) : Nat := x.2.2.1.1+x.2.2.1.2.1+x.2.2.1.1

def initialLeaf (x : InitInput) (l : Nat) : Nat :=
  let p := x.2.2.1.1
  let q := x.2.2.1.2.1
  let n := x.2.1.1
  if l<p then
    rateRaw (n,(0,0),(Storage.read x.1.2.2 l).1,(0,0)) (initialColumn x l).2
  else if l<p+q then
    blockLeaf n (0,0) (blockAt x.1 (l-p)).2.2.2.1
  else
    columnLeaf n (0,0) (Storage.read x.1.2.2 (l-(p+q))).2

def initialWeights (x : InitInput) : List Nat :=
  (List.range (leafCount x)).map (initialLeaf x)

def initialHeap (x : InitInput) : List Nat :=
  load (x.2.2.1.2.2.1,x.2.2.1.2.2.2,initialWeights x)

def initHeapPlan : Algorithm initialHeap :=
  let weights := (Algorithm.fillRows leafCount initialLeaf).map
    (fun z => (z.1.2.2.1.2.2.1,z.1.2.2.1.2.2.2,z.2))
  weights.thenDo loadPlan

def initState (x : InitInput) : Mutable := (initialDynamic x,initialHeap x)

def initializePlan : Algorithm initState :=
  (initDynamicFramePlan.thenDo (initHeapPlan.first Dynamic)).map Prod.swap

def initializeWork (x : InitInput) : Nat :=
  x.2.2.2+3*x.2.2.1.1+2*x.2.2.1.2.2.2+
    leafCount x*(2*(x.2.2.1.2.2.1+1)+13)+17

theorem initializePlan_cost_le (x : InitInput) : initializePlan.cost x ≤ initializeWork x := by
  have hl := loadPlan_cost_le (x.2.2.1.2.2.1,x.2.2.1.2.2.2,initialWeights x)
  have hs : (initialWeights x).length = leafCount x := by simp [initialWeights]
  change loadPlan.cost (x.2.2.1.2.2.1,x.2.2.1.2.2.2,initialWeights x) ≤
    2*x.2.2.1.2.2.2+5+(initialWeights x).length*(2*(x.2.2.1.2.2.1+1)+10) at hl
  rw [hs] at hl
  change x.2.2.2+1+(x.2.2.1.1+1+(2*x.2.2.1.1+3))+1+
    ((leafCount x+1)+(2*leafCount x+3)+1+
      loadPlan.cost (x.2.2.1.2.2.1,x.2.2.1.2.2.2,initialWeights x))+1 ≤ _
  unfold initializeWork
  rw [show leafCount x*(2*(x.2.2.1.2.2.1+1)+13) =
    leafCount x*(2*(x.2.2.1.2.2.1+1)+10)+3*leafCount x by ring]
  omega

theorem initializeSolves : initializePlan.kernel.Solves (fun x y => y=initState x)
    initializeWork := initializePlan.correct.bound initializePlan_cost_le

end Engine.FixedGrid.Storage
