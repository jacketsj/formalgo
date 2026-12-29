import BlockFlow.Impl.Finite.Serialization.PayloadWordsData
import Engine.MapCallsBound
import Engine.Library.CeilLogAlgorithm

/-! Linear scans of the four flattened numeric arrays. Retain the
raw row and column length tables and the key table while converting
each numeric record using the common fixed grid. All software
division substeps are charged by their supplied plans. -/

namespace BlockFlow.Impl.Finite.Serialization.PayloadWords
open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage

def weightQuery (x : Nat × Prefix) : RatioInput :=
  (x.1, SignedRatio.sub x.2.1 x.2.2)

def weightPlan : Algorithm (fun x : Nat × Prefix => weight x.1 x.2) :=
  (ofRatioLoopPlan.prepare weightQuery).map magnitude

def entryQuery (x : Nat × RowEntry) : RatioInput := (x.1, x.2.2)

def entryPlan : Algorithm (fun x : Nat × RowEntry => entry x.1 x.2) :=
  ((ofRatioLoopPlan.first Nat).prepare (fun x => (entryQuery x, x.2.1))).map Prod.swap

def originQuery (x : Nat × BlockEntry) : RatioInput :=
  (x.1, SignedRatio.mul x.2.2.1 (SignedRatio.sub x.2.2.2.1 x.2.2.2.2))

def barrierQuery (x : Nat × BlockEntry) : RatioInput :=
  (x.1, SignedRatio.mul x.2.2.1 x.2.2.2.2)

def metaPlan : Algorithm (fun x : Nat × BlockEntry => blockMeta x.1 x.2) :=
  let init := (ofRatioLoopPlan.first (RatioInput × Nat)).prepare
    (fun x => (originQuery x, barrierQuery x, x.2.1))
  let last := (ofRatioLoopPlan.first Nat).second Parts
  ((init.thenDo last).map (fun z => (z.2.2, z.1, z.2.1))).congr (fun _ => rfl)

theorem weightPlan_cost (x : Nat × Prefix) : weightPlan.cost x ≤ ofRatioWork (weightQuery x) + 2 := by
  have h := ofRatioLoopPlan_cost (weightQuery x)
  change 1 + ofRatioLoopPlan.cost (weightQuery x) + 1 ≤ _
  omega

theorem entryPlan_cost (x : Nat × RowEntry) : entryPlan.cost x ≤ ofRatioWork (entryQuery x) + 2 := by
  have h := ofRatioLoopPlan_cost (entryQuery x)
  change 1 + ofRatioLoopPlan.cost (entryQuery x) + 1 ≤ _
  omega

theorem metaPlan_cost (x : Nat × BlockEntry) :
    metaPlan.cost x ≤ ofRatioWork (originQuery x) + ofRatioWork (barrierQuery x) + 2 := by
  have h₁ := ofRatioLoopPlan_cost (originQuery x)
  have h₂ := ofRatioLoopPlan_cost (barrierQuery x)
  change 1 + ofRatioLoopPlan.cost (originQuery x) + ofRatioLoopPlan.cost (barrierQuery x) + 1 ≤ _
  omega

abbrev WeightBatch := List Prefix × Nat
abbrev OffsetBatch := List Ratio × Nat
abbrev EntryBatch := List RowEntry × Nat
abbrev MetaBatch := List BlockEntry × Nat
-- block count, column lengths, column keys, row lengths
abbrev Structure := Nat × List Nat × List Nat × List Nat
abbrev Requests := WeightBatch × OffsetBatch × EntryBatch × MetaBatch × Structure

def requests (x : Input) : Requests :=
  let n := x.1
  let r := x.2
  ((r.1.2.2.2, n), (r.2.1, n), (r.2.2.1.2, n), (r.2.2.2, n),
    (r.1.1, r.1.2.1, r.1.2.2.1, r.2.2.1.1))

def weightsPlan := Algorithm.mapCaptured weight weightPlan
def offsetsPlan := Algorithm.mapCaptured SignedRatio.convert ofRatioLoopPlan
def entriesPlan := Algorithm.mapCaptured entry entryPlan
def metasPlan := Algorithm.mapCaptured blockMeta metaPlan

/-- Each array is consumed exactly once by a linear traversal.
The original length and key arrays are retained without cloning. -/
def plan : Algorithm build :=
  let a := (weightsPlan.first (OffsetBatch × EntryBatch × MetaBatch × Structure)).prepare requests
  let b := (offsetsPlan.first (EntryBatch × MetaBatch × Structure)).second (List Nat)
  let c := (((entriesPlan.first (MetaBatch × Structure)).second (List Parts)).second (List Nat))
  let d := (((metasPlan.first Structure).second (List Entry)).second (List Parts)).second (List Nat)
  let h := ((((ceilLogAlgorithm.first (List Nat × List Nat × List Nat)).second
    (List Assemble.Meta)).second (List Entry)).second (List Parts)).second (List Nat)
  (((((a.thenDo b).thenDo c).thenDo d).thenDo h).map (fun z =>
    let t := z.2.2.2.2
    (((t.1, t.2.1, t.2.2.1, z.1), z.2.1),
      ((t.2.2.2, z.2.2.1), z.2.2.2.1)))).congr (fun _ => rfl)

def count (x : Input) : Nat :=
  x.2.1.2.2.2.length + x.2.2.1.length + x.2.2.2.1.2.length + x.2.2.2.2.length

theorem cost_le_uniform (x : Input) (cap : Nat)
    (hw : ∀ a ∈ x.2.1.2.2.2, weightPlan.cost (x.1, a) ≤ cap)
    (ho : ∀ a ∈ x.2.2.1, ofRatioLoopPlan.cost (x.1, a) ≤ cap)
    (he : ∀ a ∈ x.2.2.2.1.2, entryPlan.cost (x.1, a) ≤ cap)
    (hm : ∀ a ∈ x.2.2.2.2, metaPlan.cost (x.1, a) ≤ cap) :
    plan.cost x ≤ count x * (cap + 3) + 2 * x.2.1.1.log2 + 16 := by
  have h₁ := Algorithm.mapCaptured_cost_le (op := weight) weightPlan
    (requests x).1 cap hw
  have h₂ := Algorithm.mapCaptured_cost_le (op := SignedRatio.convert) ofRatioLoopPlan
    (requests x).2.1 cap ho
  have h₃ := Algorithm.mapCaptured_cost_le (op := entry) entryPlan
    (requests x).2.2.1 cap he
  have h₄ := Algorithm.mapCaptured_cost_le (op := blockMeta) metaPlan
    (requests x).2.2.2.1 cap hm
  have hh := ceilLogAlgorithm_cost x.2.1.1
  change 1 + weightsPlan.cost (requests x).1 + offsetsPlan.cost (requests x).2.1 +
    entriesPlan.cost (requests x).2.2.1 + metasPlan.cost (requests x).2.2.2.1 +
    ceilLogAlgorithm.cost x.2.1.1 + 1 ≤ _
  change weightsPlan.cost (requests x).1 ≤ x.2.1.2.2.2.length * (cap + 3) + 2 at h₁
  change offsetsPlan.cost (requests x).2.1 ≤ x.2.2.1.length * (cap + 3) + 2 at h₂
  change entriesPlan.cost (requests x).2.2.1 ≤ x.2.2.2.1.2.length * (cap + 3) + 2 at h₃
  change metasPlan.cost (requests x).2.2.2.1 ≤ x.2.2.2.2.length * (cap + 3) + 2 at h₄
  unfold count
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

end BlockFlow.Impl.Finite.Serialization.PayloadWords
