import Engine.Library.ShortcutDimensions
import Engine.Library.ShortcutInitWords
import Engine.Library.ShortcutControllerBounds
import Engine.Library.ShortcutControlWord
import Engine.Library.ShortcutPruneWords

/-! # Complete physical common-grid sparse matching pipeline

Compute the public logarithmic dimensions, initialize the
original terminal arcs, reserve the persistent queue and
notification storage, execute the microstep controller, and
extract/prune the resulting terminal records. The final
flag and all count fields are retained. The output row
prefix has the logical pruned occurrence count. -/

namespace Engine.Library.ShortcutPipeline

open Engine Engine.Library MachineKit.Control
open Engine.FixedGrid

abbrev Input := Nat × Nat × Nat × Nat × List (Nat × Nat) × List Parts × List Parts × List Nat
abbrev Saved := Nat × Nat × Nat × List Nat
abbrev PruneSaved := Nat × Nat × List Nat
abbrev Counters := Nat × Nat × Nat × Nat × Nat × Nat × Nat
/-- Product-grid denominator, logical row count, preallocated
record array, and flag/pair/handle/skip/push/pop/comparison counters. -/
abbrev Output := Nat × Nat × List ShortcutStoreWords.Record × Counters

def n (x : Input) : Nat := x.1
def m (x : Input) : Nat := x.2.1
def D (x : Input) : Nat := x.2.2.1
def F (x : Input) : Nat := x.2.2.2.1
def ends (x : Input) : List (Nat × Nat) := x.2.2.2.2.1
def flow (x : Input) : List Parts := x.2.2.2.2.2.1
def imbalance (x : Input) : List Parts := x.2.2.2.2.2.2.1
def target (x : Input) : List Nat := x.2.2.2.2.2.2.2

def dimensionsInput (x : Input) : ShortcutControlWords.DimensionInput := (n x,m x+2*n x)
def dimensionsResult (x : Input) : ShortcutControlWords.Dimensions × Input := (ShortcutControlWords.dimensions (dimensionsInput x),x)

def dimensionsPlan : Algorithm dimensionsResult :=
  ((ShortcutControlWords.dimensionPlan.bound _ ShortcutControlWords.dimensions_cost).first Input).prepare (fun x => (dimensionsInput x,x))

def initialPrepare (z : ShortcutControlWords.Dimensions × Input) : ShortcutInitWords.Input × Saved :=
  ((n z.2,m z.2,z.1.1,ends z.2,flow z.2,imbalance z.2),D z.2,F z.2,z.1.2,target z.2)

def initialResult (z : ShortcutControlWords.Dimensions × Input) : ShortcutInitWords.Output × Saved :=
  (ShortcutInitWords.output (initialPrepare z).1,(initialPrepare z).2)

def initialPlan : Algorithm initialResult :=
  (((⟨ShortcutInitWords.wordPlan.kernel,ShortcutInitWords.wordWork,ShortcutInitWords.word_solves⟩ : Algorithm ShortcutInitWords.output).first Saved).prepare initialPrepare)

def seedPrepare (z : ShortcutInitWords.Output × Saved) : ShortcutControlWords.SeedInput × PruneSaved :=
  ((ShortcutInitWords.n z.1.1,ShortcutInitWords.count z.1.1,ShortcutInitWords.pairBudget z.1.1,z.2.2.2.1,z.1.2),z.2.1,z.2.2.1,z.2.2.2.2)

def seedResult (z : ShortcutInitWords.Output × Saved) : ShortcutControlWords.State × PruneSaved :=
  (ShortcutControlWords.seed (seedPrepare z).1,(seedPrepare z).2)

def seedPlan : Algorithm seedResult :=
  (((⟨ShortcutControlWords.seedPlan.kernel,ShortcutControlWords.seedWork,ShortcutControlWords.seed_solves⟩ : Algorithm ShortcutControlWords.seed).first PruneSaved).prepare seedPrepare)

def controlPlan : Algorithm ShortcutControlWords.result :=
  ⟨ShortcutControlWords.controllerFull,ShortcutControlWords.fullWork,ShortcutControlWords.full_solves⟩

def controlled (z : ShortcutControlWords.State × PruneSaved) : ShortcutControlWords.State × PruneSaved := (ShortcutControlWords.result z.1,z.2)

def prunePrepare (z : ShortcutControlWords.State × PruneSaved) : ShortcutPruneWords.Input × Counters :=
  let x := z.1
  ((ShortcutControlWords.vertices x,z.2.1,z.2.2.1,z.2.2.2,ShortcutControlWords.store x),
    ShortcutControlWords.flag x,ShortcutControlWords.pairs x,ShortcutStoreWords.used (ShortcutControlWords.store x),
    ShortcutControlWords.skipped x,ShortcutControlWords.pushes x,ShortcutControlWords.pops x,ShortcutControlWords.comparisons x)

def pruneFinish (z : ShortcutPruneWords.Output × Counters) : Output :=
  (ShortcutPruneWords.grid z.1.1,z.1.2.2.1,z.1.2.2.2,z.2)

def pruned (z : ShortcutControlWords.State × PruneSaved) : Output := pruneFinish (ShortcutPruneWords.output (prunePrepare z).1,(prunePrepare z).2)

def prunePlan : Algorithm pruned :=
  (((⟨ShortcutPruneWords.plan.kernel,ShortcutPruneWords.work,ShortcutPruneWords.solves⟩ : Algorithm ShortcutPruneWords.output).first Counters).prepare prunePrepare).map pruneFinish

def output (x : Input) : Output := pruned (controlled (seedResult (initialResult (dimensionsResult x))))

def plan : Algorithm output := (((dimensionsPlan.thenDo initialPlan).thenDo seedPlan).thenDo (controlPlan.first PruneSaved)).thenDo prunePlan

-- Sketch: The initialized store can insert at most one
-- record for each reverse candidate and keeps its arena
-- length on every path, including malformed signed data.
theorem init_size (x : ShortcutInitWords.Input) :
    ShortcutStoreWords.used (ShortcutInitWords.output x).2 ≤ ShortcutInitWords.count x ∧
      (ShortcutStoreWords.slots (ShortcutInitWords.output x).2).length = ShortcutInitWords.capacity x := by
  have h (j : Nat) :
      ShortcutStoreWords.used ((List.range j).foldl (ShortcutInitWords.step x) (ShortcutInitWords.seed x)) ≤ j ∧
      (ShortcutStoreWords.slots ((List.range j).foldl (ShortcutInitWords.step x) (ShortcutInitWords.seed x))).length = ShortcutInitWords.capacity x := by
    induction j with
    | zero => exact ⟨le_rfl,by simp [ShortcutInitWords.seed,ShortcutStoreWords.empty,ShortcutStoreWords.slots]⟩
    | succ j ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      unfold ShortcutInitWords.step
      dsimp only
      split
      · exact ⟨ih.1.trans (Nat.le_succ _),ih.2⟩
      · exact ⟨(ShortcutStoreWords.insert_used _ _).trans (Nat.succ_le_succ ih.1),(ShortcutStoreWords.insert_lengths _ _).1.trans ih.2⟩
  exact h _

/-- Public sparse allocation capacity, independent of any
flow values or reply path. -/
def capacity (x : Input) : Nat := ShortcutInitWords.capacity (initialPrepare (dimensionsResult x)).1

def work (x : Input) : Nat :=
  ShortcutControlWords.dimensionsWork (dimensionsInput x)+
  ShortcutInitWords.wordWork (initialPrepare (dimensionsResult x)).1+
  ShortcutControlWords.seedWork (seedPrepare (initialResult (dimensionsResult x))).1+
  ShortcutControlWords.fullWork (seedResult (initialResult (dimensionsResult x))).1+
  3*n x+3*capacity x+20

-- Sketch: Each of the first four regions has its explicit
-- public charge. The controller never grows the initial
-- slot arena, so greedy extraction costs at most one visit
-- per reserved handle.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  let a := dimensionsResult x
  let b := initialResult a
  let c := seedResult b
  let d := controlled c
  have hinit := init_size (initialPrepare a).1
  have hs : ShortcutStoreWords.used (ShortcutControlWords.store c.1) ≤ (ShortcutStoreWords.slots (ShortcutControlWords.store c.1)).length := by
    change ShortcutStoreWords.used b.1.2 ≤ (ShortcutStoreWords.slots b.1.2).length
    change _ ≤ (ShortcutStoreWords.slots (ShortcutInitWords.output (initialPrepare a).1).2).length
    rw [hinit.2]
    exact hinit.1.trans (by unfold ShortcutInitWords.capacity; omega)
  obtain ⟨hv,hl,hu⟩ := ShortcutControlWords.result_shape c.1 hs
  have hvertices : ShortcutPruneWords.vertices (prunePrepare d).1 = n x := hv
  have hlen : (ShortcutStoreWords.slots (ShortcutPruneWords.store (prunePrepare d).1)).length = capacity x := hl.trans hinit.2
  have hused : ShortcutStoreWords.used (ShortcutPruneWords.store (prunePrepare d).1) ≤ capacity x := hu.trans_eq hlen
  have hp : ShortcutPruneWords.work (prunePrepare d).1 ≤ 3*n x+3*capacity x+11 := by
    unfold ShortcutPruneWords.work
    rw [hvertices]
    omega
  change (1+ShortcutControlWords.dimensionsWork (dimensionsInput x))+(1+ShortcutInitWords.wordWork (initialPrepare a).1)+
    (1+ShortcutControlWords.seedWork (seedPrepare b).1)+ShortcutControlWords.fullWork c.1+(1+ShortcutPruneWords.work (prunePrepare d).1+1) ≤ _
  unfold work
  change _ ≤ ShortcutControlWords.dimensionsWork (dimensionsInput x)+ShortcutInitWords.wordWork (initialPrepare a).1+
    ShortcutControlWords.seedWork (seedPrepare b).1+ShortcutControlWords.fullWork c.1+3*n x+3*capacity x+20
  omega

end Engine.Library.ShortcutPipeline
