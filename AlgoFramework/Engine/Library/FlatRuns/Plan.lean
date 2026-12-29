import Engine.Library.FlatRuns.Counts
import Engine.Library.Compression.Size
import Engine.Library.Compression.Canonical
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! Sort and coalesce integer keys into exact frequencies.
Sparse keys are compressed by stable radix passes, so the
histogram allocation is bounded by the actual number of supplied
records and does not depend on the key universe. -/

namespace Engine.Library.FlatRuns
open Engine Engine.Library
open MachineKit.Control

/-- Public key bound and actual primitive keys. -/
abbrev Input := ℕ × List ℕ

def len (x : Input) := x.2.length
def key (x : Input) (i : ℕ) := Coordinates.read x.2 i

def ranking (x : Input) := Compression.compress len Prod.fst key x

/-- Logical distinct key count and padded sorted dictionary,
retained together with the frequency table. -/
def frequencies (t : Compression.Table) : Radix.Cursor × List ℕ :=
  (t.1, counts (t.1.1,t.2))

/-- Read one distinct key and its exact occurrence count. -/
def resultEntry (x : Radix.Cursor × List ℕ) (i : ℕ) : ℕ × ℕ :=
  (Coordinates.read x.1.2 i,Coordinates.read x.2 i)

/-- The final output contains just the distinct entries, in
their sorted order, with each input multiplicity. -/
def output (x : Input) : List (ℕ × ℕ) :=
  let z := frequencies (ranking x)
  (List.range z.1.1).map (resultEntry z)

/-- Keep the retained dictionary during the one histogram pass. -/
def frequencyPlan : Algorithm frequencies :=
  ((countsPlan.first Radix.Cursor).prepare
    (fun t : Compression.Table => ((t.1.1,t.2),t.1))).map Prod.swap

/-- Sparse ranking, one histogram and one distinct-entry fill. -/
def plan : Algorithm output :=
  (((Compression.plan len Prod.fst key).map Prod.snd).thenDo frequencyPlan).thenDo
    (Algorithm.tabulateAction (fun x : Radix.Cursor × List ℕ => x.1.1) resultEntry)

-- Sketch: Each pass after the radix ranking uses at most the
-- supplied number of keys, even on an invalid public key bound.
theorem plan_cost_le (x : Input) :
    plan.cost x ≤ Compression.work len Prod.fst x + 5*len x+12 := by
  let t := ranking x
  obtain ⟨hr,hkeys,hranks⟩ := Compression.compress_size len Prod.fst key x
  change t.1.1 ≤ len x at hr
  change t.2.length=len x at hranks
  change (Compression.plan len Prod.fst key).cost x + 1 +
    (1+countsPlan.cost (t.1.1,t.2)+1)+
    ((t.1.1+1)+(2*t.1.1+3)+1) ≤ _
  rw [Compression.plan_cost,countsPlan_cost,hranks]
  omega

/-- A public bound on the logical output size for arbitrary reply
records, including an invalid maximum-key declaration. -/
-- Sketch: The distinct-key cursor advances at most once per key.
theorem output_length_le (x : Input) : (output x).length≤x.2.length := by
  simp only [output,List.length_map,List.length_range,frequencies]
  exact (Compression.compress_size len Prod.fst key x).1

def work (x : Input) := Compression.work len Prod.fst x+5*len x+12

-- Sketch: Use the exact source composition and its public cost.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost_le

instance : Growth work := by unfold work Compression.work Radix.work Radix.bits len; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
build_word compiled from solves

end Engine.Library.FlatRuns
