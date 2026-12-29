import Engine.Library.FlatRuns.CSRCorrect
import Engine.Library.FlatRuns.CSRSorted
import MachineKit.QuoteInvariantProgram

/-! Stable indexed sorting into sparse rows. Sort the compound natural
key (row, order within row, original occurrence index). The final
index makes every occurrence distinct, so the checked sparse
dictionary's coalescing preserves all records. The result contains
the original indices in their stable row order. -/

namespace Engine.Library.IndexedSortCSR
open Engine Engine.Library MachineKit.Control

/-- Row count, secondary-order radix, and one row/order key pair per record. -/
abbrev Input := Nat × Nat × List (Nat × Nat)
abbrev Output := List Nat × List Nat

def len (x : Input) : Nat := x.2.2.length
def base (x : Input) : Nat := len x+1
def bound (x : Input) : Nat := x.1*x.2.1*base x

def key (x : Input) (i : Nat) : Nat :=
  let a := Coordinates.read x.2.2 i
  (a.1*x.2.1+a.2)*base x+i

def keys (x : Input) : List Nat := (List.range (len x)).map (key x)

def rankInput (x : Input) : FlatRuns.Input := (bound x,keys x)

def ranked (x : Input) : (Nat × Nat × Nat) × List (Nat × Nat) :=
  ((x.1,x.2.1,base x),FlatRuns.output (rankInput x))

def rankPlan : Algorithm ranked :=
  ((Algorithm.fillRows len key).thenDo
    ((FlatRuns.plan.first (Nat × Nat × Nat)).prepare (fun z : Input × List Nat =>
      ((bound z.1,z.2),z.1.1,z.1.2.1,base z.1)))).map Prod.swap

abbrev Ranked := (Nat × Nat × Nat) × List (Nat × Nat)

def rekey (z : Ranked) (i : Nat) : Nat :=
  let k := (Coordinates.read z.2 i).1
  k/(z.1.2.1*z.1.2.2)*z.1.2.2+k%z.1.2.2

def rekeys (z : Ranked) : List Nat := (List.range z.2.length).map (rekey z)

def csrInput (z : Ranked) : FlatRuns.CSR.Input := (z.1.2.2,z.1.1,rekeys z)

def csrPlan : Algorithm (fun z : Ranked => FlatRuns.CSR.output (csrInput z)) :=
  ((Algorithm.fillRows (fun z : Ranked => z.2.length) rekey).map
    (fun z => (z.1.1.2.2,z.1.1.1,z.2))).thenDo FlatRuns.CSR.plan

def output (x : Input) : Output := FlatRuns.CSR.output (csrInput (ranked x))
def plan : Algorithm output := rankPlan.thenDo csrPlan

def work (x : Input) : Nat := FlatRuns.work (rankInput x)+13*len x+2*x.1+30

set_option maxHeartbeats 2000000 in
-- Unfold the retained radix composition to add the actual stage charges.
theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  let z := ranked x
  have h : FlatRuns.plan.cost (rankInput x) ≤ FlatRuns.work (rankInput x) := FlatRuns.plan_cost_le (rankInput x)
  have hl : z.2.length≤len x := by
    simpa [z,ranked,rankInput,keys,FlatRuns.len] using FlatRuns.output_length_le (rankInput x)
  have hc := FlatRuns.CSR.plan_cost_le (csrInput z)
  have hlen : (csrInput z).2.2.length=z.2.length := by simp [csrInput,rekeys]
  change ((len x+1+(2*len x+3))+(1+FlatRuns.plan.cost (rankInput x))+1)+
    ((z.2.length+1+(2*z.2.length+3)+1)+FlatRuns.CSR.plan.cost (csrInput z)) ≤ _
  have hr : (csrInput z).2.1=x.1 := rfl
  change FlatRuns.CSR.plan.cost (csrInput z) ≤ 7*(csrInput z).2.2.length+2*(csrInput z).2.1+18 at hc
  rw [hlen,hr] at hc
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

set_option synthInstance.maxHeartbeats 1000000 in
-- Infer polynomial growth from the compound key and actual record length.
instance : Growth work := by
  unfold work FlatRuns.work Compression.work Radix.work Radix.bits FlatRuns.len rankInput
    bound base keys len
  dsimp only
  simp only [List.length_map,List.length_range]
  infer_instance

noncomputable def tree : InvariantProgram plan.kernel := .infer _

set_option maxHeartbeats 5000000 in
-- Compile the compound-key fill, sparse sort and final CSR projection.
set_option maxRecDepth 8192 in
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end Engine.Library.IndexedSortCSR
