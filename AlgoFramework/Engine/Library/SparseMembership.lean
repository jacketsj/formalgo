import Engine.Library.FlatRuns.Correct
import Engine.Library.Compression.Size

/-! Sparse membership queries with arbitrary repeated keys. Compress
member and query labels together, count only the member ranks, then
answer queries in their original order. The rank table is sized by
the number of records, not by the largest key. -/

namespace Engine.Library.SparseMembership
open Engine Engine.Library MachineKit.Control

abbrev Input := Nat × List Nat × List Nat

def len (x : Input) : Nat := x.2.1.length+x.2.2.length

def key (x : Input) (i : Nat) : Nat :=
  if i < x.2.1.length then Coordinates.read x.2.1 i
  else Coordinates.read x.2.2 (i-x.2.1.length)

def ranking (x : Input) := Compression.compress len Prod.fst key x
abbrev Ranked := Input × Compression.Table

def memberRanks (z : Ranked) : List Nat :=
  (List.range z.1.2.1.length).map (Coordinates.read z.2.2)

def memberPlan : Algorithm (fun z : Ranked => (z,memberRanks z)) :=
  Algorithm.fillRows (fun z : Ranked => z.1.2.1.length) (fun z i => Coordinates.read z.2.2 i)

def counts (z : Ranked) : List Nat :=
  FlatRuns.counts (z.2.1.1,memberRanks z)

/-- Query flags are read by the same dense rank as the counted members. -/
def flag (z : Ranked × List Nat) (i : Nat) : Nat :=
  if Coordinates.read z.2 (Coordinates.read z.1.2.2 (z.1.1.2.1.length+i)) = 0 then 0 else 1

def output (x : Input) : List Nat :=
  let z := (x,ranking x)
  (List.range x.2.2.length).map (flag (z,counts z))

def frequencyPlan : Algorithm (fun z : Ranked => (z,counts z)) :=
  memberPlan.thenDo (((FlatRuns.countsPlan.first Ranked).prepare
    (fun z : Ranked × List Nat => ((z.1.2.1.1,z.2),z.1))).map Prod.swap)

def plan : Algorithm output :=
  ((Compression.plan len Prod.fst key).thenDo frequencyPlan).thenDo
    (Algorithm.tabulateAction (fun z : Ranked × List Nat => z.1.1.2.2.length) flag)

def work (x : Input) : Nat := Compression.work len Prod.fst x + 6*len x+16

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have hs := (Compression.compress_size len Prod.fst key x).1
  let z := (x,ranking x)
  change (ranking x).1.1 ≤ len x at hs
  change (Compression.plan len Prod.fst key).cost x+
    ((x.2.1.length+1+(2*x.2.1.length+3))+
      (1+FlatRuns.countsPlan.cost ((ranking x).1.1,memberRanks z)+1))+
    (x.2.2.length+1+(2*x.2.2.length+3)+1) ≤ _
  rw [Compression.plan_cost,FlatRuns.countsPlan_cost]
  have hm : (memberRanks z).length = x.2.1.length := by simp [memberRanks,z]
  rw [hm]
  have hs' : (ranking x).1.1 ≤ x.2.1.length+x.2.2.length := hs
  unfold work len
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work :=
  plan.correct.bound plan_cost

instance : Growth work := by unfold work Compression.work Radix.work Radix.bits len; infer_instance

set_option maxHeartbeats 4000000 in
-- The checked sort and the subsequent two rank scans are compiled together.
set_option maxRecDepth 8192 in
build_word compiled from solves

end Engine.Library.SparseMembership
