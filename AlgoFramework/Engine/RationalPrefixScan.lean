import Engine.RationalGridLift
import Engine.RationalRankSort
import Engine.PlanAllocation

/-!
# Scan a stable order for the first negative prefix at a key boundary

The integer error column has one shared scale. The scan stops
changing the selected prefix once a boundary has fired, while the
physical loop continues through the remaining records.
-/

namespace Engine.RationalWords.PrefixScan

open Engine.FixedGrid

abbrev Input := (Rank.Sort.Table × List Nat) × List Parts
abbrev Item := Nat × Nat × Parts
abbrev State := Nat × Parts × List Nat

def size (x : Input) := x.1.2.length

def entry (x : Input) (i : Nat) : Item :=
  let j := x.1.2.getD i 0
  let k := x.1.2.getD (i+1) 0
  let gap := if i+1 < size x then
      (if Rank.Sort.value x.1.1 k ≤ Rank.Sort.value x.1.1 j then 0 else 1)
    else 1
  (j,gap,x.2.getD j (0,0))

def items (x : Input) := (List.range (size x)).map (entry x)

def step (s : State) (u : Item) : State :=
  let q := FixedGrid.add s.2.1 u.2.2
  let hit := if q.1 < q.2 then u.2.1 else 0
  let mark := if s.1 = 0 then 1 else s.2.2.getD u.1 0
  (max s.1 hit, q, s.2.2.set u.1 mark)

def start (n : Nat) : State := (0,(0,0),List.replicate n 0)

def output (x : Input) := (items x).foldl step (start (size x))

def packed := Algorithm.fillRows size entry

def seed := Algorithm.appendRowsNat (fun x : Input × List Item => size x.1) (fun _ => 0)

def plan : Algorithm output :=
  ((packed.thenDo seed).map (fun z => (z.1.2,0,(0,0),z.2))).thenDo (Algorithm.foldFrom step)

def work (x : Input) := 5 * size x + 8

-- Sketch: Count the fill, the initial flags, and the full traversal.
theorem plan_cost (x : Input) : plan.cost x = work x := by
  change (size x + 1 + (2 * size x + 3) + (size x + 1) + 1) +
    ((items x).length + 1 + 1) = _
  rw [items,List.length_map,List.length_range,work]
  omega

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound fun x => (plan_cost x).le

end Engine.RationalWords.PrefixScan
