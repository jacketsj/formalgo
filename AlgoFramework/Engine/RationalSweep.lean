import Engine.RationalRankSortWord
import Engine.RationalPrefixScanWord

/-!
# Full sparse prefix sweep on word arrays

Sort vertex positions while retaining the key table, lift each
signed error to a shared grid, and scan the ordered groups. The
program takes both magnitude parameters with its input arrays.
-/

namespace Engine.RationalWords.Sweep

open Engine.Library

abbrev Sorted := Rank.Sort.Table × List Nat
abbrev Input := Rank.Sort.Input × GridLift.Input

def sorted (x : Rank.Sort.Input) : Sorted :=
  (Rank.Sort.table x, Rank.Sort.output x)

def output (x : Input) := PrefixScan.output (sorted x.1, GridLift.column x.2)

def arrange : Algorithm sorted :=
  Rank.Sort.tablePlan.thenDo (Radix.plan Rank.Sort.len Rank.Sort.bound Rank.Sort.value)

def plan : Algorithm output :=
  ((arrange.first GridLift.Input).thenDo
    ((GridLift.plan.first Sorted).prepare Prod.swap)).thenDo (PrefixScan.plan.prepare Prod.swap)

def work (x : Input) :=
  Rank.Sort.work x.1 + GridLift.work x.2 + 5 * x.1.1.length + 9

-- Sketch: The stable order is a permutation even on malformed
-- data. The entire prefix scan is bounded by the input key count.
theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have ho : (Rank.Sort.output x.1).length = x.1.1.length := by
    rw [Rank.Sort.output, (Radix.order_perm _ _ _ _).length_eq,List.length_range]
    simp [Rank.Sort.len,Rank.Sort.table]
  have h := Rank.Sort.plan_cost x.1
  change arrange.cost x.1 + 1 ≤ _ at h
  have hl := GridLift.plan_cost x.2
  change arrange.cost x.1 + (1 + GridLift.plan.cost x.2) +
    (1 + PrefixScan.plan.cost (sorted x.1,GridLift.column x.2)) ≤ _
  rw [PrefixScan.plan_cost]
  simp only [PrefixScan.work, PrefixScan.size, sorted, ho,work]
  omega

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound plan_cost

end Engine.RationalWords.Sweep
