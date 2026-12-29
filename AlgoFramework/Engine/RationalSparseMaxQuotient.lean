import Engine.RationalSegmentSumsWord
import Engine.RationalMaxQuotientWord

/-!
# A maximum quotient of two sparse reductions

Each input has its own payload and offsets. Read both sets of
segments exactly once and retain the source arrays for the caller.
Use the count of the first table for the final aligned division.
-/

namespace Engine.RationalWords.SparseMaxQuotient

abbrev Sources := SegmentSums.Env × SegmentSums.Env
abbrev Input := Sources × Words
abbrev Both := SegmentSums.Input × SegmentSums.Input
abbrev Output := ScatterFold.Acc × Sources

def both (x : Sources) : Both := (SegmentSums.build x.1,SegmentSums.build x.2)

def bothPlan : Algorithm both :=
  (SegmentSums.plan.first SegmentSums.Env).thenDo
    (SegmentSums.plan.second SegmentSums.Input)

def arrange (z : Both × Words) : MaxQuotient.Input × Sources :=
  ((z.1.1.1.1,z.2,z.1.1.1.2.2.1,z.1.1.2,z.1.2.2),z.1.1.1,z.1.2.1)

def output (x : Input) : Output :=
  let z := arrange (both x.1,x.2)
  (MaxQuotient.output z.1,z.2)

def plan : Algorithm output :=
  (bothPlan.first Words).thenDo ((MaxQuotient.plan.first Sources).prepare arrange)

def work (x : Input) :=
  SegmentSums.work x.1.1 + SegmentSums.work x.1.2 +
    (1 + MaxQuotient.work (x.1.1.1,x.2,x.1.1.2.2.1,[],[]))

theorem plan_cost (x : Input) : plan.cost x = work x := by
  change SegmentSums.work x.1.1 + SegmentSums.work x.1.2 +
    (1 + MaxQuotient.plan.cost (arrange (both x.1,x.2)).1) = _
  rw [MaxQuotient.plan_cost]
  rfl

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound fun x => (plan_cost x).le

theorem retained (x : Input) : (output x).2 = x.1 := rfl

end Engine.RationalWords.SparseMaxQuotient
