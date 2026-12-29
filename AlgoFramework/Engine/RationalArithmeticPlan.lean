import Engine.RationalArithmeticBounds

/-! Exact rational arithmetic plans. Each arithmetic operation prepares
its raw numerator/denominator and invokes the same canonical reduction.
The shared cost bound depends only on the incoming magnitudes. -/

namespace Engine.RationalWords

def addPlan : Algorithm add := reducePlan.prepare addRaw
def subPlan : Algorithm sub := reducePlan.prepare subRaw
def mulPlan : Algorithm mul := reducePlan.prepare mulRaw
def divPlan : Algorithm div := reducePlan.prepare divRaw
def absPlan : Algorithm abs := reducePlan.prepare absRaw
def lePlan : Algorithm le := Algorithm.act le

private theorem prepare_cost {f : BinInput → Words}
    (h : ∀ x : BinInput, SignedRatio.Fits (f x) (bits x.1 + bits x.2 + 1)) (x : BinInput) :
    (reducePlan.prepare f).cost x ≤ binaryWork x := by
  have hr := (reducePlan_cost (f x)).trans (reduceWork_le_bits (h x))
  change 1 + reducePlan.cost (f x) ≤ _
  unfold binaryWork
  omega

theorem addPlan_cost (x : BinInput) : addPlan.cost x ≤ binaryWork x :=
  prepare_cost (fun x => addRaw_fits (bits_fits x.1) (bits_fits x.2)) x

theorem subPlan_cost (x : BinInput) : subPlan.cost x ≤ binaryWork x :=
  prepare_cost (fun x => subRaw_fits (bits_fits x.1) (bits_fits x.2)) x

theorem mulPlan_cost (x : BinInput) : mulPlan.cost x ≤ binaryWork x :=
  prepare_cost (fun x => (mulRaw_fits (bits_fits x.1) (bits_fits x.2)).mono (by omega)) x

theorem divPlan_cost (x : BinInput) : divPlan.cost x ≤ binaryWork x :=
  prepare_cost (fun x => (divRaw_fits (bits_fits x.1) (bits_fits x.2)).mono (by omega)) x

theorem absPlan_cost (x : Words) : absPlan.cost x ≤ unaryWork x := by
  have hr := (reducePlan_cost (absRaw x)).trans (reduceWork_le_bits (absRaw_fits (bits_fits x)))
  change 1 + reducePlan.cost (absRaw x) ≤ _
  unfold unaryWork
  omega

end Engine.RationalWords
