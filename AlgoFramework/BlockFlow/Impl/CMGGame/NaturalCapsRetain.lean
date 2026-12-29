import BlockFlow.Impl.CMGGame.NaturalCapsWords
import Engine.RationalScaleBatchWord

/-! Retain the local graph and masks while materializing
canonical auxiliary capacity words on their product grid. -/

namespace BlockFlow.Impl.CMGGame.NaturalCapsWords

open Engine Engine.RationalWords MachineKit.Control

def keep (x : Input) := (x,output x)
def keepPlan : Algorithm keep := (Algorithm.fillRows count cell).map (fun z => (z.1,grid z.1,z.2))

theorem keep_solves : keepPlan.kernel.Solves (fun x y => y=keep x) work := by
  apply keepPlan.correct.bound
  intro x
  change count x+1+(2*count x+3)+1≤_
  unfold work; omega

def capWords (x : Output) : List Words := ScaleBatch.values (x.2,(1,x.1))
def capPlan : Algorithm capWords := ScaleBatch.plan.prepare (fun x : Output => (x.2,1,x.1))

def capWork (x : Output) := ScaleBatch.work (x.2,(1,x.1))+1

theorem cap_solves : capPlan.kernel.Solves (fun x y => y=capWords x) capWork := by
  apply capPlan.correct.bound
  intro x
  change 1+ScaleBatch.plan.cost (x.2,1,x.1)≤_
  have h := ScaleBatch.cost_le (x.2,1,x.1)
  unfold capWork; omega

noncomputable def keepTree : InvariantProgram keepPlan.kernel := .infer _
noncomputable def capTree : InvariantProgram capPlan.kernel := .infer _

noncomputable def keepCode := compile_invariant_region(keepTree)

set_option maxHeartbeats 20000000 in
-- One checked canonical fraction reduction per auxiliary edge.
noncomputable def capCode := compile_invariant_region(capTree)

end BlockFlow.Impl.CMGGame.NaturalCapsWords
