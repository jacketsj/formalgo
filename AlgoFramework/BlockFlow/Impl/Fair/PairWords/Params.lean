import Engine.RationalGuardWord
import MachineKit.Retain

/-! Fixed physical parameter calculation at a fair-pair call.
The shared denominator is constructed from the natural count and
canonical q; both divisions and the multiplication execute the
guarded rational service. -/
namespace BlockFlow.Impl.Fair.PairWords.Params
open Engine Engine.RationalWords MachineKit.Control

/-- Arithmetic cap, epsilon, quality parameter, outer count. -/
abbrev Input := Nat × Words × Words × Nat
abbrev Output := Words × Words
abbrev Theta := Input × Words
abbrev Denom := Theta × Words

def natWord (v : Nat) : Words := ((v,0),1)
def thetaQuery (x : Input) : Guard.Input := (x.1,4,x.2.1,natWord 4)
def theta (x : Input) : Theta := (x,(Guard.run (thetaQuery x)).2.1)
def denomQuery (z : Theta) : Guard.Input :=
  (z.1.1,3,natWord (24*z.1.2.2.2),z.1.2.2.1)
def denom (z : Theta) : Denom := (z,(Guard.run (denomQuery z)).2.1)
def etaQuery (z : Denom) : Guard.Input := (z.1.1.1,4,z.1.1.2.1,z.2)
def finish (z : Denom) : Output := (z.1.2,(Guard.run (etaQuery z)).2.1)
def output (x : Input) : Output := finish (denom (theta x))

def thetaPlan : Algorithm theta :=
  ((Guard.plan.first Input).prepare (fun x => (thetaQuery x,x))).map (fun z => (z.2,z.1.2.1))
def denomPlan : Algorithm denom :=
  ((Guard.plan.first Theta).prepare (fun z => (denomQuery z,z))).map (fun z => (z.2,z.1.2.1))
def finishPlan : Algorithm finish :=
  ((Guard.plan.first Words).prepare (fun z => (etaQuery z,z.1.2))).map (fun z => (z.2,z.1.2.1))
def plan : Algorithm output := (thetaPlan.thenDo denomPlan).thenDo finishPlan

def work (x : Input) : Nat := 3*Guard.work (x.1,0,zero,zero)+6
theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h₁ := Guard.plan_cost (thetaQuery x)
  have h₂ := Guard.plan_cost (denomQuery (theta x))
  have h₃ := Guard.plan_cost (etaQuery (denom (theta x)))
  change Guard.plan.cost (thetaQuery x) ≤ Guard.work (x.1,0,zero,zero) at h₁
  change Guard.plan.cost (denomQuery (theta x)) ≤ Guard.work (x.1,0,zero,zero) at h₂
  change Guard.plan.cost (etaQuery (denom (theta x))) ≤ Guard.work (x.1,0,zero,zero) at h₃
  change 1+Guard.plan.cost (thetaQuery x)+1+(1+Guard.plan.cost (denomQuery (theta x))+1)+
    (1+Guard.plan.cost (etaQuery (denom (theta x)))+1) ≤ _
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost
instance : Growth work := by unfold work Guard.work Guard.cap; infer_instance

noncomputable def thetaTree : InvariantProgram thetaPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain Guard.code Guard.tree Input)) (.infer _)
noncomputable def denomTree : InvariantProgram denomPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain Guard.code Guard.tree Theta)) (.infer _)
noncomputable def finishTree : InvariantProgram finishPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain Guard.code Guard.tree Words)) (.infer _)
noncomputable def tree : InvariantProgram plan.kernel := .thenDo (.thenDo thetaTree denomTree) finishTree
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.PairWords.Params
