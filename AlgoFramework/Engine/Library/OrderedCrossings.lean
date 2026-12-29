import Engine.Library.OrderedIncidence
import Engine.Library.SparseCrossingsWord
import MachineKit.Retain
import MachineKit.MobileGrowth

/-! Ordered sparse cut boundaries for arbitrary directed graphs.
Build the directed tagged incidence once, expand only the supplied
cut memberships, and use the shared sparse membership join to
drop incidences whose opposite endpoint lies inside the cut.
The resulting edge IDs retain outgoing-then-incoming order. -/
namespace Engine.Library.OrderedCrossings

open Engine Engine.Library MachineKit.Control

abbrev Input := OrderedIncidence.Input × SparseCrossings.CSR
abbrev Output := SparseCrossings.Output

def prepare (x : Input) : SparseCrossings.Input :=
  (x.1.1+1,x.1.2.1+1,x.2,OrderedIncidence.output x.1)
def preparePlan : Algorithm prepare :=
  ((OrderedIncidence.plan.first (Nat × Nat × SparseCrossings.CSR)).prepare
    (fun x : Input => (x.1,x.1.1+1,x.1.2.1+1,x.2))).map
      (fun z => (z.2.1,z.2.2.1,z.2.2.2,z.1))
def prepareWork (x : Input) := OrderedIncidence.work x.1+2
theorem prepares : preparePlan.kernel.Solves (fun x y => y=prepare x) prepareWork :=
  preparePlan.correct.bound (fun x => by
    change 1+OrderedIncidence.plan.cost x.1+1 ≤ _
    have := OrderedIncidence.plan_cost x.1
    unfold prepareWork
    omega)

noncomputable def prepareTree : InvariantProgram preparePlan.kernel :=
  .thenDo (.thenDo (.infer _) (.retain OrderedIncidence.code OrderedIncidence.tree
    (Nat × Nat × SparseCrossings.CSR))) (.infer _)
noncomputable def prepareCode := compile_invariant_region(prepareTree)

def output (x : Input) : Output := SparseCrossings.output (prepare x)
def plan : Algorithm output := preparePlan.thenDo SparseCrossings.plan
def work (x : Input) := prepareWork x+SparseCrossings.work (prepare x)

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  have h1 := OrderedIncidence.plan_cost x.1
  have h2 := SparseCrossings.plan_cost (prepare x)
  change 1+OrderedIncidence.plan.cost x.1+1+SparseCrossings.plan.cost (prepare x) ≤ _
  unfold work prepareWork
  omega

instance : Growth prepareWork := by
  letI : Growth (fun x : Input => OrderedIncidence.work x.1) :=
    Growth.fst (B := SparseCrossings.CSR) OrderedIncidence.work
  unfold prepareWork
  infer_instance
instance : Growth work := by
  letI := prepareCode.nextGrowth prepares SparseCrossings.work
  unfold work
  infer_instance

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.cached prepareCode prepareTree) SparseCrossings.cachedTree
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end Engine.Library.OrderedCrossings
