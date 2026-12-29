import BlockFlow.Impl.CMGGame.NaturalCapsWords
import MachineKit.Retain

/-! Repair uses a second degree scan on the compact local
graph. A selected edge lies inside the parent and crosses
the removed-set mask. Only its surviving endpoint keeps
its degree numerator. The previously prepared original
weights and their grid remain shared by the repair call. -/

namespace BlockFlow.Impl.Repair.NaturalOuterWords

open Engine MachineKit.Control
open CMGPrep.NaturalWeightsWords (Input)

abbrev Source := Input × List Nat
abbrev Saved := Nat × List Nat × List Nat × List Nat
abbrev Output := Source × List Nat

def selected (z : Source) (i : Nat) : Nat :=
  let uv := Coordinates.read (CMGPrep.NaturalWeightsWords.ends z.1) i
  if CMGPrep.NaturalWeightsWords.member z.1 uv.1 ∧ CMGPrep.NaturalWeightsWords.member z.1 uv.2 ∧
      Coordinates.read z.2 uv.1 ≠ Coordinates.read z.2 uv.2 then 1 else 0

def mask (z : Source) := (List.range (CMGPrep.NaturalWeightsWords.m z.1)).map (selected z)
def prepare (z : Source × List Nat) : NaturalDegreeWords.Input × Saved :=
  let x := z.1.1
  (CMGPrep.NaturalWeightsWords.degreeInput x z.2,
    CMGPrep.NaturalWeightsWords.D x,CMGPrep.NaturalWeightsWords.parent x,CMGPrep.NaturalWeightsWords.labels x,z.1.2)

def degreePlan : Algorithm (fun z : NaturalDegreeWords.Input × Saved => (NaturalDegreeWords.output z.1,z.2)) :=
  (⟨NaturalDegreeWords.plan.kernel,NaturalDegreeWords.work,NaturalDegreeWords.solves⟩ : Algorithm NaturalDegreeWords.output).first Saved

def restore (z : NaturalDegreeWords.Output × Saved) : Source × List Nat :=
  let x := z.1.1
  (((z.2.1,NaturalDegreeWords.n x,NaturalDegreeWords.m x,NaturalDegreeWords.ends x,NaturalDegreeWords.weights x,z.2.2.1,z.2.2.2.1),z.2.2.2.2),z.1.2)

def cell (z : Source × List Nat) (i : Nat) :=
  if CMGPrep.NaturalWeightsWords.member z.1.1 i ∧ Coordinates.read z.1.2 i=0 then Coordinates.read z.2 i else 0

def outer (z : Source × List Nat) := (List.range (CMGPrep.NaturalWeightsWords.n z.1.1)).map (cell z)
def output (z : Source) : Output :=
  (z,outer (z,(NaturalDegreeWords.output (CMGPrep.NaturalWeightsWords.degreeInput z.1 (mask z))).2))

def plan : Algorithm output :=
  (((((Algorithm.fillRows (fun z : Source => CMGPrep.NaturalWeightsWords.m z.1) selected).map prepare).thenDo degreePlan).map restore).thenDo
    (Algorithm.fillRows (fun z : Source × List Nat => CMGPrep.NaturalWeightsWords.n z.1.1) cell)).map (fun z => (z.1.1,z.2))

def work (z : Source) := 5*CMGPrep.NaturalWeightsWords.m z.1+4*CMGPrep.NaturalWeightsWords.n z.1+17

-- Sketch: One selected-mask fill, one two-endpoint degree
-- scan, and one survivor-mask fill with constant framing.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro z
  let n := CMGPrep.NaturalWeightsWords.n z.1
  let m := CMGPrep.NaturalWeightsWords.m z.1
  change (m+1+(2*m+3)+1)+(n+2*m+6)+1+(n+1+(2*n+3))+1≤_
  unfold work
  change _≤5*m+4*n+17
  omega

instance : Growth work := by unfold work CMGPrep.NaturalWeightsWords.m CMGPrep.NaturalWeightsWords.n; infer_instance
attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.infer _) (InvariantProgram.retain NaturalDegreeWords.code NaturalDegreeWords.tree Saved)) (.infer _)) (.infer _)) (.infer _)

set_option maxHeartbeats 10000000 in
-- Reuse the same actual compact endpoint scan.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Repair.NaturalOuterWords
