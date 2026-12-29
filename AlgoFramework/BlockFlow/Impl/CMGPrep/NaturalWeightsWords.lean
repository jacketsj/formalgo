import Engine.NaturalDegreeWords
import MachineKit.Retain

/-! # Physical common-grid cut-matching weights

On a compact parent, the original weight denominator is
shared by all capacities and degrees. The structural edge
mask detects a top-label or parent-membership crossing.
The padded numerator is the maximum of the actual degree
and the denominator (representing one). Both degree and
parent-volume scans are sparse, with no opaque arithmetic
or additional common-grid conversion. -/

namespace BlockFlow.Impl.CMGPrep.NaturalWeightsWords

open Engine MachineKit.Control

/-- Grid, local n/m, endpoints, capacity numerators,
parent bits and top labels. -/
abbrev Input := Nat × Nat × Nat × List (Nat × Nat) × List Nat × List Nat × List Nat
abbrev Weights := List Nat × List Nat × Nat
abbrev Output := Input × Weights
abbrev Shared := Nat × List Nat × List Nat

def D (x : Input) := x.1
def n (x : Input) := x.2.1
def m (x : Input) := x.2.2.1
def ends (x : Input) := x.2.2.2.1
def cap (x : Input) := x.2.2.2.2.1
def parent (x : Input) := x.2.2.2.2.2.1
def labels (x : Input) := x.2.2.2.2.2.2

def member (x : Input) (i : Nat) : Prop := Coordinates.read (parent x) i ≠ 0
instance (x : Input) (i : Nat) : Decidable (member x i) := inferInstanceAs (Decidable (_ ≠ _))

def selected (x : Input) (i : Nat) : Nat :=
  let uv := Coordinates.read (ends x) i
  if Coordinates.read (labels x) uv.1 ≠ Coordinates.read (labels x) uv.2 ∨
      Coordinates.read (parent x) uv.1 ≠ Coordinates.read (parent x) uv.2 then 1 else 0

def mask (x : Input) := (List.range (m x)).map (selected x)
def degreeInput (x : Input) (ms : List Nat) : NaturalDegreeWords.Input := (n x,m x,ends x,cap x,ms)
def shared (x : Input) : Shared := (D x,parent x,labels x)

def selectPlan := (Algorithm.fillRows m selected).map (fun z => (degreeInput z.1 z.2,shared z.1))

def degreePlan : Algorithm (fun z : NaturalDegreeWords.Input × Shared => (NaturalDegreeWords.output z.1,z.2)) :=
  (⟨NaturalDegreeWords.plan.kernel,NaturalDegreeWords.work,NaturalDegreeWords.solves⟩ : Algorithm NaturalDegreeWords.output).first Shared

def restore (z : NaturalDegreeWords.Output × Shared) : Input :=
  (z.2.1,NaturalDegreeWords.n z.1.1,NaturalDegreeWords.m z.1.1,NaturalDegreeWords.ends z.1.1,NaturalDegreeWords.weights z.1.1,z.2.2.1,z.2.2.2)

def actualAt (z : Input × List Nat) (i : Nat) := if member z.1 i then Coordinates.read z.2 i else 0
def actual (z : Input × List Nat) := (List.range (n z.1)).map (actualAt z)
def paddedAt (z : Input × List Nat) (i : Nat) := max (D z.1) (Coordinates.read z.2 i)
def padded (z : Input × List Nat) := (List.range (n z.1)).map (paddedAt z)

def frame (x : Input) := (x,(NaturalDegreeWords.output (degreeInput x (mask x))).2)

def prepare (z : Input × List Nat) : Weights := (actual z,padded (z.1,actual z),(actual z).sum)

abbrev WeightFrame := Input × List Nat × List Nat

def totalStep (z : WeightFrame) (a i : Nat) := a+Coordinates.read z.2.1 i

def sumPlan : Algorithm (fun z : WeightFrame => (z,(List.range (n z.1)).foldl (totalStep z) 0)) :=
  (Algorithm.rangeFoldKeeping totalStep).prepare (fun z => (n z.1,z,0))

def tablesPlan : Algorithm (fun z : Input × List Nat => (z.1,actual z,padded (z.1,actual z))) :=
  ((((Algorithm.fillRows (fun z : Input × List Nat => n z.1) actualAt).map
    (fun z => (z.1.1,z.2))).thenDo (Algorithm.fillRows (fun z : Input × List Nat => n z.1) paddedAt)).map
    (fun z => (z.1.1,z.1.2,z.2)))

-- Sketch: Summing its indexed actual table is the same
-- as summing the exact list in vertex order.
theorem total_eq (x : Input) (as ps : List Nat) (h : as.length=n x) :
    (List.range (n x)).foldl (totalStep (x,as,ps)) 0=as.sum := by
  rw [← h]
  have hread : (List.range as.length).map (Coordinates.read as) = as := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp [Coordinates.read,hj]
  unfold totalStep
  rw [← List.foldl_map,hread,List.sum_eq_foldl]

def finishPlan : Algorithm (fun z : Input × List Nat => (z.1,prepare z)) :=
  ((tablesPlan.thenDo sumPlan).map (fun z => (z.1.1,z.1.2.1,z.1.2.2,z.2))).congr
    (by intro z; unfold prepare; rw [total_eq _ _ _ (by simp [actual])])

def output (x : Input) : Output := (x,prepare (frame x))

def plan : Algorithm output :=
  (((selectPlan.thenDo degreePlan).map (fun z => (restore z,z.1.2))).thenDo finishPlan).congr (by intro x; rfl)

def work (x : Input) := 6*m x+10*n x+30

-- Sketch: Three sparse table fills and the indexed volume
-- scan pay their explicit charges, together with the shared
-- degree traversal and scalar frame changes.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  change (m x+1+(2*m x+3)+1)+(n x+2*m x+6)+1+
    ((n x+1+(2*n x+3)+1)+(n x+1+(2*n x+3))+1+(1+(2*n x+3+1))+1)≤_
  unfold work
  omega

instance : Growth work := by unfold work n m; infer_instance
attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.infer _) (InvariantProgram.retain NaturalDegreeWords.code NaturalDegreeWords.tree Shared)) (.infer _)) (.infer _)

set_option maxHeartbeats 16000000 in
-- Compose the local degree controller with actual/padded and volume scans.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.CMGPrep.NaturalWeightsWords
