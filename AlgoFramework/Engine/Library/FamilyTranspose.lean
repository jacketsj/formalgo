import Engine.Library.FlatRuns.ExpandKeep
import Engine.Library.FlatRuns.ExpandCorrect
import Engine.Library.FlatRuns.CSRCorrect
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch
import MachineKit.QuoteInvariantProgram

/-! # Stable sparse family transpose with duplicate suppression

Expand the represented source CSR rows once into labeled cells.
Swap cut and vertex labels in each integer key. The shared
FlatRuns dictionary groups exactly the encountered swapped
keys, coalescing repeated memberships, and its CSR decoder
forms the inverse rows. The original family is retained.
-/

namespace Engine.Library.FamilyTranspose

open Engine Engine.Library MachineKit.Control

abbrev Table := List Nat × List Nat
abbrev Input := Nat × Nat × Table
abbrev Expanded := Input × List Nat
abbrev Transposed := Input × Table

def vertexCount (x : Input) : Nat := x.1
def cutCount (x : Input) : Nat := x.2.1
def table (x : Input) : Table := x.2.2
def base (x : Input) : Nat := vertexCount x+1
def radix (x : Input) : Nat := cutCount x+1
def queries (x : Input) : List (Nat × Nat) :=
  (List.range (cutCount x)).map (fun i => (i,i))

def expandInput (x : Input) : FlatRuns.Expand.Input := (base x,table x,queries x)
def expanded (x : Input) : Expanded := (x,FlatRuns.Expand.output (expandInput x))

def queryPlan : Algorithm (fun x : Input => (x,queries x)) :=
  Algorithm.fillRows cutCount (fun _ i => (i,i))

def expandPrepare (z : Input × List (Nat × Nat)) : FlatRuns.Expand.Input × (Nat × Nat) :=
  ((base z.1,table z.1,z.2),vertexCount z.1,cutCount z.1)

def expandFinish (z : (FlatRuns.Expand.Input × List Nat) × (Nat × Nat)) : Expanded :=
  ((z.2.1,z.2.2,z.1.1.2.1),z.1.2)

def expandPlan : Algorithm expanded :=
  ((queryPlan.thenDo ((FlatRuns.Expand.keepPlan.first (Nat × Nat)).prepare expandPrepare)).map
    expandFinish)

def swap (x : Input) (z : Nat) : Nat := (z%base x)*radix x+z/base x

def swapped (z : Expanded) : Expanded := (z.1,z.2.map (swap z.1))

def swapPlan : Algorithm swapped :=
  let a := Algorithm.mapCaptured (fun (t : Nat × Nat) (z : Nat) => (z%t.1)*t.2+z/t.1)
    (Algorithm.act (fun z : (Nat × Nat) × Nat => (z.2%z.1.1)*z.1.2+z.2/z.1.1))
  ((a.first Input).prepare (fun z : Expanded => ((z.2,base z.1,radix z.1),z.1))).map Prod.swap

def keyBound (x : Input) : Nat := vertexCount x*radix x+cutCount x

def runsInput (z : Expanded) : FlatRuns.Input := (keyBound z.1,z.2)
def unique (z : Expanded) : Expanded :=
  (z.1,(FlatRuns.output (runsInput z)).map Prod.fst)

def uniquePlan : Algorithm unique :=
  ((((FlatRuns.plan.first Input).prepare (fun z : Expanded => (runsInput z,z.1))).thenDo
    ((Algorithm.mapItems Prod.fst (Algorithm.act (fun z : Nat × Nat => z.1))).first Input)).map
    Prod.swap)

def csrInput (z : Expanded) : FlatRuns.CSR.Input := (radix z.1,vertexCount z.1,z.2)

def output (x : Input) : Transposed :=
  let z := unique (swapped (expanded x))
  (z.1,FlatRuns.CSR.output (csrInput z))

def csrPlan : Algorithm (fun z : Expanded => (z.1,FlatRuns.CSR.output (csrInput z))) :=
  ((FlatRuns.CSR.plan.first Input).prepare (fun z => (csrInput z,z.1))).map Prod.swap

set_option maxHeartbeats 1000000 in
-- Elaborate source equality across the retained transpose stages.
def plan : Algorithm output := ((expandPlan.thenDo swapPlan).thenDo uniquePlan).thenDo csrPlan

def volume (x : Input) : Nat := FlatRuns.Expand.volume (expandInput x)

theorem expanded_length (x : Input) : (expanded x).2.length = volume x := by
  unfold expanded volume
  rw [FlatRuns.Expand.output_eq,FlatRuns.Expand.expansion_length]
  rfl

-- Sketch: The dense histogram is allocated only over output
-- vertex rows. Between the expansion and CSR assembly all work
-- scales with actual incidences or their distinct key count.
set_option maxHeartbeats 3000000 in
theorem plan_cost (x : Input) :
    plan.cost x ≤ FlatRuns.work (runsInput (swapped (expanded x)))+
      16*volume x+14*cutCount x+2*vertexCount x+46 := by
  have he := FlatRuns.Expand.keepPlan_cost (expandInput x)
  have hu := FlatRuns.plan_cost_le (runsInput (swapped (expanded x)))
  have hc := FlatRuns.CSR.plan_cost_le (csrInput (unique (swapped (expanded x))))
  have hlen := expanded_length x
  have hq : FlatRuns.Expand.len (expandInput x) = cutCount x := by simp [FlatRuns.Expand.len,expandInput,queries]
  have hU : (FlatRuns.output (runsInput (swapped (expanded x)))).length ≤ volume x := by
    have h := FlatRuns.output_length_le (runsInput (swapped (expanded x)))
    simpa [runsInput,swapped,hlen] using h
  have hC : (csrInput (unique (swapped (expanded x)))).2.2.length ≤ volume x := by
    simpa [csrInput,unique] using hU
  change (cutCount x+1+(2*cutCount x+3))+
    (1+FlatRuns.Expand.keepPlan.cost (expandInput x))+1+
    (1+(((expanded x).2.map (fun _ => 1+3)).sum+2)+1)+
    (1+FlatRuns.plan.cost (runsInput (swapped (expanded x)))+
      (((FlatRuns.output (runsInput (swapped (expanded x)))).map (fun _ => 1+1)).sum+3)+1)+
    (1+FlatRuns.CSR.plan.cost (csrInput (unique (swapped (expanded x))))+1) ≤ _
  simp only [List.map_const',List.sum_replicate,nsmul_eq_mul,Nat.cast_id,hlen]
  change FlatRuns.CSR.plan.cost (csrInput (unique (swapped (expanded x)))) ≤
    7*(csrInput (unique (swapped (expanded x)))).2.2.length+2*vertexCount x+18 at hc
  change FlatRuns.Expand.keepPlan.cost (expandInput x) ≤
    3*volume x+11*FlatRuns.Expand.len (expandInput x)+11 at he
  rw [hq] at he
  change FlatRuns.plan.cost (runsInput (swapped (expanded x))) ≤
    FlatRuns.work (runsInput (swapped (expanded x))) at hu
  omega

-- Sketch: The radix work depends only on the public swapped
-- key bound and the actual emitted incidence volume.
def work (x : Input) : Nat :=
  ((keyBound x).log2+1)*(5*volume x+18)+3*volume x+11+(4*volume x+8)+
    5*volume x+12+16*volume x+14*cutCount x+2*vertexCount x+46

set_option maxHeartbeats 1000000 in
theorem solves : plan.kernel.Solves (fun x y => y = output x) work := by
  apply plan.correct.bound
  intro x
  have h := plan_cost x
  unfold FlatRuns.work Compression.work Radix.work Radix.bits FlatRuns.len at h
  change plan.cost x ≤ ((keyBound x).log2+1)*
    (5*((expanded x).2.map (swap x)).length+18)+3*((expanded x).2.map (swap x)).length+11+
    (4*((expanded x).2.map (swap x)).length+8)+
    5*((expanded x).2.map (swap x)).length+12+16*volume x+14*cutCount x+2*vertexCount x+46 at h
  simpa only [List.length_map,expanded_length,work] using h

instance : Growth work := by
  let B (x : Input) := cutCount x*(table x).2.length
  have hB (x : Input) : volume x ≤ B x := by
    have h := FlatRuns.Expand.volume_le (expandInput x)
    simpa [volume,B,expandInput,FlatRuns.Expand.len,queries] using h
  letI : Growth (fun x : Input =>
    ((keyBound x).log2+1)*(5*B x+18)+28*B x+14*cutCount x+2*vertexCount x+77) := by
    unfold B keyBound radix cutCount vertexCount table
    infer_instance
  exact Growth.of_le (g := fun x : Input =>
    ((keyBound x).log2+1)*(5*B x+18)+28*B x+14*cutCount x+2*vertexCount x+77)
    (by
      intro x
      have h := Nat.mul_le_mul_left ((keyBound x).log2+1) (Nat.add_le_add_right
        (Nat.mul_le_mul_left 5 (hB x)) 18)
      unfold work
      have h' := hB x
      omega)

attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel := .infer _

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
-- The complete transpose is the composition of finite sparse row passes.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.Library.FamilyTranspose
