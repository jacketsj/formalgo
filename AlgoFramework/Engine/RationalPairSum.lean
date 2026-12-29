import Engine.RationalIndexFoldWord

/-! # Guarded sums of two aligned rational contributions

The contribution records are visited in their original order.
Two retained scalar accumulations reproduce the independent
sums. An initial flag scan preserves every producer failure;
no contribution array is copied or reallocated per pass.
-/

namespace Engine.RationalWords.PairSum

open Engine MachineKit.Control

abbrev Row := Nat × Words × Words
abbrev Table := Nat × List Row
abbrev Input := Nat × Table
abbrev Sum := Nat × Words × Words
abbrev Output := Input × Sum

def firstTerm (rs : Table) (i : Nat) : Nat × Words := (1,(Coordinates.read rs.2 i).2.1)
def secondTerm (rs : Table) (i : Nat) : Nat × Words := (1,(Coordinates.read rs.2 i).2.2)

def flag (rs : List Row) : Nat := rs.foldl (fun a r => min a r.1) 1

def flagPlan : Algorithm (fun x : Input => (x,flag x.2.2)) :=
  let p : Algorithm (fun z : List Row × Nat => (z.1,z.1.foldl (fun a r => min a r.1) z.2)) :=
    ⟨Kernel.fold _,fun z => z.1.length+1,(Kernel.fold_correct _).refine (fun _ _ h => Prod.ext h.1 h.2)⟩
  (((p.prepare (fun rs : List Row => (rs,1))).first (Nat × Nat)).prepare (fun x : Input => (x.2.2,x.1,x.2.1))).map
    (fun z => ((z.2.1,z.2.2,z.1.1),z.1.2))

def firstInput (z : Input × Nat) : IndexFold.Input Table := (z.1,z.2,zero)
def firstResult (z : Input × Nat) : IndexFold.Input Table :=
  ((firstInput z).1,IndexFold.output Prod.fst firstTerm (firstInput z))

def firstPlan : Algorithm firstResult :=
  (⟨IndexFold.keepController Prod.fst firstTerm,IndexFold.work Prod.fst,
    IndexFold.keepSolves Prod.fst firstTerm⟩ : Algorithm _).prepare firstInput

def secondInput (z : IndexFold.Input Table) : IndexFold.Input Table := (z.1,z.2.1,zero)
def secondResult (z : IndexFold.Input Table) : Output :=
  let a := IndexFold.output Prod.fst secondTerm (secondInput z)
  (z.1,a.1,z.2.2,a.2)

def secondPlan : Algorithm secondResult :=
  (((⟨IndexFold.keepController Prod.fst secondTerm,IndexFold.work Prod.fst,
      IndexFold.keepSolves Prod.fst secondTerm⟩ : Algorithm _).first Words).prepare
    (fun z : IndexFold.Input Table => (secondInput z,z.2.2))).map
    (fun z => (z.1.1,z.1.2.1,z.2,z.1.2.2))

def output (x : Input) : Output := secondResult (firstResult (x,flag x.2.2))
def plan : Algorithm output := (flagPlan.thenDo firstPlan).thenDo secondPlan

def work (x : Input) : Nat := x.2.1*(2*Guard.work (x.1,0,zero,zero)+8)+x.2.2.length+14

-- Sketch: The flag pass costs one record visit. Each
-- accumulator requests one rational addition per record.
theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  change 1+(1+(x.2.2.length+1))+1+(1+IndexFold.work Prod.fst (firstInput (x,flag x.2.2)))+
    (1+IndexFold.work Prod.fst (secondInput (firstResult (x,flag x.2.2)))+1) ≤ _
  change 1+(1+(x.2.2.length+1))+1+(1+(x.2.1*(Guard.work (x.1,0,zero,zero)+4)+3))+
    (1+(x.2.1*(Guard.work (x.1,0,zero,zero)+4)+3)+1) ≤ _
  unfold work
  ring_nf
  omega

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := plan.correct.bound plan_cost

instance : Growth work := by
  unfold work Guard.work Guard.cap
  dsimp only
  infer_instance

noncomputable def firstTree : InvariantProgram firstPlan.kernel :=
  .thenDo (.infer _) (IndexFold.keepTree Prod.fst firstTerm)

noncomputable def secondTree : InvariantProgram secondPlan.kernel :=
  .thenDo (.thenDo (.infer _) ((IndexFold.keepTree Prod.fst secondTerm).first Words)) (.infer _)

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.infer _) firstTree) secondTree

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 2000000 in
-- Both accumulations retain the same immutable contribution array.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.RationalWords.PairSum
