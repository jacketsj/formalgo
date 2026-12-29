import BlockFlow.Impl.Hierarchy.SuffixLoop
import MachineKit.MobileGrowth

/-! # Materialize a complete hierarchy family on words

Allocate just the zero initial rank array and two empty table
arrays. Carry the length separately from loop fuel, so the caller
recovers its input frames intact alongside the new family.
-/

namespace BlockFlow.Impl.Hierarchy.SuffixWords
open Engine MachineKit.Control

def seed (x : Head) : State := (List.replicate x.2.1 0,x,[],[])

def seedPlan : Algorithm seed :=
  ((((Algorithm.appendRowsNat (fun x : Head => x.2.1) (fun _ => 0)).thenDo
    (Algorithm.appendRowsNat (fun _ => 0) (fun _ => 0))).thenDo
    (Algorithm.appendRowsNat (fun _ => 0) (fun _ => 0)))).map
      (fun z => (z.1.1.2,z.1.1.1,z.1.2,z.2))

def materialize (x : Head) : Keep :=
  let s := Loop.output (seed x)
  ((x.1,s.2.1.2),table s)

def program : Algorithm materialize :=
  (((seedPlan.thenDo Loop.program).first Nat).prepare (fun x : Head => (x,x.1))).map
    (fun z => ((z.2,z.1.2.1.2),table z.1))

def work (x : Head) := 1 + (x.2.1+1+(0+1)+(0+1)+1 + Loop.work (seed x)) + 1

theorem solves : program.kernel.Solves (fun x y => y = materialize x) work := program.correct

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 3000000
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000

noncomputable def seedTree : InvariantProgram seedPlan.kernel := .infer _
noncomputable def seedCode := compile_invariant_region(seedTree)

instance : Growth work := by
  let fee := fun x : Head => x.2.1+1+(0+1)+(0+1)+1
  have hs : seedPlan.kernel.Solves (fun x y => y=seed x) fee := seedPlan.correct
  letI : Growth fee := by unfold fee; infer_instance
  letI := seedCode.nextGrowth hs Loop.work
  unfold work
  infer_instance

attribute [charge_atom] work

noncomputable def coreTree : InvariantProgram (seedPlan.thenDo Loop.program).kernel :=
  .thenDo (.cached seedCode seedTree) (.cached Loop.code Loop.tree)

noncomputable def coreCode := compile_invariant_region(coreTree)
noncomputable def fullTree : InvariantProgram program.kernel :=
  .thenDo (.thenDo (.infer _) (.retain coreCode coreTree Nat)) (.infer _)

noncomputable def fullCode := compile_invariant_region(fullTree)

build_word compiled from (Mobile.certificate fullCode solves)

end BlockFlow.Impl.Hierarchy.SuffixWords
