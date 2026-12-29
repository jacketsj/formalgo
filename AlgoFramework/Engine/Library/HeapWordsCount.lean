import Engine.Library.HeapWordsUp

/-! Retain the actual number of occupied descent frames during
unwinding. It records exactly the key-comparison count of the
logical merge and is independent of its padded traversal fee. -/

namespace Engine.Library.HeapWords

open Engine Engine.Heap MachineKit.Control

def counted (x : Input) : Output × Nat := (output x,(descended x).2)

def countedPlan : Algorithm counted :=
  (downPlan.thenDo ((upPlan.first Nat).prepare (fun z : Down => (z,z.2)))).map
    (fun z => ((z.1.1,z.1.2.1,z.1.2.2.1),z.2))

def countedWork (x : Input) : Nat := 4*depth x+12

-- Sketch: Preserve one scalar when preparing the unwind.
-- The two actual bounded passes keep their original charge.
theorem countedSolves : countedPlan.kernel.Solves (fun x y => y = counted x) countedWork := by
  apply countedPlan.correct.bound
  intro x
  have hd (i : Nat) : depth ((List.range i).foldl downStep (x,0)).1 = depth x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      have hstep (z : Down) : depth (downStep z i).1 = depth z.1 := by
        unfold downStep
        dsimp only
        split_ifs <;> rfl
      rw [hstep,ih]
  change (1+(2*depth x+3+1))+(1+(1+(2*depth (descended x).1+3+1)))+1 ≤ _
  rw [show depth (descended x).1 = depth x from hd _]
  unfold countedWork
  omega

instance : Growth countedWork := by unfold countedWork depth; infer_instance
attribute [charge_atom] countedWork

noncomputable def countedTree : InvariantProgram countedPlan.kernel :=
  .thenDo (.thenDo downTree (.thenDo (.infer _) (upTree.first Nat))) (.infer _)

set_option maxHeartbeats 10000000 in
-- Reuse the completed node arena and frame storage after
-- saving the descent comparison count in one scalar field.
noncomputable def countedCode := compile_invariant_region(countedTree)

build_word countedCompiled from (Mobile.certificate countedCode countedSolves)

end Engine.Library.HeapWords
