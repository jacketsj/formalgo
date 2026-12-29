import Engine.RationalHistoryReplayWord

/-! Retain the immutable replay history for the next
cut-matching round. The same checked indexed loop returns
its original environment alongside the new projection.
No history buffer is duplicated in the physical frame. -/

namespace Engine.RationalWords.HistoryReplay

open Engine MachineKit.Control

def keepCore : Algorithm (fun z : Env × Acc => (z.1,(List.range (rounds z.1)).foldl (step z.1) z.2)) :=
  IndexedController.plan id rounds step price id

def keepPlan : Algorithm (fun x : Input => (x.1,output x)) :=
  (((Algorithm.fillRows (fun x : Input => n x.1) (fun x => sign x.2)).map (fun z => (z.1.1,1,z.2))).thenDo keepCore)

-- Sketch: Only the final projection differs from the
-- previously checked history controller. The exact
-- countdown charges are identical.
theorem keep_solves : keepPlan.kernel.Solves (fun x y => y=(x.1,output x)) work := by
  apply keepPlan.correct.bound
  intro x
  change plan.cost x≤work x
  obtain ⟨_,k,_,_,hk⟩ := solves x
  -- The public fee was obtained by bounding the exact
  -- indexed core price, with the same sign allocation.
  change n x.1+1+(2*n x.1+3)+1+(((List.range (rounds x.1)).map (fun _ => 3*n x.1+3*stride x.1+updatePrice x.1+12+2)).sum+3)≤_
  simp only [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id]
  unfold work
  rw [show 3*n x.1+3*stride x.1+updatePrice x.1+12+2=3*n x.1+3*stride x.1+updatePrice x.1+14 by omega]
  omega

noncomputable def keepCoreTree : InvariantProgram keepCore.kernel :=
  .thenDo (.thenDo (.infer _) (.loop (fun z => z.2 < rounds z.1.1) bound (.expand expansion callTree))) (.infer _)

noncomputable def keepTree : InvariantProgram keepPlan.kernel := .thenDo (.infer _) keepCoreTree

set_option maxHeartbeats 18000000 in
-- Use the same explicit replay invariant and cached update.
noncomputable def keepCode := compile_invariant_region(keepTree)

build_word keepCompiled from (Mobile.certificate keepCode keep_solves)

end Engine.RationalWords.HistoryReplay
