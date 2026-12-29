import BlockFlow.Impl.Level.WordTaskObserve

/-! The arena representation and recursive task replay have the same
result after every physical transition. The strict potential bound
ensures the physical countdown finishes all pending tasks, so its
final labels are exactly the recursive source traversal. -/
namespace BlockFlow.Impl.Level.WordController
open Engine WordArena

-- Sketch: The represented active list has exactly its frame length.
-- A zero-size or zero-depth task completes before any compact call.
theorem simple_eq (s : State) : simpleLeaf s ↔ (observeTask s (frame s)).2.1=0 ∨ (observeTask s (frame s)).1.isEmpty=true := by
  unfold simpleLeaf observeTask
  have h : (WordArena.read (frame s,arena s)).length=len (frame s) := by simp [WordArena.read]
  rw [List.isEmpty_iff_length_eq_zero,h]

-- Sketch: Expand the observed top task. Leaves scatter their prefix;
-- failed visits complete the same local task after scratch/cursor
-- changes; successful visits replace it by the same ordered children.
theorem observe_step {s : State} {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (hn : WordVisit.NodeLive node) (h : Safe s) (h0 : 0<sp s) : observe (step node s)=expand node (observe s) := by
  have ho := observe_last h h0
  have hs := simple_eq s
  unfold step
  by_cases hl : simpleLeaf s
  · rw [if_pos hl,leaf_observe h h0]
    unfold expand
    rw [ho]
    simp only [hs.mp hl,if_true]
  · rw [if_neg hl]
    unfold nonleaf afterVisit expand
    rw [ho]
    have hneg : ¬((observeTask s (frame s)).2.1=0 ∨ (observeTask s (frame s)).1.isEmpty=true) := fun h' => hl (hs.mpr h')
    simp only [hneg,if_false]
    let z := visitStage node (readStage s)
    have hv : taskVisit node (observe s).1 (observeTask s (frame s)).1=z.1 := rfl
    rw [hv]
    change observe (if failed z then failStage z else splitStage z)=_
    by_cases hf : failed z
    · rw [if_pos hf]
      have hf' : z.1.2.1≠1 := hf
      try rw [if_pos hf']
      unfold failStage
      rw [leaf_observe (restore_safe hn h) h0]
      rfl
    · rw [if_neg hf]
      have hf' : ¬z.1.2.1≠1 := hf
      try rw [if_neg hf']
      have hd : 0<depth (frame s) := Nat.pos_of_ne_zero (fun he => hl (Or.inl he))
      exact split_observe hn h h0 hd

-- Sketch: A physical run preserves the result of recursively
-- completing its represented task worklist; every transition
-- consumes one unfolding of that mathematical recursion.
theorem replay_invariant {node : WordVisit.NodeInput → WordVisit.NodeOutput} (hn : WordVisit.NodeLive node)
    (k : Nat) (s : State) (hs : Safe s) : finishReplay node (observe (Countdown.run flag (step node) k s))=finishReplay node (observe s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Countdown.run]
    split
    · next hf =>
      have h0 : 0<sp s := by unfold flag at hf; split at hf <;> omega
      rw [ih _ (progress hn hs h0).1,observe_step hn hs h0,expand_eq]
    · rfl

-- Sketch: The empty final stack leaves only its retained input,
-- scratch and label vector. The initial stack has one root task.
theorem output_recursive {node : WordVisit.NodeInput → WordVisit.NodeOutput} (hn : WordVisit.NodeLive node) (x : Input) :
    let d := recursive node (H x) (x,(List.replicate (graphN x) 0,List.replicate (graphN x) 0),List.replicate (graphN x) 0) (List.range (graphN x)) 0 1
    output node x=(d.1,d.2.2,1) := by
  intro d
  let s := init x
  let y := run node s
  have hd := output_done hn x
  change flag y=1 at hd
  have hz : sp y=0 := by unfold flag at hd; split at hd <;> omega
  have h := replay_invariant hn (fuel s) s (init_safe x)
  change finishReplay node (observe y)=finishReplay node (observe s) at h
  have hi : tasks s=[root x] := by change ((List.replicate (H x+1) (default : Frame)).set 0 (root x)).take 1=_; simp [List.replicate_succ]
  have hr : observeTask s (root x)=(List.range (graphN x),H x,0,1) := by
    unfold observeTask
    have he : WordArena.read (root x,arena s)=List.range (graphN x) := by
      rw [read_exact _ (by simp [root,start,len,s,init,arena])]
      simp [root,start,len,s,init,arena]
    rw [he]; rfl
  unfold finishReplay observe at h
  rw [hi] at h
  simp only [tasks,hz,List.take_zero,List.reverse_nil,List.map_nil,finishTasks,List.reverse_singleton,List.map_cons] at h
  rw [hr] at h
  have hp : (input y,scratch y,labels y)=d := h
  have hi' : input y=d.1 := congrArg (fun z : Data => z.1) hp
  have hl' : labels y=d.2.2 := congrArg (fun z : Data => z.2.2) hp
  change (input y,labels y,flag y)=(d.1,d.2.2,1)
  rw [hi',hl',hd]
end BlockFlow.Impl.Level.WordController
