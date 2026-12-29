import BlockFlow.Impl.Level.WordStackSplit

/-! The explicit public traversal fuel covers all pending tasks even
under arbitrary compact split masks. A task of size a and depth d
has potential two a times d+1 plus one. Splitting a positive-size,
positive-depth task decreases total potential at least one; leaf
completion removes its whole potential. -/
namespace BlockFlow.Impl.Level.WordController
open Engine WordArena

def taskFuel (f : Frame) := 2*len f*(depth f+1)+1
def potential (s : State) := ((tasks s).map taskFuel).sum

-- Sketch: Identify occupied predecessor tasks by the exact last-task
-- decomposition; the old state adds one positive task contribution.
theorem leaf_potential {s : State} (h : Safe s) (h0 : 0<sp s) : potential (leaf s)+1≤potential s := by
  have he := tasks_last s h0 h.top
  unfold potential
  rw [leaf_tasks,he,List.map_append,List.sum_append]
  simp [taskFuel]

-- Sketch: Adjacent children have complementary lengths and each
-- remaining depth at most the parent's predecessor. Losing one
-- depth on every parent member pays the extra right task.
theorem split_potential {s : State} {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (hn : WordVisit.NodeLive node) (h : Safe s) (h0 : 0<sp s) (hd : 0<depth (frame s)) (ha : 0<len (frame s)) :
    potential (splitStage (visitStage node (readStage s)))+1≤potential s := by
  let z := visitStage node (readStage s)
  let k := count (splitPrepare z).1.1
  let r := rightFrame (input (restore z)) (frame s) k z.1.2.2.1
  let l := leftFrame (input (restore z)) (frame s) k
  have ht : tasks (splitStage z)=(tasks s).take (sp s-1)++[r,l] := split_tasks hn h h0 hd
  have he := tasks_last s h0 h.top
  have hpre : (tasks s).take (sp s-1)=(stack s).take (sp s-1) := by unfold tasks; rw [List.take_take,min_eq_left (Nat.sub_le ..)]
  have hk : k≤len (frame s) := count_le _
  have hrd : depth r+1≤depth (frame s) := by
    change (if z.1.2.2.1=1 then depth (frame s)-1 else 0)+1≤_
    split <;> omega
  have hld : depth l+1=depth (frame s) := by change depth (frame s)-1+1=_; omega
  have hs : len r+len l=len (frame s) := by change len (frame s)-k+k=_; omega
  have hR := Nat.mul_le_mul_left (2*len r) hrd
  have hp : taskFuel r+taskFuel l+1≤taskFuel (frame s) := by
    unfold taskFuel
    rw [hld]
    have hsum : 2*len r*depth (frame s)+2*len l*depth (frame s)=2*len (frame s)*depth (frame s) := by rw [← Nat.add_mul,← Nat.mul_add,hs]
    rw [show 2*len (frame s)*(depth (frame s)+1)=2*len (frame s)*depth (frame s)+2*len (frame s) by rw [Nat.mul_add,Nat.mul_one]]
    omega
  unfold potential
  rw [ht,hpre,he]
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  omega

-- Sketch: A positive stack cursor names a pending task. Each branch
-- preserves the stack invariant and removes at least one potential.
theorem progress {s : State} {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (hn : WordVisit.NodeLive node) (h : Safe s) (h0 : 0<sp s) : Safe (step node s) ∧ potential (step node s)+1≤potential s := by
  unfold step nonleaf afterVisit
  by_cases hs : simpleLeaf s
  · rw [if_pos hs]; exact ⟨leaf_safe h,leaf_potential h h0⟩
  · rw [if_neg hs]
    split
    · exact ⟨leaf_safe (restore_safe hn h),leaf_potential (restore_safe hn h) h0⟩
    · have hd : 0<depth (frame s) := Nat.pos_of_ne_zero (fun h => hs (Or.inl h))
      have ha : 0<len (frame s) := Nat.pos_of_ne_zero (fun h => hs (Or.inr h))
      exact ⟨split_safe hn h h0 hd,split_potential hn h h0 hd ha⟩

-- Sketch: A nonempty occupied stack has a positive sum, since each
-- task contributes at least one. This is independent of its mask.
theorem positive {s : State} (h : Safe s) (h0 : 0<sp s) : 0<potential s := by
  rw [potential,tasks_last s h0 h.top,List.map_append,List.sum_append]
  simp [taskFuel]

-- Sketch: Induct through the explicit countdown. Exhaustion with a
-- positive stack would contradict its remaining potential allowance.
theorem complete {node : WordVisit.NodeInput → WordVisit.NodeOutput} (hn : WordVisit.NodeLive node)
    (k : Nat) (s : State) (hs : Safe s) (hk : potential s≤k) : flag (Countdown.run flag (step node) k s)=1 := by
  induction k generalizing s with
  | zero =>
    change flag s=1
    unfold flag
    split
    · rfl
    · have h0 : 0<sp s := by omega
      have hp := positive hs h0
      omega
  | succ k ih =>
    rw [Countdown.run]
    split
    · next hf =>
      have h0 : 0<sp s := by unfold flag at hf; split at hf <;> omega
      have hp := progress hn hs h0
      exact ih _ hp.1 (by omega)
    · next hf => unfold flag at *; split <;> simp_all

-- Sketch: The initial potential is exactly the public root budget.
-- Consequently the physical level always empties its DFS stack.
theorem output_done {node : WordVisit.NodeInput → WordVisit.NodeOutput} (hn : WordVisit.NodeLive node) (x : Input) :
    (output node x).2.2=1 := by
  have ht : tasks (init x)=[root x] := by change ((List.replicate (H x+1) (default : Frame)).set 0 (root x)).take 1=_; simp [List.replicate_succ]
  have hp : potential (init x)=budget x := by simp [potential,ht,taskFuel,root,len,depth,budget]
  exact complete hn (fuel (init x)) (init x) (init_safe x) hp.le
end BlockFlow.Impl.Level.WordController
