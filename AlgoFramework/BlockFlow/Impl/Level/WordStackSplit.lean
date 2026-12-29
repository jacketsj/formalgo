import BlockFlow.Impl.Level.WordStackFacts
import BlockFlow.Impl.Level.WordLabelBounds

/-! Splitting a valid pending range yields two ordered disjoint child
ranges. Every preceding stack task stays untouched; the positive
remaining depth pays the additional stack slot. -/
namespace BlockFlow.Impl.Level.WordController
open Engine WordArena

-- Sketch: The compact visit changes the tape cursor and scratch
-- only, so all arena and pending-stack bounds are unchanged.
theorem restore_safe {s : State} {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (hn : WordVisit.NodeLive node) (h : Safe s) : Safe (restore (visitStage node (readStage s))) := by
  have he := (WordVisit.output_fields hn (visitPrepare (readStage s)).1).1
  have hn' : graphN (input (restore (visitStage node (readStage s))))=graphN (input s) := by
    change graphN (WordVisit.erase (WordVisit.output node (visitPrepare (readStage s)).1).1.1)=graphN (WordVisit.erase (visitPrepare (readStage s)).1.1)
    rw [he]
  have hd : H (input (restore (visitStage node (readStage s))))=H (input s) := by
    change H (WordVisit.erase (WordVisit.output node (visitPrepare (readStage s)).1).1.1)=H (WordVisit.erase (visitPrepare (readStage s)).1.1)
    rw [he]
  refine ⟨h.arenaSize.trans hn'.symm,h.stackSize.trans (congrArg (fun t => t+1) hd.symm),h.top,h.ranges,?_,h.ordered⟩
  rw [hd]; exact h.depths

-- Sketch: In a positive-depth valid task, the next two stack slots
-- exist. The clipped stack pointer equals its intended increase.
theorem split_tasks {s : State} {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (hn : WordVisit.NodeLive node) (h : Safe s) (h0 : 0<sp s) (hd : 0<depth (frame s)) :
    let z := visitStage node (readStage s)
    let k := count (splitPrepare z).1.1
    let r := rightFrame (input (restore z)) (frame s) k z.1.2.2.1
    let l := leftFrame (input (restore z)) (frame s) k
    tasks (splitStage z)=(tasks s).take (sp s-1)++[r,l] := by
  intro z k r l
  have hp : sp s<(stack s).length := top_room h h0 hd
  have hi : sp s-1+1=sp s := by omega
  change (((stack s).set (sp s-1) r).set (sp s) l).take (min ((stack s).set (sp s-1) r).length (sp s+1))=_
  rw [List.length_set,min_eq_right (by omega : sp s+1≤(stack s).length)]
  have he := push_take (stack s) (sp s-1) r l (by omega)
  rw [hi,show sp s-1+2=sp s+1 by omega] at he
  rw [he]
  simp [tasks,List.take_take,min_eq_left (Nat.sub_le (sp s) 1)]

-- Sketch: Each child length is at most the parent length; their
-- adjacent ranges exactly cover the old one. The right-first stack
-- insertion preserves the ordered pending partition.
theorem split_safe {s : State} {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (hn : WordVisit.NodeLive node) (h : Safe s) (h0 : 0<sp s) (hd : 0<depth (frame s)) : Safe (splitStage (visitStage node (readStage s))) := by
  let z := visitStage node (readStage s)
  let x := restore z
  let y := splitStage z
  let k := count (splitPrepare z).1.1
  let r := rightFrame (input x) (frame s) k z.1.2.2.1
  let l := leftFrame (input x) (frame s) k
  let pre := (tasks s).take (sp s-1)
  have hx := restore_safe hn h
  have ht : tasks y=pre++[r,l] := split_tasks hn h h0 hd
  have hlast := tasks_last s h0 h.top
  have hparent : frame s∈tasks s := by rw [hlast]; simp
  have hb := h.ranges _ hparent
  have hk : k≤len (frame s) := count_le _
  have hh : graphN (input x)=(arena s).length := hx.arenaSize.symm
  have hrstart : start r=start (frame s)+k := by
    change min (graphN (input x)) (start (frame s)+k)=_
    rw [hh,min_eq_right (by omega)]
  have hlstart : start l=start (frame s) := rfl
  have hrlen : len r=len (frame s)-k := rfl
  have hllen : len l=k := rfl
  have hrd : depth r≤depth (frame s)-1 := by change (if z.1.2.2.1=1 then depth (frame s)-1 else 0)≤_; split; exact le_rfl; exact Nat.zero_le _
  have hld : depth l=depth (frame s)-1 := rfl
  have hay : (arena y).length=(arena s).length := write_length _
  have hsty : (stack y).length=(stack s).length := by change (((stack s).set _ _).set _ _).length=_; simp
  have hp : sp s<(stack s).length := top_room h h0 hd
  have hsp : sp y=sp s+1 := by change min ((stack s).set _ _).length (sp s+1)=_; rw [List.length_set,min_eq_right (by omega)]
  have hnewGraph : graphN (input y)=graphN (input x) := rfl
  have hnewH : H (input y)=H (input x) := rfl
  have hxH : H (input x)=H (input s) := by
    change H (WordVisit.erase (WordVisit.output node (visitPrepare (readStage s)).1).1.1)=H (WordVisit.erase (visitPrepare (readStage s)).1.1)
    rw [(WordVisit.output_fields hn (visitPrepare (readStage s)).1).1]
  have hprelen : pre.length=sp s-1 := by unfold pre tasks; simp [List.length_take]; omega
  have hpredepth : DepthOK (H (input s)) pre := by
    intro i
    have hi : i.val<(tasks s).length := i.isLt.trans_le (by simp [pre,List.length_take])
    change depth ((tasks s).take (sp s-1))[i.val]+i.val≤_
    rw [List.getElem_take]; exact h.depths ⟨i.val,hi⟩
  have hfdepth : depth (frame s)+(sp s-1)≤H (input s) := by
    have hi : sp s-1<(tasks s).length := by unfold tasks; simp [List.length_take,min_eq_left h.top]; omega
    have hh := h.depths ⟨sp s-1,hi⟩
    have hf : (tasks s)[sp s-1]=frame s := by unfold tasks frame Coordinates.read; simp only [List.getElem_take]; rw [List.getElem?_eq_getElem (by omega : sp s-1<(stack s).length),Option.getD_some]
    simpa [hf] using hh
  refine ⟨hay.trans (hh.symm.trans hnewGraph.symm),hsty.trans (h.stackSize.trans (congrArg (fun t => t+1) (hnewH.trans hxH).symm)),by rw [hsp,hsty]; omega,?_,?_,?_⟩
  · rw [ht,hay]
    intro f hf
    rcases List.mem_append.mp hf with hh' | hh'
    · exact h.ranges f (List.mem_of_mem_take hh')
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hh'
      rcases hh' with rfl | rfl
      · omega
      · omega
  · unfold DepthOK
    rw [ht,hnewH,hxH]
    intro i
    change depth ((pre++[r,l])[i.val])+i.val≤_
    by_cases hi : i.val<pre.length
    · rw [List.getElem_append_left hi]; exact hpredepth ⟨i.val,hi⟩
    · rw [List.getElem_append_right (by omega)]
      have hidx : i.val<pre.length+2 := i.isLt.trans_eq (by simp)
      have hcase : i.val=pre.length ∨ i.val=pre.length+1 := by omega
      rcases hcase with hc | hc
      · have hdex : i.val-pre.length=0 := by omega
        simp [hdex]; omega
      · have hdex : i.val-pre.length=1 := by omega
        simp [hdex]; omega
  · rw [Ordered,ht,List.pairwise_append]
    have hprev : Ordered pre := h.ordered.sublist (List.take_sublist ..)
    refine ⟨hprev,?_,?_⟩
    · simp; omega
    · intro a ha b hb'
      have hp' : start (frame s)+len (frame s)≤ start a := by
        have he := h.ordered
        rw [Ordered,hlast,List.pairwise_append] at he
        have hpre : a∈(stack s).take (sp s-1) := by simpa [pre,tasks,List.take_take,min_eq_left (Nat.sub_le ..)] using ha
        exact he.2.2 a hpre _ (by simp)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb'
      rcases hb' with rfl | rfl <;> omega

end BlockFlow.Impl.Level.WordController
