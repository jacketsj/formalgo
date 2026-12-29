import BlockFlow.Impl.Level.WordTaskReplay

/-! One physical parent visit is exactly the expansion of the first
represented recursive worklist task. Stable arena partition supplies
its child lists and preserves every previously pending task. -/
namespace BlockFlow.Impl.Level.WordController
open Engine WordArena

-- Sketch: Each old pending frame lies to the right of the current
-- parent. The stable writes preserve that disjoint source slice.
theorem pending_observe {s : State} {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (h : Safe s) (h0 : 0<sp s) :
    ∀ f∈(tasks s).take (sp s-1), observeTask (splitStage (visitStage node (readStage s))) f=observeTask s f := by
  intro f hf
  let a := (splitPrepare (visitStage node (readStage s))).1
  have hp := tasks_last s h0 h.top
  have hn : frame s∈tasks s := by rw [hp]; simp
  have hbound := h.ranges _ hn
  have hd : start (frame s)+len (frame s)≤ start f := by
    have ho := h.ordered
    rw [Ordered,hp,List.pairwise_append] at ho
    have hpre : f∈(stack s).take (sp s-1) := by
      unfold tasks at hf; rw [List.take_take,min_eq_left (Nat.sub_le ..)] at hf; exact hf
    exact ho.2.2 f hpre _ (by simp)
  have he : WordArena.read (f,(partition a).2.2)=WordArena.read (f,arena s) := pending a f hbound (Or.inr hd)
  exact congrArg (fun vs => (vs,depth f,label f,place f)) he

-- Sketch: The represented new child tasks have the actual stable
-- left/right lists and the same little-endian label extensions.
theorem child_observe {s : State} {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (hn : WordVisit.NodeLive node) (h : Safe s) (h0 : 0<sp s) :
    let z := visitStage node (readStage s)
    let y := splitStage z
    let k := count (splitPrepare z).1.1
    let r := rightFrame (input (restore z)) (frame s) k z.1.2.2.1
    let l := leftFrame (input (restore z)) (frame s) k
    (observeTask y l,observeTask y r)=children (taskData (observe s).1 z.1) (observeTask s (frame s)) z.1.2 := by
  intro z y k r l
  let a := (splitPrepare z).1
  have hh := restore_safe hn h
  have hp := tasks_last s h0 h.top
  have hparent : frame s∈tasks s := by rw [hp]; simp
  have hb := h.ranges _ hparent
  have hk : k≤len (frame s) := count_le _
  have hstart : start r=start (frame s)+k := by
    change min (graphN (input (restore z))) (start (frame s)+k)=_
    rw [← hh.arenaSize]; change min (arena s).length (start (frame s)+k)=_; rw [min_eq_right (by omega)]
  have hlen : (WordArena.read (frame s,arena s)).length=len (frame s) := by simp [WordArena.read]
  have hleft : selected a.1 true (len (frame s))=child (observeTask s (frame s)).1 z.1.2.2.2 true := by
    unfold child observeTask selected left
    rw [hlen]
    have he : a.1.2.1=WordArena.read (frame s,arena s) := (WordVisit.output_fields hn (visitPrepare (readStage s)).1).2.1
    rw [he]; rfl
  have hright : selected a.1 false (len (frame s))=child (observeTask s (frame s)).1 z.1.2.2.2 false := by
    unfold child observeTask selected left
    rw [hlen]
    have he : a.1.2.1=WordArena.read (frame s,arena s) := (WordVisit.output_fields hn (visitPrepare (readStage s)).1).2.1
    rw [he]; rfl
  have hc := WordArena.children a hb
  have hlread : WordArena.read (l,arena y)=child (observeTask s (frame s)).1 z.1.2.2.2 true := hc.1.trans hleft
  have hrread : WordArena.read (r,arena y)=child (observeTask s (frame s)).1 z.1.2.2.2 false := by
    have he : WordArena.read (r,arena y)=WordArena.read ((start (frame s)+k,len (frame s)-k,0,0,0),arena y) := by unfold WordArena.read cell; rw [hstart]; rfl
    exact he.trans (hc.2.trans hright)
  unfold observeTask children
  rw [hlread,hrread]
  rfl

-- Sketch: The occupied prefix replaces its top task by right then
-- left. Reversing the stack yields the recursive left-first order.
theorem split_observe {s : State} {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (hn : WordVisit.NodeLive node) (h : Safe s) (h0 : 0<sp s) (hd : 0<depth (frame s)) :
    let z := visitStage node (readStage s)
    let d := taskData (observe s).1 z.1
    let kids := children d (observeTask s (frame s)) z.1.2
    observe (splitStage z)=(d,kids.1::kids.2::((tasks s).take (sp s-1)).reverse.map (observeTask s)) := by
  intro z d kids
  apply Prod.ext
  · rfl
  change (tasks (splitStage z)).reverse.map (observeTask (splitStage z))=_
  rw [split_tasks hn h h0 hd,List.reverse_append,List.map_append]
  have hc := child_observe hn h h0
  have hl := congrArg Prod.fst hc
  have hr := congrArg Prod.snd hc
  dsimp only at hl hr
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.map_cons,List.map_nil]
  rw [hl,hr]
  change kids.1::kids.2::((tasks s).take (sp s-1)).reverse.map (observeTask (splitStage z))=kids.1::kids.2::((tasks s).take (sp s-1)).reverse.map (observeTask s)
  simp only [List.cons.injEq,true_and]
  apply List.map_congr_left
  intro f hf
  exact pending_observe h h0 f (List.mem_reverse.mp hf)
end BlockFlow.Impl.Level.WordController
