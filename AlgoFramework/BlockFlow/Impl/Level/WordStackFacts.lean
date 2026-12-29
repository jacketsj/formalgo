import BlockFlow.Impl.Level.WordController
import BlockFlow.Impl.Level.WordChildrenExact

/-! A resident DFS stack uses a prefix cursor. Popping removes its
last task, and pushing the two children replaces that task with right
then left. The public depth gives enough allocated stack cells. -/
namespace BlockFlow.Impl.Level.WordController
open Engine WordArena

def tasks (s : State) := (stack s).take (sp s)

-- Sketch: The occupied stack prefix equals the old prefix with the
-- current task as its last element.
theorem tasks_last (s : State) (h0 : 0<sp s) (h : sp s≤(stack s).length) :
    tasks s=(stack s).take (sp s-1)++[frame s] := by
  have hi : sp s-1<(stack s).length := by omega
  unfold tasks frame Coordinates.read
  rw [List.getElem?_eq_getElem hi,Option.getD_some]
  have he : sp s=sp s-1+1 := by omega
  conv_lhs => rw [he,List.take_succ_eq_append_getElem hi]

-- Sketch: Two in-range replacement cells give exactly the old
-- preceding prefix followed by the two new child tasks.
theorem push_take {A : Type} (xs : List A) (i : Nat) (r l : A) (h : i+1<xs.length) :
    ((xs.set i r).set (i+1) l).take (i+2)=xs.take i++[r,l] := by
  apply List.ext_getElem
  · simp [List.length_take]; omega
  · intro j hj hj'
    have hj0 : j < i+2 := by have he := hj; simp only [List.length_take,List.length_set] at he; exact he.trans_le (min_le_left ..)
    have hjx : j<xs.length := by omega
    simp only [List.getElem_take]
    by_cases hi : j < i
    · rw [List.getElem_set_ne (by omega),List.getElem_set_ne (by omega),List.getElem_append_left (by simp [List.length_take]; omega),List.getElem_take]
    · have he : (xs.take i).length=i := by simp; omega
      rw [List.getElem_append_right (by omega)]
      by_cases hjr : j=i
      · subst j
        rw [List.getElem_set_ne (by omega),List.getElem_set_self]
        simp [he]
      · obtain rfl : j=i+1 := by omega
        rw [List.getElem_set_self]
        simp [he]

-- Sketch: Popping only lowers the prefix cursor, with no stack write.
theorem leaf_tasks (s : State) : tasks (leaf s)=(stack s).take (sp s-1) := rfl

def DepthOK (H : Nat) (fs : List Frame) : Prop := ∀ i : Fin fs.length, depth fs[i]+i.val≤H

def Ordered (fs : List Frame) : Prop := fs.Pairwise (fun a b => start b+len b≤ start a)

/-- Valid physical stack and arena, with an ordered sequence of
nonoverlapping pending ranges. -/
structure Safe (s : State) : Prop where
  arenaSize : (arena s).length=graphN (input s)
  stackSize : (stack s).length=H (input s)+1
  top : sp s≤(stack s).length
  ranges : ∀ f∈tasks s,start f+len f≤(arena s).length
  depths : DepthOK (H (input s)) (tasks s)
  ordered : Ordered (tasks s)

-- Sketch: Initial one task covers exactly the original arena; its
-- depth equals the public depth and its stack index is zero.
theorem init_safe (x : Input) : Safe (init x) := by
  have ht : tasks (init x)=[root x] := by
    change ((List.replicate (H x+1) (default : Frame)).set 0 (root x)).take 1=_
    simp [List.replicate_succ]
  refine ⟨by simp [init,arena,input],by simp [init,stack,input],by simp [init,stack,sp],?_,?_,?_⟩
  · rw [ht]; intro f hf; simp at hf; subst f; simp [root,start,len,init,arena]
  · unfold DepthOK; rw [ht]; intro i
    have hi : i.val=0 := by have hlt := i.isLt; change i.val<1 at hlt; omega
    change depth ([root x][i.val]) + i.val≤H x
    have he : ([root x][i.val])=root x := by simp [hi]
    rw [he,hi]; simp [root,depth]
  · simp [Ordered,ht]

-- Sketch: The last task occupies index sp-1 and hence has strictly
-- enough stack space for a further push whenever its depth is positive.
theorem top_room {s : State} (h : Safe s) (h0 : 0<sp s) (hd : 0<depth (frame s)) : sp s<(stack s).length := by
  have hi : sp s-1<(tasks s).length := by unfold tasks; simp [List.length_take,min_eq_left h.top]; omega
  have hf := h.depths ⟨sp s-1,hi⟩
  have htop := h.top
  have he : (tasks s)[sp s-1]=frame s := by
    unfold tasks frame Coordinates.read
    simp only [List.getElem_take]
    rw [List.getElem?_eq_getElem (by omega : sp s-1<(stack s).length),Option.getD_some]
  change depth ((tasks s)[sp s-1])+(sp s-1)≤H (input s) at hf
  rw [he] at hf
  have hs := h.stackSize
  omega

-- Sketch: Every popped-list predecessor was already a pending task.
-- Its range, index-depth bound and pairwise order remain unchanged.
theorem leaf_safe {s : State} (h : Safe s) : Safe (leaf s) := by
  have ht : tasks (leaf s)=(tasks s).take (sp s-1) := by rw [leaf_tasks]; unfold tasks; rw [List.take_take,min_eq_left (Nat.sub_le ..)]
  refine ⟨h.arenaSize,h.stackSize,(Nat.sub_le ..).trans h.top,?_,?_,?_⟩
  · rw [ht]; intro f hf; exact h.ranges f (List.mem_of_mem_take hf)
  · unfold DepthOK; rw [ht]; intro i
    have hi : i.val<(tasks s).length := by have := i.isLt; simp only [List.length_take] at this; exact this.trans_le (min_le_right ..)
    change depth ((tasks s).take (sp s-1))[i.val]+i.val≤H (input s)
    rw [List.getElem_take]
    exact h.depths ⟨i.val,hi⟩
  · rw [Ordered,ht]; exact h.ordered.sublist (List.take_sublist ..)
end BlockFlow.Impl.Level.WordController
