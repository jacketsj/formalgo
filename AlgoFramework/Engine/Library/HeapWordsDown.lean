import Engine.Library.HeapWordsStep

/-! The bounded physical descent has the identical logical
argument and saved-frame sequence as the generic leftist
recursion. Its rank sum decreases at every nonterminal step,
so the public logarithmic depth suffices. -/

namespace Engine.Library.HeapWords

open Engine Engine.Heap Priority.Leftist

abbrev H := Priority.Leftist.Heap Item
abbrev Logical := H × H
abbrev LogicalFrame := Item × H

def ranks (a : Logical) : Nat := rank a.1+rank a.2

def merged (a : Logical) : H := (merge key a.1 a.2).1
def comparisons (a : Logical) : Nat := (merge key a.1 a.2).2

def foldFrames (b : H) (fs : List LogicalFrame) : H := fs.foldl (fun s f => assemble f.1 f.2 s) b

structure DownInv (x : Input) (orig : Logical) (i : Nat) (z : Down) : Prop where
  depth_eq : depth z.1 = depth x
  arena_eq : arena z.1 = arena x
  frameLength : (frames z.1).length = (frames x).length
  bound : z.2 ≤ i
  full : ¬ stop z.1 → z.2 = i
  represented : ∃ a : Logical, ∃ fs : List LogicalFrame,
    Engine.Heap.Input (pairView z) a ∧ Valid key a.1 ∧ Valid key a.2 ∧
    List.Forall₂ (FrameRep (pairView z).2) (downFrames z) fs ∧
    z.2+ranks a ≤ ranks orig ∧ foldFrames (merged a) fs = merged orig ∧
    z.2+comparisons a = comparisons orig

-- Sketch: The initialized logical argument is the original
-- pair. There are no occupied frames or consumed depth slots.
theorem down_start (x : Input) {a : Logical} (h : Engine.Heap.Input (pairView (x,0)) a)
    (ha : Valid key a.1) (hb : Valid key a.2) : DownInv x a 0 (x,0) := by
  refine ⟨rfl,rfl,rfl,le_rfl,fun _ => rfl,?_⟩
  exact ⟨a,[],h,ha,hb,.nil,by simp,rfl,by simp⟩

-- Sketch: When terminal, the physical pass leaves every
-- frame and root unchanged. Otherwise the reference rank
-- drop reserves one unused frame and preserves the exact
-- logical continuation invariant under the matching step.
theorem down_step {x : Input} {orig : Logical} {i : Nat} {z : Down} (h : DownInv x orig i z)
    (hdepth : ranks orig ≤ depth x) (hframe : depth x ≤ (frames x).length) :
    DownInv x orig (i+1) (downStep z i) := by
  by_cases hd : stop z.1
  · rw [down_stop z i hd]
    exact ⟨h.depth_eq,h.arena_eq,h.frameLength,h.bound.trans (Nat.le_succ _),fun hn => (hn hd).elim,h.represented⟩
  · obtain ⟨a,fs,ha,hv₁,hv₂,hfs,hb,hfold,hcmp⟩ := h.represented
    let law := merge_represents key
    let spec := abstractMerge_solves key
    have hm : ¬ (abstractMerge key).done a := fun hs => hd ((law.test _ _ ha).mpr hs)
    have hdrop := spec.drop a ⟨hv₁,hv₂⟩ hm
    change ranks ((abstractMerge key).child a) < ranks a at hdrop
    have hfit : z.2 < (frames z.1).length := by rw [h.frameLength]; omega
    obtain ⟨hp,hstack,hcount,harena,hflen⟩ := down_eq z i hd hfit
    let a' := (abstractMerge key).child a
    let f := (abstractMerge key).save a
    have hv := spec.child_valid a ⟨hv₁,hv₂⟩ hm
    have ha' := law.child _ _ ha hm
    have hf := law.save _ _ ha hm
    have hfs' := hfs.imp (fun g f hgf => law.descFrame _ _ ha hm g f hgf)
    have he : depth (downStep z i).1 = depth z.1 := by unfold downStep; dsimp only; split_ifs <;> rfl
    refine ⟨he.trans h.depth_eq,harena.trans h.arena_eq,hflen.trans h.frameLength,by rw [hcount]; exact Nat.add_le_add_right h.bound 1,
      fun _ => by rw [hcount,h.full hd],?_⟩
    refine ⟨a',f::fs,?_,hv.1,hv.2,?_,?_,?_,?_⟩
    · rw [hp]; exact ha'
    · rw [hstack,hp]; exact .cons hf hfs'
    · change (downStep z i).2+ranks ((abstractMerge key).child a) ≤ _
      rw [hcount]; omega
    · change foldFrames (assemble f.1 f.2 (merged a')) fs = merged orig
      have he := spec.step_eq a ⟨hv₁,hv₂⟩ hm
      change merged a = assemble f.1 f.2 (merged a') at he
      rw [← he]
      exact hfold
    · have hc : comparisons a = comparisons a'+1 := by
        rcases a with ⟨a,b⟩
        cases a with
        | empty => exact (hm (Or.inl rfl)).elim
        | node k x l r =>
          cases b with
          | empty => exact (hm (Or.inr rfl)).elim
          | node j y l' r' => simp only [comparisons,a',abstractMerge,merge]; split <;> rfl
      rw [hcount]
      omega

-- Sketch: Iterate the prefix invariant. If the final state
-- were nonterminal, it would have saved all depth frames
-- while retaining strictly positive rank, contradicting the
-- initial public rank allowance.
theorem descended_ready (x : Input) {orig : Logical} (h : Engine.Heap.Input (pairView (x,0)) orig)
    (ha : Valid key orig.1) (hb : Valid key orig.2) (hdepth : ranks orig ≤ depth x)
    (hframe : depth x ≤ (frames x).length) : DownInv x orig (depth x) (descended x) ∧ stop (descended x).1 := by
  have hall (i : Nat) : DownInv x orig i ((List.range i).foldl downStep (x,0)) := by
    induction i with
    | zero => exact down_start x h ha hb
    | succ i ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact down_step ih hdepth hframe
  have hd := hall (depth x)
  change DownInv x orig (depth x) (descended x) at hd
  refine ⟨hd,?_⟩
  by_contra hn
  obtain ⟨a,fs,ha,hv₁,hv₂,hfs,hb,hfold,hcmp⟩ := hd.represented
  let law := merge_represents key
  have hm : ¬ (abstractMerge key).done a := fun hs => hn ((law.test _ _ ha).mpr hs)
  have hdrop := (abstractMerge_solves key).drop a ⟨hv₁,hv₂⟩ hm
  change ranks ((abstractMerge key).child a) < ranks a at hdrop
  have hf := hd.full hn
  omega

-- Sketch: At the terminal descent the remaining logical
-- merge compares no keys, so the number of saved frames is
-- exactly the comparison count of the original merge.
theorem descended_count (x : Input) {orig : Logical} (h : Engine.Heap.Input (pairView (x,0)) orig)
    (ha : Valid key orig.1) (hb : Valid key orig.2) (hdepth : ranks orig ≤ depth x)
    (hframe : depth x ≤ (frames x).length) : (descended x).2 = comparisons orig := by
  obtain ⟨hd,hstop⟩ := descended_ready x h ha hb hdepth hframe
  obtain ⟨a,fs,ha,hv₁,hv₂,hfs,hb,hfold,hcmp⟩ := hd.represented
  have hm := ((merge_represents key).test _ _ ha).mp hstop
  have hc : comparisons a = 0 := by
    rcases a with ⟨a,b⟩
    rcases hm with hm | hm
    · change a = .empty at hm
      subst a; simp [comparisons,merge]
    · change b = .empty at hm
      subst b; cases a <;> simp [comparisons,merge]
  rw [hc,add_zero] at hcmp
  exact hcmp

end Engine.Library.HeapWords
