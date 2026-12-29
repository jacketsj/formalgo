import Engine.Library.ShortcutControlInspect
import Engine.Library.ShortcutReverse
import BlockFlow.Impl.Shortcut.StoreWordsPair

/-! In the local-pairing phase, each physical microstep
removes one stale head, executes one splice, or terminates
when the selected degree reaches zero. These deterministic
phase identities bridge the actual countdown to the exact
logical cleanup. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library Engine.Library.ShortcutControlWords Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

abbrev WordState := ShortcutControlWords.State

-- Sketch: Neither heap dispatch is active in phase two;
-- the next actual microstep is the local pair transition.
theorem local_step_eq (x : WordState) (hp : phase x=2) : reverseStep x = ShortcutControlWords.pairStep x := by
  rw [reverse_phase12 x (Or.inr hp)]
  unfold step needPush needPop plainStep
  simp [hp]

def localFrame (x : WordState) (j : Nat) (s : Store) : WordState :=
  (x.1,(fuel x-j,0,2,vertex x,vertices x,remaining x,seedCursor x,notificationCount x,0,
    pairs x,skipped x+j,pushes x,pops x,comparisons x),s,active x,touched x)

-- Sketch: The stored local phase begins immediately after
-- a successful pop or a completed splice, with a zero
-- notification-read cursor. Reassembling its fields gives
-- the same state.
theorem localFrame_zero (x : WordState) (hp : phase x=2) (hf : flag x=0) (hn : notificationCursor x=0) :
    localFrame x 0 (store x) = x := by
  rcases x with ⟨q,⟨⟨f,g,p,v,n,r,sc,tc,ti,a,b,c,d,e⟩,s,on,ts⟩⟩
  change p=2 at hp
  change g=0 at hf
  change ti=0 at hn
  subst p g ti
  rfl

-- Sketch: Cleanup ticks lower the countdown once and
-- increment the skipped counter once. The selected vertex
-- and notification prefix remain fixed.
theorem skipIn_frame (x : WordState) (j : Nat) (s : Store) :
    skipInStep (localFrame x j s) = localFrame x (j+1) (skipIn s (vertex x)) := by
  unfold skipInStep localFrame plain
  simp [fuel,flag,phase,vertex,vertices,remaining,seedCursor,notificationCount,notificationCursor,pairs,skipped,pushes,pops,comparisons,counts,store,active,touched,Nat.sub_sub,add_assoc]

theorem skipOut_frame (x : WordState) (j : Nat) (s : Store) :
    skipOutStep (localFrame x j s) = localFrame x (j+1) (skipOut s (vertex x)) := by
  unfold skipOutStep localFrame plain
  simp [fuel,flag,phase,vertex,vertices,remaining,seedCursor,notificationCount,notificationCursor,pairs,skipped,pushes,pops,comparisons,counts,store,active,touched,Nat.sub_sub,add_assoc]

-- Sketch: A nonzero incoming dead head is the first
-- branch available at positive selected degree.
theorem step_skipIn (x : WordState) (hp : phase x=2) (hd : 0 < degree (store x) (vertex x))
    (hh : inHead (store x) (vertex x) ≠ 0) (hl : (slot (store x) (inHead (store x) (vertex x))).1=0) :
    reverseStep x = skipInStep x := by
  rw [local_step_eq x hp]
  unfold ShortcutControlWords.pairStep skipInStep
  dsimp only
  rw [if_neg (Nat.ne_of_gt hd),if_neg hh,if_pos hl]

-- Sketch: Once incoming cleanup has reached a live head,
-- each nonzero outgoing dead head is removed before splicing.
theorem step_skipOut (x : WordState) (hp : phase x=2) (hd : 0 < degree (store x) (vertex x))
    (hi : inHead (store x) (vertex x) ≠ 0) (hl : (slot (store x) (inHead (store x) (vertex x))).1=1)
    (hj : outHead (store x) (vertex x) ≠ 0) (ho : (slot (store x) (outHead (store x) (vertex x))).1=0) :
    reverseStep x = skipOutStep x := by
  rw [local_step_eq x hp]
  unfold ShortcutControlWords.pairStep skipOutStep
  dsimp only
  rw [if_neg (Nat.ne_of_gt hd),if_neg hi,hl,if_neg (by decide : ¬ (1:Nat)=0),if_neg hj,if_pos ho]

-- Sketch: A skipped pointer leaves every degree cell
-- unchanged. Outgoing cleanup additionally leaves the
-- already-clean incoming live head and its slot unchanged.
theorem skip_degree (s : Store) (d : Bool) (v w : Nat) : degree (skip s d v) w = degree s w := by cases d <;> rfl

theorem skip_out_in (s : Store) (v w : Nat) : inHead (skipOut s v) w = inHead s w := rfl

theorem skip_out_slot (s : Store) (v h : Nat) : slot (skipOut s v) h = slot s h := rfl

end BlockFlow.Impl.Shortcut.StoreWords
