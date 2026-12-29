import Engine.Library.ShortcutControlWord
import Engine.Library.ShortcutControllerBounds

/-! The reference queue batch inserts the tail before its
head. Initial vertex and completed notification cursors
therefore read the last occupied row backwards. All other
microsteps retain their original control and fixed storage. -/

namespace Engine.Library.ShortcutControlWords

open Engine Engine.Library MachineKit.Control

def reverseNotification (x : State) : Nat := Coordinates.read (touched x) (notificationCount x-1-notificationCursor x)

def reversePushNeeded (x : State) : Prop := (phase x=0 ∧ seedCursor x<vertices x) ∨
  (phase x=3 ∧ notificationCursor x<notificationCount x ∧ activeAt x (reverseNotification x))
instance (x : State) : Decidable (reversePushNeeded x) := inferInstanceAs (Decidable (_ ∨ _))

def reversePrepare (x : State) : (HeapWords.QueueState × HeapWords.Item) × Meta :=
  let v := if phase x=0 then vertices x-1-seedCursor x else reverseNotification x
  ((x.1,(v,ShortcutStoreWords.degree (store x) v)),x.2)

def reversePush (x : State) : State := pushFinish (HeapWords.pushResult (reversePrepare x).1,x.2)
def reverseStep (x : State) : State := if reversePushNeeded x then reversePush x else if needPop x then popStep x else plainStep x

def reverseResult (x : State) : State := Countdown.output fuel flag reverseStep x
def reverseController := Countdown.controller fuel flag reverseStep fee

-- Sketch: Reverse reading changes only the snapshot label;
-- the same physical push advances the existing counters.
theorem reverse_fuel (x : State) : fuel (reverseStep x) = fuel x-1 := by
  unfold reverseStep; split; rfl
  split; rfl
  unfold plainStep; split_ifs <;> try rfl
  unfold pairStep; dsimp only; split_ifs <;> rfl

theorem reverse_depth (x : State) : (reverseStep x).1.1 = x.1.1 := by
  unfold reverseStep; split; rfl
  split; rfl
  unfold plainStep; split_ifs <;> try rfl
  unfold pairStep; dsimp only; split_ifs <;> rfl

theorem reverse_phase12 (x : State) (hp : phase x=1 ∨ phase x=2) : reverseStep x = step x := by
  rcases hp with hp | hp <;> simp [reverseStep,step,reversePushNeeded,needPush,hp]

-- Sketch: Both selected indices fit the old frame, by
-- natural subtraction for the reverse seed or because a
-- reverse notification is a bounded array lookup.
theorem reverse_prepare_live {M : Nat} (x : State) (hm : 1 < M) (hx : SizeOK M x) : SizeOK M (reversePrepare x).1 := by
  obtain ⟨hq,hc,hs,_,ht⟩ := state_parts hx
  have hv : SizeOK M (if phase x=0 then vertices x-1-seedCursor x else reverseNotification x) := by
    split
    · have hn := (counts_bounds hc).2.2.2.2.1
      exact SizeOK.nat_iff.mpr (by omega)
    · exact ShortcutStoreWords.read_live _ _ hm ht
  have hd := ShortcutStoreWords.read_live _ (if phase x=0 then vertices x-1-seedCursor x else reverseNotification x) hm (ShortcutStoreWords.store_parts hs).2.2.2.2
  exact SizeOK.pair_iff.mpr ⟨hq,SizeOK.pair_iff.mpr ⟨hv,hd⟩⟩

-- Sketch: The old queue live-size bound applies to the
-- reverse snapshot just as it did to the forward one.
theorem reverse_push_live {M : Nat} (x : State) (hm : 1 < M) (hx : SizeOK M x) : SizeOK (M+2*x.1.1+5) (reversePush x) := by
  obtain ⟨hq,hc,hs,ha,ht⟩ := state_parts hx
  rcases counts_bounds hc with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄⟩
  let z := HeapWords.pushResult (reversePrepare x).1
  have hheap : SizeOK (M+2*x.1.1+1) z.1 := HeapWords.push_live _ hm (reverse_prepare_live x hm hx)
  have hcmp : z.2 ≤ x.1.1 := HeapWords.push_count _
  apply state_size (x := reversePush x) (hheap.widen (by omega)) _ (hs.widen (by omega)) (ha.widen (by omega)) (ht.widen (by omega))
  change SizeOK (M+2*x.1.1+5) (fuel x-1,flag x,phase x,vertex x,vertices x,remaining x,
    if phase x=0 then seedCursor x+1 else seedCursor x,notificationCount x,
    if phase x=3 then notificationCursor x+1 else notificationCursor x,pairs x,skipped x,pushes x+1,pops x,comparisons x+z.2)
  simp only [SizeOK.pair_iff,SizeOK.nat_iff]
  split_ifs <;> omega

theorem reverse_live {M : Nat} (x : State) (hm : 1 < M) (hx : SizeOK M x) : SizeOK (M+2*x.1.1+5) (reverseStep x) := by
  unfold reverseStep
  split
  · exact reverse_push_live x hm hx
  · split
    · exact popStep_live x hm hx
    · exact (plainStep_live x hm hx).widen (by omega)

-- Sketch: The same public countdown and fixed merge depth
-- bound all iterations of the corrected reverse cursor.
theorem reverse_solves : reverseController.Solves (fun x y => y=reverseResult x) fullWork :=
  Countdown.solves fuel flag reverseStep fee (fun x _ => reverse_fuel x) (fun x _ => by unfold fee; rw [reverse_depth])

end Engine.Library.ShortcutControlWords
