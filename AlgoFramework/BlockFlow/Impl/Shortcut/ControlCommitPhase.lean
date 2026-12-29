import BlockFlow.Impl.Shortcut.ControlLocalRun
import BlockFlow.Impl.Shortcut.ControlNotifyRun

/-! The two phase changes of one global elimination isolate
its selected vertex and commit all endpoint notifications.
The physical active-bit update has precisely the logical
`Function.update` effect. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library Engine.Library.ShortcutControlWords Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

variable {V : Type} [DecidableEq V] {k : Nat}

-- Sketch: At degree zero the local phase performs the
-- single active-bit write and starts the notification pass.
theorem finish_local (x : WordState) (hp : phase x=2) (hd : degree (store x) (vertex x)=0) : reverseStep x=donePair x := by
  rw [local_step_eq x hp]
  unfold ShortcutControlWords.pairStep donePair
  dsimp only
  rw [if_pos hd]

-- Sketch: The selected original vertex's index is in the
-- active vector. Setting that coordinate to zero changes
-- precisely its logical active bit, including vertices
-- outside the original active prefix.
theorem active_remove {idx : V ↪ Fin k} {x : WordState} {on : V → Bool} (h : activeRep idx x on)
    (hlen : (active x).length=vertices x) {v : V} (hv : on v=true) (hvertex : vertex x=(idx v).val) :
    activeRep idx (donePair x) (Function.update on v false) := by
  have ⟨hidx,_⟩ := (h v).mpr hv
  intro w
  change ((idx w).val < vertices x ∧ Coordinates.read ((active x).set (vertex x) 0) (idx w).val=1) ↔ Function.update on v false w=true
  rw [hvertex]
  by_cases hw : w=v
  · subst w
    have hlt : (idx v).val < (active x).length := hlen.symm ▸ hidx
    simp [Coordinates.read,List.getElem?_set_self hlt]
  · have hne : (idx v).val ≠ (idx w).val := fun he => hw (idx.injective (Fin.ext he.symm))
    rw [Function.update_of_ne hw]
    unfold Coordinates.read
    rw [List.getElem?_set_ne hne]
    exact h w

-- Sketch: Once the notification cursor has exhausted its
-- buffer, the next step returns to selection, or marks the
-- controller done if no active original remains.
theorem finish_notify (x : WordState) (hp : phase x=3) (he : notificationCursor x=notificationCount x) : reverseStep x=endPhase x := by
  simp [reverseStep,reversePushNeeded,needPop,plainStep,hp,he,endPhase]

end BlockFlow.Impl.Shortcut.StoreWords
