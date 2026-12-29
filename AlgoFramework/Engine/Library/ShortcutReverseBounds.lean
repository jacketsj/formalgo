import Engine.Library.ShortcutReverse
import Engine.Library.ShortcutSeedWords

/-! The reverse snapshot read changes no allocation or
store bound. A two-vertex equal-key regression demonstrates
that the forward and reverse cursors select different roots. -/

namespace Engine.Library.ShortcutControlWords

open Engine Engine.Library.ShortcutStoreWords

-- Sketch: The changed push and the pop both preserve the
-- arc store; each ordinary phase retains the same capacity.
theorem reverse_shape (x : State) (h : used (store x) ≤ (slots (store x)).length) :
    vertices (reverseStep x) = vertices x ∧ (slots (store (reverseStep x))).length = (slots (store x)).length ∧
      used (store (reverseStep x)) ≤ (slots (store (reverseStep x))).length := by
  unfold reverseStep
  split
  · exact ⟨rfl,rfl,h⟩
  · split
    · exact ⟨rfl,rfl,h⟩
    · unfold plainStep
      split_ifs <;> try exact ⟨rfl,rfl,h⟩
      unfold pairStep
      dsimp only
      split_ifs with hdeg hi hdead_i hj hdead_j hroom <;> try exact ⟨rfl,rfl,h⟩
      refine ⟨rfl,splice_slots _ _ _,?_⟩
      change used (splice (store x) (inHead (store x) (vertex x)) (outHead (store x) (vertex x))) ≤ (slots (splice _ _ _)).length
      rw [splice_slots]
      exact (splice_used _ _ _).trans hroom.1

theorem reverse_result_shape (x : State) (h : used (store x) ≤ (slots (store x)).length) :
    vertices (reverseResult x) = vertices x ∧ (slots (store (reverseResult x))).length = (slots (store x)).length ∧
      used (store (reverseResult x)) ≤ (slots (store (reverseResult x))).length := by
  have hrun (j : Nat) (x : State) (h : used (store x) ≤ (slots (store x)).length) :
      vertices (Countdown.run flag reverseStep j x) = vertices x ∧
      (slots (store (Countdown.run flag reverseStep j x))).length = (slots (store x)).length ∧
      used (store (Countdown.run flag reverseStep j x)) ≤ (slots (store (Countdown.run flag reverseStep j x))).length := by
    induction j generalizing x with
    | zero => exact ⟨rfl,rfl,h⟩
    | succ j ih =>
      unfold Countdown.run
      split
      · obtain ⟨hv,hl,hu⟩ := reverse_shape x h
        obtain ⟨hv',hl',hu'⟩ := ih (reverseStep x) hu
        exact ⟨hv'.trans hv,hl'.trans hl,hu'⟩
      · exact ⟨rfl,rfl,h⟩
  exact hrun _ _ h

def tieSeed : State := seed (2,0,0,2,empty 6 0)

def topLabel (x : State) : HeapWords.Item := (HeapWords.read x.1.2.2.1 x.1.2.1).1.2

-- Sketch: Equal degree is resolved in favor of the newly
-- inserted first merge argument. Forward seeding visits
-- 0 then 1, whereas the source's right-to-left batch visits
-- 1 then 0. The physical roots therefore distinguish them.
theorem equal_key_regression : topLabel (step (step tieSeed)) = (1,0) ∧ topLabel (reverseStep (reverseStep tieSeed)) = (0,0) := by decide

end Engine.Library.ShortcutControlWords
