import Engine.FlagRetry
import MachineKit.MobileOutput
import MachineKit.IterationBound

/-!
# A retry invariant from one callback bound

The old buffer can survive a step, or a fresh buffer is computed
from one slice of the original tape. No later call receives the old
buffer as input. Consequently the size estimate for one callback
suffices throughout the loop.
-/

namespace Engine.FlagRetry

open MachineKit.Control Engine.SlicedRetry

variable {P A : Type} [Layout P] [Layout A]

-- Sketch: The header is preserved, the slice length is an input
-- field and every tape word is an original word or zero.
theorem argument_size {m : Nat} {x : Input P} (hx : SizeOK m x) (i : Nat) :
    SizeOK m (argument x i) := by
  obtain ⟨hp, ht⟩ := SizeOK.pair_iff.mp hx
  obtain ⟨hw, hs⟩ := SizeOK.pair_iff.mp (SizeOK.pair_iff.mp ht).2
  have hl := SizeOK.nat_iff.mp hw
  obtain ⟨_, hb⟩ := SizeOK.list_iff.mp hs
  refine SizeOK.pair_iff.mpr ⟨hp, SizeOK.list_iff.mpr ⟨?_, ?_⟩⟩
  · simpa [argument, slice] using hl
  · intro v hv
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    unfold SlicedRetry.read
    by_cases hn : j + x.2.2.1 * i < x.2.2.2.length
    · simp only [List.getD, List.getElem?_eq_getElem hn, Option.getD_some]
      exact hb _ (List.getElem_mem _)
    · simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_gt hn), Option.getD_none]
      exact (Nat.zero_le _).trans_lt hl

variable {f : P × List Nat → A × Nat} (b : OutputBound f)

def live (m i : Nat) (z : State P A) :=
  SizeOK m z.1.1 ∧ SizeOK (b.cap.eval m 0) z.1.2 ∧ z.2 < m + i

theorem live_step {m i : Nat} {z : State P A} (hz : live b m i z) :
    live b m (i + 1) (IndexedController.next (step f) z) := by
  refine ⟨hz.1, ?_, ?_⟩
  · change SizeOK _ (step f z.1.1 z.1.2 z.2)
    unfold step
    split
    · exact hz.2.1
    · exact b.size (argument_size hz.1 _)
  · change z.2 + 1 < m + (i + 1)
    have := hz.2.2
    omega

def iterationBound (price : State P A → Nat) :
    IterationBound (Kernel.call (IndexedController.next (step f)) price) where
  cap := b.cap.join (Envelope.linear 1)
  inv := live b
  start := by
    intro m z hz
    obtain ⟨hs, ht⟩ := SizeOK.pair_iff.mp hz
    obtain ⟨hx, hy⟩ := SizeOK.pair_iff.mp hs
    exact ⟨hx, hy.widen (b.cap.covers _ _), SizeOK.nat_iff.mp ht⟩
  step := by
    intro m i z y k hz hr
    obtain ⟨rfl, _⟩ := hr
    exact live_step b hz
  fits := by
    intro m i z _ hz
    have hh := b.cap.mono (m := m) le_rfl (Nat.zero_le i)
    refine SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hz.1.widen ?_, hz.2.1.widen ?_⟩,
      SizeOK.nat_iff.mpr ?_⟩
    · exact (b.cap.covers _ _).trans (le_max_left _ _)
    · exact hh.trans (le_max_left _ _)
    · exact hz.2.2.trans_le (by simp [Envelope.join, Envelope.linear])

end Engine.FlagRetry
