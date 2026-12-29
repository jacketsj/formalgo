import Engine.Library.IndexReach.Basic

/-!
# Reachability result size on arbitrary array views

Even a malformed endpoint can only cause an out-of-range set, which
leaves length unchanged. The caller can price a subsequent scan using
the original vertex count.
-/

namespace Engine.Library.IndexReach.Network

variable (g : Network)

-- Sketch: The only change to the mark table is a point write.
theorem advance_length (a : Links) (z : State) :
    (g.advance a z).1.length = z.1.length := by
  unfold advance
  dsimp only
  split
  · rfl
  split
  · rfl
  split <;> simp

-- Sketch: Iterate the one-step identity, then inspect the allocation.
theorem explore_length : g.explore.length = g.n := by
  have aux (k : Nat) :
      ((g.advance g.build)^[k] (g.start g.build)).1.length = g.n := by
    induction k with
    | zero => simp [start]
    | succ k ih => rw [Function.iterate_succ_apply', g.advance_length, ih]
  exact aux g.ticks

end Engine.Library.IndexReach.Network
