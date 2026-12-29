import BlockFlow.Impl.Finite.ParameterMetric
import Engine.FixedGridFlatTrialWork

/-! Word bounds for the accepted finite solver buffer. Each
attempt's coordinate cap holds on every tape, including rejected
and incomplete attempts. The retry result, when present, is one
of these buffers. -/

namespace Engine.FixedGrid.Storage.Attempt

open Engine

/-- The completed flat trial has the same coordinate bound as all
its prefixes, independently of the final residual verdict. -/
-- Sketch: Use the actual tape length and zero initialization in
-- the existing prefix coordinate invariant.
theorem result_coordinates (x : Input) {s b : ℕ} (h : Limits x.1.1 s b) :
    CoordinatesWithin (2^b) (result x).1 := by
  let z := tape (Begin.build x.1.1, x.1.2)
  exact flatPrefix_coordinates z _ (initial x.1.1 _) h.price h.response (z.1.1.length/2)

end Engine.FixedGrid.Storage.Attempt

namespace Engine.FixedGrid.Storage.Retry

open Engine

/-- Whenever retry produces an accepted buffer, that particular
buffer meets the public coordinate cap, with arbitrary tape. -/
-- Sketch: Induct over the retry loop. An accepted state is kept,
-- and a newly accepted one is the output of a bounded attempt.
theorem observe_coordinates (x : Input) {s b : ℕ} (h : Attempt.Limits x.1.1 s b)
    {z : Storage.Dynamic} (hz : SlicedRetry.observe (result x) = some z) :
    CoordinatesWithin (2^b) z := by
  have one (i : ℕ) : CoordinatesWithin (2^b) (call (SlicedRetry.argument x i)).1 :=
    Attempt.result_coordinates (BitAttempt.expand (trial (SlicedRetry.argument x i))) h
  have loop (is : List ℕ) (y : Dynamic × Bool)
      (hy : y.2=true → CoordinatesWithin (2^b) y.1) :
      let v := is.foldl (SlicedRetry.step call x) y
      v.2=true → CoordinatesWithin (2^b) v.1 := by
    induction is generalizing y with
    | nil => exact hy
    | cons i is ih =>
      apply ih
      unfold SlicedRetry.step
      split
      · exact hy
      · intro _
        exact one i
  have hloop := loop (List.range x.2.1) (default,false) (by simp)
  change (result x).2=true → CoordinatesWithin (2^b) (result x).1 at hloop
  unfold SlicedRetry.observe at hz
  split at hz
  · rename_i hp
    exact Option.some.inj hz ▸ hloop hp
  · contradiction

end Engine.FixedGrid.Storage.Retry

namespace BlockFlow.Impl.Finite.AttemptSpec

open Engine Engine.FixedGrid Engine.FixedGrid.Storage BlockFlow.Rbcd

variable {S : SaddleSystem} {b : ℕ} (c : AttemptSpec S (2^b))

/-- Return coordinates of the actual observed solver buffer have
uniform word size, with no assumption about good random draws. -/
-- Sketch: Apply the retry output bound to the existing public
-- parameter and support limits of the exact prepared attempt.
theorem solve_coordinates (h : c.Sized) (r : ℕ) (xs : List (Fin 2))
    {z : Storage.Dynamic} (hz : c.solve r xs = some z) :
    CoordinatesWithin (2^c.arithmeticBits) z :=
  Retry.observe_coordinates (c.retryInput r xs) (c.limits h) hz

/-- Both numbered coordinate readers use the same bounded buffer. -/
-- Sketch: Apply the stored primal and price read bounds at their
-- respective finite indices.
theorem solve_coordinateReads (h : c.Sized) (r : ℕ) (xs : List (Fin 2))
    {z : Storage.Dynamic} (hz : c.solve r xs = some z) :
    (∀ i, magnitude ((coordinates S z).1 i) ≤ 2^c.arithmeticBits) ∧
      (∀ j, magnitude ((coordinates S z).2 j) ≤ 2^c.arithmeticBits) := by
  have he := c.solve_coordinates h r xs hz
  exact ⟨fun i => he.readPrimal i.val,fun j => he.readPrice j.val⟩

end BlockFlow.Impl.Finite.AttemptSpec
