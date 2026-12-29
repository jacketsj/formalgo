import BlockFlow.Impl.Finite.RationalServiceBound
import Engine.RationalGuard

/-! Specialize exact guarded arithmetic to public rational width bounds. -/

namespace BlockFlow.Impl.Finite.RationalService
open Engine Engine.RationalWords BlockFlow.Gen

variable {x y z : ℚ} {W tag : ℕ}

-- Sketch: Check each operand and the computed result at the same cap.
theorem binary (hx : RatWidth W x) (hy : RatWidth W y) (hz : RatWidth W z)
    (h : Service.reply (tag,encode x,encode y) = Service.scalar (encode z)) :
    Guard.run (2^W,tag,encode x,encode y) = Service.scalar (encode z) := by
  refine (Guard.run_exact (x := (2^W,tag,encode x,encode y))
    (Guard.within_of_fits (width_fits hx) le_rfl)
    (Guard.within_of_fits (width_fits hy) le_rfl) ?_).trans h
  rw [h]
  exact Guard.within_of_fits (width_fits hz) le_rfl

theorem guard_add (hx : RatWidth W x) (hy : RatWidth W y) (hz : RatWidth W (x + y)) :
    Guard.run (2^W,1,encode x,encode y) = Service.scalar (encode (x + y)) :=
  binary hx hy hz (by simp [Service.reply,add_encode])

theorem guard_div (hx : RatWidth W x) (hy : RatWidth W y) (hz : RatWidth W (x / y)) :
    Guard.run (2^W,4,encode x,encode y) = Service.scalar (encode (x / y)) :=
  binary hx hy hz (by simp [Service.reply,div_encode])

end BlockFlow.Impl.Finite.RationalService
