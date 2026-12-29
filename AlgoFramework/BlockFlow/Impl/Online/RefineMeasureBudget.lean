import BlockFlow.Impl.Online.RefineMeasured
import BlockFlow.Impl.Settings.HierarchyWidth

/-!
# Simplified structural allowance for live refinement

The retained hierarchy depth is linear in the public size logarithm.
Trim and sparse setup/update charges consequently add only a
linear-size logarithmic allowance, separate from the ticket service
and prepaid numerical scalar fee.
-/

namespace BlockFlow.Impl.Online

open Engine BlockFlow.Approx.Level BlockFlow.Impl.Runtime
open BlockFlow.Impl.Services BlockFlow.Impl.Settings

/-- The structural allowance outside the measured numerical
ticket is controlled by the actual runtime dimensions, public
level logarithm and the prepaid scalar/control fee. -/
-- Sketch: Expand the trim and sparse dispatch reserves. Substitute
-- the exact public level-count formula and collect nonnegative
-- terms into the common graph-size product.
theorem refineMeasuredFee_le (a limit : ℕ) (scope : Services.Scope)
    (n m budget ell : ℕ) :
    refineMeasuredFee a limit scope n m budget ell ≤
      ticketStructuralFee a limit scope +
      600000*(ell+1)*(n+m+1) + 8*budget + 18*((a+15)*ell) := by
  unfold refineMeasuredFee trimWorkFee dispatchWorkFee buildReserve pointReserve
  rw [levelCountBound, bound_logCount]
  ring_nf
  omega

/-- If the public per-refinement fee has already been bounded by
a common graph-size envelope, the measured overhead has the
corresponding additive bound. -/
-- Sketch: Substitute the preceding explicit estimate.
theorem refineMeasuredFee_le_of (a limit : ℕ) (scope : Services.Scope)
    (n m budget ell B T : ℕ) (hb : budget ≤ B) (ht : ticketStructuralFee a limit scope ≤ T) :
    refineMeasuredFee a limit scope n m budget ell ≤
      T+600000*(ell+1)*(n+m+1)+8*B+18*((a+15)*ell) := by
  exact (refineMeasuredFee_le a limit scope n m budget ell).trans
    (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right ht _) (Nat.mul_le_mul_left 8 hb)) _)

end BlockFlow.Impl.Online
