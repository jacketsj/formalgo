import BlockFlow.Ipm.Nonlinear.Cache.Live.Stored
import BlockFlow.Ipm.Nonlinear.Cache.Live.Response

/-! # Grouped guarded response on the common stored trial grid -/
namespace BlockFlow.Ipm.Nonlinear.Cache.Live

open BlockFlow.Rbcd BlockFlow.Ipm.Nonlinear.Refine

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ)

-- Sketch: solve at the tighter stored tolerance using exactly the
-- same grouped callback proof. The stored rounding theorem then
-- supplies the original call interface on the unchanged trial budget.
theorem stored_grouped_callApprox (hk : BlockWidth I k) (n : Nat)
    (hn : 2^storedBits c k ≤ n) (approx : Response c.saddle)
    (himpl : GroupedImplementation c k (storedTolerance c k) approx) :
    CallApprox c k (storedResponse c n approx) :=
  stored_callApprox c k hk n hn approx
    (approxAt_of_grouped c k (storedTolerance c k) (storedTolerance_pos c k hk) hk approx himpl)

end BlockFlow.Ipm.Nonlinear.Cache.Live
