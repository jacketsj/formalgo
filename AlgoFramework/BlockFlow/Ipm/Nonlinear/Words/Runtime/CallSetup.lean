import BlockFlow.Ipm.Nonlinear.Words.Runtime.Backend
import BlockFlow.Ipm.Nonlinear.Words.Runtime.PrimalBuild
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Setup
import BlockFlow.Ipm.Nonlinear.Cache.Live.StoredGrouped

/-! # One common grid for a live nonlinear driver call

Set the precision before choosing the response implementation.
The selector, estimates, predictor, writes and rounded block
coordinates are all interpreted at this same scale. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Ipm.Saddle
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Ipm.Nonlinear.Cache.Live

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    (c : Call d q overlap) (hk : BlockWidth I k)

noncomputable def bits :=
  max (storedBits c k) (Setup.bits (ofCall c k hk (callResponse c) (exact_callApprox c k)))

structure Local (c : Call d q overlap) (hk : BlockWidth I k) where
  n : ℕ
  enough : 2^bits c hk ≤ n
  response : Response c.saddle
  grouped : GroupedImplementation c k (storedTolerance c k) response
  block : BlockHandler
  evaluate : FinalCheck.Provider

namespace Local
variable {c hk} (l : Local c hk)

theorem approximate : CallApprox c k (storedResponse c l.n l.response) :=
  stored_grouped_callApprox c k hk l.n
    ((Nat.pow_le_pow_right (by decide : 0<2) (le_max_left _ _)).trans l.enough)
    l.response l.grouped

noncomputable def trial := ofCall c k hk (storedResponse c l.n l.response) l.approximate

theorem grid : 2^Setup.bits l.trial ≤ l.n :=
  (Nat.pow_le_pow_right (by decide : 0<2)
    (le_max_right (storedBits c k) (Setup.bits l.trial))).trans l.enough

noncomputable def precision := l.trial.grid l.n (Setup.sample_grid l.grid)
noncomputable def layout := Setup.layout l.trial l.n
noncomputable def program := Setup.program l.trial l.n (PrimalTable.canonical c.saddle l.n)
  l.block l.evaluate

structure Ready : Prop where
  block : BlockReady l.precision l.n l.layout l.block
  evaluate : FinalCheck.FAccurate l.precision l.n l.layout l.evaluate

noncomputable def service (h : l.Ready) : Service c hk where
  response := storedResponse c l.n l.response
  approximate := l.approximate
  program := l.program
  installed := Setup.installed l.grid (PrimalTable.canonical_rep c.saddle l.n) h.block h.evaluate

end Local
end BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
