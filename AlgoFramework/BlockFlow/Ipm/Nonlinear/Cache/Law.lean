import BlockFlow.Ipm.Nonlinear.Cache.Attempt

/-!
# Exact tape law of the cached retries

The deterministic attempt/retry equivalence identifies the scalar
method's interpretation with the capped retry PMF. This proof
also accounts for exhausted responses and failed acceptance.
-/
namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Rbcd Engine.Stochastic Engine.Independent BlockFlow.Gen

-- Sketch: Push the pointwise retry simulation through the PMF map.
theorem Program.retryM_law {S : SaddleSystem} {p : Program S ℝ} {resp : Refine.Response S}
    (hp : p.Rep resp) (D K t : ℕ) [NeZero D] (a : ℝ) :
    (tapePMF (Law.uniform (Refine.Trial D K)) (2*t)).map
      (fun gs => evalExact (p.retryM (Cap.limit K a) gs)) =
      (Cap.draw (p.process resp D) (p.charge D) (0,0) (Algo.Passes S p.eta) a K t).map
        (Option.map Subtype.val) := by
  unfold Cap.draw
  rw [PMF.map_comp]
  apply congrArg (PMF.map · (tapePMF (Law.uniform (Refine.Trial D K)) (2*t)))
  funext gs
  exact p.retryM_spec hp a gs

end BlockFlow.Ipm.Nonlinear.Cache
