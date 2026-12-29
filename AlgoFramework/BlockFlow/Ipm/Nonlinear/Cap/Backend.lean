import BlockFlow.Ipm.Nonlinear.Cap.Charge
import BlockFlow.Ipm.Nonlinear.Oracle.Reference
import BlockFlow.Rbcd.BlockSolver.Arithmetic.Service

/-! # Block search with a hard limit on expensive updates

Each trial has its own charge budget and consumes fresh randomness.
The services evaluate F through the chosen local gradient interface.
-/
namespace BlockFlow.Ipm.Nonlinear.Cap

open Engine Refine Rbcd BlockSolver

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (k : ℕ)

noncomputable def services : Services c.saddle := fun r v i =>
  Arithmetic.implementation c.saddle i r v
    (Oracle.referenceBlockMap c.hyp c.active.ipm.1.tau_pos.le i)
    (Oracle.referenceBlockMap_spec c.hyp c.active.ipm.1.tau_pos.le i)

noncomputable def update := roundedResponse c k (services c)

/-- Maximum number of rounded solves on one attempt. -/
noncomputable def blockLimit := limit (callPlan c k).K (2 / (k : ℝ))

noncomputable def attemptLaw (t : ℕ) : PMF (Option c.Accepted) :=
  draw (process c k (update c k)) (charge c k) (0,0) (Algo.Passes c.saddle c.params.eta)
    (2 / (k : ℝ)) (callPlan c k).K t

-- Sketch: Apply the independent-trial result to exactly the process
-- used by the sampler. Its successful answers carry the residual proof.
theorem attemptLaw_almost (hk : BlockWidth I k) (t : ℕ) :
    Almost (attemptLaw c k t) (fun o => o ≠ none) (ENNReal.ofReal ((1/4 : ℝ)^t)) :=
  draw_almost _ _ _ _ _ _ (by positivity) (charge_le c k hk.1 _)
    (trial c k hk _ (rounded_callApprox c k hk (services c))) t

noncomputable def backend (d : Problem I) (q : ℝ) (overlap t k : ℕ)
    (hk : BlockWidth I k) : Solver d q overlap t where
  draw c := attemptLaw c k t
  almost c := attemptLaw_almost c k hk t

end BlockFlow.Ipm.Nonlinear.Cap
