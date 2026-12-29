import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Run
import BlockFlow.Ipm.Nonlinear.Reachable.Funding

/-! # Public logarithmic fuel for every guarded raw refinement

The numeric initial bound depends only on the data scale, scheduled
accuracy and sparse family shape. The existing cutoff and response
box therefore satisfy the uniform regularizer query limits, without
the hierarchy's quality event. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Regularizer

open Gen Driver Loop Raw Saddle Rbcd Rbcd.Budget Cache
open Reachable

variable {I : BlockInstance}

noncomputable def publicFuel (d : Problem I) (a : Nat) :=
  (cutDegree a + 32) * scaleBits d.R

-- Sketch: The initial budget is between one and B^(j+20).
-- The sum of two cutoff radii and the response radius plus one
-- is at most 2348 times that budget, fitting twelve further powers.
theorem job_limits {d : Problem I} {a : Nat} (j : Job d a)
    {phase : Phase} {r : Nat} (hs : GammaInv d.schedule (.active phase r j.state))
    (data : Data ℝ (saddle d a j.ok j.cuts).N (saddle d a j.ok j.cuts).p
      (saddle d a j.ok j.cuts).q)
    (cols : Fin (saddle d a j.ok j.cuts).p → ColumnTree ℝ (saddle d a j.ok j.cuts).q)
    (FCall : ∀ i, BlockSolver.Arithmetic.BlockCall (saddle d a j.ok j.cuts) i ℝ) :
    Limits (publicFuel d a) (jobProgram j data cols FCall) := by
  let c := NumericJob.ofJob j
  let U := (config d a j.ok j.cuts).initial
  let B := dyadicScale d.R
  have hu : 1 ≤ U := NumericJob.initialBound_one c
  have hU : U ≤ B^(cutDegree a+20) := (NumericJob.envelope c hs).U_upper
  have hB : 2 ≤ B := d.data.two_le.trans (le_dyadicScale d.R)
  have hcap : (exponentCap (publicFuel d a) : ℝ) = B^(cutDegree a+32) := by
    unfold exponentCap publicFuel B
    rw [dyadicScale_pow,Nat.cast_pow,Nat.cast_ofNat]
  constructor
  · change 0 ≤ cutoff U
    unfold cutoff
    positivity
  · change cutoff U ≤ Refine.responseBound U
    unfold Refine.responseBound cutoff
    linarith
  · change cutoff U+(Refine.responseBound U+cutoff U)+1 ≤ _
    rw [hcap]
    calc
      _ ≤ 2348*U := by unfold Refine.responseBound cutoff; linarith
      _ ≤ B^(12+(cutDegree a+20)) :=
        mul_le_power (by linarith) (constant_le_power hB (by norm_num)) hU (by linarith)
      _ = _ := by congr 1; omega

end BlockFlow.Ipm.Nonlinear.Execution.Regularizer
