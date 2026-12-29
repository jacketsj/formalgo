import BlockFlow.Ipm.Nonlinear.Raw.Record

/-! # Local oracle accounting for every executed job -/
namespace BlockFlow.Ipm.Nonlinear.Raw

open Rbcd BlockSolver Oracle OracleWork Driver Spec

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Job d a)

local notation "S" => saddle d a j.ok j.cuts
local notation "U" => config d a j.ok j.cuts
local notation "H" => safe d j.ok (qualityCert d a) j.cuts

-- Sketch: The dimension estimate uses only the fixed block partition.
-- The guard covers the numerical precision even for bad cut samples.
theorem priced_response (r : Fin (S).N → ℝ) (v : Fin (S).p → ℝ)
    (i : Fin (S).q) {k' : ℕ} (index : Fiber S i ≃ Fin k')
    (cost : CostCall ℝ k') (hc : CostSpec H j.ok.scale i index cost)
    (hCost T : ℕ) (hH : hCost ≤ Work.bitBudget d a) (hp : ∀ z, (cost z).Within (opFee hCost) T) :
    let m := sourceResponseM H j.ok.scale i index cost r v
      (Refine.responseBound (U).initial)
      (Refine.rootError (U).initial (width I) (U).b) (U).radius (U).lip
    m.Within (opFee hCost) (responseFee (width I) (Work.bitBudget d a) T) ∧
      decodeResponse r (evalExact m) =
        response d j.ok (qualityCert d a) j.cuts (cutOverlap d.R) (width I) r v i := by
  have hd : (S).blockDim i ≤ width I :=
    Refine.system_blockDim_with (eC := Ipm.Saddle.coordNum I) (eP := Ipm.Saddle.cutNum I j.cuts.length)
      (eB := Ipm.Saddle.blockNum I) j.state.y j.state.st H j.ok.scale (Block.width I) i
  have hlocal : k' ≤ width I := by
    have he := layout_dim index
    rw [dim_eq] at he
    omega
  exact reference_response_priced H j.ok.scale i index cost hc r v _ _ _ _
    (width I) (Work.bitBudget d a) hCost T (le_max_left _ _) hlocal (Work.bitBudget_pos d a)
    (j.fits.precision i) hH hp

end BlockFlow.Ipm.Nonlinear.Raw
