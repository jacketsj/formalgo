import BlockFlow.MaxFlow.Online.ServiceSpec
import BlockFlow.Ipm.Driver.RowPayloads

/-!
# The original sampling law implements the modular contracts
-/

namespace BlockFlow.Impl.Sampling

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Ipm.Driver BlockFlow.Ipm.Driver.LinearProblem BlockFlow.Ipm.Loop
  BlockFlow.Ipm.PriceRep BlockFlow.Approx.Level BlockFlow.Impl.Runtime
  BlockFlow.Impl.Stage BlockFlow.Impl.Online BlockFlow.MaxFlow

-- Sketch: The model enumerates every sampled set without repeats.
theorem families_ok (a : ℕ) : FamiliesOK a (families a) := by
  intro r hw
  rw [families, dif_pos hw]
  apply Almost.map
  refine (oracleLaw_almost (splitGraph r.graph) hw (a + 1)).monoOn ?_
  intro cs _ hc
  exact ⟨cs, enumerate cs, rfl, enumerate_rows _, hc⟩

-- Sketch: The selected settings meet the bit guard. Use the
-- numerical theorem with precisely the supplied order of each row.
theorem options_ok (a : ℕ) : SettingsOK a (options a) := by
  intro P F hF hcap I d hCost budget limit hb hl p r s hs cuts xs hx hc
  have sz := P.reduced_graphSize_le F hF hcap
  have ht : (options a ⟨I.m, scaleBits d.R, r + 1, cuts.length⟩).cost
      (chosenRetries d.R a) ≤ limit :=
    (d.shape_bits_le sz hb hs cuts hc).trans hl
  rw [Kernel.guarded, if_pos ht]
  exact d.rowPayloads_almost a hs cuts hc xs hx sz hb

end BlockFlow.Impl.Sampling
