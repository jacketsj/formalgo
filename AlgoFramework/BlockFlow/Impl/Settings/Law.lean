import BlockFlow.Impl.Settings.ReducedWork
import BlockFlow.Ipm.Driver.RowPayloads

/-!
# Conditional success for rational settings

The new deterministic parameters and trial plan fit the same two
prepaid guards. At every successful represented cut family, with
any duplicate-free order of its row vertices, the existing numerical
refinement guarantee applies to these rationally parameterized trials.
-/

namespace BlockFlow.Impl.Settings

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Driver.LinearProblem BlockFlow.Ipm.Loop
open BlockFlow.Ipm.PriceRep BlockFlow.Approx.Level BlockFlow.Impl.Runtime
open BlockFlow.Impl.Stage BlockFlow.Impl.Sampling BlockFlow.Impl.Online BlockFlow.Algo
open BlockFlow.MaxFlow
open scoped ENNReal

variable {I : BlockInstance} (d : LinearProblem I)
variable {p : Phase} {r : ℕ} {s : IpmState I}
variable (hJ : I.J = I.m) (hK : I.K = I.m) (hL : d.L = 1) (hε : d.ε = 1)
variable (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s)
variable (cuts : List (Finset (Fin (I.n + I.m)))) (a : ℕ)
variable (hc : CutCoords.SparseGuarantee (splitGraph I.G)
  (splitWeights I (trimState s (d.multipliers s)).X) cuts (cutQuality d.R a)
  (cutOverlap d.R))
variable (xs : Vector (List (Fin (I.n + I.m))) cuts.length)

include hJ hK hL hε hs hc

/-- The actual model ticket law agrees with the prepared call on the
supplied row order and fresh trial tape. -/
-- Sketch: Substitute the public solver-plan equality and erase
-- the proof-carrying call into the same ticket fields.
theorem reduced_tape_eq :
    Kernel.tape (chosenRetries d.R a) ⟨cuts.length, xs⟩
      (modelOptions a (reducedShape d r cuts.length)) =
      d.payloads (reducedCall d hJ hL hε hs cuts a hc) xs (chosenRetries d.R a) := by
  let c := reducedCall d hJ hL hε hs cuts a hc
  have he := reducedCall_plan d hs cuts a hc hJ hK hL hε
  change c.plan = shapePlan a (reducedShape d r cuts.length) at he
  unfold modelOptions
  rw [← he]
  rfl

/-- Conditional numerical success when the supplied represented row
family has the required sparse quality and overlap. -/
-- Sketch: Convert to the prepared tape law, use the existing
-- row-order-independent numerical theorem, then show the exact
-- capped method agrees on every supported tape.
theorem reduced_tape_almost (hxs : Layout.Rows cuts xs) (sz : (I.n + I.m : ℝ) ≤ d.R)
    {hCost budget : ℕ} (hb : d.refinementAllowance a hCost ≤ (budget : ℝ)) :
    Almost (Kernel.tape (chosenRetries d.R a) ⟨cuts.length, xs⟩
      (modelOptions a (reducedShape d r cuts.length)))
      (fun u => d.Improved s (evalExact (limited d.context (view s) hCost budget d.depth u)))
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ chosenRetries d.R a)) := by
  rw [reduced_tape_eq d hJ hK hL hε hs cuts a hc xs]
  let c := reducedCall d hJ hL hε hs cuts a hc
  have hf := reducedCall_work d hJ hL hε hs cuts a hc sz hCost
  have ht : c.refineCost (chosenRetries d.R a) hCost ≤ budget := by exact_mod_cast hf.2.trans hb
  refine (d.payloads_almost c xs hs rfl hxs _).monoOn ?_
  intro u hu himp
  rw [payloads, PMF.support_map] at hu
  obtain ⟨gs, hgs, rfl⟩ := hu
  rw [d.improve_eq c _ rfl] at himp
  rw [d.limited_payload c _ rfl hxs _ ht hgs]
  exact himp

omit hJ hK hL hε hs hc

/-- The rational shape model realizes the complete modular max-flow
settings contract, with the original scalar and fair-bit allowances. -/
-- Sketch: Both dimensions and scale factors are fixed by the singleton
-- reduction. Guard success follows from the actual trial-bit bound,
-- and the conditional tape theorem yields the required improvement.
theorem modelOptions_ok (a : ℕ) : SettingsOK a (modelOptions a) := by
  intro P F hF hcap I d hCost budget limit hb hl p r s hs cuts xs hx hc
  have sz := P.reduced_graphSize_le F hF hcap
  have hJ : I.J = I.m := rfl
  have hK : I.K = I.m := rfl
  have hL : d.L = 1 := rfl
  have hε : d.ε = 1 := rfl
  have ht : (modelOptions a ⟨I.m, scaleBits d.R, r + 1, cuts.length⟩).cost
      (chosenRetries d.R a) ≤ limit :=
    (reduced_shape_bits_le d hJ hL hε hs cuts a hc hK sz hb).trans hl
  rw [Kernel.guarded, if_pos ht]
  exact reduced_tape_almost d hJ hK hL hε hs cuts a hc xs hx sz hb

end BlockFlow.Impl.Settings
