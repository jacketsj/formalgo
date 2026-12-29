import BlockFlow.Ipm.Driver.RawPayloads

/-!
# Conditional solver trials using the provider's row order

Each cut may be enumerated in any order without repetitions.
The numerical system is charged and verified using that particular
enumeration. There is no sorting or canonicalization step.
-/

namespace BlockFlow.Ipm.Driver.LinearProblem

open Engine BlockFlow.Spec BlockFlow.Ipm.Loop BlockFlow.Ipm.Start
  BlockFlow.Gen.Curvature BlockFlow.Impl BlockFlow.Impl.Stage
open scoped ENNReal

variable {I : BlockInstance} (d : LinearProblem I) {T A : Type}

open BlockFlow.Impl.Runtime BlockFlow.Algo BlockFlow.Gen

/-- A numerical input law for any raw hierarchy output. -/
noncomputable def rowPayloads (a r : ℕ) (cuts : List (Finset (Fin (I.n + I.m))))
    (xs : Vector (List (Fin (I.n + I.m))) cuts.length) :=
  let x := RefineShape.ofProblem I cuts.length
  let p := x.params (5 * d.schedule.gamma r) d.L d.ε (cutQuality d.R a)
  trials xs p (x.plan p (cutOverlap d.R)) (chosenRetries d.R a)

open BlockFlow.Ipm.PriceRep

variable {p : Phase} {r : ℕ} {s : IpmState I} (a : ℕ)
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s)
    (cuts : List (Finset (Fin (I.n + I.m))))
    (hc : CutCoords.SparseGuarantee (splitGraph I.G)
      (splitWeights I (trimState s (d.multipliers s)).X) cuts (cutQuality d.R a) (cutOverlap d.R))
    (xs : Vector (List (Fin (I.n + I.m))) cuts.length)

-- Sketch: The trim multiplies the scheduled error by five.
-- The remainder of the plan depends only on the public shape.
include hs hc in
theorem rowPayloads_eq :
    let c := prepareLinearCall d.curvature d.edges d.eps_pos d.eps_le d.w d.linear
      d.singleton hs (d.multipliers_ok hs) cuts (by linarith [cutQuality_one d.R a]) hc
    d.rowPayloads a r cuts xs = d.payloads c xs (chosenRetries d.R a) := by
  intro c
  rw [rowPayloads, RefineShape.params_eq, ← hs.gamma_eq]
  change trials xs c.params
    ((RefineShape.ofProblem I c.cuts.length).plan c.params c.overlap) _ = _
  rw [RefineShape.plan_eq c]
  rfl

-- Sketch: Use the family certificate solely in the proof. The exact
-- path stays inside the guard on every trial tape with positive mass.
include hs hc in
theorem rowPayloads_almost (hxs : Layout.Rows cuts xs) (sz : (I.n + I.m : ℝ) ≤ d.R)
    {hCost budget : ℕ} (hb : d.refinementAllowance a hCost ≤ (budget : ℝ)) :
    Almost (d.rowPayloads a r cuts xs)
      (fun u => d.Improved s (evalExact (limited d.context (view s) hCost budget d.depth u)))
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ chosenRetries d.R a)) := by
  rw [d.rowPayloads_eq a hs cuts hc xs]
  let h := d.multipliers_ok hs
  let c := prepareLinearCall d.curvature d.edges d.eps_pos d.eps_le d.w d.linear
    d.singleton hs h cuts (by linarith [cutQuality_one d.R a]) hc
  have hf := d.prepared_refinement_le sz a hCost hs h cuts hc
  have ht : c.refineCost (chosenRetries d.R a) hCost ≤ budget := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact le_trans (le_add_of_nonneg_left (by positivity)) (le_trans hf hb)
  refine (d.payloads_almost c xs hs rfl hxs _).monoOn ?_
  intro u hu himp
  rw [payloads, PMF.support_map] at hu
  obtain ⟨gs, hgs, rfl⟩ := hu
  rw [d.improve_eq c _ rfl] at himp
  rw [d.limited_payload c _ rfl hxs _ ht hgs]
  exact himp

end BlockFlow.Ipm.Driver.LinearProblem
