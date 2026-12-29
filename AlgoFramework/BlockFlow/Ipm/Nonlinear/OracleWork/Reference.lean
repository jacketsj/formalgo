import BlockFlow.Ipm.Nonlinear.OracleWork.Source
import BlockFlow.Ipm.Nonlinear.OracleWork.Congruence

/-! # Charge the public mathematical block law

A priced local gradient provider need not be the pure mathematical
reference oracle. Nevertheless its rounded solver response is
exactly the same response as the public mathematical law. Thus the
operation price applies to a realization of that law. -/
namespace BlockFlow.Ipm.Nonlinear.OracleWork
open Engine BlockFlow.Spec Saddle Oracle Rbcd Rbcd.BlockSolver Rbcd.BlockSolver.Arithmetic

variable {I : BlockInstance}
  {X : I.Coord→ℝ} {y : I.Row→ℝ} {st : I.Stage}
  {gC : (Fin I.J→ℝ)→Fin I.J→ℝ} {cuts : List (Finset (Fin (I.n+I.m)))}
  {h α mu : ℝ} (hyp : Hyp I X cuts gC h α mu) (hτ : 0 ≤ st.tau)

variable {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}

local notation "sys" => systemWith X y st gC cuts eC eP eB hyp hτ

-- Sketch: Both block-map methods satisfy the same exact FSpec.
-- The response congruence theorem identifies their interpreted
-- responses, irrespective of how the cost answers were produced.
theorem reference_response_eq {k' : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k')
    (cost : CostCall ℝ k') (hc : CostSpec (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost)
    (r : Fin (sys).N→ℝ) (v : Fin (sys).p→ℝ) (R ω ρ L : ℝ) :
    (implementation sys i r v (blockMapM index (sourceData (eC := eC) (eP := eP) (eB := eB) hyp hτ i index) cost)
      (blockMapM_spec (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost hc)).response R ω ρ L=
    (implementation sys i r v (referenceBlockMap (eC := eC) (eP := eP) (eB := eB) hyp hτ i)
      (referenceBlockMap_spec (eC := eC) (eP := eP) (eB := eB) hyp hτ i)).response R ω ρ L :=
  implementation_response_congr _ _ (blockMapM_spec (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost hc)
    (referenceBlockMap_spec (eC := eC) (eP := eP) (eB := eB) hyp hτ i) r v R ω ρ L

-- Sketch: Price the actual call for an arbitrary exact cost
-- provider, then identify its decoded output with the reference
-- response used by the public deterministic block service. The
-- exact equality also covers exhausted outputs.
theorem reference_response_priced {k' : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k')
    (cost : CostCall ℝ k') (hc : CostSpec (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost)
    (r : Fin (sys).N→ℝ) (v : Fin (sys).p→ℝ) (R ω ρ L : ℝ) (k b₀ hCost T : Nat)
    (hk : 1 ≤ k) (hlocal : k' ≤ k) (hb : 1 ≤ b₀)
    (hB : bits sys i R ω ρ L ≤ b₀) (hH : hCost ≤ b₀)
    (hp : ∀ z,(cost z).Within (opFee hCost) T) :
    let m := implementation sys i r v (referenceBlockMap (eC := eC) (eP := eP) (eB := eB) hyp hτ i) (referenceBlockMap_spec (eC := eC) (eP := eP) (eB := eB) hyp hτ i)
    let call := sourceResponseM (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost r v R ω ρ L
    call.Within (opFee hCost) (responseFee k b₀ T) ∧ decodeResponse r (evalExact call)=m.response R ω ρ L := by
  obtain ⟨hprice,he⟩ := sourceResponse_priced (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost hc r v R ω ρ L k b₀ hCost T
    hk hlocal hb hB hH hp
  exact ⟨hprice,he.trans (reference_response_eq (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost hc r v R ω ρ L)⟩

end BlockFlow.Ipm.Nonlinear.OracleWork
