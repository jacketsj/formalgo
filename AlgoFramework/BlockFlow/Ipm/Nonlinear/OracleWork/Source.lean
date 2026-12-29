import BlockFlow.Ipm.Nonlinear.OracleWork.Service
import BlockFlow.Ipm.Nonlinear.Oracle.LocalGradient

/-! # Operation count and response equality at the actual saddle system

The prepared grouped arrays have the source observation from
Saddle.system. Any cost-gradient provider satisfying CostSpec
and its own fee bound yields the concrete priced block response.
The equality observes the same response as the mathematical
solver interface, including its exhaustion fallback. -/
namespace BlockFlow.Ipm.Nonlinear.OracleWork
open Engine BlockFlow.Spec Oracle Saddle Rbcd Rbcd.BlockSolver Rbcd.BlockSolver.Arithmetic

variable {I : BlockInstance}
  {X : I.Coord→ℝ} {y : I.Row→ℝ} {st : I.Stage}
  {gC : (Fin I.J→ℝ)→Fin I.J→ℝ} {cuts : List (Finset (Fin (I.n+I.m)))}
  {h α mu : ℝ} (hyp : Hyp I X cuts gC h α mu) (hτ : 0 ≤ st.tau)

variable {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}

local notation "sys" => systemWith X y st gC cuts eC eP eB hyp hτ

/-- The actual local response instantiated on the represented
saddle block, with the same public dyadic schedule as the reference. -/
noncomputable def sourceResponseM {k' : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k')
    (cost : CostCall ℝ k') (r : Fin (sys).N→ℝ) (v : Fin (sys).p→ℝ)
    (R ω ρ L : ℝ) : Method (OpRet ℝ) (Option (Fiber sys i→ℝ)) :=
  responseM (axisIndex sys i) index (fun c=>(sys).lo c.val) (sourceData (eC := eC) (eP := eP) (eB := eB) hyp hτ i index) cost
    ((sys).blockRate r v i) (fun c=>BlockSolver.rhs sys i r v c.val) R ω (bits sys i R ω ρ L)

-- Sketch: The arithmetic source arrays instantiate the local
-- response service. Its fee uses only the maximum arity, the
-- public dyadic bound and the price of the original cost gradient.
theorem sourceResponseM_within {k' : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k')
    (cost : CostCall ℝ k') (r : Fin (sys).N→ℝ) (v : Fin (sys).p→ℝ)
    (R ω ρ L : ℝ) (k b₀ hCost T : Nat) (hk : 1 ≤ k) (hlocal : k' ≤ k)
    (hb : 1 ≤ b₀) (hB : bits sys i R ω ρ L ≤ b₀) (hH : hCost ≤ b₀)
    (hc : ∀ z,(cost z).Within (opFee hCost) T) :
    (sourceResponseM (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost r v R ω ρ L).Within (opFee hCost) (responseFee k b₀ T) :=
  responseM_within _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk hlocal hb hB hH hc

-- Sketch: CostSpec identifies the local block-map arithmetic
-- with the selected component of system.F. Substitute that
-- proved FSpec into the service-to-response observation equality.
theorem sourceResponseM_eval {k' : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k')
    (cost : CostCall ℝ k') (hc : CostSpec (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost)
    (r : Fin (sys).N→ℝ) (v : Fin (sys).p→ℝ) (R ω ρ L : ℝ) :
    let m := implementation sys i r v (blockMapM index (sourceData (eC := eC) (eP := eP) (eB := eB) hyp hτ i index) cost)
      (blockMapM_spec (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost hc)
    decodeResponse r (evalExact (sourceResponseM (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost r v R ω ρ L))=
      m.response R ω ρ L :=
  responseM_eval index (sourceData (eC := eC) (eP := eP) (eB := eB) hyp hτ i index) cost (blockMapM_spec (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost hc) r v R ω ρ L

-- Sketch: Combine the exact observation and the all-reply price
-- into a single contract at the actual saddle instance. The
-- numerical cost hypothesis concerns only the supplied local
-- cost-gradient method, which may be realized independently.
theorem sourceResponse_priced {k' : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k')
    (cost : CostCall ℝ k') (hc : CostSpec (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost)
    (r : Fin (sys).N→ℝ) (v : Fin (sys).p→ℝ) (R ω ρ L : ℝ) (k b₀ hCost T : Nat)
    (hk : 1 ≤ k) (hlocal : k' ≤ k) (hb : 1 ≤ b₀)
    (hB : bits sys i R ω ρ L ≤ b₀) (hH : hCost ≤ b₀)
    (hp : ∀ z,(cost z).Within (opFee hCost) T) :
    let m := implementation sys i r v (blockMapM index (sourceData (eC := eC) (eP := eP) (eB := eB) hyp hτ i index) cost)
      (blockMapM_spec (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost hc)
    let call := sourceResponseM (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost r v R ω ρ L
    call.Within (opFee hCost) (responseFee k b₀ T) ∧ decodeResponse r (evalExact call)=m.response R ω ρ L :=
  ⟨sourceResponseM_within (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost r v R ω ρ L k b₀ hCost T hk hlocal hb hB hH hp,
    sourceResponseM_eval (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost hc r v R ω ρ L⟩

end BlockFlow.Ipm.Nonlinear.OracleWork
