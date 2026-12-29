import BlockFlow.Spec.EvalGather
import BlockFlow.Impl.Services.Program
import BlockFlow.MaxFlow.Online.ServiceSpec

/-!
# From positive split weights to the bounded graph problem

The scale is an integer power determined by the graph request.
Inject it once and multiply each weight in a single indexed pass.
The executable service runs even outside the envelope. Only its
probability proof uses the lower and upper bounds.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec BlockFlow.Ipm.PriceRep BlockFlow.Approx.Level

variable {V : Type} [Inhabited V] {m : ℕ}

/-- Scale both halves of the edge vector by the same dyadic constant. -/
def scaleM (w : Fin m → V) (ell : ℕ) : Method (OpRet V) (Fin m → V) := do
  let z ← Method.ask (R := OpRet V) (.const (2 ^ (25 * ell)))
  Method.gather (fun e => Method.ask (R := OpRet V) (.mul z (w e)))

-- Sketch: Charge the single injection and each indexed multiplication.
theorem scaleM_within (w : Fin m → V) (ell hCost : ℕ) :
    (scaleM w ell).Within (opFee hCost) (1 + m) := by
  unfold scaleM
  apply (Method.within_ask _ _).bind
  intro z
  simpa only [Nat.mul_one] using (gather_within (V := V) (n := m) (b := 1)
    (hCost := hCost) (f := fun e => Method.ask (R := OpRet V) (.mul z (w e)))
    (fun _ => Method.within_ask _ _))

-- Sketch: Evaluate pointwise and use the product law for exponents.
theorem scaleM_eval (w : Fin m → ℝ) (ell : ℕ) :
    evalExact (scaleM w ell) = (((2 : ℝ) ^ ell) ^ 25) • w := by
  simp only [scaleM, evalExact_bind, evalExact_ask, eval_gather, evalOp]
  funext e
  change ((2 ^ (25 * ell) : ℚ) : ℝ) * w e = ((2 : ℝ) ^ ell) ^ 25 * w e
  push_cast
  rw [Nat.mul_comm, pow_mul]

/-- The hierarchy takes a graph, a scaled capacity vector, a common
size envelope and the requested inverse-polynomial error exponent. -/
abbrev Builder (W : Type) :=
  ∀ {n m : ℕ}, Digraph n m → (Fin m → W) → ℕ → ℕ →
    Method (Level.Ret W) (Option (Sampling.Family n))

/-- Reject requests larger than the public size envelope without
inspecting a scalar. The numerical loop uses only admissible sizes
on the successful prefix of the analysis. -/
def graphM (build : Builder V) (a : ℕ) (r : Online.Request V) :
    Method (Level.Ret V) (Option (Sampling.Family (r.n + r.m))) := do
  let B := Online.bound r.ell
  if r.n + r.m ≤ B ∧ r.m + r.m ≤ B then
    let w ← Level.liftScalar (scaleM r.weights r.ell)
    build (splitGraph r.graph) w B (a + 1)
  else pure none

end BlockFlow.Impl.Services
