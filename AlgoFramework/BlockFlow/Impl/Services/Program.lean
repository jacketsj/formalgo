import BlockFlow.Impl.Services.Primitives
import BlockFlow.Impl.Sampling.Kernel

/-!
# Installing implementations of the graph and settings channels

Random graph construction uses the level interface. Shape-only
settings are deterministic scalar computations. Their translations
share one interface with the original binary solver.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec

/-- Two methods independent of the driver's state representation. -/
structure Program (V : Type) where
  rows : ∀ r : Online.Request V, Method (Level.Ret V)
    (Option (Sampling.Family (r.n + r.m)))
  controls : Sampling.Shape → Method (OpRet V) (Sampling.Settings V)

namespace Program

variable {V : Type} (p : Program V)

/-- Expand a single adaptive request. -/
def lower : Method.Reduction (Sampling.Answer V) (Reply V)
  | .op q => scalar q
  | .cuts r => (p.rows r).link hierarchy
  | .settings x => (p.controls x).link scalar
  | .bit => bit

/-- The uniform service fees used at the numerical method boundary. -/
structure Priced (hCost c u : ℕ) : Prop where
  cuts : ∀ r, (p.rows r).Within (Level.queryFee hCost) c
  settings : ∀ x, (p.controls x).Within (opFee hCost) u

-- Sketch: Forward the numerical requests and the two implementations
-- at their own fees. Fresh signs are paid at one bit per coordinate.
theorem lower_fee {hCost c u : ℕ} (hp : p.Priced hCost c u) (q : Sampling.Ask V) :
    (p.lower q).Within (fee hCost) (Sampling.fee hCost c u q) := by
  cases q with
  | op q => exact Method.within_ask _ _
  | cuts r => exact (hp.cuts r).link hierarchy (hierarchy_fee hCost)
  | settings x => exact (hp.settings x).link scalar (fun _ => Method.within_ask _ _)
  | bit => exact Method.within_ask (R := Reply V) .bit (fee hCost)

variable (d : Program ℝ)

/-- Actual conditional laws of the supplied implementations. -/
noncomputable def kernel : Sampling.Kernel :=
  ⟨fun r => (d.rows r).interpret Level.provide, fun x => evalExact (d.controls x)⟩

-- Sketch: Each channel has the same conditional distribution before
-- and after expanding graph construction and deterministic settings.
theorem lower_law (q : Sampling.Ask ℝ) :
    (d.lower q).interpret exactService = d.kernel.serve q := by
  cases q with
  | op q => exact Method.interpret_ask (R := Reply ℝ) (.scalar q) exactService
  | cuts r => exact hierarchy_law _
  | bit => exact bit_law
  | settings x =>
    rw [lower, Method.interpret_link]
    have he (q : OpQ ℝ) : (scalar q).interpret exactService = PMF.pure (evalOp q) :=
      Method.interpret_ask (R := Reply ℝ) (.scalar q) exactService
    simp only [he]
    exact Level.scalar_interpret _

-- Sketch: Interpretation commutes with linking even for adaptive
-- methods whose next request depends on all earlier replies.
theorem law {A : Type} (m : Method (Sampling.Answer ℝ) A) :
    (m.link d.lower).interpret exactService = m.interpret d.kernel.serve := by
  rw [Method.interpret_link, show (fun q => (d.lower q).interpret exactService) =
    d.kernel.serve from funext d.lower_law]

end Program

end BlockFlow.Impl.Services
