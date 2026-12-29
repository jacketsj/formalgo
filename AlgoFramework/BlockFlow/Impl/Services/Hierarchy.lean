import BlockFlow.Impl.Services.Price
import BlockFlow.Impl.Services.Polylog
import BlockFlow.Impl.Hierarchy.BuilderCorrect
import BlockFlow.Impl.Hierarchy.Work

/-!
# Servicing every graph request with the represented hierarchy

The solver uses a fresh run of the public clustering loop on its
actual trimmed weights. Each iteration constructs the packed rows
and the two sparse fair providers from the current prefix.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Approx.Level BlockFlow.Impl.Hierarchy

variable {V : Type} [Inhabited V]

/-- The graph service is fixed. Only the deterministic controls
are supplied as a parameter. -/
def withHierarchy (a : ℕ) (f : Controls V) : Program V :=
  install (builderM (V := V)) f a

/-- Use the local exponent chosen for a graph request. -/
def graphCoefficient (a B : ℕ) := hierarchyPolynomial B (a + 1)

-- Sketch: Multiply the per-level coefficient by a logarithmic
-- number of clustering steps. The four injections occur at each step.
theorem graphCoefficient_polylog (a : ℕ) : Polylog (graphCoefficient a) := by
  unfold Polylog graphCoefficient hierarchyPolynomial
  let k := PolynomialIn.const logCount
  exact ((k 3).mul (PolynomialIn.identity logCount)).mul
    ((k 4).add (level_polylog (gameExponent (a + 1))))

-- Sketch: Apply the pathwise hierarchy bound before scaling the
-- original split graph. Both dimensions are guarded by the adapter.
theorem hierarchy_price (a hCost : ℕ) :
    GraphPrice (builderM (V := V)) a hCost (graphCoefficient a) := by
  intro n m G w B aB hn hm
  exact builderM_within G w B (a + 1) hCost hn hm

-- Sketch: The unscaling proof transfers all sparse guarantees
-- to the solver without inspecting any hierarchy success event.
theorem withHierarchy_ok (a : ℕ) (f : Controls ℝ) :
    Sampling.FamiliesOK a (withHierarchy a f).kernel.family :=
  graphM_ok builderM_reliable a

-- Sketch: Compose the two service bills at the requested public shape.
theorem withHierarchy_fits (a : ℕ) {f : Controls V} {hCost u : ℕ}
    (hf : ∀ x, (f x).Within (Spec.opFee hCost) u) (t : Scope) :
    (withHierarchy a f).Fits t hCost (t.graphFee (graphCoefficient a)) u :=
  install_fits (hierarchy_price a hCost) hf t

end BlockFlow.Impl.Services
