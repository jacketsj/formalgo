import BlockFlow.Impl.Services.Scale

/-!
# Contract of the graph builder

Establish the graph service contract on the original positive
weights from a guarantee on the scaled graph. The order inside
each represented row is retained.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Ipm.PriceRep BlockFlow.Approx.Level
open scoped ENNReal

/-- Represented output of one hierarchy run. -/
def Constructed {n m : ℕ} (G : Digraph n m) (w : Fin m → ℝ)
    (B a : ℕ) (y : Option (Sampling.Family n)) : Prop :=
  ∃ (cuts : List (Finset (Fin n))) (xs : Vector (List (Fin n)) cuts.length),
    y = some ⟨cuts.length, xs⟩ ∧ Layout.Rows cuts xs ∧
      CutCoords.SparseGuarantee G w cuts
        (qualityBound B (gameExponent a)) (levelCountBound B)

/-- The scaled inputs have dimensions at most B and capacities in [1,B+1]. -/
def Reliable (build : Builder ℝ) : Prop :=
  ∀ {n m : ℕ} (G : Digraph n m) (w : Fin m → ℝ) (B a : ℕ),
    1 ≤ B → n ≤ B → m ≤ B → (∀ i, 1 ≤ w i) → (∀ i, w i ≤ (B : ℝ) + 1) →
      Almost ((build G w B a).interpret Level.provide) (Constructed G w B a)
        (ENNReal.ofReal (1 / ((B : ℝ) + 1) ^ a))

-- Sketch: Both size guards pass under the scale envelope. The
-- scalar pass computes exactly the required common multiple.
-- The quality inequality is homogeneous in capacities and demand.
theorem graphM_ok {build : Builder ℝ} (h : Reliable build) (a : ℕ) :
    Sampling.FamiliesOK a (fun r => (graphM build a r).interpret Level.provide) := by
  intro r hw
  simp only [graphM, if_pos (And.intro hw.vertices hw.edges),
    Method.interpret_bind, Level.liftScalar_interpret, scaleM_eval]
  let z := ((2 : ℝ) ^ r.ell) ^ 25
  let B := Online.bound r.ell
  let G := splitGraph r.graph
  change Almost ((PMF.pure (z • r.weights)).bind _) _ _
  rw [PMF.pure_bind]
  refine (h G (z • r.weights) B (a + 1) hw.base hw.vertices hw.edges
    hw.lower hw.upper).monoOn ?_
  rintro y _ ⟨cuts, xs, hy, hx, hc⟩
  exact ⟨cuts, xs, hy, hx, unscale hw.scale_pos hc⟩

end BlockFlow.Impl.Services
