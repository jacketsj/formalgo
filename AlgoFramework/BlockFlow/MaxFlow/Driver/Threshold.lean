import BlockFlow.MaxFlow.Driver.Scale
import BlockFlow.MaxFlow.Driver.Exit

/-!
# The represented threshold method

Compute loop limits, grid data and the starting point once. The
method receives an implementation of the numerical refinement and a
bounded execution tape. A successful output either rules out the
threshold or returns an integral flow meeting it exactly.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

/-- Three loop counts from the computed bit length. -/
def loopLimits (ell : ℕ) : Limits := ⟨8 * ell, 12 * ell, 169 * ell⟩

/-- Shared exact data for one threshold. -/
structure Setup where
  ell : ℕ
  data : P.ExactGridData

variable (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (F : ℕ)

/-- Evaluate the bit count before building the represented grid. -/
def setupPlan : Charged P.Setup :=
  (P.bitsPlan cap).thenDo fun ell =>
    (P.gridDataPlan orig cap F (100 * ell)).map fun data => ⟨ell, data⟩

/-- Correctness of the retained threshold data. -/
structure Setup.Rep (F : ℕ) (a : P.Setup) : Prop where
  bits : a.ell = scaleBits P.decisionScale
  grid : ExactGridData.Rep P F (100 * a.ell) a.data

-- Sketch: The second traversal uses exactly the computed bit length.
theorem setupPlan_rep (ho : storedGraph orig = P.G) (hc : vectorFn cap = P.cap) :
    Setup.Rep P F (P.setupPlan orig cap F).value := by
  simp only [setupPlan, Charged.thenDo_value, Charged.map_value]
  have he := P.bitsPlan_eq cap hc
  generalize (P.bitsPlan cap).value = ell at he ⊢
  constructor
  · exact he
  · dsimp only
    exact P.gridDataPlan_correct orig cap ho hc F (100 * ell)

-- Sketch: Compare the three dimensions of the public schedule.
theorem limits_eq (a : P.Setup) (ha : Setup.Rep P F a) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e) :
    loopLimits a.ell = (P.thresholdProblem F hF hcap).limits := by
  rw [ha.bits]
  rfl

/-- The remaining service operates on the latest numerical frame.
It receives only the current ticket, never the future suffix. -/
abbrev Improver (V T : Type) :=
  P.Setup → Phase → ℕ → Frame V P.n P.redEdges P.redEdges → T →
    Method (OpRet V) (Option (IpmPoint V P.n P.redEdges P.redEdges))

variable {V T : Type} (u : P.Improver V T)

/-- The termination callback is fixed independently of the refinement. -/
def services (a : P.Setup) : Services V T P.Answer P.n P.redEdges P.redEdges :=
  ⟨u a, P.checkM orig a.data a.ell⟩

variable [Inhabited V]

/-- Start and run using the retained integer data. -/
def fromSetup (a : P.Setup) (ts : List T) : Method (OpRet V) (Option P.Answer) := do
  let f ← P.initialM orig cap F a.data
  Stage.run (loopLimits a.ell) (P.services orig u a) f ts

/-- The threshold program on original endpoints, capacities and tickets. -/
def thresholdM (ts : List T) : Method (OpRet V) (Option P.Answer) :=
  P.fromSetup orig cap F u (P.setupPlan orig cap F).value ts

end BlockFlow.MaxFlow.Input
