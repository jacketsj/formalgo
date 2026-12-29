import BlockFlow.MaxFlow.Driver.Static
import BlockFlow.Ipm.Driver.TicketLaw
import BlockFlow.MaxFlow.Locate.Public

/-!
# The concrete per-action numerical method for the threshold search

Compute the static scalar data and the incidence and group indices from
the stored threshold setup. Run the public-depth trim followed by the
indexed solve. The payload supplies the hierarchy rows, numerical
settings and trial draws, independently of the scalar implementation.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime

/-- For this reduction the group and block maps are both the identity. -/
def staticContext {V : Type} (b : Layout.Base V P.n P.redEdges P.redEdges P.redEdges) :
    Context V P.n P.redEdges P.redEdges P.redEdges :=
  ⟨b, Layout.build b.tail b.head id id Function.surjective_id⟩

/-- Execute from dynamically sized payloads, with no model state. -/
def runtime {V : Type} [Inhabited V] : P.Improver V (Option (Ticket V)) :=
  fun a _ _ f t => do
    let b ← P.staticM a
    improve (P.staticContext b) f (75 * a.ell) t

-- Sketch: The static callback gives precisely the reduced layout.
-- The graph and inverse tables are determined by these fields.
theorem staticContext_eq (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (a : P.Setup) (ha : Setup.Rep P F a) :
    P.staticContext (evalExact (P.staticM a)) = (P.thresholdProblem F hF hcap).context := by
  rw [P.staticM_eq F hcap a ha]
  rfl

/-- A single numerical implementation at every problem size. -/
def numerical {V : Type} [Inhabited V] : Solver V (Option (Ticket V)) :=
  fun Q _ => Q.runtime

-- Sketch: Under the represented setup the scalar calculation runs
-- the trim at the public depth and dispatches the supplied payload.
theorem runtime_eval (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (a : P.Setup) (ha : Setup.Rep P F a) (p : Phase) (r : ℕ)
    (f : Frame ℝ P.n P.redEdges P.redEdges) (t : Option (Ticket ℝ)) :
    evalExact (P.runtime a p r f t) =
      evalExact (improve (P.thresholdProblem F hF hcap).context f
        (P.thresholdProblem F hF hcap).depth t) := by
  rw [runtime, evalExact_bind, P.staticContext_eq F hF hcap a ha, ha.bits]
  rfl

end BlockFlow.MaxFlow.Input
