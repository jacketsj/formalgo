import BlockFlow.MaxFlow.Public.SizeGraph
import BlockFlow.MaxFlow.Public.SizeLocal

/-! # Actual refinement price for the wider cap

The numerical and graph calls use the unchanged installed code.
Every passing trim has the same represented source state and the
word cap is both adequate and exactly the supplied public power.
-/
namespace BlockFlow.MaxFlow.Public.Size

open Engine MachineKit.Control BlockFlow.Gen BlockFlow.Impl.CMGGame BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords.Controller
open WordFlow.Installed NumericalController

noncomputable def stepBill (a : ℕ) (W A : Input → ℕ) (P : Input) :=
  Refine.localBill P.normalized (a+2) (Input.Resource.ell P) 240 (W P) (WordFlow.tapeLength P a) +
    graphBill W A P

theorem step_work (a : ℕ) {W A : Input → ℕ} (hW : Small W) (hA : Small A) :
    Linear (stepBill a W A) := (local_work (a+2) 240 hW a).add (graph_work hW hA)

def PricedSteps (a : ℕ) (W B : Input → ℕ) : Prop :=
  ∀ (P : Input) (xs : List ℕ), xs.length = WordFlow.tapeLength P a →
    LocalPrice P.normalized (Refine.output graph)
      (Refine.region graph graphRegion retryCode) (Size.config a (W P)) xs (B P)

-- Sketch: Enlarge only the cap argument of the full source-work
-- theorem. Exact hierarchy replay and the source retry bound are
-- unchanged, and the graph allowance is applied on a passing guard.
theorem priced_steps (a : ℕ) {W A : Input → ℕ} (hp : ParentPrice a W A)
    (hres : ∀ P, WordFlow.reserve P a ≤ W P) : PricedSteps a W (stepBill a W A) := by
  intro P xs hx F hF b hb S hs hg c hc i _ q _
  have hr : Refine.GraphCall.RealizesAt P.normalized graph (Size.config a (W P)) :=
    GraphMachine.realizes _ _ LocalNodeWords.node_live LocalNodeWords.concrete_replay
  have hW : globalCapBits (Size.config a (W P)).1 b.ell (Size.config a (W P)).2.1 ≤ W P := by
    rw [hb.bits]
    exact hres P
  have hz : 2^(globalCapBits (Size.config a (W P)).1 b.ell (Size.config a (W P)).2.1) ≤
      (Size.config a (W P)).2.2 := Nat.pow_le_pow_right (by decide) hW
  have hh := Refine.source_work P.normalized F hF P.normalized_positive b hb S c hc.1 q
    (Size.config a (W P)) xs i hz (W P) le_rfl hs hg graph hr graphRegion
    (graphBill W A P) (graph_cost a hp hres P xs F hF b hb S hs hg c q i)
    retryCode (fun x => (retryCode_cost x).le)
  rw [hb.bits, hx] at hh
  exact hh

end BlockFlow.MaxFlow.Public.Size
