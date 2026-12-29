import BlockFlow.MaxFlow.Public.ExtraLocal
import BlockFlow.MaxFlow.Public.SizeStep

/-! # Refinement on the entire supplied tape

The existing source-work theorem prices the actual retained tape
length. Substituting the arbitrary larger length changes only
that affine part of the allowance.
-/
namespace BlockFlow.MaxFlow.Public.Extra

open Engine MachineKit.Control BlockFlow.Gen BlockFlow.Impl.CMGGame BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords.Controller
open WordFlow.Installed NumericalController

noncomputable def stepBill (a : ℕ) (W A N : Input → ℕ) (P : Input) :=
  Refine.localBill P.normalized (a+2) (Input.Resource.ell P) 240 (W P) (N P) + Size.graphBill W A P

theorem step_work (a : ℕ) {W A N : Input → ℕ} (hW : Size.Small W) (hA : Size.Small A)
    (hN : Size.Linear N) : Size.Linear (stepBill a W A N) :=
  (local_work (a+2) 240 a hW hN).add (Size.graph_work hW hA)

def PricedSteps (a : ℕ) (W N B : Input → ℕ) : Prop :=
  ∀ (P : Input) (xs : List ℕ), xs.length = N P →
    LocalPrice P.normalized (Refine.output graph)
      (Refine.region graph graphRegion retryCode) (Size.config a (W P)) xs (B P)

-- Sketch: The graph and retry prices have no restriction on the
-- tape length. The exact source-work theorem includes its actual
-- length, which equals the supplied public allowance N.
theorem priced_steps (a : ℕ) {W A N : Input → ℕ} (hp : Size.ParentPrice a W A)
    (hres : ∀ P, WordFlow.reserve P a ≤ W P) : PricedSteps a W N (stepBill a W A N) := by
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
    (Size.graphBill W A P) (Size.graph_cost a hp hres P xs F hF b hb S hs hg c q i)
    retryCode (fun x => (retryCode_cost x).le)
  rw [hb.bits, hx] at hh
  exact hh

end BlockFlow.MaxFlow.Public.Extra
