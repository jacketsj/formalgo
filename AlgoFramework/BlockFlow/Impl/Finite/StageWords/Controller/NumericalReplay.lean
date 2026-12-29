import BlockFlow.Impl.Finite.StageWords.Controller.NumericalController
import BlockFlow.Impl.Finite.StageWords.Controller.RefineSource
import BlockFlow.Impl.Finite.StageWords.Controller.PreparedSearchReplay

/-! Exact full numerical controller replay through the actual
raw hierarchy callback and finite numerical service. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.NumericalController
open Engine Engine.Library Formalgo.Lib.IR BlockFlow.Gen BinaryReplay BlockFlow.Gen.BinaryRounding
open BlockFlow.MaxFlow.Input BlockFlow.Ipm.Driver BlockFlow.Impl.Finite
variable (P : BlockFlow.MaxFlow.Input)
-- Sketch: Instantiate the exact complete numerical callback on
-- each actual represented threshold's physical stage. The
-- stronger graph-cap reserve is part of its indexed contract.
theorem realizesThresholds (call : Refine.GraphCall) (cfg : Config)
    (hcall : Refine.GraphCall.RealizesAt P call cfg) (hcap : ∀ e,0<P.cap e)
    (hC : 2^(globalCapBits cfg.1 (scaleBits P.decisionScale) cfg.2.1) ≤ cfg.2.2) :
    RealizesThresholds P (Refine.output call) cfg := by
  intro F hF b hb S hS hgrid c hc q xs i
  have hC' : 2^(globalCapBits cfg.1 b.ell cfg.2.1) ≤ cfg.2.2 := by rw [hb.bits]; exact hC
  exact Refine.output_source P F hF hcap b hb S c q cfg xs i call hcall hc.1 hS hgrid hC'

/-- Complete physical numerical source equality on the public
input encoding and full supplied bit tape. -/
-- Sketch: Compute exact shared scalar preparation, establish
-- the ranked search's arithmetic and digit invariants, apply
-- both guard transparency and complete source replay, and
-- identify the original zero cache initialization.
theorem output_source (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap) (hcap : ∀ e,0<P.cap e)
    (call : Refine.GraphCall) (cfg : Config) (hg : 240 ≤ cfg.2.1)
    (hcall : Refine.GraphCall.RealizesAt P call cfg)
    (hC : 2^(globalCapBits cfg.1 (scaleBits P.decisionScale) cfg.2.1) ≤ cfg.2.2)
    (D d : ℕ) (hmetric : StepMetric (Refine.output call) D d) (xs : List ℕ)
    (htape : bits P cfg.1 ≤ xs.length) :
    output call D d (cfg,BlockFlow.MaxFlow.Check.graph P,xs)=
      Search.proposalWords P (run xs ((fun z : FiniteMeter _=>z.value) <$>
        ((P.finiteSearch orig cap cfg.2.1 (P.physicalProvider cfg.1 cfg.2.1)).link drawRandom)) 0) :=
  prepared_output_source P orig ho cap hc hcap (Refine.output call) cfg hg
    (realizesThresholds P call cfg hcall hcap hC) (globalCap_numerical hC) D d hmetric xs htape

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.NumericalController
