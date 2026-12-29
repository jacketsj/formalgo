import BlockFlow.Impl.Finite.StageWords.Controller.GraphContract
import BlockFlow.Impl.Finite.GlobalPowerCap

/-! The installed graph implementation may require a larger
public magnitude reserve than the numerical builder. Fix the
entire shared configuration, allowing the public caller to
establish both reserves before any adaptive refinement. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine BlockFlow.Gen BinaryReplay BlockFlow.MaxFlow.Input

/-- Exact graph replay at one supplied shared configuration.
Any stronger public graph-cap prerequisite is part of the
separate proof supplying this interface. -/
def GraphCall.RealizesAt (P : BlockFlow.MaxFlow.Input) (call : GraphCall) (cfg : Config) : Prop :=
  ∀ F (hF : F≤P.capSum) (hcap : ∀ e,0<P.cap e) b (hb : Setup.Rep P F b)
    S c q xs i,
    S ≤ 2^(cfg.2.1*b.ell) →
    2^(globalCapBits cfg.1 b.ell cfg.2.1) ≤ cfg.2.2 →
    (splitGuardPlan q S b.ell).value=true →
    call (graphInput (sourceConfig P b S c q cfg xs i))=
      graphWords P (run xs ((fun z : FiniteMeter _ => z.value) <$>
        ((graphMethod P b q S cfg.1).link drawRandom)) i)

-- Sketch: A uniformly realized service in particular realizes
-- the actual fixed shared configuration.
theorem GraphCall.Realizes.at {P : BlockFlow.MaxFlow.Input} {call : GraphCall}
    (h : Realizes P call) (cfg : Config) : RealizesAt P call cfg :=
  fun F hF hcap b hb S c q xs i _ hC hsplit =>
    h F hF hcap b hb S c q cfg xs i (globalCap_numerical hC) hsplit

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
