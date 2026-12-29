import BlockFlow.Impl.Finite.StageWords.Controller.ProviderReplay
import BlockFlow.Impl.Finite.StageWords.Controller.FamilyReplay
import BlockFlow.Impl.Finite.StageWords.Controller.GraphContractAt
import Engine.MethodPostprocess

/-! The complete raw numerical callback realizes the installed
width-guarded finite provider on its physically represented
reachable stages, with exact indexed digit consumption. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library BlockFlow.Gen BinaryReplay BlockFlow.Impl.Sampling
open BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Serialization BlockFlow.MaxFlow.Input

variable (P : BlockFlow.MaxFlow.Input) (F : ℕ) (hF : F≤P.capSum)
    (hcap : ∀ e,0<P.cap e) (b : P.Setup) (hb : Setup.Rep P F b) (S : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (cfg : Config) (xs : List ℕ) (i : ℕ)

include hF hcap hb in
/-- Physically reached cursor, common dyadic grid and public
arithmetic cap are the only numerical proof premises. The actual
mathematical IPM invariant is not required for replay of failures. -/
-- Sketch: Both point and split checks have the same raw values.
-- On passage the graph's exact indexed replay supplies one actual
-- sparse family, whose all-path volume bound permits the complete
-- physical builder and solver replay. Each rejection preserves the
-- original state and the consumed offset.
theorem output_source (call : GraphCall) (hcall : GraphCall.RealizesAt P call cfg)
    (hc : P.PhysicalStage b.ell c) (hS : 0<S) (hgrid : S≤2^(cfg.2.1*b.ell))
    (hGlobal : 2^(globalCapBits cfg.1 b.ell cfg.2.1) ≤ cfg.2.2) :
    output call (sourceConfig P b S c q cfg xs i)=
      sourceRefined P b S c q xs (run xs ((fun z : FiniteMeter _ => z.value) <$>
        ((P.physicalProvider cfg.1 cfg.2.1 F b S c q).link drawRandom)) i) := by
  have hC := globalCap_numerical hGlobal
  have he : 1≤b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  rw [providerObserved_eq P F b S c q cfg xs i]
  unfold output providerObserved
  rw [source_pointFlag P b S c q cfg xs i he hC,source_splitFlag P b S c q cfg xs i he hC]
  by_cases hp : (pointGuardPlan q (pointBits cfg.1 b.ell cfg.2.1)).value=true
  · simp only [hp,Bool.true_and,if_true]
    by_cases hs : (splitGuardPlan q S b.ell).value=true
    · simp only [hs,if_true]
      rw [hcall F hF hcap b hb S c q xs i hgrid hGlobal hs,run_map]
      generalize hr : run xs ((graphMethod P b q S cfg.1).link drawRandom) i=z
      rcases z with ⟨z,j⟩
      cases hz : z.value with
      | none =>
        simp only [graphWords,hz,afterGraph]
        rfl
      | some f =>
        have hval : (run xs ((graphMethod P b q S cfg.1).link drawRandom) i).1.value=some f := by rw [hr,hz]
        have hf := graphReply_within P b q S cfg.1 xs i f hval
        unfold graphWords afterGraph
        simp only [hz,true_and,if_pos (show (1:ℕ)=1 from rfl)]
        change (if c.left ≤ 169*b.ell then runSettings (sourceFamily P b S c q cfg xs j f)
          else failed (sourceConfig P b S c q cfg xs j).2)=_
        rw [if_pos hc.1,runSettings_source P b S c q cfg xs j f F hF hcap hb hc hf hC hS hgrid hp]
    · simp only [hs,Bool.false_eq_true,if_false]
      rfl
  · have hpf : (pointGuardPlan q (pointBits cfg.1 b.ell cfg.2.1)).value=false := by
      cases h : (pointGuardPlan q (pointBits cfg.1 b.ell cfg.2.1)).value <;> simp_all
    simp only [hpf,Bool.false_and,Bool.false_eq_true,if_false]
    rfl

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
