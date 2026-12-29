import BlockFlow.Impl.Finite.StageWords.Controller.Setup
import BlockFlow.Impl.Finite.StageWords.Controller.SeedPointCorrect

/-! Complete physical threshold setup source equality. The
new static arrays, shared doubled seed, and exact initial
point and reciprocal controls agree with the actual source
setup and starting cursor. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Setup
open Engine Engine.Library Engine.FixedGrid BlockFlow.Gen.BinaryRounding
open BlockFlow.MaxFlow.Input

variable (P : BlockFlow.MaxFlow.Input)

/-- Source projection of the shared public graph and already
verified scalar preparation. -/
def sourceInput (b : P.Setup) (H F : ℕ) : Input :=
  ((BlockFlow.MaxFlow.Check.graph P,b.ell,H,b.data.denom,P.capSum,queryLimit P.capSum),F)

-- Sketch: The static setup uses the same shared denominator
-- and threshold as the represented reduced problem.
theorem env_source (b : P.Setup) (H F : ℕ) (hb : Setup.Rep P F b) :
    env (sourceInput P b H F)=Boundary.sourceEnv P b.data b.ell (2*H) := by
  exact Static.source_output P b F (2*H) hb

/-- Complete exact seed cursor with the same doubled starting
flow and its original integer objective. -/
-- Sketch: Substitute the exact source static reduction and
-- actual physical seed flow; the four seed point arrays already
-- have the source encoding theorem.
theorem source_output (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap)
    (b : P.Setup) (H F : ℕ) (hb : Setup.Rep P F b) :
    output (sourceInput P b H F)=Boundary.sourceInput P b (2*H)
      (P.finiteFirstPlan orig cap F H b).value := by
  unfold output
  rw [env_source P b H F hb]
  have hpoint : pointInput (sourceInput P b H F)=
      Seed.sourceInput b.ell H (P.startPlan orig cap F).value b.data.upper
        (P.startCost (P.startPlan orig cap F).value).value.toNat P.n := by
    unfold pointInput
    rw [env_source P b H F hb]
    have hf := SeedFlow.source_seed (P:=P) orig ho cap hc F
    have ht := SeedFlow.source_cost (P:=P) orig ho cap hc F
    change ((b.ell,H,P.n,P.redEdges),(SeedFlow.output (SeedFlow.sourceInput P F)).1,
      List.ofFn (fun e : Fin P.redEdges => integerParts b.data.upper[e.val]),
      (SeedFlow.output (SeedFlow.sourceInput P F)).2)=_
    rw [hf,ht]
    rfl
  rw [hpoint,Seed.source_output P]
  rfl

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Setup
