import BlockFlow.Word.BlockStep.Defs
import BlockFlow.Word.BlockStep.Facts
import BlockFlow.Word.BlockStep.Region.Vectors
import BlockFlow.Word.BlockStep.Region.Loop
import BlockFlow.Word.BlockStep.Region.Gather

/-! The compiled word regions. -/

namespace BlockFlow.Word.BlockStep

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Rbcd.Ellipsoid.Solver BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Execution.Regularizer
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup Finset
open BlockFlow.Word BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep
open SaddleSystem BlockSolver

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ)

/-- The word region. One program per evaluator, fixed before the input. It
returns its input unchanged with the answer words. The stated cost holds on
gathered live inputs. -/
theorem blockStep_region {S : Type} [Layout S] [Formalgo.Code S ℕ] [Loader S]
    [Layout.MetricBound S] (E : Evaluator S) :
    ∃ (region : VerifiedRegion (fun y : S × Packet => (y, answer E y.1 y.2))) (A e : ℕ),
      ∀ (F : Family) (s : S) (κ : ℝ) (W₀ : ℕ) (T Hx : ℕ → ℕ → ℕ),
        Implements E F s κ W₀ T Hx →
        ∀ {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)
          (k : ℕ), BlockWidth I k →
        ∀ {l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin l)
          (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ), c.saddle.Dom r →
          (∑ a, |r a|) + ∑ j, |v j| < cutoff (initialBound c) →
        ∀ (x : Packet), Gathered c k i order r v x →
          ((src c i order).loads = true → 0 < l →
            ∃ (B : Fin F.K) (hw : F.width B = l),
              Calls (S := S) (F := F) c k κ W₀ i B (order.trans (finCongr hw.symm)) r v x) →
        ∀ w : ℕ, x.Bounded w →
          region.plan.cost (s, x) ≤ stepWork A e (T x.width x.bits) x w := by
  obtain ⟨K⟩ := Region.kernels
  exact Region.blockStep_of_kernels K E

/-- The callback region of `Context.loopRegion`: the gather costs time linear in
the block size times a polynomial in the word length, with no evaluator work,
and the store is not copied. -/
theorem provider_region {S : Type} [Layout S] [Formalgo.Code S ℕ] [Loader S]
    [Layout.MetricBound S] (E : Evaluator S) :
    ∃ (region : VerifiedRegion (fun y : Ctx S × TickWords.Selected => (y, provider E y)))
      (solve : VerifiedRegion (fun y : S × Packet => (y, answer E y.1 y.2))) (A e : ℕ),
      ∀ y w, GatherBounded w y →
        region.plan.cost y ≤ solve.plan.cost (y.1.1, packetAt y) +
          A * (blockSize y + 1) * (w + 2 ^ (packetAt y).fuelH + 1) ^ e := by
  obtain ⟨solve, _⟩ := blockStep_region E
  obtain ⟨region, A, e, h⟩ := Region.gather_region E solve
  exact ⟨region, solve, A, e, h⟩

end BlockFlow.Word.BlockStep
