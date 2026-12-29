import BlockFlow.Impl.Fair.WeightSolveWord
import BlockFlow.Impl.Fair.WeightTime
import BlockFlow.Impl.Finite.RationalServiceBound

/-! Uniform initialized word realization of the signed routing solver. -/

namespace BlockFlow.Impl.Fair.WeightLoop.Solve

open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Impl.Finite.RationalService (Instruction)

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 2000000 in
-- Sketch: Use one finite program at all graph sizes. The solver
-- initializes its weights, runs the countdown and divides the sum.
theorem word_solve :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC)
        (a : TDAlgorithm Instruction PC Solve.Input Solve.Output),
      ∀ {n m L d l v r B : ℕ} (j : Job n m L) (k : ℕ),
        Valid j d l v r B → k ≤ 2 ^ l → 1 + k * growth j d l v ≤ B →
        L ≤ 2 ^ j.W → Buckets.size j.transpose ≤ 2 ^ j.W → j.rows.vertexSize ≤ 2 ^ j.W →
        let x := (k,layout j)
        (∃ y s, evalRat (sourceSolve j k) = some y ∧ decode y s ∧
          Outputs a (tdWordRAM MachineKit.Portable.wordArithmetic) x s) ∧
        (∃ t ≤ C * (k+1) * (j.W+1) * volume j,
          HaltsWithin a (tdWordRAM MachineKit.Portable.wordArithmetic) x t) ∧
        a.wordSize x ≤ a.width + a.scale * (j.W+6+1) := by
  obtain ⟨C,PC,i,a,ho,ht⟩ := compiled
  refine ⟨C * 1200,PC,i,a,?_⟩
  intro n m L d l v r B j k h hk hb hL hs hf
  obtain ⟨y,he,hd⟩ := exact_result h k hk hb
  obtain ⟨s,hr,hy⟩ := ho (k,layout j)
  change s = result _ at hy
  rw [hy] at hr
  refine ⟨⟨y,_,he,hd,hr⟩,⟨_,?_,ht _⟩,WordMetric.wordSize_le a _ (metric h hk hL hs hf)⟩
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left C (time_le h k)

end BlockFlow.Impl.Fair.WeightLoop.Solve
