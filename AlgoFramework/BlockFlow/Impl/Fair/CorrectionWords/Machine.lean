import BlockFlow.Impl.Fair.CorrectionWords.Metric

/-! # A single word machine for the geometric contraction prefix -/

namespace BlockFlow.Impl.Fair.CorrectionWords.Loop
open Engine BlockFlow.Spec BlockFlow.Gen
open Formalgo MachineKit.Control
open BlockFlow.Impl.Finite.RationalService (Instruction)

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 3000000 in
-- Sketch: The execution reduces the recursive correction problem
-- for every forest, under one work bound and word-size estimate.
theorem word_contract :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (q : TDAlgorithm Instruction PC State State),
      ∀ {n m L D d w l r j : ℕ} (p : Data n m L) (a : Point n m),
        Room p a D d w l j → Valid p l r →
        L ≤ 2^p.W → p.rows.vertexSize ≤ 2^p.W → p.rows.edgeSize ≤ 2^p.W →
        j ≤ 2^p.W →
        (∃ s, Result p a D l j s ∧ Outputs q (tdWordRAM MachineKit.Portable.wordArithmetic)
            (p.start a j) s) ∧
        (∃ t ≤ C * (j*(p.stepCap+3) + length p + 2),
          HaltsWithin q (tdWordRAM MachineKit.Portable.wordArithmetic) (p.start a j) t) ∧
        q.wordSize (p.start a j) ≤ q.width + q.scale * (p.W+6+1) := by
  obtain ⟨C,PC,i,q,ho,ht⟩ := compiled
  refine ⟨C,PC,i,q,?_⟩
  intro n m L D d w l r j p a h v hL hv he hj
  obtain ⟨s,hr,hy⟩ := ho (p.start a j)
  change s = Loop.output _ at hy
  rw [hy] at hr
  exact ⟨⟨_,h.output_exact v,hr⟩,⟨_,Nat.mul_le_mul_left C (total_le h v),ht _⟩,
    WordMetric.wordSize_le q _ (metric h v hL hv he hj)⟩

end BlockFlow.Impl.Fair.CorrectionWords.Loop
