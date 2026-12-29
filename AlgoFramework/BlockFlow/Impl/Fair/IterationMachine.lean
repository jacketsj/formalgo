import BlockFlow.Impl.Fair.IterationMetric
import BlockFlow.Impl.Finite.RationalServiceBound

/-! # Uniform word machine for a bounded sequence of directed requests -/

namespace BlockFlow.Impl.Fair.IterationWords
open Engine BlockFlow.Spec BlockFlow.Gen StepWords
open Formalgo MachineKit.Control
open BlockFlow.Impl.Finite.RationalService (Instruction)

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 3000000 in
-- Sketch: Apply the word compiler once. Identify all returned live
-- fields from the same program whose runtime and word size are bounded.
theorem word_iterate :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (q : TDAlgorithm Instruction PC State State),
      ∀ {n m L D d w l r j : ℕ} (p : Data n m L) (a : IterationData ℚ n m),
        Room p a D d w l j → Valid p l r →
        L ≤ 2^p.W → p.rows.vertexSize ≤ 2^p.W → p.rows.edgeSize ≤ 2^p.W →
        a.count ≤ 2^p.W → j ≤ 2^p.W →
        (∃ b, ∃ s : State, evalRat (source p a j) = some (some b) ∧
          s.1 = p.input b ∧ Outputs q (tdWordRAM MachineKit.Portable.wordArithmetic)
            (input p a j) s) ∧
        (∃ t ≤ C * (j*(p.stepCap+3) + length p + 2),
          HaltsWithin q (tdWordRAM MachineKit.Portable.wordArithmetic) (input p a j) t) ∧
        q.wordSize (input p a j) ≤ q.width + q.scale * (p.W+6+1) := by
  obtain ⟨C,PC,i,q,ho,ht⟩ := compiled
  refine ⟨C,PC,i,q,?_⟩
  intro n m L D d w l r j p a h v hL hv he ha hj
  obtain ⟨b,hb,hout⟩ := output_exact h v
  obtain ⟨s,hr,hy⟩ := ho (input p a j)
  change s = IterationWords.output _ at hy
  rw [hy] at hr
  exact ⟨⟨b,_,hb,hout,hr⟩,⟨_,Nat.mul_le_mul_left C (total_le h v),ht _⟩,
    WordMetric.wordSize_le q _ (metric h v hL hv he ha hj)⟩

end BlockFlow.Impl.Fair.IterationWords
