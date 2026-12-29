import BlockFlow.Impl.Fair.PairWords.Metric

/-! # A uniform word program for a fair pair with dynamic precision -/

namespace BlockFlow.Impl.Fair.PairWords.Packed
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding

variable {n m L w l r v : ℕ} {p : Data n m L}

open Formalgo MachineKit.Control
open BlockFlow.Impl.Finite.RationalService (Instruction)

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 3000000 in
-- Sketch: Identify the joint mask and flow reply and the common
-- denominator returned by the very same bounded machine.
theorem word_pair :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (q : TDAlgorithm Instruction PC Input Output),
      ∀ {n m L w l r v : ℕ} (p : Data n m L),
        Valid p l w l r v →
        L ≤ 2^p.W → p.rows.vertexSize ≤ 2^p.W → p.rows.edgeSize ≤ 2^p.W →
        (∃ y, ∃ s : Output, evalRat p.source = some y ∧ decode y s.1 ∧ s.2 = denominator p ∧
          Outputs q (tdWordRAM MachineKit.Portable.wordArithmetic) (input p) s) ∧
        (∃ u ≤ C * (budget p l v + (Front.inputLength p.outer + 1) + 1),
          HaltsWithin q (tdWordRAM MachineKit.Portable.wordArithmetic) (input p) u) ∧
        q.wordSize (input p) ≤ q.width + q.scale * (p.W+6+1) := by
  obtain ⟨C,PC,i,q,ho,ht⟩ := compiled
  refine ⟨C,PC,i,q,?_⟩
  intro n m L w l r v p h hL hv he
  obtain ⟨s,hr,hy⟩ := ho (input p)
  change s = output _ at hy
  rw [hy] at hr
  obtain ⟨y,hz,hs,hd⟩ := exact_output h
  exact ⟨⟨y,_,hz,hs,hd,hr⟩,⟨_,Nat.mul_le_mul_left C (total_le h),ht _⟩,
    WordMetric.wordSize_le q _ (metric h hL hv he)⟩

end BlockFlow.Impl.Fair.PairWords.Packed
