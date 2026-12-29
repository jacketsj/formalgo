import BlockFlow.Impl.Fair.RoutingSource
import BlockFlow.Impl.Fair.RoutingWord
import BlockFlow.Impl.Finite.RationalServiceBound

/-! Uniform directed word program, beginning with the sparse views
of an extended family and ending with a decoded cut or mean flow. -/

namespace BlockFlow.Impl.Fair.RoutingWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec WeightLoop
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Impl.Finite.RationalService (Instruction)

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 2000000 in
-- Sketch: Use the exact initializer and the repeated solver. Charge
-- the two sparse volumes separately to retain the one-time edge scan.
theorem word_route :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC)
        (p : TDAlgorithm Instruction PC RoutingWords.Input Solve.Output),
      ∀ {n m L d l v r : ℕ} (G : Digraph n m) (a : RowData n m L) (S : Vector Bool n)
        (b : Fin n → ℚ) (u : BoxData ℚ m) (c : Fin m → ℚ) (η : ℚ) (D w W k : ℕ),
        let j := extend G a S b u c η D w W
        Bounds j d l v r k → L+1 ≤ 2^W → Buckets.size j.rows.members ≤ 2^W →
        j.rows.vertexSize ≤ 2^W → j.rows.edgeSize ≤ 2^W →
        (∃ y s, evalRat (routingM G a k b u c S η) = some (some y) ∧ Solve.decode y s ∧
          Outputs p (tdWordRAM MachineKit.Portable.wordArithmetic) (j.input k) s) ∧
        (∃ t ≤ C * (400 * (W+1) * setupSize j +
            1200 * (k+1) * (W+1) * Solve.volume j.job),
          HaltsWithin p (tdWordRAM MachineKit.Portable.wordArithmetic) (j.input k) t) ∧
        p.wordSize (j.input k) ≤ p.width + p.scale * (W+6+1) := by
  obtain ⟨C,PC,i,p,ho,ht⟩ := compiled
  refine ⟨C,PC,i,p,?_⟩
  intro n m L d l v r G a S b u c η D w W k j h hL ht' hf ha
  obtain ⟨y,he,hd⟩ := source_result G a S b u c η D w W h
  obtain ⟨s,hr,hy⟩ := ho (j.input k)
  change s = result _ at hy
  rw [hy] at hr
  exact ⟨⟨y,_,he,hd,hr⟩,⟨_,Nat.mul_le_mul_left C h.time_le,ht _⟩,
    WordMetric.wordSize_le p _ (h.metric hL ht' hf ha)⟩

end BlockFlow.Impl.Fair.RoutingWords
