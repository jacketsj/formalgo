import BlockFlow.Impl.Fair.CorrectionWords.FullTime
import BlockFlow.Impl.Fair.CorrectionWords.Metric

/-! # One machine for the full recursive correction from a zero prefix -/

namespace BlockFlow.Impl.Fair.CorrectionWords.Full
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open Formalgo Formalgo.Lib.IR MachineKit.Control

variable {n m L D d w l r j : ℕ} {p : Data n m L} {a : Point n m}

variable (t : Postorder n m)

open BlockFlow.Impl.Finite.RationalService (Instruction)

theorem exact_answer (h : Room p a D d w l j) (v : Valid p l r) (hz : a.total = 0) :
    ∃ z, evalRat (p.source a j t) = some z ∧ Leaf.decode z (output (input t p a j)) := by
  obtain ⟨z,he,ho⟩ := Leaf.exact_result t (h.output_exact v) v
  rw [Data.zero_total hz] at he
  exact ⟨z,he,ho⟩

theorem metric (h : Room p a D d w l j) (v : Valid p l r)
    (hL : L ≤ 2^p.W) (hv : p.rows.vertexSize ≤ 2^p.W) (he : p.rows.edgeSize ≤ 2^p.W)
    (hj : j ≤ 2^p.W) (ht : t.vertices.length ≤ 2^p.W) :
    inputMetric (input t p a j) ≤ 2^(p.W+6) := by
  have hs := v.space
  have hw := h.room.2
  have hl : 2^l ≤ 2^p.W := Nat.pow_le_pow_right (by decide) (by omega)
  have hn := v.vertices.trans hl
  have hm := v.edges.trans hl
  have hu := Loop.metric h v hL hv he hj
  have one : 1 ≤ 2^p.W := Nat.pow_pos (by decide)
  apply WordMetric.metric_le
  · apply WordMetric.prod
    · exact fun i hi => (WordMetric.fits_metric _ i hi).trans hu
    · exact ForestWords.postorderWords_fits t (by rw [pow_add]; omega)
        (by rw [pow_add]; omega) (by rw [pow_add]; omega)
  · change (words _).length ≤ _
    rw [input_length,length,Loop.length,pow_add]
    omega

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 3000000 in
-- Sketch: Apply the postorder result only when the loop returns
-- a live demand. Price this very execution from the sparse input.
theorem word_correct :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (q : TDAlgorithm Instruction PC Input Leaf.Output) (scale : ℕ),
      (∀ x, q.wordBits x ≤ scale * TDMachine.logInputSize x) ∧
      ∀ {n m L D d w l r j : ℕ} (p : Data n m L) (a : Point n m) (t : Postorder n m),
        Room p a D d w l j → Valid p l r → a.total = 0 →
        L ≤ 2^p.W → p.rows.vertexSize ≤ 2^p.W → p.rows.edgeSize ≤ 2^p.W →
        j ≤ 2^p.W → t.vertices.length ≤ 2^p.W →
        let x := input t p a j
        (∃ z s, evalRat (p.source a j t) = some z ∧ Leaf.decode z s ∧
          Outputs q (tdWordRAM MachineKit.Portable.wordArithmetic) x s) ∧
        (∃ u ≤ C * (budget t p j + length t p + 1),
          HaltsWithin q (tdWordRAM MachineKit.Portable.wordArithmetic) x u) ∧
        q.wordSize x ≤ q.width + scale * (p.W+6+1) := by
  obtain ⟨C,PC,i,width,prog,scale,ho,ht⟩ := compiled
  letI := i
  let q : TDAlgorithm Instruction PC Input Leaf.Output :=
    ⟨width, prog, fun x => scale * TDMachine.logInputSize x⟩
  refine ⟨C,PC,i,q,scale,fun _ => le_rfl,?_⟩
  intro n m L D d w l r j p a t h v hz hL hv he hj hp x
  obtain ⟨s,hr,hy⟩ := ho x
  change s = output x at hy
  rw [hy] at hr
  have hb : total work x ≤ budget t p j + length t p + 1 := by
    unfold x total
    rw [input_length]
    exact Nat.add_le_add_right (Nat.add_le_add_right (work_le t h v) _) _
  obtain ⟨z,hz',hs⟩ := exact_answer t h v hz
  exact ⟨⟨z,_,hz',hs,hr⟩,⟨_,Nat.mul_le_mul_left C hb,ht _⟩,
    WordMetric.wordSize_le q (fun _ => le_rfl) _ (metric t h v hL hv he hj hp)⟩

end BlockFlow.Impl.Fair.CorrectionWords.Full
