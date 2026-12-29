import BlockFlow.Impl.Fair.DynamicTime
import BlockFlow.Impl.Finite.RationalServiceBound

/-! # A single directed routing program from unextended sparse data -/

namespace BlockFlow.Impl.Fair.DynamicRoute
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec WeightLoop
open Formalgo Formalgo.Lib.IR MachineKit.Control
open RoutingWords (extend Bounds setupSize)
open BlockFlow.Impl.Finite.RationalService (Instruction)

variable {n m L d l v r k : ℕ}

theorem source_result (G : Digraph n m) (a : RowData n m L) (S : Vector Bool n)
    (b : Fin n → ℚ) (u : BoxData ℚ m) (c : Fin m → ℚ) (η : ℚ) (D w W : ℕ)
    (h : Bounds (extend G a S b u c η D w W) d l v r k) :
    ∃ y, evalRat (routingM G a k b u c S η) = some (some y) ∧
      Solve.decode y (result (input G a S b u c η D w W k)) := by
  simp only [result,request_eq]
  exact RoutingWords.source_result G a S b u c η D w W h

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 2000000 in
-- Sketch: The source equation identifies the returned cut or flow.
-- Pay the sparse transpose once before initialization and all rounds.
theorem word_route :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC)
        (p : TDAlgorithm Instruction PC DynamicRoute.Input Solve.Output) (scale : ℕ),
      (∀ y, p.wordBits y ≤ scale * TDMachine.logInputSize y) ∧
      ∀ {n m L d l v r : ℕ} (G : Digraph n m) (a : RowData n m L) (S : Vector Bool n)
        (b : Fin n → ℚ) (u : BoxData ℚ m) (c : Fin m → ℚ) (η : ℚ) (D w W k : ℕ),
        let j := extend G a S b u c η D w W
        let x := input G a S b u c η D w W k
        Bounds j d l v r k → L+1 ≤ 2^W → Buckets.size j.rows.members ≤ 2^W →
        j.rows.vertexSize ≤ 2^W → j.rows.edgeSize ≤ 2^W →
        (∃ y s, evalRat (routingM G a k b u c S η) = some (some y) ∧ Solve.decode y s ∧
          Outputs p (tdWordRAM MachineKit.Portable.wordArithmetic) x s) ∧
        (∃ t ≤ C * (rebuild G a S + (400 * (W+1) * setupSize j +
            1200 * (k+1) * (W+1) * Solve.volume j.job)),
          HaltsWithin p (tdWordRAM MachineKit.Portable.wordArithmetic) x t) ∧
        p.wordSize x ≤ p.width + scale * (W+6+1) := by
  obtain ⟨C,PC,i,width,prog,scale,ho,ht⟩ := compiled
  letI := i
  let p : TDAlgorithm Instruction PC DynamicRoute.Input Solve.Output :=
    ⟨width, prog, fun y => scale * TDMachine.logInputSize y⟩
  refine ⟨C,PC,i,p,scale,fun _ => le_rfl,?_⟩
  intro n m L d l v r G a S b u c η D w W k j x h hL ht' hf ha
  obtain ⟨y,he,hd⟩ := source_result G a S b u c η D w W h
  obtain ⟨s,hr,hy⟩ := ho x
  change s = result _ at hy
  rw [hy] at hr
  exact ⟨⟨y,_,he,hd,hr⟩,⟨_,Nat.mul_le_mul_left C (time_le G a S b u c η D w W k h),ht _⟩,
    WordMetric.wordSize_le p (fun _ => le_rfl) _ (metric G a S b u c η D w W k h hL ht' hf ha)⟩


end BlockFlow.Impl.Fair.DynamicRoute
