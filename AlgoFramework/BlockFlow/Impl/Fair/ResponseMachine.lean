import BlockFlow.Impl.Fair.ResponseTime
import BlockFlow.Impl.Fair.ResponseWord
import BlockFlow.Impl.Finite.RationalServiceBound

/-! One uniform word machine for a complete weighted routing response. -/

namespace BlockFlow.Impl.Fair.ResponseWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Impl.Finite.RationalService (Instruction)

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 2000000 in
-- Sketch: The input bounds supply every guard for the signed rows
-- and grid arithmetic. The output branch is the original source sum.
theorem word_response :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC)
        (a : TDAlgorithm Instruction PC ResponseWords.Input Route.Output),
      ∀ {n m L d w l D k v W : ℕ} (G : Digraph n m) (rs : RowData n m L)
        (u : BoxData ℚ m) (b : Fin n → ℚ) (ms : Vector (List (Fin L)) n)
        (z : Fin L → ℚ × ℚ) (inv : Fin L → ℚ),
        Trace.Box D w u → Trace.Cells D w b → GridSize d D →
        n ≤ 2 ^ W → m ≤ 2 ^ l → d + Trace.errBits l w + 1 ≤ W →
        (∀ i, Trace.Pair k (z i)) → (∀ i, RatWidth v (inv i)) →
        Registers.width (max k v) 2 ≤ W → k+k+1+v ≤ W →
        (∀ i, 1 + (PotentialWords.memberships ms i).length * (k+k+1+v+1) ≤ W) →
        L ≤ 2 ^ W → Buckets.size ms ≤ 2 ^ W →
        let x := input G u b ms z inv D w W
        (∃ r y, evalRat (responseM G rs ms u b 0 inv z) = some r ∧ decode r y ∧
          Outputs a (tdWordRAM MachineKit.Portable.wordArithmetic) x y) ∧
        (∃ t ≤ C * (W+1) * (m+n+L+Buckets.size ms+1),
          HaltsWithin a (tdWordRAM MachineKit.Portable.wordArithmetic) x t) ∧
        a.wordSize x ≤ a.width + a.scale * (W+6+1) := by
  obtain ⟨C,PC,i,a,h,t⟩ := compiled
  refine ⟨C * 360,PC,i,a,?_⟩
  intro n m L d w l D k v W G rs u b ms z inv hu hb hd hn hm hw hz hi hc hk hs hL hv
  obtain ⟨r,he,hr⟩ := exact_output G u b ms z inv hz hi hc hk hs rs hu hb hd hm hw
  obtain ⟨y,ho,hy⟩ := h (input G u b ms z inv D w W)
  change y = output _ at hy
  rw [hy] at ho
  refine ⟨⟨r,_,he,hr,ho⟩,⟨_,?_,t _⟩,WordMetric.wordSize_le a _
    (metric G u b ms z inv hu hb hd hn hm hw hz hi hk hL hv)⟩
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left C
    (total_le G u b ms z inv hd hm hw)

end BlockFlow.Impl.Fair.ResponseWords
