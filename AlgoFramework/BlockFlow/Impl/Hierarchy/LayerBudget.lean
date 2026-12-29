import BlockFlow.Impl.Hierarchy.LayerWords
import Engine.Library.IndexedSortCSRCost

/-! # Explicit radix charge of one backward hierarchy layer

Compression emits at most one distinct key per vertex even when
the supplied key bound is wrong. Thus the secondary sort budget
depends only on the number of vertices.
-/

namespace BlockFlow.Impl.Hierarchy.LayerWords
open Engine Engine.Library MachineKit.Control

def budget (N B : ℕ) :=
  (B.log2+1)*(5*N+18) + ((N*(N+1)).log2+1)*(5*N+18) + 37*N+90

-- Sketch: The first sorting bound is the supplied key cap. In
-- the second pass there are at most N rows with radix N+1.
theorem work_le (x : Input) : work x ≤ budget (n x) (bound x) := by
  have h := Compression.compress_size n bound key x
  let y := groupInput (compressed x)
  have hc : y.1 ≤ n x := h.1
  have hl : IndexedSortCSR.len y = n x := by
    simpa only [IndexedSortCSR.len,y,groupInput,groupKeys,List.length_map,List.length_range]
      using (show (compressed x).2.length = n x from h.2.2)
  have hb : IndexedSortCSR.bound y ≤ n x*(n x+1) := by
    change y.1*1*(IndexedSortCSR.len y + 1) ≤ _
    rw [hl,Nat.mul_one]
    exact Nat.mul_le_mul_right _ hc
  have hlb : (IndexedSortCSR.bound y).log2 ≤ (n x*(n x+1)).log2 := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) hb
  have hm := Nat.mul_le_mul_right (5*n x+18) (Nat.add_le_add_right hlb 1)
  change Compression.work n bound x + IndexedSortCSR.work y + 3*n x + 10 ≤ _
  rw [IndexedSortCSR.work_eq,hl]
  unfold Compression.work Radix.work Radix.bits budget
  omega

end BlockFlow.Impl.Hierarchy.LayerWords
