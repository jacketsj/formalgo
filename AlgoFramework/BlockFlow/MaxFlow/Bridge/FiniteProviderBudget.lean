import BlockFlow.MaxFlow.Bridge.FinitePreparation
import BlockFlow.Impl.Finite.OuterCheckedProviderData

/-!
# Uniform allowances for the guarded finite provider

Compose the graph, payload, retry and state update costs. Each
stage sees one active graph and polynomially many passes in the
bit scale. Both bounds refer to the same guarded provider.
-/

namespace BlockFlow.MaxFlow.Input.Resource

open Engine BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Services
open BlockFlow.Ipm.Driver BlockFlow.Approx.Level BlockFlow.Impl.Finite.Outer

theorem checkedFamily (a g : ℕ) :
    Linear (fun P => total (P.normalized.familyCheckedBill (ell P) a g)) := by
  simp only [familyCheckedBill, total_add, total_mk]
  refine Linear.add (prep a g) ?_
  have hs := ((Linear.left (constant 4) (tape a)).add (fixed 4)).add (fixed 0)
  have hsize := (((size.add (Linear.left (constant 2) reduced)).add count).add volume).add (fixed 1)
  exact hs.add (((retries a).add (fixed 1)).add (Linear.left (constant 150) hsize))

theorem checkedWork (a g : ℕ) :
    Linear (fun P => total (P.normalized.checkedProviderBill (ell P) a g)) := by
  simp only [checkedProviderBill, checkedProviderCoreBill, total_add, total_mk]
  have hguard := (fixed (0+0)).add
    (((ofSmall ((constant 120).mul bits)).add (Linear.left (constant 22) reduced)).add (fixed 6))
  have hbase := (((Linear.left (constant 8) reduced).add (fixed 1)).add
    (Linear.left (constant 2) reduced)).add (fixed 0)
  exact hguard.add ((hbase.add (graphWork a)).add (checkedFamily a g))

theorem checkedDigits (a : ℕ) :
    Linear (fun P => P.normalized.checkedProviderBitBill (ell P) a) :=
  (graphDigits a).add (tape a)

end BlockFlow.MaxFlow.Input.Resource
