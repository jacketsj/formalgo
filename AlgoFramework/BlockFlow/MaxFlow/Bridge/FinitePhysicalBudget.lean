import BlockFlow.MaxFlow.Bridge.FiniteProviderBudget
import BlockFlow.Impl.Finite.OuterPhysicalProvider

/-!
# Paying for the two point-width checks

The public power construction depends on the bit budget.
Scanning all six columns costs linear work even on failure.
-/

namespace BlockFlow.MaxFlow.Input.Resource

open Engine BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Services
open BlockFlow.Ipm.Driver BlockFlow.Approx.Level BlockFlow.Impl.Finite.Outer


open BlockFlow.Impl.Finite BlockFlow.Impl.Settings BlockFlow.Impl.Runtime

theorem pointWidth (a g : ℕ) : Small (fun P => pointBits a (ell P) g) := by
  have hp : Small (fun P => publicWidth a (ell P) g) :=
    ((constant settingsWidthCoeff).mul (((constant 112).mul bits).add
      (constant (Nat.clog 2 (a+1))))).add ((constant (localCoeff a+g+32)).mul bits)
  exact ((constant 8).mul hp).add (constant 3)

-- Sketch: Charge both guards unconditionally and reuse the inner bill.
theorem physicalWork (a g : ℕ) :
    Linear (fun P => total (P.normalized.physicalProviderBill (ell P) a g)) := by
  simp only [physicalProviderBill, widthProviderBill, pointGuardFee, total_add, total_mk]
  have hg := (fixed (0+0)).add (((ofSmall ((constant 2).mul (pointWidth a g))).add
    (Linear.left (constant 17) ((size.add reduced).add reduced))).add (fixed 10))
  exact hg.add ((checkedWork a g).add hg)
end BlockFlow.MaxFlow.Input.Resource
