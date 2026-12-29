import BlockFlow.Impl.Finite.OuterWidthProvider
import BlockFlow.Impl.Finite.OuterCheckedProvider

/-! Installed guarded physical refinement provider. It retains
all existing graph, serializer, tape and retry guards and checks
the six point vectors on both sides of that concrete callback. -/

namespace BlockFlow.MaxFlow.Input
open Engine BlockFlow.Gen BlockFlow.Impl.Finite.Outer
open scoped ENNReal

variable (P : Input)

/-- The final physical-width-guarded instance of the concrete
finite refinement service. -/
def physicalProvider (a g : ℕ) : P.FiniteProvider FiniteRandomRet :=
  P.widthProvider a g (P.checkedProvider a g)

/-- Its complete three-counter work allowance. -/
def physicalProviderBill (ell a g : ℕ) : FiniteWork :=
  P.widthProviderBill ell a g (P.checkedProviderBill ell a g)

/-- The physical provider enjoys the same local correctness law. -/
-- Sketch: Specialize the transparent width wrapper to the
-- previously certified actual provider.
theorem physicalProvider_correct (hcap : ∀ e, 0 < P.cap e) (a g : ℕ) :
    FiniteProvider.Correct P hcap a g (P.physicalProvider a g) finiteRandomProvide (P.providerRisk a) :=
  P.widthProvider_correct hcap a g _ _ (P.checkedProvider_correct hcap a g)

/-- The complete physically guarded implementation has uniform
pathwise work, including its two additional fixed scans. -/
-- Sketch: Specialize the wrapper bill to the actual provider.
theorem physicalProvider_bounded (hcap : ∀ e, 0 < P.cap e) (a g : ℕ) :
    FiniteProvider.Bounded P g (P.physicalProvider a g)
      (P.physicalProviderBill (scaleBits P.decisionScale) a g) :=
  P.widthProvider_bounded a g _ _ (P.checkedProvider_bounded hcap a g)

/-- No additional random digit is consumed by the physical guards. -/
-- Sketch: Both checks are deterministic and purely post/preprocessing.
theorem physicalProvider_within (a g F : ℕ) (b : P.Setup) (S : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges) :
    (P.physicalProvider a g F b S c q).Within randomPrice (P.checkedProviderBitBill b.ell a) :=
  P.widthProvider_within a g _ F b S c q _ _ (P.checkedProvider_within a g F b S c q)

end BlockFlow.MaxFlow.Input
