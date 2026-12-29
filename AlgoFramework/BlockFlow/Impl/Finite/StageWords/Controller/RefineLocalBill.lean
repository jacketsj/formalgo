import BlockFlow.Impl.Finite.StageWords.Controller.RefineHeaderBillCore
import BlockFlow.Impl.Finite.StageWords.Controller.BuilderFrameBill
import BlockFlow.Impl.Finite.StageWords.Controller.RefineCountRegion

/-! Public structural and arithmetic allowances for the local
physical IPM numerical service. The separately certified graph
algorithm has its own additive work term. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open BlockFlow.MaxFlow.Input

/-- Fixed scalar circuit allowance for the two public count
limits, independent of the graph and actual numerical words. -/
def countFee : ℕ := qualityCoeff+iterationCoeffBase+60

variable (P : BlockFlow.MaxFlow.Input)

def builderBill (a ell g A : ℕ) := 8*Frame.spanBill P ell+Frame.frameBill P ell A+
  400000*P.familySourceSpanCap ell*(A+12*ell+1)+headerBill P a ell g+5

def settingsBill (a ell : ℕ) := 1000000000000*(112*ell+Nat.clog 2 (a+1))

def localBill (a ell g A tapeLen : ℕ) :=
  clogFee (a+1)+2*pointBits a ell g+4*(P.n+5*P.redEdges)+8*(21+4*P.n+19*P.redEdges)+
    20*P.redEdges+120*ell+7*tapeLen+countFee+settingsBill a ell+builderBill P a ell g A+80

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
