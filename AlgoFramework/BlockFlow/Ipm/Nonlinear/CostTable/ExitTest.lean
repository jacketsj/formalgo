import BlockFlow.Ipm.Nonlinear.CostTable.Service
import BlockFlow.Ipm.Nonlinear.Concrete.ExitTestExact

/-! # Full sparse provider at the concrete exit test

The verified circuit and other local gradients are required only
on positive coordinates. The actual acceptance method queries
its full value-gradient provider only on the loads of the strictly
feasible candidate. Exactness at that single input suffices; the
all-reply operation bound retains the sparse callback price. -/
namespace BlockFlow.Ipm.Nonlinear.CostTable
open Engine BlockFlow.Spec BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear.Concrete
open BlockFlow.Gen.Curvature

variable {I : BlockInstance}

-- Sketch: Observe the actual sparse load, then the provider at
-- that load only. The certificate scan and comparison have the
-- same exact formula as the reference predicate.
theorem testM_passes_at (cost : ValueGradient ℝ I.J) (out : ExitResult I) (ε δ : ℝ)
    (hc : evalExact (cost (I.load out.flow))=(I.objective out.flow,costGrad I.totalCost (I.load out.flow))) :
    evalExact (testM I.G I.group I.lower I.upper I.coeff out.flow out.price cost ε δ)=true ↔
      Passes (costGrad I.totalCost) ε δ out := by
  unfold testM
  rw [evalExact_bind,loadM_eval,evalExact_bind,hc,evalExact_bind]
  change evalExact (do
    let one ← Method.ask (R:=OpRet ℝ) (.const 1)
    let fac ← Method.ask (R:=OpRet ℝ) (.add one ε)
    let sc ← Method.ask (R:=OpRet ℝ) (.mul fac (evalExact (certificateM I.G I.group I.lower I.upper I.coeff
      out.flow out.price (costGrad I.totalCost (I.load out.flow)) (I.objective out.flow))))
    let th ← Method.ask (R:=OpRet ℝ) (.add sc δ)
    Method.ask (R:=OpRet ℝ) (.le (I.objective out.flow) th))=true ↔ _
  rw [certificateM_eval]
  simp only [evalExact_bind,evalExact_ask,evalOp,Passes]
  change decide (I.objective out.flow ≤ ((↑(1:ℚ):ℝ)+ε)*Certificate.certificateValue I (costGrad I.totalCost) out.flow out.price+δ)=true ↔ _
  simp only [Rat.cast_one,decide_eq_true_eq]

-- Sketch: Substitute the exact full local provider at the
-- positive candidate loads. Differentiability is required only
-- there; the callback may have arbitrary semantics elsewhere.
theorem fullTest_passes {L : Layout I.J I.K} (h : Valid L I.block) (ranks : Vector Nat I.J)
    (hr : RankRep L ranks) (calls : Calls L ℝ) (hc : LocalSpec I h ranks hr calls)
    (out : ExitResult I) (ε δ : ℝ) (hx : ∀ j,0 < I.load out.flow j)
    (hd : DifferentiableAt ℝ I.totalCost (I.load out.flow)) :
    evalExact (testM I.G I.group I.lower I.upper I.coeff out.flow out.price (fullM L calls) ε δ)=true ↔
      Passes (costGrad I.totalCost) ε δ out :=
  testM_passes_at (fullM L calls) out ε δ (fullM_correct I h ranks hr calls hc _ hx hd)

-- Sketch: The already priced certificate method uses its single
-- full cost-gradient call within the measured full-provider fee.
theorem fullTest_within {L : Layout I.J I.K} (h : Valid L I.block) (calls : Calls L ℝ)
    (out : ExitResult I) (ε δ : ℝ) (hCost T : Nat)
    (hc : ∀ B u,(calls B u).Accounts (opFee hCost) (fun r t=>r.cost+t ≤ T)) :
    (testM I.G I.group I.lower I.upper I.coeff out.flow out.price (fullM L calls) ε δ).Within (opFee hCost)
      (7+13*I.m+fullFee I.J I.K T) :=
  testM_within I.G I.group I.lower I.upper I.coeff out.flow out.price _ ε δ hCost _
    (fun x=>fullM_within h calls x hCost T hc)

end BlockFlow.Ipm.Nonlinear.CostTable
