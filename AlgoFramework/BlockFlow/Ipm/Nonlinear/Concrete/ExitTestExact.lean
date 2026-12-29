import BlockFlow.Ipm.Nonlinear.Concrete.ExitTest

/-! # Exact acceptance semantics

The edge scan yields the exact certificate value. Its final scalar
comparison is precisely the driver's Passes predicate. The value
and gradient oracle remains a separately specified dependency,
with a mathematical interpretation for the public real-arithmetic
law. -/
namespace BlockFlow.Ipm.Nonlinear.Concrete
open Engine BlockFlow.Spec BlockFlow.Ipm.Driver BlockFlow.Ipm.Certificate
open BlockFlow.Gen.Curvature Finset

variable {I : BlockInstance}

/-- The cost oracle on materialized group loads. -/
def ValueGradientSpec (I : BlockInstance) (cost : ValueGradient ℝ I.J) : Prop :=
  ∀ z, evalExact (cost z)=(I.totalCost z,costGrad I.totalCost z)

noncomputable def referenceValueGradient (I : BlockInstance) : ValueGradient ℝ I.J :=
  fun z=>pure (I.totalCost z,costGrad I.totalCost z)

theorem referenceValueGradient_spec (I : BlockInstance) : ValueGradientSpec I (referenceValueGradient I) := by
  intro z
  rfl

noncomputable def certificateTerm (I : BlockInstance) (gC : (Fin I.J→ℝ)→Fin I.J→ℝ)
    (f : Fin I.m→ℝ) (p : Fin I.n→ℝ) (e : Fin I.m) : ℝ :=
  min (-(reducedGrad I gC p f e*(f e-I.lower e))) (reducedGrad I gC p f e*(I.upper e-f e))

theorem certificateCellM_eval (I : BlockInstance) (gC : (Fin I.J→ℝ)→Fin I.J→ℝ)
    (f : Fin I.m→ℝ) (p : Fin I.n→ℝ) (e : Fin I.m) :
    evalExact (certificateCellM I.G I.group I.lower I.upper I.coeff f p (gC (I.load f)) 0 e)=
      certificateTerm I gC f p e := by
  unfold certificateCellM certificateTerm reducedGrad Digraph.grad
  simp only [evalExact_bind,evalExact_ask,evalOp,evalExact_pure,zero_sub,decide_eq_true_eq,min_def]

private theorem certificateFold_eval (I : BlockInstance) (gC : (Fin I.J→ℝ)→Fin I.J→ℝ)
    (f : Fin I.m→ℝ) (p : Fin I.n→ℝ) (es : List (Fin I.m)) (acc : ℝ) :
    evalExact (es.foldlM (certificateStepM I.G I.group I.lower I.upper I.coeff f p (gC (I.load f)) 0) acc)=
      acc+(es.map (certificateTerm I gC f p)).sum := by
  induction es generalizing acc with
  | nil => simp
  | cons e es ih =>
    rw [List.foldlM_cons,evalExact_bind]
    have he : evalExact (certificateStepM I.G I.group I.lower I.upper I.coeff f p (gC (I.load f)) 0 acc e)=
        acc+certificateTerm I gC f p e := by
      unfold certificateStepM
      rw [evalExact_bind,certificateCellM_eval]
      rfl
    rw [he,ih,List.map_cons,List.sum_cons,add_assoc]

-- Sketch: The seed is the actual objective value, and every
-- edge contributes its original affine endpoint minimum once.
theorem certificateM_eval (I : BlockInstance) (gC : (Fin I.J→ℝ)→Fin I.J→ℝ)
    (f : Fin I.m→ℝ) (p : Fin I.n→ℝ) :
    evalExact (certificateM I.G I.group I.lower I.upper I.coeff f p (gC (I.load f)) (I.objective f))=
      certificateValue I gC f p := by
  unfold certificateM
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero]
  change evalExact ((List.finRange I.m).foldlM
    (certificateStepM I.G I.group I.lower I.upper I.coeff f p (gC (I.load f)) 0) (I.objective f))=_
  rw [certificateFold_eval,← List.sum_toFinset _ (List.nodup_finRange I.m),List.toFinset_finRange]
  rfl

-- Sketch: Substitute the sparse load observation and the exact
-- value-gradient contract. The certificate scan and final five
-- requests perform the original comparison with no proof choice.
theorem testM_passes (I : BlockInstance) (cost : ValueGradient ℝ I.J) (hc : ValueGradientSpec I cost)
    (out : ExitResult I) (ε δ : ℝ) :
    evalExact (testM I.G I.group I.lower I.upper I.coeff out.flow out.price cost ε δ)=true ↔
      Passes (costGrad I.totalCost) ε δ out := by
  unfold testM
  rw [evalExact_bind,loadM_eval,evalExact_bind,hc]
  rw [evalExact_bind]
  change evalExact (do
    let one ← Method.ask (R:=OpRet ℝ) (.const 1)
    let fac ← Method.ask (R:=OpRet ℝ) (.add one ε)
    let scaled ← Method.ask (R:=OpRet ℝ) (.mul fac (evalExact (certificateM I.G I.group I.lower I.upper I.coeff
      out.flow out.price (costGrad I.totalCost (I.load out.flow)) (I.objective out.flow))))
    let threshold ← Method.ask (R:=OpRet ℝ) (.add scaled δ)
    Method.ask (R:=OpRet ℝ) (.le (I.objective out.flow) threshold))=true ↔ _
  rw [certificateM_eval]
  simp only [evalExact_bind,evalExact_ask,evalOp,Passes]
  change decide (I.objective out.flow≤((↑(1:ℚ):ℝ)+ε)*certificateValue I (costGrad I.totalCost) out.flow out.price+δ)=true ↔ _
  simp only [Rat.cast_one,decide_eq_true_eq]

/-- The exact reference evaluation using the actual acceptance
method. Only the value/gradient calls use their mathematical
oracle interpretation. -/
noncomputable def exitTest (I : BlockInstance) (out : ExitResult I) (ε δ : ℝ) : Bool :=
  evalExact (testM I.G I.group I.lower I.upper I.coeff out.flow out.price (referenceValueGradient I) ε δ)

theorem exitTest_passes (I : BlockInstance) (out : ExitResult I) (ε δ : ℝ) :
    exitTest I out ε δ=true ↔ Passes (costGrad I.totalCost) ε δ out :=
  testM_passes I (referenceValueGradient I) (referenceValueGradient_spec I) out ε δ

end BlockFlow.Ipm.Nonlinear.Concrete
