import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.LocalSolver
import BlockFlow.Ipm.Nonlinear.Cache.Service

/-! # Cached prediction and local context query ranges

A live tick starts in the narrow norm box. The price predictor's
argument is bounded independently of the equation's cut quality.
RHS construction then uses just the original narrow primal entries. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Regularizer

open Engine Spec Rbcd SaddleSystem BlockSolver Cache BlockSolver.Arithmetic

variable {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
  {st : State ℝ S.N S.p S.q} {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
  {f : Nat} {C : ℝ}

theorem predict_trace (hd : d.Rep S) (hs : st.Rep S r v)
    (h : Narrow C r v) (hC : C + 1 ≤ (exponentCap f : ℝ)) (j : Fin S.p) :
    Trace (Supported f) (predictM d st j) := by
  have hv := (narrow_wide h hC).2 j
  unfold predictM
  simp only [Trace.bind_iff,Trace.ask_iff,evalExact_ask,evalOp,Supported,true_and]
  rw [hs.v_eq,hs.MTr_eq,hd.g,hd.mu,hs.P_eq]
  exact ⟨hv,Trace.ask (prediction_arg h hC j)⟩

theorem predictions_trace (hd : d.Rep S) (hs : st.Rep S r v)
    (h : Narrow C r v) (hC : C + 1 ≤ (exponentCap f : ℝ))
    (es : Entries ℝ (Fin S.p)) (acc : Fin S.p → ℝ) :
    Trace (Supported f) (predictionsM d st es acc) := by
  unfold predictionsM
  exact Trace.foldlM _ _ _ (fun t e => (predict_trace hd hs h hC e.1).bind (Trace.pure _))

theorem rhsEntry_trace (hs : st.Rep S r v) (h : Narrow C r v)
    (hC : C + 1 ≤ (exponentCap f : ℝ)) (pred : Fin S.p → ℝ) (R zero : ℝ) (c : Fin S.N) :
    Trace (Supported f) (rhsEntryM d st pred R zero c) := by
  unfold rhsEntryM
  refine (Trace.supported_of_within f (weightedSumM_within _ _ _)).bind ?_
  simp only [Trace.bind_iff,Trace.ask_iff,Supported,true_and]
  rw [hs.r_eq]
  exact ⟨(narrow_wide h hC).1 c,Trace.ask trivial⟩

theorem context_trace (hd : d.Rep S) (hs : st.Rep S r v)
    (h : Narrow C r v) (hC : C + 1 ≤ (exponentCap f : ℝ))
    {i : Fin S.q} (axis : Layout S i) :
    Trace (Supported f) (contextM d st axis) := by
  unfold contextM
  refine (Trace.supported_of_within f (blockRateM_within d st i)).bind ?_
  refine (Trace.ask (P:=Supported f) (q:=.const 0) trivial).bind ?_
  refine (predictions_trace hd hs h hC _ _).bind ?_
  refine (Trace.gather _ ?_).bind (Trace.pure _)
  intro j
  unfold rhsAxisM
  split
  · exact Trace.pure _
  · exact rhsEntry_trace hs h hC _ _ _ _

theorem response_trace (hd : d.Rep S) (hs : st.Rep S r v)
    (h : Narrow C r v) (hC : C + 1 ≤ (exponentCap f : ℝ))
    {i : Fin S.q} (axis : Layout S i) (FCall : BlockCall S i ℝ)
    (hF : ∀ x, Trace (Supported f) (FCall x)) {R : ℝ} (hR : 0 ≤ R)
    (hcap : R + 1 ≤ (exponentCap f : ℝ)) (ω : ℝ) (B b : Nat) :
    Trace (Supported f) (responseM d st axis FCall R ω B b) := by
  unfold responseM
  refine (context_trace hd hs h hC axis).bind ?_
  exact (service_trace f hR _ _ FCall _ _ ω B b hF hcap).bind (Trace.pure _)

-- Sketch: A returned response vector consists of accepted local
-- coordinates in the starting ball, and the unchanged old primal
-- outside the block. This conclusion needs no convergence theorem.
theorem response_box (hd : d.Rep S) (hs : st.Rep S r v)
    (h : Narrow C r v) {i : Fin S.q} (axis : Layout S i) (FCall : BlockCall S i ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hCR : C ≤ R) (ω : ℝ) (B b : Nat)
    {t : State ℝ S.N S.p S.q} {w : Fin S.N → ℝ}
    (hw : evalExact (responseM d st axis FCall R ω B b) = some (t,w)) :
    t = st ∧ (∀ c, |w c| ≤ R) ∧ (∀ c,S.blk c ≠ i → w c = r c) := by
  rw [responseM_eval hd hs] at hw
  generalize he : (evalExact (serviceM axis (fun c => S.lo c.val) FCall
    (S.blockRate r v i) (fun c => BlockSolver.rhs S i r v c.val) R ω B b)).1 = out at hw
  cases out with
  | none => simp at hw
  | some z =>
    have hb := service_box hR axis (fun c => S.lo c.val) FCall (S.blockRate r v i)
      (fun c => BlockSolver.rhs S i r v c.val) ω B b z he
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at hw
    obtain ⟨rfl,hw⟩ := hw
    subst w
    refine ⟨rfl,fun c => ?_,fun c hc => by simp [responseVector,hc]⟩
    unfold responseVector
    split
    · exact hb _
    · exact (h.1 c).trans hCR

end BlockFlow.Ipm.Nonlinear.Execution.Regularizer
