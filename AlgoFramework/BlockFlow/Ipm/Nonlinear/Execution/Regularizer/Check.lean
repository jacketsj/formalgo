import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Patch
import BlockFlow.Ipm.Nonlinear.Cache.Check

/-! # Terminal residual checks on possibly overshooting states

The final sparse residual check uses H on stored coordinates.
The wide box supplied by the previous step covers both primal
and price regularizer inputs, even on a failed trial. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Regularizer

open Engine Spec Rbcd SaddleSystem Cache BlockSolver.Arithmetic

variable {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
  {st : State ℝ S.N S.p S.q} {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
  {f : Nat}

theorem priceCheck_trace (hs : st.Rep S r v) (h : Wide f r v) (eta : ℝ)
    (j : Fin S.p) : Trace (Supported f) (priceCheckM d st eta j) := by
  unfold priceCheckM
  simp only [Trace.bind_iff,Trace.ask_iff,Supported,true_and]
  rw [hs.v_eq]
  exact ⟨h.2 j,Trace.ask trivial⟩

theorem primalCheck_trace (hs : st.Rep S r v) (h : Wide f r v)
    (eta zero : ℝ) (c : Fin S.N) (val : ℝ) :
    Trace (Supported f) (primalCheckM d st eta zero c val) := by
  unfold primalCheckM
  refine (Trace.supported_of_within f (weightedSumM_within _ _ _)).bind ?_
  refine (Trace.ask (P:=Supported f) (q:=.H (st.r c)) ?_).bind ?_
  · rw [hs.r_eq]; exact h.1 c
  · simp only [Trace.bind_iff,Trace.ask_iff,Supported,true_and]
    exact Trace.pure _

theorem all_trace {A : Type} (g : A → Method (OpRet ℝ) Bool) (xs : List A)
    (hg : ∀ a, Trace (Supported f) (g a)) :
    Trace (Supported f) (allM g xs) := by
  unfold allM
  exact Trace.foldlM _ _ _ (fun b a => (hg a).bind (Trace.pure _))

theorem blockCheck_trace (hs : st.Rep S r v) (h : Wide f r v)
    {i : Fin S.q} (axis : Layout S i) (FCall : BlockCall S i ℝ)
    (hF : ∀ x, Trace (Supported f) (FCall x)) (eta zero : ℝ) :
    Trace (Supported f) (blockCheckM d st axis FCall eta zero) := by
  unfold blockCheckM
  refine (hF _).bind ?_
  refine all_trace _ _ ?_
  intro j
  split
  · exact Trace.pure _
  · exact primalCheck_trace hs h _ _ _ _

theorem check_trace (hs : st.Rep S r v) (h : Wide f r v)
    (axis : ∀ i, Layout S i) (FCall : ∀ i, BlockCall S i ℝ)
    (hF : ∀ i x, Trace (Supported f) (FCall i x)) (eta : ℝ) :
    Trace (Supported f) (checkM d st axis FCall eta) := by
  unfold checkM
  refine (Trace.ask (P := Supported f) (q:=.const 0) trivial).bind ?_
  refine (all_trace _ _ (priceCheck_trace hs h eta)).bind ?_
  exact (all_trace _ _ (fun i => blockCheck_trace hs h _ _ (hF i) _ _)).bind
    (Trace.pure _)

end BlockFlow.Ipm.Nonlinear.Execution.Regularizer
