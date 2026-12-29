import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Check
import BlockFlow.Ipm.Nonlinear.Cache.Attempt
import BlockFlow.Ipm.Nonlinear.Cache.RawWork

/-! # All-tape query support of the stopped numerical controller

Before every live step the cached norm guard establishes the narrow
box. Its resulting prices and primal entries satisfy the wide box;
if that state overshoots the cutoff, the next tick returns it without
issuing further regularizer queries. Exhausted searches retain the
previous state and the terminal check is covered in either case. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Regularizer

open Engine Spec Rbcd SaddleSystem Cache BlockSolver.Arithmetic

variable {S : SaddleSystem}

/-- Public numeric conditions for the query fuel. -/
structure Limits (f : Nat) (p : Program S ℝ) : Prop where
  cutoff_nonneg : 0 ≤ p.cutoff
  radius_ge : p.cutoff ≤ p.radius
  cap : p.cutoff + (p.radius + p.cutoff)+1 ≤ (exponentCap f : ℝ)

/-- A represented state whose terminal regularizer operands fit. -/
def Live (f : Nat) (st : State ℝ S.N S.p S.q) : Prop :=
  ∃ r v, st.Rep S r v ∧ Wide f r v

theorem trace_post_bind {A B : Type} {P : OpQ ℝ → Prop}
    {m : Method (OpRet ℝ) A} {k : A → Method (OpRet ℝ) B} {Q : B → Prop}
    (hm : Trace P m) (hk : Trace P (k (evalExact m)) ∧ Q (evalExact (k (evalExact m)))) :
    Trace P (m >>= k) ∧ Q (evalExact (m >>= k)) :=
  ⟨hm.bind hk.1,by rw [evalExact_bind]; exact hk.2⟩

variable {f : Nat} {p : Program S ℝ} {resp : Refine.Response S}
  (hp : p.Rep resp) (hl : Limits f p)
  (hF : ∀ i x, Trace (Supported f) (p.FCall i x))
include hp hl hF

theorem option_trace {st : State ℝ S.N S.p S.q} {r v} (hs : st.Rep S r v)
    (hn : Narrow p.cutoff r v) (l : Option (Fin (S.p + S.q))) :
    Trace (Supported f) (scheduledOptionM p.data st p.axis p.FCall p.radius
      p.tolerance p.bits l) := by
  have hR := hl.cutoff_nonneg.trans hl.radius_ge
  have hC : p.cutoff + 1 ≤ (exponentCap f : ℝ) := by linarith [hl.cap,hl.cutoff_nonneg]
  have hcap : p.radius + 1 ≤ (exponentCap f : ℝ) := by linarith [hl.cap,hl.cutoff_nonneg]
  cases l with
  | none => exact Trace.pure _
  | some l =>
    induction l using Fin.addCases with
    | left j =>
      simp only [scheduledOptionM,Fin.addCases_left]
      exact (priceStep_trace hp.data hs hn hC j).map some
    | right i =>
      simp only [scheduledOptionM,Fin.addCases_right,solveBlockM]
      refine (response_trace hp.data hs hn hC (p.axis i) (p.FCall i) (hF i) hR hcap
        p.tolerance _ _).bind ?_
      generalize he : evalExact (responseM p.data st (p.axis i) (p.FCall i) p.radius
        p.tolerance (p.bits i) (p.bits i+p.bits i)) = out
      cases out with
      | none => exact Trace.pure _
      | some z =>
        obtain ⟨ht,hw,hoff⟩ := response_box hp.data hs hn (p.axis i) (p.FCall i)
          hR hl.radius_ge p.tolerance _ _ he
        rcases z with ⟨t,w⟩
        dsimp only at ht hw hoff
        subst t
        exact (blockStep_trace hp.data hs hn hR hl.cutoff_nonneg hl.cap i w hw hoff).map some

-- Sketch: Successful response coordinates fit the prescribed box,
-- and on exhaustion the response is exactly the previous vector.
omit hF in
theorem response_model_box {st : State ℝ S.N S.p S.q} {r v} (hs : st.Rep S r v)
    (hn : Narrow p.cutoff r v) (i : Fin S.q) :
    (∀ c, |resp r v i c| ≤ p.radius) ∧ (∀ c, S.blk c ≠ i → resp r v i c = r c) := by
  have hR := hl.cutoff_nonneg.trans hl.radius_ge
  have h := hp.response hs i
  generalize he : evalExact (responseM p.data st (p.axis i) (p.FCall i) p.radius
    p.tolerance (p.bits i) (p.bits i+p.bits i)) = out at h
  cases out with
  | none =>
    change resp r v i = r at h
    rw [h]
    exact ⟨fun c => (hn.1 c).trans hl.radius_ge,fun _ _ => rfl⟩
  | some z =>
    change z.1 = st ∧ z.2 = resp r v i ∧ _ at h
    obtain ⟨ht,hw,hoff⟩ := response_box hp.data hs hn (p.axis i) (p.FCall i)
      hR hl.radius_ge p.tolerance _ _ he
    rw [← h.2.1]
    exact ⟨hw,hoff⟩

-- Sketch: The model price and block updates issue exactly the
-- supported inverse arguments, so their outputs fit the wide box.
omit hF in
theorem option_wide {st : State ℝ S.N S.p S.q} {r v} (hs : st.Rep S r v)
    (hn : Narrow p.cutoff r v) (l : Option (Fin (S.p + S.q))) :
    Wide f (optionState S r v (resp r v) l).1 (optionState S r v (resp r v) l).2 := by
  have hR := hl.cutoff_nonneg.trans hl.radius_ge
  have hC : p.cutoff + 1 ≤ (exponentCap f : ℝ) := by linarith [hl.cap,hl.cutoff_nonneg]
  have hcap : p.radius + 1 ≤ (exponentCap f : ℝ) := by linarith [hl.cap,hl.cutoff_nonneg]
  have hw := narrow_wide hn hC
  cases l with
  | none => exact hw
  | some l =>
    induction l using Fin.addCases with
    | left j =>
      simp only [optionState,optStep,Fin.addCases_left,priceStep]
      refine ⟨hw.1,fun k => ?_⟩
      by_cases hk : k=j
      · subst k
        rw [Function.update_self]
        exact inverse_magnitude (prediction_arg hn hC j)
      · rw [Function.update_of_ne hk]
        exact hw.2 k
    | right i =>
      simp only [optionState,optStep,Fin.addCases_right,blockStep]
      obtain ⟨hb,hoff⟩ := response_model_box hp hl hs hn i
      exact ⟨fun c => small_H (by linarith [hb c]),
        fun j => inverse_magnitude (block_arg hn hR hl.cap hl.cutoff_nonneg i hb hoff j)⟩

omit hF in
theorem option_live {st : State ℝ S.N S.p S.q} {r v} (hs : st.Rep S r v)
    (hn : Narrow p.cutoff r v) (l : Option (Fin (S.p + S.q))) :
    Live f ((evalExact (scheduledOptionM p.data st p.axis p.FCall p.radius p.tolerance
      p.bits l)).getD st) := by
  exact ⟨_,_,scheduledOptionM_fallback_spec hp.data hs p.axis p.FCall p.radius
    p.tolerance p.bits (resp r v) (hp.response hs) l,option_wide hp hl hs hn l⟩

theorem run_trace {D : Nat} [NeZero D] (xs : List (Fin D × Fin D))
    (st : State ℝ S.N S.p S.q) (b : Nat) (hs : Live f st) :
    Trace (Supported f) (p.runM xs st b) ∧
      ∀ t, evalExact (p.runM xs st b) = some t → Live (S := S) f t := by
  induction xs generalizing st b with
  | nil => exact ⟨Trace.pure _,fun t ht => (Option.some.inj ht) ▸ hs⟩
  | cons x xs ih =>
    obtain ⟨r,v,hr,hw⟩ := hs
    rw [Program.runM]
    have hle : Trace (Supported f)
        (Method.ask (R := OpRet ℝ) (.le p.cutoff st.norm) : Method (OpRet ℝ) Bool) :=
      Trace.ask trivial
    refine trace_post_bind (Q := fun o => ∀ t : State ℝ S.N S.p S.q, o = some t → Live (S := S) f t) hle ?_
    have hEval : evalExact (Method.ask (R:=OpRet ℝ) (.le p.cutoff st.norm)) =
        decide (p.cutoff ≤ st.norm) := rfl
    rw [hEval]
    by_cases hstop : p.cutoff ≤ st.norm
    · simp only [hstop,decide_true,if_true,evalExact_pure]
      exact ⟨Trace.pure _,fun t ht => (Option.some.inj ht) ▸ ⟨r,v,hr,hw⟩⟩
    · have hn : Narrow p.cutoff r v := norm_narrow (by
        have h := le_of_lt (lt_of_not_ge hstop)
        rwa [hr.norm_eq] at h)
      simp only [hstop,decide_false,Bool.false_eq_true,if_false]
      have hcols := fun j => (hp.cols j).length_le
      refine trace_post_bind (Q := fun o => ∀ t : State ℝ S.N S.p S.q, o = some t → Live (S := S) f t)
        (Trace.supported_of_within f (fun hCost =>
          selectM_within p.data p.cols st p.rate x hCost S.q hcols)) ?_
      let l := evalExact (selectM p.data p.cols st p.rate x)
      by_cases hcharge : blockCharge S l ≤ b
      · rw [if_pos hcharge]
        exact trace_post_bind (Q := fun o => ∀ t : State ℝ S.N S.p S.q, o = some t → Live (S := S) f t)
          (option_trace hp hl hF hr hn l)
          (ih _ _ (option_live hp hl hr hn l))
      · rw [if_neg hcharge]
        exact ⟨Trace.pure _,fun _ h => by simp at h⟩

theorem attempt_trace {D K : Nat} [NeZero D] (g : Refine.Trial D K) (b : Nat) :
    Trace (Supported f) (p.attemptM g b) := by
  unfold Program.attemptM
  refine (Trace.supported_of_within f (seedM_within p.data)).bind ?_
  let st := evalExact (seedM p.data)
  have hseed := seedM_spec hp.data
  have hs : Live f st := ⟨0,0,hseed,narrow_wide (C:=p.cutoff)
    ⟨fun _=>by simpa using hl.cutoff_nonneg,fun _=>by simpa using hl.cutoff_nonneg⟩
    (by linarith [hl.cap,hl.cutoff_nonneg,hl.radius_ge])⟩
  obtain ⟨ht,hlive⟩ := run_trace hp hl hF (List.ofFn g) st b hs
  refine ht.bind ?_
  generalize he : evalExact (p.runM (List.ofFn g) st b) = out
  cases out with
  | none => exact Trace.pure _
  | some t =>
    obtain ⟨r,v,hr,hw⟩ := hlive t he
    exact (check_trace hr hw p.axis p.FCall hF _).bind (Trace.pure _)

theorem retry_trace {D K : Nat} [NeZero D] (gs : List (Refine.Trial D K)) (b : Nat) :
    Trace (Supported f) (p.retryM b gs) := by
  induction gs with
  | nil => exact Trace.pure _
  | cons g gs ih =>
    rw [Program.retryM]
    refine (attempt_trace hp hl hF g b).bind ?_
    cases evalExact (p.attemptM g b) with
    | none => exact ih
    | some z => exact Trace.pure _

end BlockFlow.Ipm.Nonlinear.Execution.Regularizer
