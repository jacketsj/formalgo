import BlockFlow.Ipm.Nonlinear.Cache.Live.StoredGrouped
import BlockFlow.Ipm.Nonlinear.Cache.Live.LocalAnswer

/-! # Local answer words for a stored nonlinear response

The grouped response certificate ensures success at each live
state. Keep the successful local dense vector in any represented
member order, then convert exactly those member coordinates
to the retained trial grid. -/
namespace BlockFlow.Ipm.Nonlinear.Cache.Live
open Engine Engine.FixedGrid BlockFlow.Spec BlockFlow.Rbcd BlockSolver
open BlockSolver.Arithmetic BlockSolver.GridResponse
open Ellipsoid.Solver.Dense BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ)

/-- Mathematical success evidence for the actual grouped method
at a live iterate, before local-grid conversion. -/
theorem grouped_actual (ω : ℝ) (hω : 0<ω) (hk : BlockWidth I k)
    (approx : Response c.saddle) (himpl : GroupedImplementation c k ω approx)
    (r : Fin c.saddle.N→ℝ) (v : Fin c.saddle.p→ℝ)
    (hr : c.saddle.Dom r) (hlive : (∑ a, |r a|)+∑ j, |v j| < cutoff (initialBound c))
    (i : Fin c.saddle.q) :
    ∃ (l : Nat) (index : Fiber c.saddle i≃Fin l)
      (data : Data ℝ c.saddle.N c.saddle.p c.saddle.q) (st : State ℝ c.saddle.N c.saddle.p c.saddle.q)
      (cost : Oracle.CostCall ℝ l),
      data.Rep c.saddle ∧ st.Rep c.saddle r v ∧
      evalExact (responseM (data.guarded (margin c k)) st (axisIndex c.saddle i)
        (Oracle.blockMapM index (src c i index) cost) (R c) (ω/2) (bitsAt c k i ω)
        (bitsAt c k i ω+bitsAt c k i ω)) = some (st,approx r v i) := by
  obtain ⟨l,index,data,st,cost,hd,hst,hobs,herr⟩ := himpl r v hr hlive i
  have hex : ∃ w', evalExact (responseM (data.guarded (margin c k)) st (axisIndex c.saddle i)
      (Oracle.blockMapM index (src c i index) cost) (R c) (ω/2) (bitsAt c k i ω) (bitsAt c k i ω+bitsAt c k i ω)) =
        some (st,w') ∧ c.saddle.IsApproxBlockResponse r v i ω w' ∧
          ∀ j, |w' j|≤R c := by
    by_cases hload : (src c i index).loads=true
    · by_cases hl : 0<l
      · obtain ⟨⟨L₀,hcurv⟩,herror⟩ := herr hload hl
        exact grouped_liveAt c k i index ω hω hl hload hk hr hlive cost hcurv herror hd hst
      · exact exact_liveAt c k i index ω hω (Or.inr (by omega)) hk hr hlive cost hd hst
    · exact exact_liveAt c k i index ω hω (Or.inl (Bool.eq_false_of_not_eq_true hload)) hk hr hlive cost hd hst
  obtain ⟨w',he,_,_⟩ := hex
  have he' : approx r v i=w' := by
    rw [hobs,observedAt,he]
    rfl
  exact ⟨l,index,data,st,cost,hd,hst,he' ▸ he⟩

-- Sketch: a successful response in the canonical axes also succeeds
-- in the caller's represented member layout. Extract its dense
-- result and round only the actual selected member coordinates.
theorem answer_of_observed {l L : Nat} (i : Fin c.saddle.q)
    (index : Fiber c.saddle i≃Fin l) (order : Fiber c.saddle i≃Fin L)
    (ω : ℝ) (n : Nat) (r : Fin c.saddle.N→ℝ) (v : Fin c.saddle.p→ℝ)
    (data : Data ℝ c.saddle.N c.saddle.p c.saddle.q) (st : State ℝ c.saddle.N c.saddle.p c.saddle.q)
    (cost : Oracle.CostCall ℝ l) (hd : data.Rep c.saddle) (hst : st.Rep c.saddle r v)
    {w : Fin c.saddle.N→ℝ}
    (he : evalExact (responseM (data.guarded (margin c k)) st (axisIndex c.saddle i)
      (Oracle.blockMapM index (src c i index) cost) (R c) (ω/2) (bitsAt c k i ω)
      (bitsAt c k i ω+bitsAt c k i ω))=some (st,w)) :
    ∃ z, evalExact (localResponseM (data.guarded (margin c k)) st (layoutFromIndex order)
      (Oracle.blockMapM index (src c i index) cost) (R c) (ω/2) (bitsAt c k i ω)
      (bitsAt c k i ω+bitsAt c k i ω))=some (st,z) ∧
      (answerWords n order z).length=L ∧
      ∀ a : Fiber c.saddle i, value n (Storage.read (answerWords n order z) (order a).val)=
        rounded n r (observedAt c k i index ω r data st cost) i a.val := by
  let F := Oracle.blockMapM index (src c i index) cost
  let B := bitsAt c k i ω
  let localCall := localResponseM (data.guarded (margin c k)) st (layoutFromIndex order)
    F (R c) (ω/2) B (B+B)
  have he' : evalExact (responseM (data.guarded (margin c k)) st (layoutFromIndex order)
      F (R c) (ω/2) B (B+B))=some (st,w) := by
    rw [guarded_responseM_layout_eq hd hst (axisIndex c.saddle i) (layoutFromIndex order)]
    exact he
  rw [responseM_eq_local] at he'
  change (evalExact localCall).map _=some (st,w) at he'
  cases hlocal : evalExact localCall with
  | none => rw [hlocal] at he'; contradiction
  | some z =>
    obtain ⟨st',z⟩ := z
    rw [hlocal,Option.map_some] at he'
    have hs := congrArg Prod.fst (Option.some.inj he')
    have hz := congrArg Prod.snd (Option.some.inj he')
    change st'=st at hs
    subst st'
    have hw : observedAt c k i index ω r data st cost=w := by
      rw [observedAt,he]
      rfl
    refine ⟨z,rfl,by simp [answerWords],?_⟩
    intro a
    rw [answerWords_read,hw,rounded,if_pos a.property]
    congr 2
    have ha := congrFun hz a.val
    simpa only [responseVector,dif_pos a.property] using ha

-- Sketch: instantiate the actual grouped method at the tightened
-- tolerance and expose its rounded word list in any supplied fiber
-- order. The observed response equals the successful local output.
theorem stored_grouped_answer (hk : BlockWidth I k) (n : Nat)
    (approx : Response c.saddle) (himpl : GroupedImplementation c k (storedTolerance c k) approx)
    (r : Fin c.saddle.N→ℝ) (v : Fin c.saddle.p→ℝ)
    (hr : c.saddle.Dom r) (hlive : (∑ a, |r a|)+∑ j, |v j| < cutoff (initialBound c))
    (i : Fin c.saddle.q) {L : Nat} (order : Fiber c.saddle i≃Fin L) :
    ∃ (l : Nat) (index : Fiber c.saddle i≃Fin l)
      (data : Data ℝ c.saddle.N c.saddle.p c.saddle.q) (st : State ℝ c.saddle.N c.saddle.p c.saddle.q)
      (cost : Oracle.CostCall ℝ l) (z : Fin (dim c.saddle i)→ℝ),
      data.Rep c.saddle ∧ st.Rep c.saddle r v ∧
      evalExact (localResponseM (data.guarded (margin c k)) st (layoutFromIndex order)
        (Oracle.blockMapM index (src c i index) cost) (R c) (storedTolerance c k/2)
        (bitsAt c k i (storedTolerance c k))
        (bitsAt c k i (storedTolerance c k)+bitsAt c k i (storedTolerance c k)))=some (st,z) ∧
      (answerWords n order z).length=L ∧
      ∀ a : Fiber c.saddle i, value n (Storage.read (answerWords n order z) (order a).val)=
        storedResponse c n approx r v i a.val := by
  let ω := storedTolerance c k
  obtain ⟨l,index,data,st,cost,hd,hst,he⟩ := grouped_actual c k ω (storedTolerance_pos c k hk)
    hk approx himpl r v hr hlive i
  obtain ⟨z,hz,hlen,hread⟩ := answer_of_observed c k i index order ω n r v data st cost hd hst he
  have hw : observedAt c k i index ω r data st cost=approx r v i := by
    rw [observedAt,he]
    rfl
  refine ⟨l,index,data,st,cost,z,hd,hst,hz,hlen,fun a=>?_⟩
  rw [hread,hw]
  rfl

end BlockFlow.Ipm.Nonlinear.Cache.Live
