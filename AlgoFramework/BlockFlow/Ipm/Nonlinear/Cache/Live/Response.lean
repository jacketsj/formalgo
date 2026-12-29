import BlockFlow.Ipm.Nonlinear.Cache.Live.Accuracy

/-! # Guarded grouped responses on the live nonlinear call -/
namespace BlockFlow.Ipm.Nonlinear.Cache.Live
open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic BlockSolver.Inexact Ellipsoid.Solver.Dense
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine Finset
open BlockFlow.Gen.Curvature Oracle.ScaledProbe
open BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ)

-- Sketch: instantiate the guarded grouped response on actual source
-- records, and derive all its geometric and arithmetic budgets.
theorem grouped_liveAt {l : ℕ} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l)
    (ω : ℝ) (hω : 0 < ω)
    (hl : 0<l) (hload : (src c i index).loads=true)
    {r : Fin c.saddle.N→ℝ} {v : Fin c.saddle.p→ℝ}
    (hk : BlockWidth I k) (hr : c.saddle.Dom r)
    (hlive : (∑ c, |r c|) + ∑ j, |v j| < cutoff (initialBound c))
    (cost : Oracle.CostCall ℝ l) {L₀ : ℝ} (hcurv : CurvatureBound L₀ (localC c i index))
    (herr : ∀ x : Space c.saddle i, ‖x‖ ≤ R c → Inside (margin c k) x →
      let z := Oracle.movedValues (src c i index) (fun j=>x (.inr (index.symm j)))
      ∀ j, |evalExact (cost z) j-costGrad (localC c i index) z j| * z j ≤
        probeAccuracyAt c k i index ω r v * localC c i index z)
    {data : Data ℝ c.saddle.N c.saddle.p c.saddle.q} {st : State ℝ c.saddle.N c.saddle.p c.saddle.q}
    (hd : data.Rep c.saddle) (hst : st.Rep c.saddle r v) :
    ∃ w', evalExact (responseM (data.guarded (margin c k)) st (axisIndex c.saddle i)
      (Oracle.blockMapM index (src c i index) cost) (R c) (ω/2) (bitsAt c k i ω) (bitsAt c k i ω+bitsAt c k i ω)) =
        some (st,w') ∧ c.saddle.IsApproxBlockResponse r v i (ω) w' ∧
          ∀ j, |w' j| ≤ R c := by
  let η := probeAccuracyAt c k i index ω r v
  let g := localC c i index
  let oracle : Oracle.CostCall ℝ l := fun z=>pure (costGrad g z)
  have hExact : ∀ z∈posOrthant, evalExact (oracle z)=costGrad g z := fun z _=>rfl
  have hF : FSpec c.saddle i (Oracle.blockMapM index (src c i index) oracle) :=
    Oracle.blockMapM_spec c.hyp c.active.ipm.1.tau_pos.le i index oracle
      (Oracle.localCost_oracle_spec c.hyp c.active.ipm.1.tau_pos.le d.curvature rfl i index oracle
        (fun _ _=>rfl))
  obtain ⟨hreg,hsize,hrb,hD⟩ := live_bounds c k hr hlive i hk
  obtain ⟨hA,hP,hT,hG⟩ := source_caps c i index
  obtain ⟨hη,ha,hb,hsmall,hretain⟩ := probeAccuracyAt_bounds c k i index ω hω r v
  have hrate : 0<c.saddle.blockRate r v i := zero_lt_one.trans_le
    (rate_ge_one c.saddle i r v (index.symm ⟨0,hl⟩))
  have ha' : l*absFee (src c i index) (c.saddle.blockRate r v i) (R c) (margin c k)
      (baseCost c) (baseCost c) (P c) (I.m+1) (R c+(2*overlap+3)*R c) η ≤
        absCoeff c k i index r v*η := by
    unfold absCoeff absFee
    ring_nf
    exact le_rfl
  have hb' : l*relFee (src c i index) (R c) (margin c k) η ≤ relCoeff c k i index*η := by
    unfold relCoeff relFee
    ring_nf
    exact le_rfl
  exact grouped_response index (src c i index) g oracle cost hF hExact hload hcurv
    c.hyp.h_pos c.hyp.α_pos c.active.ipm.1.tau_pos.le hrate hη.le
    (Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i index) hG (fun _=>rfl)
    hA hP hT hD herr ha' hb' hd hst hr (callResponse_spec c r v hr i) hreg
    (radius_pos c) hω hsize hrb ha hb hsmall hretain

-- Sketch: flow/slack or an empty fiber has no selected load
-- derivative, so its grouped FSpec is independent of cost replies.
theorem exact_liveAt {l : ℕ} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l)
    (ω : ℝ) (hω : 0 < ω)
    (hnon : (src c i index).loads=false ∨ l=0)
    {r : Fin c.saddle.N→ℝ} {v : Fin c.saddle.p→ℝ}
    (hk : BlockWidth I k) (hr : c.saddle.Dom r)
    (hlive : (∑ c, |r c|) + ∑ j, |v j| < cutoff (initialBound c))
    (cost : Oracle.CostCall ℝ l)
    {data : Data ℝ c.saddle.N c.saddle.p c.saddle.q} {st : State ℝ c.saddle.N c.saddle.p c.saddle.q}
    (hd : data.Rep c.saddle) (hst : st.Rep c.saddle r v) :
    ∃ w', evalExact (responseM (data.guarded (margin c k)) st (axisIndex c.saddle i)
      (Oracle.blockMapM index (src c i index) cost) (R c) (ω/2) (bitsAt c k i ω) (bitsAt c k i ω+bitsAt c k i ω)) =
        some (st,w') ∧ c.saddle.IsApproxBlockResponse r v i (ω) w' ∧
          ∀ j, |w' j| ≤ R c := by
  have hF : FSpec c.saddle i (Oracle.blockMapM index (src c i index) cost) := by
    apply Oracle.blockMapM_spec
    intro z hz a j hj
    rcases hnon with hn|h0
    · have hkey := Oracle.load_key (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le i a
      rw [hj] at hkey
      change true = (src c i index).loads at hkey
      rw [hn] at hkey
      contradiction
    · exact (by have := (index a).isLt; omega : False).elim
  obtain ⟨hreg,hsize,hrb,hD⟩ := live_bounds c k hr hlive i hk
  have hR := radius_pos c
  have hρ : 0 < margin c k := by unfold margin blockRadius Local.radius; positivity [blockProgress_nonneg c k, c.hyp.h_pos,d.curvature.1]
  have hK : 0 ≤ blockLip c k := hreg.lip_nonneg
  have hslope := slope_pos c.saddle i hK
  have hret : 0 < retained c.saddle i (R c) (ω/3) (margin c k) (blockLip c k) := by
    unfold retained Ellipsoid.Solver.monotoneRadius Ellipsoid.separationDistance
    positivity
  refine responseM_guarded (a:=0) (b:=0) hd hst _ hr (callResponse_spec c r v hr i)
    hreg hR hω hsize hrb le_rfl le_rfl (by simp; positivity) (by simp; positivity) ?_
  intro x hx hdom
  unfold Inexact.decode
  rw [gradientM_eval c.saddle i _ hF r v x]
  have he : (basis c.saddle i).repr.symm
      (WithLp.toLp 2 (coordinates (basis c.saddle i) (residual c.saddle i r v x))) =
        residual c.saddle i r v x := LinearIsometryEquiv.symm_apply_apply _ _
  rw [he]
  simp

-- A pure observation of the actual cache result. Each caller supplies
-- its represented state and original local order, not the exact root.
noncomputable def observedAt {l : ℕ} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l) (ω : ℝ)
    (r : Fin c.saddle.N→ℝ) (data : Data ℝ c.saddle.N c.saddle.p c.saddle.q)
    (st : State ℝ c.saddle.N c.saddle.p c.saddle.q) (cost : Oracle.CostCall ℝ l) :
    Fin c.saddle.N→ℝ :=
  ((evalExact (responseM (data.guarded (margin c k)) st (axisIndex c.saddle i)
    (Oracle.blockMapM index (src c i index) cost) (R c) (ω/2) (bitsAt c k i ω)
    (bitsAt c k i ω+bitsAt c k i ω))).map Prod.snd).getD r

/-- The supplied local arithmetic and represented state at any target tolerance. -/
def GroupedImplementation (ω : ℝ) (approx : Response c.saddle) : Prop :=
  ∀ r v, c.saddle.Dom r → (∑ c, |r c|) + ∑ j, |v j| < cutoff (initialBound c) →
      ∀ i, ∃ (l : ℕ) (index : Fiber c.saddle i ≃ Fin l)
        (data : Data ℝ c.saddle.N c.saddle.p c.saddle.q) (st : State ℝ c.saddle.N c.saddle.p c.saddle.q)
        (cost : Oracle.CostCall ℝ l),
        data.Rep c.saddle ∧ st.Rep c.saddle r v ∧
        approx r v i = observedAt c k i index ω r data st cost ∧
        ((src c i index).loads=true → 0<l →
          (∃ L₀, CurvatureBound L₀ (localC c i index)) ∧
          ∀ x : Space c.saddle i, ‖x‖ ≤ R c → Inside (margin c k) x →
            let z := Oracle.movedValues (src c i index) (fun j=>x (.inr (index.symm j)))
            ∀ j, |evalExact (cost z) j-costGrad (localC c i index) z j| * z j ≤
              probeAccuracyAt c k i index ω r v * localC c i index z)

/-- The local response certificate with a caller-supplied target tolerance. -/
def ApproxAt (ω : ℝ) (approx : Response c.saddle) : Prop :=
  ∀ r v, c.saddle.Dom r → (∑ c, |r c|) + ∑ j, |v j| < cutoff (initialBound c) → ∀ i,
    c.saddle.IsApproxBlockResponse r v i ω (approx r v i) ∧ ∀ j, |approx r v i j| ≤ R c

-- Sketch: use the actual response on each represented live state,
-- and split only into occupied load blocks versus exact other blocks.
theorem approxAt_of_grouped (ω : ℝ) (hω : 0 < ω) (hk : BlockWidth I k)
    (approx : Response c.saddle) (himpl : GroupedImplementation c k ω approx) :
    ApproxAt c ω approx := by
  intro r v hr hlive i
  obtain ⟨l,index,data,st,cost,hd,hst,he,herr⟩ := himpl r v hr hlive i
  have hex : ∃ w', evalExact (responseM (data.guarded (margin c k)) st (axisIndex c.saddle i)
      (Oracle.blockMapM index (src c i index) cost) (R c) (ω/2) (bitsAt c k i ω) (bitsAt c k i ω+bitsAt c k i ω)) =
        some (st,w') ∧ c.saddle.IsApproxBlockResponse r v i (ω) w' ∧
          ∀ j, |w' j| ≤ R c := by
    by_cases hload : (src c i index).loads=true
    · by_cases hl : 0<l
      · obtain ⟨⟨L₀,hcurv⟩,herror⟩ := herr hload hl
        exact grouped_liveAt c k i index ω hω hl hload hk hr hlive cost hcurv herror hd hst
      · exact exact_liveAt c k i index ω hω (Or.inr (by omega)) hk hr hlive cost hd hst
    · exact exact_liveAt c k i index ω hω (Or.inl (Bool.eq_false_of_not_eq_true hload)) hk hr hlive cost hd hst
  obtain ⟨w',hw,happ,hbound⟩ := hex
  have he' : approx r v i = w' := by
    rw [he,observedAt,hw]
    rfl
  rw [he']
  exact ⟨happ,hbound⟩


-- Sketch: instantiate the guarded grouped response on actual source
-- records, and derive all its geometric and arithmetic budgets.
theorem grouped_live {l : ℕ} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l)
    (hl : 0<l) (hload : (src c i index).loads=true)
    {r : Fin c.saddle.N→ℝ} {v : Fin c.saddle.p→ℝ}
    (hk : BlockWidth I k) (hr : c.saddle.Dom r)
    (hlive : (∑ c, |r c|) + ∑ j, |v j| < cutoff (initialBound c))
    (cost : Oracle.CostCall ℝ l) {L₀ : ℝ} (hcurv : CurvatureBound L₀ (localC c i index))
    (herr : ∀ x : Space c.saddle i, ‖x‖ ≤ R c → Inside (margin c k) x →
      let z := Oracle.movedValues (src c i index) (fun j=>x (.inr (index.symm j)))
      ∀ j, |evalExact (cost z) j-costGrad (localC c i index) z j| * z j ≤
        probeAccuracy c k i index r v * localC c i index z)
    {data : Data ℝ c.saddle.N c.saddle.p c.saddle.q} {st : State ℝ c.saddle.N c.saddle.p c.saddle.q}
    (hd : data.Rep c.saddle) (hst : st.Rep c.saddle r v) :
    ∃ w', evalExact (responseM (data.guarded (margin c k)) st (axisIndex c.saddle i)
      (Oracle.blockMapM index (src c i index) cost) (R c) (tolerance c k/2) (B c k i) (B c k i+B c k i)) =
        some (st,w') ∧ c.saddle.IsApproxBlockResponse r v i (tolerance c k) w' ∧
          ∀ j, |w' j| ≤ R c := by
  exact grouped_liveAt c k i index (tolerance c k) (tolerance_pos c k)
    hl hload hk hr hlive cost hcurv herr hd hst

-- Sketch: flow/slack or an empty fiber has no selected load
-- derivative, so its grouped FSpec is independent of cost replies.
theorem exact_live {l : ℕ} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l)
    (hnon : (src c i index).loads=false ∨ l=0)
    {r : Fin c.saddle.N→ℝ} {v : Fin c.saddle.p→ℝ}
    (hk : BlockWidth I k) (hr : c.saddle.Dom r)
    (hlive : (∑ c, |r c|) + ∑ j, |v j| < cutoff (initialBound c))
    (cost : Oracle.CostCall ℝ l)
    {data : Data ℝ c.saddle.N c.saddle.p c.saddle.q} {st : State ℝ c.saddle.N c.saddle.p c.saddle.q}
    (hd : data.Rep c.saddle) (hst : st.Rep c.saddle r v) :
    ∃ w', evalExact (responseM (data.guarded (margin c k)) st (axisIndex c.saddle i)
      (Oracle.blockMapM index (src c i index) cost) (R c) (tolerance c k/2) (B c k i) (B c k i+B c k i)) =
        some (st,w') ∧ c.saddle.IsApproxBlockResponse r v i (tolerance c k) w' ∧
          ∀ j, |w' j| ≤ R c := by
  exact exact_liveAt c k i index (tolerance c k) (tolerance_pos c k)
    hnon hk hr hlive cost hd hst

-- A pure observation of the actual cache result. Each caller supplies
-- its represented state and original local order, not the exact root.
noncomputable def observed {l : ℕ} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l)
    (r : Fin c.saddle.N→ℝ) (data : Data ℝ c.saddle.N c.saddle.p c.saddle.q)
    (st : State ℝ c.saddle.N c.saddle.p c.saddle.q) (cost : Oracle.CostCall ℝ l) :
    Fin c.saddle.N→ℝ :=
  ((evalExact (responseM (data.guarded (margin c k)) st (axisIndex c.saddle i)
    (Oracle.blockMapM index (src c i index) cost) (R c) (tolerance c k/2) (B c k i)
    (B c k i+B c k i))).map Prod.snd).getD r

-- Sketch: use the actual response on each represented live state,
-- and split only into occupied load blocks versus exact other blocks.
theorem callApprox_of_grouped (hk : BlockWidth I k) (approx : Response c.saddle)
    (himpl : ∀ r v, c.saddle.Dom r → (∑ c, |r c|) + ∑ j, |v j| < cutoff (initialBound c) →
      ∀ i, ∃ (l : ℕ) (index : Fiber c.saddle i ≃ Fin l)
        (data : Data ℝ c.saddle.N c.saddle.p c.saddle.q) (st : State ℝ c.saddle.N c.saddle.p c.saddle.q)
        (cost : Oracle.CostCall ℝ l),
        data.Rep c.saddle ∧ st.Rep c.saddle r v ∧
        approx r v i = observed c k i index r data st cost ∧
        ((src c i index).loads=true → 0<l →
          (∃ L₀, CurvatureBound L₀ (localC c i index)) ∧
          ∀ x : Space c.saddle i, ‖x‖ ≤ R c → Inside (margin c k) x →
            let z := Oracle.movedValues (src c i index) (fun j=>x (.inr (index.symm j)))
            ∀ j, |evalExact (cost z) j-costGrad (localC c i index) z j| * z j ≤
              probeAccuracy c k i index r v * localC c i index z)) :
    CallApprox c k approx := by
  exact approxAt_of_grouped c k (tolerance c k) (tolerance_pos c k) hk approx himpl

end BlockFlow.Ipm.Nonlinear.Cache.Live
