import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Context
import BlockFlow.Ipm.Nonlinear.Cache.Block
import BlockFlow.Ipm.Nonlinear.Cache.Price

/-! # Query bounds of the actual sparse patches

The price-only patch invokes one represented prediction. A vector
patch accumulates its full column differences before updating the
distinct neighboring prices. During that pass every unvisited price
and scratch column retains its original value. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Regularizer

open Engine Spec Rbcd SaddleSystem Cache Finset

variable {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
  {st : State ℝ S.N S.p S.q} {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
  {f : Nat} {C R : ℝ}

theorem priceStep_trace (hd : d.Rep S) (hs : st.Rep S r v)
    (h : Narrow C r v) (hC : C + 1 ≤ (exponentCap f : ℝ)) (j : Fin S.p) :
    Trace (Supported f) (priceStepM d st j) := by
  unfold priceStepM
  exact (predict_trace hd hs h hC j).bind
    (Trace.supported_of_within f (writePriceM_within d st j _ _ _))

theorem neighbor_trace (db rate zero : ℝ) (e : Fin S.p × ℝ)
    (hv : Supported f (.H (st.v e.1)))
    (ha : Supported f (.Hinv (H (st.v e.1)-st.scratch e.1/rate))) :
    Trace (Supported f) (neighborM d db rate zero st e) := by
  unfold neighborM
  simp only [Trace.bind_iff,Trace.ask_iff,evalExact_ask,evalOp,Supported,true_and]
  refine ⟨hv,ha,?_⟩
  exact ⟨Trace.supported_of_within f (writePriceM_within d st e.1 _ _ _),Trace.pure _⟩

-- Sketch: Every remaining key differs from the current key, so
-- neither the price nor scratch read by its future patch changes.
theorem neighbors_trace (db rate zero : ℝ) (es : Entries ℝ (Fin S.p))
    (hn : (es.map Prod.fst).Nodup)
    (hv : ∀ j ∈ es.map Prod.fst, Supported f (.H (st.v j)))
    (ha : ∀ j ∈ es.map Prod.fst,
      Supported f (.Hinv (H (st.v j) - st.scratch j / rate))) :
    Trace (Supported f) (neighborsM d db rate zero es st) := by
  induction es generalizing st with
  | nil => exact Trace.pure _
  | cons e es ih =>
    unfold neighborsM
    rw [List.foldlM_cons]
    refine (neighbor_trace db rate zero e (hv _ (by simp))
      (ha _ (by simp))).bind ?_
    rw [neighborM_eval]
    simp only [List.map_cons,List.nodup_cons] at hn
    have hneq : ∀ j ∈ es.map Prod.fst, j ≠ e.1 :=
      fun j hj he => hn.1 (he ▸ hj)
    have hp : ∀ j ∈ es.map Prod.fst,
        (neighborModel d db rate zero st e).v j = st.v j := by
      intro j hj
      simp [neighborModel,writePriceModel,Function.update_of_ne (hneq j hj)]
    have ht : ∀ j ∈ es.map Prod.fst,
        (neighborModel d db rate zero st e).scratch j = st.scratch j := by
      intro j hj
      simp [neighborModel,writePriceModel,Function.update_of_ne (hneq j hj)]
    exact ih hn.2 (fun j hj => by rw [hp j hj]; exact hv j (by simp [hj]))
      (fun j hj => by rw [hp j hj,ht j hj]; exact ha j (by simp [hj]))

theorem delta_full {w : Fin S.N → ℝ} {i : Fin S.q}
    (hoff : ∀ c, S.blk c ≠ i → w c = r c) (j : Fin S.p) :
    delta S r w i j = ∑ c, S.M c j*(w c-r c) := by
  unfold delta
  apply sum_subset (filter_subset _ _) _
  intro c _ hc
  have hci : S.blk c ≠ i := fun he => hc (mem_filter.mpr ⟨mem_univ _,he⟩)
  simp [hoff c hci]

theorem blockStep_trace (hd : d.Rep S) (hs : st.Rep S r v)
    (h : Narrow C r v) (hR : 0 ≤ R) (hC0 : 0 ≤ C)
    (hc : C+(R+C)+1 ≤ (exponentCap f : ℝ)) (i : Fin S.q)
    (w : Fin S.N → ℝ) (hw : ∀ c, |w c| ≤ R)
    (hoff : ∀ c, S.blk c ≠ i → w c = r c) :
    Trace (Supported f) (blockStepM d st i w) := by
  unfold blockStepM
  refine (Trace.supported_of_within f (blockRateM_within d st i)).bind ?_
  refine (Trace.ask (P:=Supported f) (q:=.const 0) trivial).bind ?_
  refine (Trace.supported_of_within f (prepareM_within d st.r w (d.members i) _)).bind ?_
  refine (Trace.supported_of_within f (installM_within d st i _)).bind ?_
  simp only [evalExact_ask,evalOp,Rat.cast_zero,blockRateM_spec hd hs,hs.r_eq,
    hs.scratch_zero,installM_eval]
  let a := evalExact (prepareM d r w (d.members i) ⟨r,0,0⟩)
  have has : a.scratch = delta S r w i := (prepare_block_spec hd hoff).2.2
  change Trace (Supported f) (neighborsM d a.diff (S.blockRate r v i) 0
    (d.neighbors i) (installModel d st i a))
  refine neighbors_trace _ _ _ _ (hd.neighbors i).nodup ?_ ?_
  · intro j hj
    change Supported f (.H (st.v j))
    rw [hs.v_eq]
    exact (narrow_wide h (by linarith)).2 j
  · intro j hj
    change Supported f (.Hinv (H (st.v j)-a.scratch j/S.blockRate r v i))
    rw [hs.v_eq,has,delta_full hoff]
    exact block_arg h hR hc hC0 i hw hoff j

end BlockFlow.Ipm.Nonlinear.Execution.Regularizer
