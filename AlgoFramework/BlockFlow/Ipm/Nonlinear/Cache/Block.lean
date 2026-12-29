import BlockFlow.Ipm.Nonlinear.Cache.Neighbors
import BlockFlow.Ipm.Nonlinear.Cache.Seed

/-!
# Complete sparse vector-block state update

Paper §5.2. The selected block rate is computed from sparse neighbor
weights. After a response is supplied, visit only its member rows
to scatter coordinate changes. Visit each distinct neighboring
price once to apply the aggregate correction and clear its
scratch entry. The sampler tracks the updated leaves throughout.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem Finset

/-- Apply a computed block response using the rate of the old state.
The response can be exact or inexact; this method only implements
the prescribed primal move and price correction. -/
def blockStepM {V : Type} [Inhabited V] {N p q : ℕ} (d : Data V N p q)
    (st : State V N p q) (i : Fin q) (w : Fin N → V) :
    Method (OpRet V) (State V N p q) := do
  let R ← blockRateM d st i
  let z ← Method.ask (R := OpRet V) (.const 0)
  let a ← prepareM d st.r w (d.members i) ⟨st.r, st.scratch, z⟩
  let st' ← installM d st i a
  neighborsM d a.diff R z (d.neighbors i) st'

-- Sketch: The first sparse pass computes Δb and the aggregate delta
-- for each neighboring price. Internal consistency survives the
-- primal install and every unique neighbor write. The compressed
-- formulas identify all final fields, including zero scratch.
theorem blockStepM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    {st : State ℝ S.N S.p S.q} {r v} (hd : d.Rep S) (h : st.Rep S r v)
    (i : Fin S.q) (w : Fin S.N → ℝ) (hoff : ∀ c, S.blk c ≠ i → w c = r c) :
    (evalExact (blockStepM d st i w)).Rep S (S.blockStep r v i w).1 (S.blockStep r v i w).2 := by
  let R := S.blockRate r v i
  let a := evalExact (prepareM d r w (d.members i) ⟨r,0,0⟩)
  let st' := installModel d st i a
  let out := evalExact (neighborsM d a.diff R 0 (d.neighbors i) st')
  have ha := prepare_block_spec hd hoff
  have har : a.r = w := ha.1
  have had : a.diff = deltaB S r w i := ha.2.1
  have has : a.scratch = delta S r w i := ha.2.2
  have hnorm : ∑ c, |a.r c| = (∑ c, |st.r c|)+a.diff := by
    rw [har,h.r_eq,had]
    exact primal_norm_update S hoff
  have hloc := installModel_local hd h.localRep i a hnorm
  have htail := neighborsM_spec hd a.diff R (d.neighbors i) (S.mBlock i)
    (hd.neighbors i).nodup (hd.neighbors i).value st' hloc
  have heval : evalExact (blockStepM d st i w) = out := by
    unfold blockStepM
    simp only [evalExact_bind, evalExact_ask, evalOp]
    rw [blockRateM_spec hd h, h.r_eq, h.scratch_zero]
    have hz : ((0 : ℚ) : ℝ) = 0 := by norm_num
    rw [hz, installM_eval]
  have hr : out.r = w := by
    have hr' : st'.r = a.r := rfl
    exact htail.r_eq.trans (hr'.trans har)
  have hb : out.b = S.bCoef w := by
    rw [htail.b_eq]
    funext l
    change Function.update st.b i (st.b i+a.diff) l = _
    rw [h.b_eq, had, bCoef_update S hoff l]
    by_cases hl : l=i
    · subst l; simp
    · simp [hl,Function.update_of_ne]
  have hv : out.v = (S.blockStep r v i w).2 := by
    funext j
    rw [htail.v_eq j]
    have hv' : st'.v = v := h.v_eq
    have hs' : st'.scratch = delta S r w i := has
    rw [hv',hs']
    by_cases hm : S.mBlock i j=0
    · rw [if_neg (fun hj => ((hd.neighbors i).keys j).mp hj hm),
        block_price_unchanged S hoff hm]
    · rw [if_pos (((hd.neighbors i).keys j).mpr hm), block_price_update S hoff j]
  have hMTr : out.MTr = S.MT w := by
    funext j
    rw [htail.MTr_eq j]
    have hm' : st'.MTr = S.MT r := h.MTr_eq
    have hs' : st'.scratch = delta S r w i := has
    rw [hm',hs',MT_update S hoff j]
    by_cases hm : S.mBlock i j=0
    · rw [if_neg (fun hj => ((hd.neighbors i).keys j).mp hj hm),delta_zero S hm, add_zero]
    · rw [if_pos (((hd.neighbors i).keys j).mpr hm)]
  have hcol : out.colB = Cache.colB S w := by
    funext j
    rw [htail.colB_eq j]
    have hc' : st'.colB = Cache.colB S r := h.colB_eq
    rw [hc',had,colB_update S hoff j]
    by_cases hm : S.mBlock i j=0
    · rw [if_neg (fun hj => ((hd.neighbors i).keys j).mp hj hm),hm,zero_mul,add_zero]
    · rw [if_pos (((hd.neighbors i).keys j).mpr hm)]
  have hs : out.scratch = 0 := by
    funext j
    rw [htail.scratch_eq j]
    have hs' : st'.scratch = delta S r w i := has
    rw [hs']
    by_cases hm : S.mBlock i j=0
    · rw [if_neg (fun hj => ((hd.neighbors i).keys j).mp hj hm),delta_zero S hm]
      rfl
    · rw [if_pos (((hd.neighbors i).keys j).mpr hm)]
      rfl
  rw [heval]
  exact htail.localRep.finish hr hv hb hMTr hcol hs

/-- The complete block patch bill. The chosen response's own
computation is charged by its separate service. -/
def blockStepFee {V : Type} {N p q : ℕ} (d : Data V N p q) (i : Fin q) (hCost : ℕ) : ℕ :=
  5+2*(d.neighbors i).length+1+
    ((d.members i).map fun c => 5+2*(d.rows c).length).sum+
    (5+4*(Nat.log 2 (p+q+p)+2))+
    (d.neighbors i).length*(18+2*hCost+8*(Nat.log 2 (p+q+p)+2))

-- Sketch: The rate reads neighbors; the preparation visits member
-- rows; the installation writes one leaf; the final pass updates
-- each unique price neighbor. All branches of the method are charged.
theorem blockStepM_within {V : Type} [Inhabited V] {N p q : ℕ} (d : Data V N p q)
    (st : State V N p q) (i : Fin q) (w : Fin N → V) (hCost : ℕ) :
    (blockStepM d st i w).Within (opFee hCost) (blockStepFee d i hCost) := by
  unfold blockStepM blockStepFee
  let C := ((d.members i).map fun c => 5+2*(d.rows c).length).sum
  let T := 5+4*(Nat.log 2 (p+q+p)+2)
  let W := (d.neighbors i).length*(18+2*hCost+8*(Nat.log 2 (p+q+p)+2))
  refine ((blockRateM_within d st i hCost).bind (m := 1+C+T+W) ?_).mono (by unfold C T W; omega)
  intro R
  refine ask_then_within (n := C+T+W) (by simp [opFee] <;> omega) ?_
  intro z
  refine ((prepareM_within d st.r w (d.members i) ⟨st.r,st.scratch,z⟩ hCost).bind (m := T+W) ?_).mono
    (by unfold C; omega)
  intro a
  exact (installM_within d st i a hCost).bind (m := W)
    (fun st' => neighborsM_within d a.diff R z (d.neighbors i) st' hCost)

end BlockFlow.Ipm.Nonlinear.Cache
