import BlockFlow.Ipm.Nonlinear.Cache.PricePatch
import BlockFlow.Impl.SolverObj.PriceCompat

/-!
# Incremental scalar price step for arbitrary blocks

The existing prediction equation depends only on one cached price
row. Its update changes no primal coordinate, so b_i, Mᵀr and the
aggregate column terms remain fixed. Two sampler leaves change.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Impl BlockFlow.Rbcd SaddleSystem Finset

/-- The price option evaluates a prediction and writes exactly one price. -/
def priceStepM {V : Type} [Inhabited V] {N p q : ℕ} (d : Data V N p q)
    (st : State V N p q) (j : Fin p) : Method (OpRet V) (State V N p q) := do
  let vhat ← predictM d st j
  writePriceM d st j vhat (st.MTr j) (st.colB j)

-- Sketch: Replace one price with an arbitrary vhat. All primal
-- quantities remain fixed, and the two affected leaf weights have
-- their exact new formulas.
theorem writePrice_same_primal {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    {st : State ℝ S.N S.p S.q} {r v} (hd : d.Rep S) (h : st.Rep S r v)
    (j : Fin S.p) (vhat : ℝ) :
    (writePriceModel d st j vhat (st.MTr j) (st.colB j)).Rep S r (Function.update v j vhat) := by
  let v' := Function.update v j vhat
  let out := writePriceModel d st j vhat (st.MTr j) (st.colB j)
  have ha : (1+|vhat| : ℝ) = S.aCoef v' j := by simp [v', aCoef]
  have hP : 200*(1+|vhat|+|d.g j|+st.colB j) = S.priceRate r v' j := by
    rw [hd.g, h.colB_eq]
    simp [v', priceRate, Cache.colB, aCoef]
  have hC : 200*(1+|vhat|)*d.colTotal j = 200*S.aCoef v' j*S.colTotal j := by
    rw [ha, hd.colTotal]
  have hv : out.v = v' := by simp [out, writePriceModel, h.v_eq, v']
  have ha' : out.a = S.aCoef v' := by
    funext l
    change Function.update st.a j (1+|vhat|) l = _
    rw [h.a_eq]
    by_cases hl : l=j
    · subst l; simp [ha]
    · simp [Function.update_of_ne hl, v', aCoef]
  have hm : out.MTr = S.MT r := by
    change Function.update st.MTr j (st.MTr j) = _
    rw [Function.update_eq_self, h.MTr_eq]
  have hc : out.colB = Cache.colB S r := by
    change Function.update st.colB j (st.colB j) = _
    rw [Function.update_eq_self, h.colB_eq]
  have hp : out.P = S.priceRate r v' := by
    funext l
    change Function.update st.P j (200*(1+|vhat|+|d.g j|+st.colB j)) l = _
    rw [h.P_eq]
    by_cases hl : l=j
    · subst l; simp [hP]
    · simp [Function.update_of_ne hl, v', priceRate, aCoef]
  have hn : out.norm = (∑ c, |r c|)+∑ j, |v' j| := by
    change st.norm+(1+|vhat|-st.a j) = _
    rw [h.norm_eq, h.a_eq, sum_abs_update]
    unfold aCoef
    ring
  have hleaf : out.tree.weights = S.leafWeight r v' := by
    change Function.update (Function.update st.tree.weights (priceLeaf j)
      (200*(1+|vhat|+|d.g j|+st.colB j))) (colLeaf j) (200*(1+|vhat|)*d.colTotal j) = _
    rw [h.leaf_eq, hP, hC]
    exact leafWeight_update_price_col S r v j vhat
  have ht : STTreeInv (S.p+S.q+S.p) out.tree.weights out.tree.tree := by
    unfold out writePriceModel
    exact setLeafModel_inv (setLeafModel_inv h.tree_inv _ _) _ _
  exact ⟨h.r_eq, hv, h.b_eq, ha', hm, hc, hp, hn, h.scratch_zero, hleaf, ht⟩

-- Sketch: Exact arithmetic evaluates the represented prediction and
-- then uses the verified price-only cache update.
theorem priceStepM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    {st : State ℝ S.N S.p S.q} {r v} (hd : d.Rep S) (h : st.Rep S r v) (j : Fin S.p) :
    (evalExact (priceStepM d st j)).Rep S (S.priceStep r v j).1 (S.priceStep r v j).2 := by
  unfold priceStepM
  rw [evalExact_bind, predictM_spec hd h, writePriceM_eval]
  exact writePrice_same_primal hd h j (S.predict r v j)

-- Sketch: Combine prediction arithmetic with the single price patch.
theorem priceStepM_within {V : Type} [Inhabited V] {N p q : ℕ} (d : Data V N p q)
    (st : State V N p q) (j : Fin p) (hCost : ℕ) :
    (priceStepM d st j).Within (opFee hCost) (18+2*hCost+8*(Nat.log 2 (p+q+p)+2)) := by
  unfold priceStepM
  exact ((predictM_within d st j hCost).bind (m := 13+8*(Nat.log 2 (p+q+p)+2))
    (fun vhat => writePriceM_within d st j vhat (st.MTr j) (st.colB j) hCost)).mono (by omega)

end BlockFlow.Ipm.Nonlinear.Cache
