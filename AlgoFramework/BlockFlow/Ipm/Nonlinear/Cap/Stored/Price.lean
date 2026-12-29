import BlockFlow.Ipm.Nonlinear.Refine.Chosen
import BlockFlow.Ipm.Driver.GridDrift

/-! # One-norm price error for arbitrary-block draws -/
namespace BlockFlow.Ipm.Nonlinear.Cap.Stored
open Engine Engine.Independent Engine.Stochastic BlockFlow.Rbcd SaddleSystem
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine Finset

variable {S : SaddleSystem} {rs r : Fin S.N → ℝ} {vs v : Fin S.p → ℝ}
  {U s k Y radius LF η ζ ε : ℝ} {Lc D K : ℕ} [NeZero D]

-- Sketch: price-only options satisfy norm_after_option. For block updates,
-- use the region bound if any coordinate exists. In dimension zero the
-- response agrees with the exact response by extensionality.
theorem ideal_price {resp approx : Response S} (hu : Initial S rs vs U)
    (hresp : ∀ i, S.IsBlockResponse r v i (resp r v i))
    (reg : Region S rs resp approx (cutoff U) (priceBound U) ε LF radius)
    (hr : S.Dom r) (hlive : (∑ c, |r c|) + ∑ j, |v j| < cutoff U) :
    ∀ l j, |(S.optStep (approx r v) r v l).2 j| ≤ priceBound U := by
  have hU : 0 ≤ U := zero_le_one.trans hu.one_le
  have hR : 0 ≤ responseBound U := responseBound_nonneg hU
  have hcap : 7 * (S.N + S.p + (∑ c, |r c|) + ∑ j, |v j|) ≤ priceBound U := by
    unfold priceBound responseBound at *
    linarith [hu.dim,hlive]
  have hexact (l : Fin (S.p+S.q)) (j : Fin S.p) : |(S.optStep (resp r v) r v l).2 j| ≤ priceBound U := by
    have hn := S.norm_after_option hr (resp r v) hresp l
    have hprimal : 0 ≤ ∑ c, |(S.optStep (resp r v) r v l).1 c| :=
      sum_nonneg (fun _ _ => abs_nonneg _)
    have hprice := single_le_sum (f := fun j => |(S.optStep (resp r v) r v l).2 j|)
      (fun _ _ => abs_nonneg _) (mem_univ j)
    linarith
  intro l j
  refine Fin.addCases (motive := fun l => |(S.optStep (approx r v) r v l).2 j| ≤ priceBound U) ?_ ?_ l
  · intro l
    simpa only [optStep,Fin.addCases_left] using hexact (Fin.castAdd S.q l) j
  · intro i
    by_cases hn : 0 < S.N
    · simpa only [optStep,Fin.addCases_right] using (reg.bounds r v hr hlive i ⟨0,hn⟩).2.2 j |>.2
    · have he : approx r v i=resp r v i := by
        funext c
        exact (by have := c.isLt; omega : False).elim
      simp only [optStep,Fin.addCases_right,he]
      simpa only [optStep,Fin.addCases_right] using hexact (Fin.natAdd S.p i) j

-- Sketch: use the max-flow price perturbation lemma on the selected
-- branch. The idle case pays zero. The unit guard covers rounding.
theorem price_error {resp approx : Response S} (hu : Initial S rs vs U)
    (hresp : ∀ i, S.IsBlockResponse r v i (resp r v i))
    (reg : Region S rs resp approx (cutoff U) (priceBound U) ε LF radius)
    (hr : S.Dom r) (hlive : (∑ c, |r c|) + ∑ j, |v j| < cutoff U)
    (rounded : Fin (S.p + S.q) → Fin S.p → ℝ)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hprice : ∀ l, ∑ j, |rounded l j - (S.optStep (approx r v) r v l).2 j| ≤ p)
    {Ω : Type} (sel : Ω → Option (Fin (S.p + S.q))) (x : Ω) :
    let z := Driver.gridStep S sel (approx r v) rounded r v x
    let y := match sel x with
      | none => (r,v)
      | some l => S.optStep (approx r v) r v l
    S.lyap rs vs z.1 z.2 ≤ S.lyap rs vs y.1 y.2 + 4 * (priceBound U + 1) * p := by
  have hU : 0 ≤ U := zero_le_one.trans hu.one_le
  have hY : 0 ≤ priceBound U := by unfold priceBound; linarith [responseBound_nonneg hU]
  have hvs (j : Fin S.p) : |vs j| ≤ priceBound U+1 := by
    have hv := single_le_sum (f := fun j => |vs j|) (fun _ _ => abs_nonneg _) (mem_univ j)
    have hprimal : 0 ≤ ∑ c, |rs c| := sum_nonneg (fun _ _ => abs_nonneg _)
    have hUY : U ≤ priceBound U := by
      unfold priceBound responseBound cutoff
      linarith
    linarith [hu.norm]
  have hideal := ideal_price hu hresp reg hr hlive
  cases hs : sel x with
  | none =>
    simp only [Driver.gridStep,hs]
    linarith [mul_nonneg (show 0 ≤ 4*(priceBound U+1) by linarith) hp]
  | some l =>
    have hrounded (j : Fin S.p) : |rounded l j| ≤ priceBound U+1 := by
      have hd := (single_le_sum (f := fun j => |rounded l j-(S.optStep (approx r v) r v l).2 j|)
        (fun _ _ => abs_nonneg _) (mem_univ j)).trans (hprice l)
      have he : rounded l j = (rounded l j-(S.optStep (approx r v) r v l).2 j) +
          (S.optStep (approx r v) r v l).2 j := by ring
      calc
        _ ≤ |rounded l j-(S.optStep (approx r v) r v l).2 j|+|(S.optStep (approx r v) r v l).2 j| := by
          conv_lhs => rw [he]
          exact abs_add_le _ _
        _ ≤ _ := by linarith [hideal l j]
    have hpert := lyap_price_perturb (S := S) (rs := rs) (r := (S.optStep (approx r v) r v l).1)
      hvs (fun j => (hideal l j).trans (by linarith)) hrounded
    have hbound := hpert.trans (mul_le_mul_of_nonneg_left (hprice l)
      (show 0 ≤ 4*(priceBound U+1) by linarith))
    simp only [Driver.gridStep,hs]
    linarith [(le_abs_self _).trans hbound]

end BlockFlow.Ipm.Nonlinear.Cap.Stored
