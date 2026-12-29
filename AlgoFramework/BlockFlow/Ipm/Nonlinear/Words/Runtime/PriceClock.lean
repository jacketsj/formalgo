import BlockFlow.Ipm.Nonlinear.Words.Runtime.Install
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Clock

/-! Uniform source prices for the installed price handler. The
actual predictor uses the quotient logarithm of the normalized
price numerator and the static inverse cap. Bounding that quotient
by the represented live price avoids any raw signed-part bound or
assumption on cache magnitudes. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Price
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite Finset

variable {S : SaddleSystem} {D K n : Nat} {t : Trial S D K}
    {q : Precision t} {a : Layout} {z : Mutable}

/-- The precise charged forward arithmetic uses the normalized
numerator, and its inverse has the static public cap. -/
private theorem cachedPlan_cost_exact (x : CachedInput) :
    cachedPlan.cost x = 4*Dyadic.level x.2.1.1 (absNumerator x.2.1.2.1)+2*(x.1.log2+1)+17 := by
  change 1+Dyadic.forwardPlan.cost (x.2.1.1,x.2.1.2.1)+1+
    Dyadic.inversePlan.cost (x.2.1.1,x.1,predictionExponent (cachedPrepare x)) = _
  rw [Dyadic.forwardPlan_cost,Dyadic.inversePlan_cost]
  unfold absNumerator
  dsimp only
  omega


theorem priceProvider_cost_exact (x : PriceCall) : priceProviderPlan.cost x =
    4*Dyadic.level x.2.1 (absNumerator (Storage.read x.2.2.1.1.2.1 x.2.2.2).1)+
      2*(x.1.1.log2+1)+20 := by
  let u := x.1.call x.2.1 x.2.2.1 x.2.2.2
  change 1+(1+cachedPlan.cost u.2.1+1)=_
  rw [cachedPlan_cost_exact]
  change 1+(1+(4*Dyadic.level x.2.1 (absNumerator (Storage.read x.2.2.1.1.2.1 x.2.2.2).1)+
    2*(x.1.1.log2+1)+17)+1)=_
  omega

/-- Uniform cost at a represented live state, including completely
arbitrary (possibly noncanonical) price parts and cache records. -/
noncomputable def providerFee (q : Precision t) (pt : PriceTable) : Nat :=
  4*(⌈q.M+1⌉₊ : Nat).log2+2*(pt.1.log2+1)+20

noncomputable def priceFee (q : Precision t) (pt : PriceTable) (a : Layout) : Nat :=
  providerFee q pt+priceWriteWork (a.shape S.p S.q)

-- Sketch: the live norm controls the actual represented price. Lift
-- this to the normalized numerator bound, divide by the grid, and
-- take the quotient logarithm used by the real plan.
theorem priceProvider_cost_live (ha : Config q n a) {extra : Mutable → Prop}
    (hz : Retained q n a extra z) (hl : z.1.2.2<a.stop)
    (pt : PriceTable) (j : Fin S.p) :
    priceProviderPlan.cost (pt,n,z,j.val) ≤ providerFee q pt := by
  have hnR : (0:ℝ)<n := by exact_mod_cast ha.positive
  have hlive : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U :=
    lt_of_not_ge (fun h => (not_le.mpr hl) ((ha.stopped hz.1).mpr h))
  let v := (Storage.read z.1.2.1 j.val).1
  have hv : |value n v|≤q.M := by
    change |(observe S n z).2 j|≤q.M
    have hv := single_le_sum (f := fun j => |(observe S n z).2 j|)
      (fun _ _ => abs_nonneg _) (mem_univ j)
    have hprimal : 0 ≤ ∑ c, |(observe S n z).1 c| := sum_nonneg (fun _ _ => abs_nonneg _)
    linarith [q.cover]
  have hnum := (div_le_iff₀ hnR).mp (show (absNumerator v:ℝ)/(n:ℝ)≤q.M by rw [absNumerator_value]; exact hv)
  let W := ⌈q.M+1⌉₊
  have hnW : absNumerator v+n ≤ W*n := by
    have hceil : q.M+1 ≤ (W:ℝ) := Nat.le_ceil _
    have h := mul_le_mul_of_nonneg_right hceil hnR.le
    have hh : (absNumerator v:ℝ)+(n:ℝ) ≤ (W:ℝ)*(n:ℝ) := by nlinarith only [h,hnum]
    exact_mod_cast hh
  have hlevel : Dyadic.level n (absNumerator v) ≤ W.log2 := by
    unfold Dyadic.level Library.ratioLength
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hnW))
  rw [priceProvider_cost_exact]
  change 4*Dyadic.level n (absNumerator v)+2*(pt.1.log2+1)+20 ≤
    4*W.log2+2*(pt.1.log2+1)+20
  omega

/-- Install the actual price provider's clock. The block provider
remains an independently priced routine. -/
def installedFees (pt : PriceTable) (n : Nat) (block : Mutable → Nat → Nat) : HandlerFees :=
  ⟨fun z j => priceProviderPlan.cost (pt,n,z,j),block⟩

/-- This is the `hprice` premise of Handlers.chargedRun_cost for the
installed handlers, with the stated invariant. Both the predictor
and the shared-state write are charged by their actual plans. -/
theorem installed_price_cost (ha : Config q n a) {extra : Mutable → Prop}
    (hz : Retained q n a extra z) (hl : z.1.2.2<a.stop)
    (pt : PriceTable) (block : BlockHandler) (blockWork : Mutable → Nat → Nat)
    (l : Fin (S.p+S.q)) (hp : l.val<S.p) :
    ((handlers pt n block).chargedAct (installedFees pt n blockWork) a S.p S.q z l).2 ≤ priceFee q pt a := by
  induction l using Fin.addCases with
  | left j =>
    have h₁ := priceProvider_cost_live ha hz hl pt j
    have h₂ := applyPricePlan_cost_le (a.shape S.p S.q,z,pt.update n z j.val)
    simpa [Handlers.chargedAct,handlers,installedFees,priceFee] using Nat.add_le_add h₁ h₂
  | right i =>
    simp only [Fin.val_natAdd] at hp
    omega

end BlockFlow.Ipm.Nonlinear.Words.Runtime
