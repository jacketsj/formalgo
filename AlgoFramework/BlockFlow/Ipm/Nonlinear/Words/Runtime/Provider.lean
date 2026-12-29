import BlockFlow.Ipm.Nonlinear.Words.Runtime.PriceCache
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Handlers

/-! The static price table and the actual cached integer predictor.
Only the selected static/dynamic column records are read by a price
operation. The mathematical encoding is used in its representation law. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Price
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Rbcd.Budget
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite Finset
open BlockFlow.Gen

variable {S : SaddleSystem} {D K : ℕ} {t : Trial S D K}

/-- The inverse cap, truncated µ and immutable column records. -/
abbrev PriceTable := Nat × Parts × List Storage.Column

def PriceTable.call (p : PriceTable) (n : ℕ) (z : Mutable) (j : ℕ) : Updates.PriceInput :=
  let c := Storage.read p.2.2 j
  let w := Storage.read z.1.2.1 j
  (j,(p.1,(n,w.1,c.1,p.2.1),w.2),c.2)

/-- A price step invokes the existing guarded cached arithmetic. -/
def PriceTable.update (p : PriceTable) (n : ℕ) (z : Mutable) (j : ℕ) : Updates.ColumnUpdate :=
  Updates.priceUpdate (p.call n z j)

abbrev PriceCall := PriceTable × Nat × Mutable × Nat

def priceProviderPlan : Algorithm (fun x : PriceCall => x.1.update x.2.1 x.2.2.1 x.2.2.2) :=
  Updates.pricePlan.prepare fun x : PriceCall => x.1.call x.2.1 x.2.2.1 x.2.2.2

def priceProviderWork (x : PriceCall) : Nat :=
  1+Updates.priceWork (x.1.call x.2.1 x.2.2.1 x.2.2.2)

theorem priceProviderPlan_cost (x : PriceCall) : priceProviderPlan.cost x ≤ priceProviderWork x :=
  Nat.add_le_add_left (Updates.pricePlan_cost_le _) 1

/-- The column total is computed once from the natural magnitudes of
the truncated coefficients. -/
noncomputable def PriceTable.column (S : SaddleSystem) (n : ℕ) (j : Fin S.p) : Storage.Column :=
  (truncateReal n (S.g j),∑ c, magnitude (truncateReal n (S.M c j)))

structure PriceTable.Rep (t : Trial S D K) (n : ℕ) (p : PriceTable) : Prop where
  cap : 2*(1+priceBound t.U) ≤ (p.1 : ℝ)
  mu : p.2.1=truncateReal n S.mu
  cols : p.2.2.length=S.p
  column : ∀ j : Fin S.p, Storage.read p.2.2 j.val=PriceTable.column S n j

noncomputable def PriceTable.ofGrid (t : Trial S D K) (n : ℕ) : PriceTable :=
  (⌈2*(1+priceBound t.U)⌉₊,truncateReal n S.mu,List.ofFn (PriceTable.column S n))

theorem PriceTable.ofGrid_rep (t : Trial S D K) (n : ℕ) :
    (PriceTable.ofGrid t n).Rep t n := by
  refine ⟨Nat.le_ceil _,rfl,List.length_ofFn,?_⟩
  intro j
  exact congrFun (Engine.Coordinates.vector_materialize (PriceTable.column S n)) j

-- Sketch: expand all block-column magnitudes by the common block map,
-- then decode each natural magnitude in the original grid units.
theorem PriceTable.column_total (S : SaddleSystem) {n : ℕ} (hn : 0<n) (j : Fin S.p) :
    ((PriceTable.column S n j).2 : ℝ)/(n:ℝ) =
      (SamplingMagnitudes.ofGrid S n hn).system.colTotal j := by
  unfold PriceTable.column colTotal
  change ((∑ c, magnitude (truncateReal n (S.M c j)) : Nat) : ℝ)/(n:ℝ) =
    ∑ i, ∑ c with S.blk c=i, |(|value n (truncateReal n (S.M c j))|)|
  simp only [abs_abs,Nat.cast_sum,sum_div]
  rw [sum_fiberwise univ S.blk (fun c => |value n (truncateReal n (S.M c j))|)]
  apply sum_congr rfl
  intro c _
  rw [truncateReal_abs,truncateReal_magnitude]

-- Sketch: the scalar prediction bound needs a finer grid in addition
-- to the sampler budget. One dyadic enlargement supplies its inverse
-- error allowance. This is independent of the chosen price coordinate.
noncomputable def _root_.BlockFlow.Ipm.Nonlinear.Cap.Stored.Trial.predictBits
    (t : Trial S D K) : ℕ :=
  scaleBits (8192*(1+priceBound t.U)*t.magnitude^5 / t.priceTolerance)

theorem price_budget_grid (t : Trial S D K) {n : ℕ}
    (hs : 2^t.sampleBits ≤ n) (hp : 2^t.predictBits ≤ n) :
    8192*(1+priceBound t.U)*(t.grid n hs).M^5*(1/(n:ℝ)) ≤ (t.grid n hs).p := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n from Nat.one_le_two_pow.trans hs)
  have hY : 2 ≤ priceBound t.U := by
    unfold priceBound
    linarith [responseBound_nonneg (zero_le_one.trans t.initial.one_le)]
  have htol : 0<t.priceTolerance := by
    unfold Trial.priceTolerance
    have ha : 0 < allowance t.ζ K := by unfold allowance; have := t.budget.gap; positivity
    exact lt_min zero_lt_one (div_pos ha (by linarith))
  let A := 8192*(1+priceBound t.U)*t.magnitude^5
  have he : A/t.priceTolerance ≤ (n:ℝ) := (le_dyadicScale _).trans (by
    change (2:ℝ)^t.predictBits ≤ n
    exact_mod_cast hp)
  change A*(1/(n:ℝ)) ≤ t.priceTolerance
  rw [mul_one_div]
  exact (div_le_iff₀ hn).2 (by simpa [mul_comm] using (div_le_iff₀ htol).mp he)

/-- A precision sharing the static data of `Trial.grid`. Only the primal
sampling magnitudes and the sampling error may differ. -/
structure GridData (q : Precision t) (n : ℕ) : Prop where
  matrix : q.mag.matrix = fun c j => |value n (truncateReal n (S.M c j))|
  offset : q.mag.offset = fun j => |value n (truncateReal n (S.g j))|
  magnitude : q.M = t.magnitude
  tolerance : q.p = t.priceTolerance

theorem GridData.grid {n : ℕ} (hs : 2^t.sampleBits ≤ n) : GridData (t.grid n hs) n :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem GridData.colTotal {q : Precision t} {n : ℕ} (h : GridData q n) (hn : 0<n) (j : Fin S.p) :
    q.mag.system.colTotal j = (SamplingMagnitudes.ofGrid S n hn).system.colTotal j := by
  unfold SaddleSystem.colTotal mBlock
  change (∑ i, ∑ c with S.blk c=i, |q.mag.matrix c j|) = _
  rw [h.matrix]
  rfl

-- Sketch: decode the one selected record, apply the certified scalar
-- prediction with δ=1/n and the dyadic precision allowance, and obtain
-- both exact rounded leaves from the same stored cache.
theorem PriceTable.update_valid (t : Trial S D K) {n : ℕ}
    (hs : 2^t.sampleBits ≤ n) (hp : 2^t.predictBits ≤ n)
    {p : PriceTable} (h : p.Rep t n) {z : Mutable}
    (hz : CacheRep (t.grid n hs) n z)
    (hd : S.Dom (observe S n z).1)
    (hl : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U)
    (j : Fin S.p) : PriceValid (t.grid n hs) n z j (p.update n z j.val) := by
  let q := t.grid n hs
  have hn : 0<n := Nat.one_le_two_pow.trans hs
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have hδ : 0≤1/(n:ℝ) := by positivity
  have hM : 1≤q.M := by
    have h0 := q.cover
    unfold cutoff at h0
    linarith [t.initial.one_le]
  have hr : (∑ c, |(observe S n z).1 c|) ≤ q.M := by
    linarith [q.cover,hl,show 0≤∑ j, |(observe S n z).2 j| from sum_nonneg fun _ _ => abs_nonneg _]
  have hdot := signed_cache_error j (hz.dot j) hδ hr
    (fun c => (truncateReal_bound hn (S.M c j)).2.le)
  have hdB : q.M*(1/(n:ℝ))≤3*q.M^2*(1/(n:ℝ)) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hδ
  have hrep := h.column j
  unfold PriceTable.update PriceTable.call
  rw [hrep,h.mu]
  let x : CachedInput := (p.1,(n,(Storage.read z.1.2.1 j.val).1,
    truncateReal n (S.g j),truncateReal n S.mu),(Storage.read z.1.2.1 j.val).2)
  change PriceValid q n z j (Updates.priceUpdate (j.val,x,(PriceTable.column S n j).2))
  apply priceUpdate_valid_of_cache q hn z j x _ (δ:=1/(n:ℝ))
    rfl hd hl le_rfl le_rfl ((div_le_one (by positivity : (0:ℝ)<n)).mpr hnR) _ _ _ (hdot.trans hdB)
    h.cap (price_budget_grid t hs hp) _ (hz.weight j)
  · exact PriceTable.column_total S hn j
  · change |value n (Storage.read z.1.2.1 j.val).1-value n (Storage.read z.1.2.1 j.val).1|≤_
    simp
  · exact (truncateReal_bound hn (S.g j)).2.le
  · exact (truncateReal_bound hn S.mu).2.le
  · change |value n (truncateReal n (S.g j))|=|(|value n (truncateReal n (S.g j))|)|
    rw [abs_abs]

theorem PriceTable.update_cache (q : Precision t) {n : ℕ}
    (p : PriceTable) {z : Mutable} (hz : Buffers S z)
    (hc : CacheRep q n z) (a : Shape) (j : Fin S.p) :
    CacheRep q n (applyPrice a z (p.update n z j.val)) :=
  hc.price hz a j _ rfl rfl

-- Sketch: the stopping-norm representation converts the runtime live
-- guard to the mathematical norm inequality used by the predictor.
theorem PriceTable.update_live (t : Trial S D K) {n : ℕ}
    (hs : 2^t.sampleBits ≤ n) (hp : 2^t.predictBits ≤ n)
    {p : PriceTable} (h : p.Rep t n) {a : Layout}
    (ha : Config (t.grid n hs) n a) {z : Mutable}
    (hz : Retained (t.grid n hs) n a (CacheRep (t.grid n hs) n) z)
    (hl : Live S n a z) (j : Fin S.p) :
    PriceValid (t.grid n hs) n z j (p.update n z j.val) := by
  apply PriceTable.update_valid t hs hp h hz.2 hl.1 _ j
  exact lt_of_not_ge (fun hc => (not_le.mpr hl.2) ((ha.stopped hz.1).mpr hc))

end BlockFlow.Ipm.Nonlinear.Words.Runtime
