import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualProvider
import Engine.FixedGridResidualCheck

/-! # General primal residual provider
The supplied local cost evaluation returns the ordinary-grid
F(r) estimates. The sparse matrix product is accumulated from the
retained price table using the existing finite row dot, and the
regularizer is the same dyadic forward evaluation as in the price
residual. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite BlockFlow.Rbcd.Budget
open BlockFlow.Gen Finset

variable {S : SaddleSystem} {D K : ℕ} {t : Trial S D K}

/-- A descriptor (start,length) for each primal coordinate, and the
shared sparse matrix entry array. -/
abbrev PrimalTable := List (Nat × Nat) × List Storage.Entry

def PrimalTable.row (p : PrimalTable) (c : ℕ) : Nat × Nat :=
  let h := Storage.read p.1 c
  (h.1,min h.2 (p.2.length-h.1))

def PrimalTable.entries (p : PrimalTable) (c : ℕ) : List Storage.Entry :=
  let h := p.row c
  (List.range h.2).map (fun l => Storage.read p.2 (h.1+l))

def PrimalTable.rowInput (p : PrimalTable) (z : Mutable) (c : ℕ) : Residual.RowInput :=
  let h := p.row c
  (p.2,z.1.2.1,h.1,h.2)

/-- The stored row lists distinct supported prices and their actual
signed static truncations. Zero entries may also be present. -/
structure PrimalTable.Rep (S : SaddleSystem) (n : ℕ) (p : PrimalTable) : Prop where
  length : p.1.length=S.N
  entries : ∀ c : Fin S.N, ∃ js : List (Fin S.p), js.Nodup ∧
    (∀ j, j∉js → S.M c j=0) ∧
    p.entries c.val=js.map (fun j => (j.val,truncateReal n (S.M c j)))

-- Sketch: the signed raw accumulator is exactly the sum of raw
-- coefficient-price products. This is the existing rowDot arithmetic
-- with only its row interval scanned.
private theorem fold_dot_raw (x : Residual.RowInput) (is : List Nat) (p : Parts) :
    raw (is.foldl (Residual.dotStep x) p) =
      raw p+(is.map fun i => raw (Residual.dotTerm x i)).sum := by
  induction is generalizing p with
  | nil => simp
  | cons i rest ih =>
    rw [List.foldl_cons,ih]
    unfold Residual.dotStep
    rw [raw_add]
    simp [add_assoc]

theorem PrimalTable.row_dot_value (P : PrimalTable) {n : ℕ}
    (hp : P.Rep S n) (z : Mutable) (c : Fin S.N) :
    Residual.squaredValue n (Residual.rowDot (P.rowInput z c.val)) =
      ∑ j, value n (truncateReal n (S.M c j))*(observe S n z).2 j := by
  obtain ⟨js,hnd,hcover,he⟩ := hp.entries c
  let f := fun e : Storage.Entry => raw e.2*raw (Storage.read z.1.2.1 e.1).1
  have hraw : raw (Residual.rowDot (P.rowInput z c.val)) =
      ((P.entries c.val).map f).sum := by
    unfold Residual.rowDot
    rw [fold_dot_raw]
    rw [show raw (0,0)=0 by simp [raw],zero_add]
    unfold PrimalTable.entries
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    unfold f Residual.dotTerm PrimalTable.rowInput
    rw [raw_rawMul]
  unfold Residual.squaredValue value
  rw [hraw,he,List.map_map]
  change ((js.map (fun j => raw (truncateReal n (S.M c j))*raw (Storage.read z.1.2.1 j.val).1)).sum : ℝ)/
      ((n*n : Nat):ℝ)=_
  rw [← List.sum_toFinset _ hnd, Nat.cast_mul, sum_div]
  calc
    _ = ∑ j∈js.toFinset, value n (truncateReal n (S.M c j))*(observe S n z).2 j := by
      apply sum_congr rfl
      intro j _
      unfold observe decoded readState value
      ring
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro j _ hj
      have hz := hcover j (by simpa using hj)
      simp [hz,truncateReal,value,raw]

-- Sketch: each coefficient is truncated by at most one grid unit.
-- Since the price vector is retained exactly, the product error is
-- bounded by its total one-norm times that single grid unit.
theorem PrimalTable.row_dot_error (P : PrimalTable) {n : ℕ} (hn : 0<n)
    (hp : P.Rep S n) (z : Mutable) (c : Fin S.N) {M : ℝ}
    (hv : ∑ j, |(observe S n z).2 j|≤M) :
    |Residual.squaredValue n (Residual.rowDot (P.rowInput z c.val)) -
      S.Mv (observe S n z).2 c|≤M*(1/(n:ℝ)) := by
  let δ := 1/(n:ℝ)
  let v := (observe S n z).2
  have hδ : 0≤δ := by unfold δ; positivity
  rw [P.row_dot_value hp z c,Mv,← sum_sub_distrib]
  calc
    _ ≤ ∑ j, |value n (truncateReal n (S.M c j))*v j-S.M c j*v j| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, δ*|v j| := by
      apply sum_le_sum
      intro j _
      rw [← sub_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (truncateReal_bound hn (S.M c j)).2.le (abs_nonneg _)
    _ = δ*(∑ j, |v j|) := by rw [mul_sum]
    _ ≤ δ*M := mul_le_mul_of_nonneg_left hv hδ
    _ = _ := mul_comm _ _

/-- Combine the represented nonlinear cost estimate, sparse row
dot and regularizer on the squared grid. -/
def primalRawEstimate (n : ℕ) (μ f r dot : Parts) : Parts :=
  add (sub (scale n f) dot) (rawMul μ (Dyadic.forward n r))

theorem primalRawEstimate_value {n : ℕ} (hn : 0<n) (μ f r dot : Parts) :
    Residual.squaredValue n (primalRawEstimate n μ f r dot) =
      value n f-Residual.squaredValue n dot+value n μ*value n (Dyadic.forward n r) := by
  unfold primalRawEstimate Residual.squaredValue
  rw [value_add,value_sub]
  change Residual.squaredValue n (scale n f)-Residual.squaredValue n dot+
    Residual.squaredValue n (rawMul μ (Dyadic.forward n r))=_
  rw [Residual.squared_scale hn,Residual.squared_product hn]
  rfl

/-- Only the supplied cost estimate and the addressed row and primal
records are read. The cost provider can be arbitrary-block. -/
def PrimalTable.residual (P : PrimalTable) (n : ℕ) (μ : Parts)
    (z : Mutable) (fs : List Parts) (c : ℕ) : Parts :=
  downGrid n (primalRawEstimate n μ (Storage.read fs c) (Storage.read z.1.1 c)
    (Residual.rowDot (P.rowInput z c)))

def PrimalTable.residuals (P : PrimalTable) (n : ℕ) (μ : Parts)
    (z : Mutable) (fs : List Parts) : List Parts :=
  (List.range P.1.length).map (P.residual n μ z fs)

-- Sketch: use the live norm for both the row-dot truncation and
-- regularizer product bounds. Add the supplied F error and the
-- last conversion back to the checker's grid.
theorem PrimalTable.residual_error (P : PrimalTable) {q : Precision t} {n : ℕ}
    (hn : 0<n) (hp : P.Rep S n) (z : Mutable)
    (hl : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U)
    (fs : List Parts) (c : Fin S.N) {e : ℝ}
    (hf : |value n (Storage.read fs c.val)-S.F (observe S n z).1 c|≤e) :
    |value n (P.residual n (truncateReal n S.mu) z fs c.val)-
      S.primalResidual (observe S n z).1 (observe S n z).2 c| ≤ e+5*q.M*(1/(n:ℝ)) := by
  let r := (observe S n z).1
  let v := (observe S n z).2
  let δ := 1/(n:ℝ)
  have hδ : 0≤δ := by unfold δ; positivity
  have hM : 1≤q.M := by
    have h := q.cover
    unfold cutoff at h
    linarith [t.initial.one_le]
  change (∑ c, |r c|)+(∑ j, |v j|)<cutoff t.U at hl
  have hv : ∑ j, |v j|≤q.M := by
    linarith [q.cover, show 0≤∑ c, |r c| from sum_nonneg fun _ _ => abs_nonneg _]
  have hr : ∑ c, |r c|≤q.M := by
    linarith [q.cover, show 0≤∑ j, |v j| from sum_nonneg fun _ _ => abs_nonneg _]
  have hrc : |r c|≤q.M := (single_le_sum (fun _ _=>abs_nonneg _) (mem_univ c)).trans hr
  have hdot := P.row_dot_error hn hp z c hv
  have hμ : |S.mu|≤1 := by rw [abs_of_pos S.mu_pos]; exact S.mu_le_one
  have hreg := muH_grid_error hn hM hμ (Storage.read z.1.1 c.val) hrc
  let y := primalRawEstimate n (truncateReal n S.mu) (Storage.read fs c.val)
    (Storage.read z.1.1 c.val) (Residual.rowDot (P.rowInput z c.val))
  have he : |Residual.squaredValue n y-S.primalResidual r v c|≤e+q.M*δ+3*q.M*δ := by
    unfold y
    rw [primalRawEstimate_value hn]
    unfold primalResidual
    rw [show value n (Storage.read fs c.val)-Residual.squaredValue n (Residual.rowDot (P.rowInput z c.val))+
      value n (truncateReal n S.mu)*value n (Dyadic.forward n (Storage.read z.1.1 c.val))-
      (S.F r c-S.Mv v c+S.mu*BlockFlow.H (r c)) =
      (value n (Storage.read fs c.val)-S.F r c)-
      (Residual.squaredValue n (Residual.rowDot (P.rowInput z c.val))-S.Mv v c)+
      (value n (truncateReal n S.mu)*value n (Dyadic.forward n (Storage.read z.1.1 c.val))-S.mu*BlockFlow.H (r c)) by ring]
    exact ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
      (add_le_add (add_le_add hf hdot) hreg)
  change |value n (downGrid n y)-S.primalResidual r v c|≤_
  refine ((abs_sub_le _ (Residual.squaredValue n y) _).trans
    (add_le_add (downGrid_error hn y).le he)).trans ?_
  have hδM : δ≤q.M*δ := by simpa using mul_le_mul_of_nonneg_right hM hδ
  change δ+(e+q.M*δ+3*q.M*δ)≤e+5*q.M*δ
  linarith

/-- Reserve half of the final component tolerance for the non-cost
arithmetic. The cost provider is funded separately. -/
noncomputable def _root_.BlockFlow.Ipm.Nonlinear.Cap.Stored.Trial.primalResidualBits
    (t : Trial S D K) : ℕ :=
  scaleBits (10*t.magnitude/FinalCheck.toleranceHalf t)

theorem primal_residual_budget_grid (t : Trial S D K) {n : ℕ}
    (hs : 2^t.sampleBits≤n) (hp : 2^t.primalResidualBits≤n) :
    5*(t.grid n hs).M*(1/(n:ℝ))≤FinalCheck.toleranceHalf t/2 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n from Nat.one_le_two_pow.trans hs)
  have htol : 0<FinalCheck.toleranceHalf t := by
    unfold FinalCheck.toleranceHalf slack
    have := t.budget.target
    have := t.region.lip_nonneg
    have := t.hs
    positivity
  have h := (le_dyadicScale (10*t.magnitude/FinalCheck.toleranceHalf t)).trans (by
    change (2:ℝ)^t.primalResidualBits≤n
    exact_mod_cast hp)
  have h' : 10*t.magnitude≤FinalCheck.toleranceHalf t*n := by
    simpa [mul_comm] using (div_le_iff₀ htol).mp h
  change 5*t.magnitude*(1/(n:ℝ))≤FinalCheck.toleranceHalf t/2
  rw [mul_one_div]
  apply (div_le_iff₀ hnR).mpr
  linarith

namespace FinalCheck

/-- Nonlinear F provider at the current represented interior point.
Every returned coordinate uses the ordinary grid and half the final
error allowance allocated to the primal residual. -/
def FAccurate (q : Precision t) (n : ℕ) (a : Layout) (f : Provider) : Prop :=
  ∀ z, Retained q n a (CacheRep q n) z → Live S n a z →
    (f z).length=S.N ∧ ∀ c : Fin S.N,
      |value n (Storage.read (f z) c.val)-S.F (observe S n z).1 c|≤toleranceHalf t/2

def fromF (P : PrimalTable) (n : ℕ) (μ : Parts) (f : Provider) : Provider :=
  fun z => P.residuals n μ z (f z)

theorem fromF_accurate {q : Precision t} {n : ℕ} {a : Layout}
    (ha : Config q n a) {P : PrimalTable} (hp : P.Rep S n)
    {μ : Parts} (hμ : μ=truncateReal n S.mu)
    (hprec : 5*q.M*(1/(n:ℝ))≤toleranceHalf t/2)
    {f : Provider} (hf : FAccurate q n a f) :
    PrimalAccurate q n a (fromF P n μ f) := by
  intro z hz hl
  have hlive : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U :=
    lt_of_not_ge fun h => (not_le.mpr hl.2) ((ha.stopped hz.1).mpr h)
  refine ⟨by simp [fromF,PrimalTable.residuals,hp.length],?_⟩
  intro c
  have hc : c.val<P.1.length := hp.length.symm ▸ c.isLt
  have he : Storage.read (fromF P n μ f z) c.val=P.residual n μ z (f z) c.val := by
    change (((List.range P.1.length).map (P.residual n μ z (f z)))[c.val]?.getD default)=_
    rw [List.getElem?_eq_getElem (by simpa using hc),List.getElem_map,List.getElem_range]
    rfl
  rw [he,hμ]
  exact (P.residual_error (q:=q) ha.positive hp z hlive (f z) c ((hf z hz hl).2 c)).trans
    (by linarith)

theorem fromF_accurate_grid (t : Trial S D K) {n : ℕ}
    (hs : 2^t.sampleBits≤n) (hres : 2^t.primalResidualBits≤n)
    {a : Layout} (ha : Config (t.grid n hs) n a)
    {P : PrimalTable} (hp : P.Rep S n) {μ : Parts} (hμ : μ=truncateReal n S.mu)
    {f : Provider} (hf : FAccurate (t.grid n hs) n a f) :
    PrimalAccurate (t.grid n hs) n a (fromF P n μ f) :=
  fromF_accurate ha hp hμ (primal_residual_budget_grid t hs hres) hf

end FinalCheck
end BlockFlow.Ipm.Nonlinear.Words.Runtime
