import BlockFlow.Ipm.Nonlinear.Words.Runtime.CacheDelta
import BlockFlow.Ipm.Nonlinear.Words.Runtime.BlockCache
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Provider

/-! # Emit the changed sparse column records
A local aggregate describes the original column key, rounded
incidence numerator, squared-grid signed dot increment, and new
price. The immutable static column record and retained cache give
the other fields of the existing exact integer update. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite Finset

variable {S : SaddleSystem} {D K : ℕ} {t : Trial S D K}

/-- Column key, ordinary-grid incidence numerator, squared-grid
signed change, and new ordinary-grid price. -/
abbrev ColumnPatch := Nat × Nat × Parts × Parts

def columnPatch (pt : PriceTable) (n before after : ℕ) (z : Mutable)
    (u : ColumnPatch) : Updates.ColumnUpdate :=
  let old := Storage.read z.1.2.1 u.1
  let cols := Storage.read pt.2.2 u.1
  let cache := changeBlockCache old.2 u.2.2.1 u.2.1 before after
  Updates.columnUpdate u.1 n u.2.2.2 cols.1 cols.2 cache

def columnPatches (pt : PriceTable) (n before after : ℕ) (z : Mutable)
    (xs : List ColumnPatch) : List Updates.ColumnUpdate :=
  xs.map (columnPatch pt n before after z)

/-- The actual output includes the supplied local new block base. -/
def blockOutput (pt : PriceTable) (n before after : ℕ) (z : Mutable)
    (xs : List ColumnPatch) (base : ℕ) : Updates.BlockOutput :=
  (columnPatches pt n before after z xs,base)

/-- Exactly the original true support is emitted, possibly retaining
columns whose truncated block mass is zero. Every aggregate decodes
to the local incidence, signed increment and finite target price. -/
structure ColumnPatchRep (q : Precision t) (n : ℕ) (z : Mutable)
    (i : Fin S.q) (target : FiniteState S) (xs : List ColumnPatch) : Prop where
  keys : ∀ u∈xs,u.1<S.p
  unique : (xs.map Prod.fst).Nodup
  support : ∀ j : Fin S.p, j.val∈xs.map Prod.fst ↔ S.mBlock i j≠0
  represented : ∀ u∈xs, ∀ j : Fin S.p, u.1=j.val →
    (u.2.1:ℝ)/(n:ℝ)=q.mag.system.mBlock i j ∧
    raw u.2.2.1/(n:ℝ)^2=gridDelta S n (observe S n z).1 (decoded n target).1 i j ∧
    u.2.2.2=target.2 j

@[simp] theorem columnPatch_key (pt : PriceTable) (n before after : ℕ) (z : Mutable)
    (u : ColumnPatch) : (columnPatch pt n before after z u).1=u.1 := rfl

theorem columnPatches_keys (pt : PriceTable) (n before after : ℕ) (z : Mutable)
    (xs : List ColumnPatch) :
    (columnPatches pt n before after z xs).map Prod.fst=xs.map Prod.fst := by
  simp only [columnPatches,List.map_map,Function.comp_def,columnPatch_key]

-- Sketch: the local cache update precisely adds the aggregate signed
-- change, and replaces the old block contribution to the weighted
-- sum. The new cache therefore supplies both semantic increment
-- equations required by the sparse block transaction.
theorem columnPatch_delta {q : Precision t} {n : ℕ} (hn : 0<n)
    {z : Mutable} (hc : CacheRep q n z) (pt : PriceTable)
    (i : Fin S.q) (target : FiniteState S) (before after : ℕ)
    (hbefore : (before:ℝ)/(n:ℝ)=q.mag.system.bCoef (observe S n z).1 i)
    (hafter : (after:ℝ)/(n:ℝ)=q.mag.system.bCoef (decoded n target).1 i)
    (hoff : ∀ c, S.blk c≠i → (decoded n target).1 c=(observe S n z).1 c)
    (u : ColumnPatch) (j : Fin S.p) (hk : u.1=j.val)
    (hm : (u.2.1:ℝ)/(n:ℝ)=q.mag.system.mBlock i j)
    (hd : raw u.2.2.1/(n:ℝ)^2=gridDelta S n (observe S n z).1 (decoded n target).1 i j) :
    let v := columnPatch pt n before after z u
    Dot.dotValue n v.2.2.1 = Dot.dotValue n (Storage.read z.1.2.1 j.val).2 +
      gridDelta S n (observe S n z).1 (decoded n target).1 i j ∧
    Dot.weightValue n v.2.2.1 = Dot.weightValue n (Storage.read z.1.2.1 j.val).2 +
      q.mag.system.mBlock i j*Cache.deltaB S (observe S n z).1 (decoded n target).1 i := by
  have h := hc.change_value hn i j (decoded n target).1 hoff u.2.2.1 u.2.1 before after
    hm hbefore hafter
  dsimp only at h
  rw [hd] at h
  dsimp only [columnPatch,Updates.columnUpdate]
  rw [hk]
  exact h

-- Sketch: the same cache's weighted value is the new full column
-- weight by colB_update. The existing per-column leaf theorem
-- converts the emitted numerators from that value and the static
-- column record to the represented price/column masses.
theorem columnPatch_leaves {q : Precision t} {n : ℕ} (hn : 0<n)
    {z : Mutable} (hc : CacheRep q n z) (pt : PriceTable)
    (i : Fin S.q) (target : FiniteState S) (before after : ℕ)
    (hbefore : (before:ℝ)/(n:ℝ)=q.mag.system.bCoef (observe S n z).1 i)
    (hafter : (after:ℝ)/(n:ℝ)=q.mag.system.bCoef (decoded n target).1 i)
    (hoff : ∀ c, S.blk c≠i → (decoded n target).1 c=(observe S n z).1 c)
    (u : ColumnPatch) (j : Fin S.p) (hk : u.1=j.val)
    (hm : (u.2.1:ℝ)/(n:ℝ)=q.mag.system.mBlock i j)
    (hv : u.2.2.2=target.2 j)
    (hg : |value n (Storage.read pt.2.2 j.val).1|=|q.mag.system.g j|)
    (hcol : ((Storage.read pt.2.2 j.val).2:ℝ)/(n:ℝ)=q.mag.system.colTotal j) :
    let v := columnPatch pt n before after z u
    (v.2.2.2.1:ℝ)/(n:ℝ)^2=q.mag.system.priceRate (decoded n target).1 (decoded n target).2 j ∧
    (v.2.2.2.2:ℝ)/(n:ℝ)^2=200*q.mag.system.aCoef (decoded n target).2 j*q.mag.system.colTotal j := by
  let cache := changeBlockCache (Storage.read z.1.2.1 j.val).2 u.2.2.1 u.2.1 before after
  have h := hc.change_value hn i j (decoded n target).1 hoff u.2.2.1 u.2.1 before after
    hm hbefore hafter
  have hw : Dot.weightValue n cache =
      ∑ l,q.mag.system.mBlock l j*q.mag.system.bCoef (decoded n target).1 l := by
    rw [show Dot.weightValue n cache = _ from h.2,hc.weight]
    change Cache.colB q.mag.system (observe S n z).1 j+q.mag.system.mBlock i j*
      Cache.deltaB q.mag.system (observe S n z).1 (decoded n target).1 i=
      Cache.colB q.mag.system (decoded n target).1 j
    exact (Cache.colB_update q.mag.system hoff j).symm
  have hval : value n u.2.2.2=(decoded n target).2 j := congrArg (value n) hv
  unfold columnPatch
  dsimp only
  rw [hk]
  exact columnUpdate_mass q.mag.system hn (decoded n target).1 (decoded n target).2 j
    u.2.2.2 (Storage.read pt.2.2 j.val).1 (Storage.read pt.2.2 j.val).2 cache hval hg hw hcol

-- Sketch: for the grid precision, the same truncated static offset
-- and ordinary-grid column total used by the price provider also
-- represent the immutable terms of a block-column leaf update.
theorem columnPatch_leaves_of (t : Trial S D K) {n : ℕ} (hn : 0<n)
    {q : Precision t} (hq : GridData q n) {z : Mutable} (hc : CacheRep q n z)
    {pt : PriceTable} (hp : pt.Rep t n)
    (i : Fin S.q) (target : FiniteState S) (before after : ℕ)
    (hbefore : (before:ℝ)/(n:ℝ)=q.mag.system.bCoef (observe S n z).1 i)
    (hafter : (after:ℝ)/(n:ℝ)=q.mag.system.bCoef (decoded n target).1 i)
    (hoff : ∀ c, S.blk c≠i → (decoded n target).1 c=(observe S n z).1 c)
    (u : ColumnPatch) (j : Fin S.p) (hk : u.1=j.val)
    (hm : (u.2.1:ℝ)/(n:ℝ)=q.mag.system.mBlock i j)
    (hv : u.2.2.2=target.2 j) :
    let v := columnPatch pt n before after z u
    (v.2.2.2.1:ℝ)/(n:ℝ)^2=q.mag.system.priceRate (decoded n target).1 (decoded n target).2 j ∧
    (v.2.2.2.2:ℝ)/(n:ℝ)^2=200*q.mag.system.aCoef (decoded n target).2 j*q.mag.system.colTotal j := by
  apply columnPatch_leaves hn hc pt i target before after hbefore hafter hoff u j hk hm hv
  · rw [hp.column j]
    change |value n (truncateReal n (S.g j))|=|q.mag.offset j|
    rw [hq.offset]
    exact (abs_abs _).symm
  · rw [hp.column j,hq.colTotal hn]
    exact PriceTable.column_total S hn j

theorem columnPatch_leaves_grid (t : Trial S D K) {n : ℕ}
    (hs : 2^t.sampleBits≤n) {z : Mutable} (hc : CacheRep (t.grid n hs) n z)
    {pt : PriceTable} (hp : pt.Rep t n)
    (i : Fin S.q) (target : FiniteState S) (before after : ℕ)
    (hbefore : (before:ℝ)/(n:ℝ)=(t.grid n hs).mag.system.bCoef (observe S n z).1 i)
    (hafter : (after:ℝ)/(n:ℝ)=(t.grid n hs).mag.system.bCoef (decoded n target).1 i)
    (hoff : ∀ c, S.blk c≠i → (decoded n target).1 c=(observe S n z).1 c)
    (u : ColumnPatch) (j : Fin S.p) (hk : u.1=j.val)
    (hm : (u.2.1:ℝ)/(n:ℝ)=(t.grid n hs).mag.system.mBlock i j)
    (hv : u.2.2.2=target.2 j) :
    let v := columnPatch pt n before after z u
    (v.2.2.2.1:ℝ)/(n:ℝ)^2=(t.grid n hs).mag.system.priceRate (decoded n target).1 (decoded n target).2 j ∧
    (v.2.2.2.2:ℝ)/(n:ℝ)^2=200*(t.grid n hs).mag.system.aCoef (decoded n target).2 j*(t.grid n hs).mag.system.colTotal j :=
  columnPatch_leaves_of t (Nat.one_le_two_pow.trans hs) (.grid hs) hc hp i target before after
    hbefore hafter hoff u j hk hm hv

-- Sketch: every emitted record comes from one compact original
-- support key. Its value, two leaves and two cache increment fields
-- follow from the local equations above. For omitted keys the
-- original support condition and supplied off-support price law
-- identify the finite target exactly.
theorem blockOutput_ready_of (t : Trial S D K) {n : ℕ} (hn : 0<n)
    {q : Precision t} (hq : GridData q n) {z : Mutable} (hc : CacheRep q n z)
    {pt : PriceTable} (hp : pt.Rep t n)
    (i : Fin S.q) (target : FiniteState S) (before after : ℕ)
    (us : List Update.Entry) (xs : List ColumnPatch) (base : ℕ)
    (hx : ColumnPatchRep q n z i target xs)
    (hbefore : (before:ℝ)/(n:ℝ)=q.mag.system.bCoef (observe S n z).1 i)
    (hafter : (after:ℝ)/(n:ℝ)=q.mag.system.bCoef (decoded n target).1 i)
    (hwrite : ∀ u∈us,∀ c : Fin S.N,u.1=c.val → u.2=target.1 c)
    (hpoff : ∀ c : Fin S.N,c.val∉us.map Prod.fst → (readState S z).1 c=target.1 c)
    (hresponse : (decoded n target).1=t.approx (observe S n z).1 (observe S n z).2 i)
    (hoff : ∀ c, S.blk c≠i → (decoded n target).1 c=(observe S n z).1 c)
    (hpriceoff : ∀ j, S.mBlock i j=0 → (readState S z).2 j=target.2 j)
    (herror : ∑ j, |(decoded n target).2 j - (S.blockStep (observe S n z).1 (observe S n z).2 i
      (t.approx (observe S n z).1 (observe S n z).2 i)).2 j| ≤ q.p)
    (hbase : (base:ℝ)/(n:ℝ)^2=200*(q.mag.system.bCoef (decoded n target).1 i+
      ∑ c with S.blk c=i, |q.mag.system.F 0 c|)) :
    let out := blockOutput pt n before after z xs base
    BlockValid q n z i us out target ∧
      (∀ j : Fin S.p,S.mBlock i j≠0 → ∃ u∈out.1,u.1=j.val) ∧
      (∀ u∈out.1,∀ j : Fin S.p,u.1=j.val →
        Dot.dotValue n u.2.2.1=Dot.dotValue n (Storage.read z.1.2.1 j.val).2+
          gridDelta S n (observe S n z).1 (decoded n target).1 i j ∧
        Dot.weightValue n u.2.2.1=Dot.weightValue n (Storage.read z.1.2.1 j.val).2+
          q.mag.system.mBlock i j*Cache.deltaB S (observe S n z).1 (decoded n target).1 i) := by
  intro out
  have hk : out.1.map Prod.fst=xs.map Prod.fst :=
    columnPatches_keys pt n before after z xs
  have hcvr (j : Fin S.p) (hj : S.mBlock i j≠0) : ∃ u∈out.1,u.1=j.val :=
    List.mem_map.mp (hk.symm ▸ (hx.support j).mpr hj)
  have hv (u : Updates.ColumnUpdate) (hu : u∈out.1) :
      ∃ x∈xs,columnPatch pt n before after z x=u :=
    List.mem_map.mp hu
  refine ⟨⟨hwrite,?_,hpoff,?_,hresponse,hoff,herror,?_,?_,hbase,?_⟩,hcvr,?_⟩
  · intro u hu j he
    obtain ⟨x,hx',rfl⟩ := hv u hu
    have he' : x.1=j.val := he
    exact (hx.represented x hx' j he').2.2
  · intro j hj
    have hmiss : S.mBlock i j=0 := by
      by_contra hne
      exact hj (hk.symm ▸ (hx.support j).mpr hne)
    exact hpriceoff j hmiss
  · intro j hj
    apply hcvr j
    intro he
    exact hj (le_antisymm ((q.mag.mBlock_le i j).trans_eq he)
      (mBlock_nonneg_gen q.mag.system i j))
  · intro u hu
    obtain ⟨x,hx',rfl⟩ := hv u hu
    exact hx.keys x hx'
  · intro u hu j he
    obtain ⟨x,hx',rfl⟩ := hv u hu
    have he' : x.1=j.val := he
    obtain ⟨hm,_,hv⟩ := hx.represented x hx' j he'
    exact columnPatch_leaves_of t hn hq hc hp i target before after hbefore hafter hoff x j he' hm hv
  · intro u hu j he
    obtain ⟨x,hx',rfl⟩ := hv u hu
    have he' : x.1=j.val := he
    obtain ⟨hm,hd,_⟩ := hx.represented x hx' j he'
    exact columnPatch_delta hn hc pt i target before after hbefore hafter hoff x j he' hm hd

theorem blockOutput_ready (t : Trial S D K) {n : ℕ}
    (hs : 2^t.sampleBits≤n) {z : Mutable} (hc : CacheRep (t.grid n hs) n z)
    {pt : PriceTable} (hp : pt.Rep t n)
    (i : Fin S.q) (target : FiniteState S) (before after : ℕ)
    (us : List Update.Entry) (xs : List ColumnPatch) (base : ℕ)
    (hx : ColumnPatchRep (t.grid n hs) n z i target xs)
    (hbefore : (before:ℝ)/(n:ℝ)=(t.grid n hs).mag.system.bCoef (observe S n z).1 i)
    (hafter : (after:ℝ)/(n:ℝ)=(t.grid n hs).mag.system.bCoef (decoded n target).1 i)
    (hwrite : ∀ u∈us,∀ c : Fin S.N,u.1=c.val → u.2=target.1 c)
    (hpoff : ∀ c : Fin S.N,c.val∉us.map Prod.fst → (readState S z).1 c=target.1 c)
    (hresponse : (decoded n target).1=t.approx (observe S n z).1 (observe S n z).2 i)
    (hoff : ∀ c, S.blk c≠i → (decoded n target).1 c=(observe S n z).1 c)
    (hpriceoff : ∀ j, S.mBlock i j=0 → (readState S z).2 j=target.2 j)
    (herror : ∑ j, |(decoded n target).2 j - (S.blockStep (observe S n z).1 (observe S n z).2 i
      (t.approx (observe S n z).1 (observe S n z).2 i)).2 j| ≤ (t.grid n hs).p)
    (hbase : (base:ℝ)/(n:ℝ)^2=200*((t.grid n hs).mag.system.bCoef (decoded n target).1 i+
      ∑ c with S.blk c=i, |(t.grid n hs).mag.system.F 0 c|)) :
    let q := t.grid n hs
    let out := blockOutput pt n before after z xs base
    BlockValid q n z i us out target ∧
      (∀ j : Fin S.p,S.mBlock i j≠0 → ∃ u∈out.1,u.1=j.val) ∧
      (∀ u∈out.1,∀ j : Fin S.p,u.1=j.val →
        Dot.dotValue n u.2.2.1=Dot.dotValue n (Storage.read z.1.2.1 j.val).2+
          gridDelta S n (observe S n z).1 (decoded n target).1 i j ∧
        Dot.weightValue n u.2.2.1=Dot.weightValue n (Storage.read z.1.2.1 j.val).2+
          q.mag.system.mBlock i j*Cache.deltaB S (observe S n z).1 (decoded n target).1 i) :=
  blockOutput_ready_of t (Nat.one_le_two_pow.trans hs) (.grid hs) hc hp i target before after us
    xs base hx hbefore hafter hwrite hpoff hresponse hoff hpriceoff herror hbase

end BlockFlow.Ipm.Nonlinear.Words.Runtime
