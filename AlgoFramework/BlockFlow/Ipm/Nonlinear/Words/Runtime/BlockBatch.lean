import BlockFlow.Ipm.Nonlinear.Words.Runtime.ColumnPatch
import BlockFlow.Ipm.Nonlinear.Words.Runtime.CorrectionBudget
import BlockFlow.Ipm.Nonlinear.Words.Runtime.SparseSums

/-! # Conditional correctness of the complete local block transaction
The supplied reductions are the old/new block norm numerators, block
base leaves, primal response words, and one old-price/dot-increment
record per true support column. The actual correction batch obtains
its old rate from those records, then computes the new prices and
the existing sparse column-update constructor emits cache and leaves. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Price
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Rbcd.Budget
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite Finset

variable {S : SaddleSystem} {D K : ℕ} {t : Trial S D K}

/-- Compute the price corrections from the old rate, then emit the
updated column cache, leaf weights and new block base. -/
def blockBatchOutput (pt : PriceTable) (n cap before after oldBase newBase : ℕ)
    (z : Mutable) (items : List PatchBatch.Item) : Updates.BlockOutput :=
  blockOutput pt n before after z (PatchBatch.output (n,cap,oldBase,items)) newBase

/-- Mathematical finite target. Off the original support retain the
old price word, and on support use the actual aggregate correction. -/
noncomputable def blockBatchTarget (S : SaddleSystem) (n cap oldBase : ℕ)
    (z : Mutable) (i : Fin S.q) (w : Fin S.N → Parts)
    (js : List (Fin S.p)) (item : Fin S.p → PatchBatch.Item) : FiniteState S :=
  (w,fun j=>if S.mBlock i j=0 then (readState S z).2 j else
    (PatchBatch.patch n cap (PatchBatch.rate n oldBase (js.map item)) (item j)).2.2.2)

-- Sketch: one supported record produces one patch with the same
-- key, mass and signed change. Each new price is exactly the finite
-- target's corresponding branch.
theorem blockBatch_patches_rep (q : Precision t) (n cap oldBase : ℕ)
    (z : Mutable) (i : Fin S.q) (w : Fin S.N → Parts)
    (js : List (Fin S.p)) (item : Fin S.p → PatchBatch.Item)
    (hnd : js.Nodup) (hsupport : ∀ j,j∈js ↔ S.mBlock i j≠0)
    (hitem : ∀ j∈js, (item j).1=j.val ∧ (item j).2.2.2=(readState S z).2 j ∧
      ((item j).2.1:ℝ)/(n:ℝ)=q.mag.system.mBlock i j ∧
      raw (item j).2.2.1/(n:ℝ)^2=gridDelta S n (observe S n z).1 (fun c=>value n (w c)) i j) :
    ColumnPatchRep q n z i (blockBatchTarget S n cap oldBase z i w js item)
      (PatchBatch.output (n,cap,oldBase,js.map item)) := by
  let R := PatchBatch.rate n oldBase (js.map item)
  let xs := PatchBatch.output (n,cap,oldBase,js.map item)
  have hxs : xs=js.map (fun j=>PatchBatch.patch n cap R (item j)) := by
    simp [xs,PatchBatch.output,R,List.map_map,Function.comp_def]
  have hk : xs.map Prod.fst=js.map Fin.val := by
    rw [show xs=PatchBatch.output (n,cap,oldBase,js.map item) from rfl,
      PatchBatch.output_keys,List.map_map]
    exact List.map_congr_left (fun j hj => (hitem j hj).1)
  change ColumnPatchRep q n z i (blockBatchTarget S n cap oldBase z i w js item) xs
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu
    have hmem : u.1∈xs.map Prod.fst := List.mem_map.mpr ⟨u,hu,rfl⟩
    rw [hk] at hmem
    obtain ⟨j,_,he⟩ := List.mem_map.mp hmem
    rw [← he]
    exact j.isLt
  · rw [hk]
    exact hnd.map Fin.val_injective
  · intro j
    rw [hk,← hsupport]
    constructor
    · intro hj
      obtain ⟨k,hk,he⟩ := List.mem_map.mp hj
      exact Fin.ext he ▸ hk
    · intro hj
      exact List.mem_map.mpr ⟨j,hj,rfl⟩
  · intro u hu j he
    rw [hxs] at hu
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
    have he' : (item k).1=j.val := he
    have hkj : k=j := Fin.ext ((hitem k hk).1.symm.trans he')
    subst k
    obtain ⟨_,_,hm,hd⟩ := hitem j hk
    refine ⟨hm,hd,?_⟩
    unfold blockBatchTarget
    dsimp only
    rw [if_neg ((hsupport j).mp hk)]

-- Sketch: use the finite target's support and off-support branches,
-- then apply the funded aggregate correction theorem. The selected
-- primal writes and retained cache agree with the target, and the
-- existing output assembly gives all columns' exact new cache and
-- sampler leaves.
theorem blockBatch_ready_of (t : Trial S D K) {n cap : ℕ}
    (hs : 2^t.sampleBits≤n) (hc : 2^Correction.bits t≤n)
    {q : Precision t} (hq : GridData q n) {e : ℝ} (he : 0≤e)
    (hclose : ∀ c, abs (abs (q.mag.primal c) - abs (value n (truncateReal n (S.F 0 c)))) ≤ e)
    (hfine : 51200*(priceBound t.U)^3*(S.N:ℝ)*((S.p:ℝ)+1)^2*e ≤ t.priceTolerance)
    {z : Mutable} (hz : CacheRep q n z)
    {pt : PriceTable} (hp : pt.Rep t n)
    (i : Fin S.q) (w : Fin S.N → Parts) (us : List Update.Entry)
    (js : List (Fin S.p)) (item : Fin S.p → PatchBatch.Item)
    (before after oldBase newBase : ℕ)
    (hdom : S.Dom (observe S n z).1)
    (hlive : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U)
    (hcap : 2*(1+priceBound t.U)≤(cap:ℝ))
    (hnd : js.Nodup) (hsupport : ∀ j,j∈js ↔ S.mBlock i j≠0)
    (hitem : ∀ j∈js, (item j).1=j.val ∧ (item j).2.2.2=(readState S z).2 j ∧
      ((item j).2.1:ℝ)/(n:ℝ)=q.mag.system.mBlock i j ∧
      raw (item j).2.2.1/(n:ℝ)^2=gridDelta S n (observe S n z).1 (fun c=>value n (w c)) i j)
    (hbefore : (before:ℝ)/(n:ℝ)=q.mag.system.bCoef (observe S n z).1 i)
    (hafter : (after:ℝ)/(n:ℝ)=q.mag.system.bCoef (fun c=>value n (w c)) i)
    (holdBase : (oldBase:ℝ)/(n:ℝ)^2=200*(q.mag.system.bCoef (observe S n z).1 i+
      ∑ c with S.blk c=i, |q.mag.system.F 0 c|))
    (hnewBase : (newBase:ℝ)/(n:ℝ)^2=200*(q.mag.system.bCoef (fun c=>value n (w c)) i+
      ∑ c with S.blk c=i, |q.mag.system.F 0 c|))
    (hresponse : (fun c=>value n (w c))=t.approx (observe S n z).1 (observe S n z).2 i)
    (hwoff : ∀ c,S.blk c≠i → w c=(readState S z).1 c)
    (hwrite : ∀ u∈us,∀ c : Fin S.N,u.1=c.val→u.2=w c)
    (hwriteCover : ∀ c,S.blk c=i → c.val∈us.map Prod.fst) :
    let out := blockBatchOutput pt n cap before after oldBase newBase z (js.map item)
    ∃ target, BlockValid q n z i us out target ∧
      (∀ j : Fin S.p,S.mBlock i j≠0 → ∃ u∈out.1,u.1=j.val) ∧
      (∀ u∈out.1,∀ j : Fin S.p,u.1=j.val →
        Dot.dotValue n u.2.2.1=Dot.dotValue n (Storage.read z.1.2.1 j.val).2+
          gridDelta S n (observe S n z).1 (decoded n target).1 i j ∧
        Dot.weightValue n u.2.2.1=Dot.weightValue n (Storage.read z.1.2.1 j.val).2+
          q.mag.system.mBlock i j*Cache.deltaB S (observe S n z).1 (decoded n target).1 i) := by
  intro out
  let target := blockBatchTarget S n cap oldBase z i w js item
  let R := PatchBatch.rate n oldBase (js.map item)
  have hx := blockBatch_patches_rep q n cap oldBase z i w js item hnd hsupport hitem
  have hpoff (c : Fin S.N) (h : c.val∉us.map Prod.fst) : (readState S z).1 c=target.1 c :=
    (hwoff c (fun he=>h (hwriteCover c he))).symm
  have hoff (c : Fin S.N) (h : S.blk c≠i) : (decoded n target).1 c=(observe S n z).1 c :=
    congrArg (value n) (hwoff c h)
  have hpriceoff (j : Fin S.p) (h : S.mBlock i j=0) : (readState S z).2 j=target.2 j := by
    simp [target,blockBatchTarget,h]
  have hcorrect (j : Fin S.p) (h : S.mBlock i j≠0) : target.2 j=
      aggregateCorrection n cap ((readState S z).2 j) (item j).2.2.1 R := by
    simp [target,blockBatchTarget,h,PatchBatch.patch,R,(hitem j ((hsupport j).mpr h)).2.1]
  have hrate := PatchBatch.rate_value (i:=i) q.mag (show 0<n from Nat.one_le_two_pow.trans hs)
    (observe S n z).1 (observe S n z).2 oldBase holdBase js hnd
    (fun j hj=>(hsupport j).mpr hj) item (fun j hj=>congrArg (value n) (hitem j hj).2.1)
    (fun j hj=>(hitem j hj).2.2.1)
  have herror := Correction.price_error_of t hs hc hq he hclose hfine z i target
    (fun j=>(item j).2.2.1) hdom hlive hresponse hcap (fun j hj=>(hitem j ((hsupport j).mpr hj)).2.2.2)
    hrate hcorrect (fun j hj=>congrArg (value n) (hpriceoff j hj).symm)
  exact ⟨target,blockOutput_ready_of t (Nat.one_le_two_pow.trans hs) hq hz hp i target before after us
    (PatchBatch.output (n,cap,oldBase,js.map item)) newBase hx hbefore hafter hwrite hpoff
    hresponse hoff hpriceoff herror hnewBase⟩

theorem blockBatch_ready (t : Trial S D K) {n cap : ℕ}
    (hs : 2^t.sampleBits≤n) (hc : 2^Correction.bits t≤n)
    {z : Mutable} (hz : CacheRep (t.grid n hs) n z)
    {pt : PriceTable} (hp : pt.Rep t n)
    (i : Fin S.q) (w : Fin S.N → Parts) (us : List Update.Entry)
    (js : List (Fin S.p)) (item : Fin S.p → PatchBatch.Item)
    (before after oldBase newBase : ℕ)
    (hdom : S.Dom (observe S n z).1)
    (hlive : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U)
    (hcap : 2*(1+priceBound t.U)≤(cap:ℝ))
    (hnd : js.Nodup) (hsupport : ∀ j,j∈js ↔ S.mBlock i j≠0)
    (hitem : ∀ j∈js, (item j).1=j.val ∧ (item j).2.2.2=(readState S z).2 j ∧
      ((item j).2.1:ℝ)/(n:ℝ)=(t.grid n hs).mag.system.mBlock i j ∧
      raw (item j).2.2.1/(n:ℝ)^2=gridDelta S n (observe S n z).1 (fun c=>value n (w c)) i j)
    (hbefore : (before:ℝ)/(n:ℝ)=(t.grid n hs).mag.system.bCoef (observe S n z).1 i)
    (hafter : (after:ℝ)/(n:ℝ)=(t.grid n hs).mag.system.bCoef (fun c=>value n (w c)) i)
    (holdBase : (oldBase:ℝ)/(n:ℝ)^2=200*((t.grid n hs).mag.system.bCoef (observe S n z).1 i+
      ∑ c with S.blk c=i, |(t.grid n hs).mag.system.F 0 c|))
    (hnewBase : (newBase:ℝ)/(n:ℝ)^2=200*((t.grid n hs).mag.system.bCoef (fun c=>value n (w c)) i+
      ∑ c with S.blk c=i, |(t.grid n hs).mag.system.F 0 c|))
    (hresponse : (fun c=>value n (w c))=t.approx (observe S n z).1 (observe S n z).2 i)
    (hwoff : ∀ c,S.blk c≠i → w c=(readState S z).1 c)
    (hwrite : ∀ u∈us,∀ c : Fin S.N,u.1=c.val→u.2=w c)
    (hwriteCover : ∀ c,S.blk c=i → c.val∈us.map Prod.fst) :
    let q := t.grid n hs
    let out := blockBatchOutput pt n cap before after oldBase newBase z (js.map item)
    ∃ target, BlockValid q n z i us out target ∧
      (∀ j : Fin S.p,S.mBlock i j≠0 → ∃ u∈out.1,u.1=j.val) ∧
      (∀ u∈out.1,∀ j : Fin S.p,u.1=j.val →
        Dot.dotValue n u.2.2.1=Dot.dotValue n (Storage.read z.1.2.1 j.val).2+
          gridDelta S n (observe S n z).1 (decoded n target).1 i j ∧
        Dot.weightValue n u.2.2.1=Dot.weightValue n (Storage.read z.1.2.1 j.val).2+
          q.mag.system.mBlock i j*Cache.deltaB S (observe S n z).1 (decoded n target).1 i) :=
  blockBatch_ready_of t hs hc (.grid hs) (e:=0) le_rfl
    (fun c => by
      change abs (abs (abs (value n (truncateReal n (S.F 0 c)))) - abs (value n (truncateReal n (S.F 0 c))))≤0
      rw [abs_abs,sub_self,abs_zero])
    (by rw [mul_zero]; exact le_min zero_le_one (div_nonneg
          (by unfold allowance; have := t.budget.gap; positivity)
          (by unfold priceBound; linarith [responseBound_nonneg (zero_le_one.trans t.initial.one_le)])))
    hz hp i w us js item before after oldBase newBase hdom hlive hcap hnd hsupport hitem hbefore
    hafter holdBase hnewBase hresponse hwoff hwrite hwriteCover

end BlockFlow.Ipm.Nonlinear.Words.Runtime
