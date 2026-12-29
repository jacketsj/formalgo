import BlockFlow.Ipm.Nonlinear.Words.Runtime.PriceCache
import BlockFlow.Ipm.Nonlinear.Words.Runtime.BlockStep
import BlockFlow.Ipm.Nonlinear.Cache.Formula

/-! # Cache preservation through a vector-block scatter

For an emitted key, require the new cache's decoded fields. Off the
emitted keys, the old cache is retained and its represented column is
unaffected. A separate local equation relates the old cache to the
change restricted to the selected block. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Price
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite Finset

variable {S : SaddleSystem} {D K : ℕ} {t : Trial S D K}

/-- A read projection of a column scatter. Every write at the queried
key need only agree on this projection. Other keys retain the original
projection even when unrelated column records are overwritten. -/
theorem read_columns_project {A : Type} (f : ColumnState → A)
    (us : List Updates.ColumnUpdate) (z : Storage.Dynamic) (j : ℕ) (target : A)
    (hj : j<z.2.1.length)
    (hw : ∀ u∈us,u.1=j → f (u.2.1,u.2.2.1)=target) :
    f (Storage.read (writeColumns (us,z)).2.1 j) =
      if j∈us.map Prod.fst then target else f (Storage.read z.2.1 j) := by
  induction us generalizing z with
  | nil => simp [writeColumns]
  | cons u rest ih =>
    change f (Storage.read (writeColumns (rest,setColumn z u)).2.1 j)=_
    have hj' : j<(setColumn z u).2.1.length := by simpa [setColumn] using hj
    rw [ih _ hj' (fun v hv => hw v (List.mem_cons_of_mem _ hv))]
    by_cases hm : j∈rest.map Prod.fst
    · simp [hm]
    · rw [if_neg hm]
      unfold setColumn
      rw [read_setColumnState _ _ _ _ hj]
      by_cases he : j=u.1
      · simp [he,hw u (by simp) he.symm]
      · simp [he,hm]

/-- Signed rounded dot increment from the selected block only. -/
noncomputable def gridDelta (S : SaddleSystem) (n : ℕ)
    (r w : Fin S.N → ℝ) (i : Fin S.q) (j : Fin S.p) : ℝ :=
  ∑ c with S.blk c=i, value n (truncateReal n (S.M c j)) * (w c-r c)

-- Sketch: Difference the two column products and restrict the sum
-- to the changed block, since the primal state is unchanged elsewhere.
theorem gridDot_update (S : SaddleSystem) (n : ℕ)
    {r w : Fin S.N → ℝ} {i : Fin S.q}
    (hoff : ∀ c, S.blk c≠i → w c=r c) (j : Fin S.p) :
    (∑ c, value n (truncateReal n (S.M c j))*w c) =
      (∑ c, value n (truncateReal n (S.M c j))*r c)+gridDelta S n r w i j := by
  unfold gridDelta
  have hs : (∑ c with S.blk c=i, value n (truncateReal n (S.M c j))*(w c-r c)) =
      ∑ c, value n (truncateReal n (S.M c j))*(w c-r c) := by
    apply sum_subset (filter_subset _ _)
    intro c _ hc
    have hci : S.blk c≠i := fun he => hc (mem_filter.mpr ⟨mem_univ _,he⟩)
    simp [hoff c hci]
  rw [hs]
  simp_rw [mul_sub,sum_sub_distrib]
  ring

-- Sketch: zero column mass on this block forces every coefficient on
-- it to vanish. Its signed truncation and every dot increment are zero.
theorem gridDelta_zero (S : SaddleSystem) (n : ℕ)
    {r w : Fin S.N → ℝ} {i : Fin S.q} {j : Fin S.p}
    (h : S.mBlock i j=0) : gridDelta S n r w i j=0 := by
  unfold gridDelta
  apply sum_eq_zero
  intro c hc
  have ha : |S.M c j|≤S.mBlock i j := by
    unfold mBlock
    exact single_le_sum (f:=fun c=>|S.M c j|) (fun _ _=>abs_nonneg _) hc
  rw [h] at ha
  have hz : S.M c j=0 := abs_eq_zero.mp (le_antisymm ha (abs_nonneg _))
  simp [hz,truncateReal,value,raw]

-- Sketch: the actual scatter identifies the target primals, and the
-- per-key projection sees the declared new cache on any emitted key.
-- No emitted key means zero true incidence, hence zero rounded dot
-- and rounded weighted-column increment by off-block agreement.
theorem CacheRep.block {q : Precision t} {n : ℕ} {z : Mutable}
    (h : CacheRep q n z) (hz : Buffers S z)
    (a : Shape) (i : Fin S.q) (us : List Update.Entry)
    (out : Updates.BlockOutput) (target : FiniteState S)
    (hv : BlockValid q n z i us out target)
    (hcover : ∀ j, S.mBlock i j≠0 → ∃ u∈out.1,u.1=j.val)
    (hw : ∀ u∈out.1, ∀ j : Fin S.p, u.1=j.val →
      Dot.dotValue n u.2.2.1 = ∑ c, value n (truncateReal n (S.M c j))*(decoded n target).1 c ∧
      Dot.weightValue n u.2.2.1 = ∑ l, q.mag.system.mBlock l j*q.mag.system.bCoef (decoded n target).1 l) :
    CacheRep q n (Update.apply (a,i.val,us,out,z)) := by
  let x : Update.Input := (a,i.val,us,out,z)
  have hread := apply_read x hz target hv.primal_written hv.price_written hv.primal_off hv.price_off
  have ho : observe S n (Update.apply x)=decoded n target := by
    unfold observe
    rw [hread]
  let r := (observe S n z).1
  let w := (decoded n target).1
  let dot (j : Fin S.p) := ∑ c, value n (truncateReal n (S.M c j))*w c
  let weight (j : Fin S.p) := ∑ l, q.mag.system.mBlock l j*q.mag.system.bCoef w l
  have hcol := (Update.shape us z.1).2
  have hp (j : Fin S.p) : j.val<(Update.primals us z.1).2.1.length :=
    hcol.symm ▸ hz.columns.symm ▸ j.isLt
  have hproj (j : Fin S.p) : (Dot.dotValue n (Storage.read (Update.apply x).1.2.1 j.val).2,
      Dot.weightValue n (Storage.read (Update.apply x).1.2.1 j.val).2) = (dot j,weight j) := by
    rw [Update.dynamic]
    change (fun b : ColumnState => (Dot.dotValue n b.2,Dot.weightValue n b.2))
        (Storage.read (writeColumns (out.1,Update.primals us z.1)).2.1 j.val)=_
    dsimp only
    rw [read_columns_project (fun b : ColumnState => (Dot.dotValue n b.2,Dot.weightValue n b.2)) _ _ _ (dot j,weight j) (hp j) (fun u hu he => Prod.ext
      (hw u hu j he).1 (hw u hu j he).2)]
    by_cases hj : j.val∈out.1.map Prod.fst
    · simp [hj]
    · rw [if_neg hj,hcol]
      have hm : S.mBlock i j=0 := by
        by_contra hne
        obtain ⟨u,hu,he⟩ := hcover j hne
        exact hj (List.mem_map.mpr ⟨u,hu,he⟩)
      have hmag : q.mag.system.mBlock i j=0 := le_antisymm
        ((q.mag.mBlock_le i j).trans_eq hm) (mBlock_nonneg_gen q.mag.system i j)
      apply Prod.ext
      · change Dot.dotValue n (Storage.read z.1.2.1 j.val).2=dot j
        rw [h.dot]
        unfold dot
        rw [gridDot_update S n hv.off_block j,gridDelta_zero S n hm,add_zero]
      · change Dot.weightValue n (Storage.read z.1.2.1 j.val).2=weight j
        rw [h.weight]
        unfold weight
        change Cache.colB q.mag.system r j=Cache.colB q.mag.system w j
        rw [Cache.colB_update q.mag.system hv.off_block j,hmag,zero_mul,add_zero]
  change CacheRep q n (Update.apply x)
  constructor
  · intro j
    rw [ho]
    exact congrArg Prod.fst (hproj j)
  · intro j
    rw [ho]
    exact congrArg Prod.snd (hproj j)

-- Sketch: certify each emitted key by its old cached summaries and
-- the two actual local increments. The full representation follows
-- from the selected-block dot identity and colB_update.
theorem CacheRep.block_of_delta {q : Precision t} {n : ℕ} {z : Mutable}
    (h : CacheRep q n z) (hz : Buffers S z)
    (a : Shape) (i : Fin S.q) (us : List Update.Entry)
    (out : Updates.BlockOutput) (target : FiniteState S)
    (hv : BlockValid q n z i us out target)
    (hcover : ∀ j, S.mBlock i j≠0 → ∃ u∈out.1,u.1=j.val)
    (hw : ∀ u∈out.1, ∀ j : Fin S.p, u.1=j.val →
      Dot.dotValue n u.2.2.1 =
        Dot.dotValue n (Storage.read z.1.2.1 j.val).2 +
          gridDelta S n (observe S n z).1 (decoded n target).1 i j ∧
      Dot.weightValue n u.2.2.1 =
        Dot.weightValue n (Storage.read z.1.2.1 j.val).2 +
          q.mag.system.mBlock i j*
            Cache.deltaB S (observe S n z).1 (decoded n target).1 i) :
    CacheRep q n (Update.apply (a,i.val,us,out,z)) := by
  apply h.block hz a i us out target hv hcover
  intro u hu j he
  obtain ⟨hd,hwt⟩ := hw u hu j he
  constructor
  · rw [hd,h.dot,gridDot_update S n hv.off_block j]
  · rw [hwt,h.weight]
    change Cache.colB q.mag.system (observe S n z).1 j +
      q.mag.system.mBlock i j*Cache.deltaB q.mag.system (observe S n z).1 (decoded n target).1 i =
        Cache.colB q.mag.system (decoded n target).1 j
    exact (Cache.colB_update q.mag.system hv.off_block j).symm

end BlockFlow.Ipm.Nonlinear.Words.Runtime
