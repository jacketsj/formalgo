import BlockFlow.Ipm.Nonlinear.Words.Sampler.Contract
import Engine.FixedGridStateUpdate
import BlockFlow.Ipm.Nonlinear.Cache.State

/-!
Both price and arbitrary vector-block mutations
share the existing natural heap batch. The numeric controller supplies the
actual updated leaf numerators. Unchanged leaves follow from the saddle
system's local dependence. Only the proof uses the decoded masses.
-/
namespace BlockFlow.Ipm.Nonlinear.Words.Sampler

open BlockFlow.Rbcd SaddleSystem
open Engine.FixedGrid.Storage Engine.NaturalMassTree
open BlockFlow.Gen.NaturalSampler

/-- Observe the logical leaf masses after the actual sparse patch batch. -/
def patchedMasses {n : ℕ} (w : Fin n → ℕ) (ps : List Patch) : Fin n → ℕ :=
  fun l => patchWeights (padded w) ps l.val

/-- The shared mutable top heap, updated by the existing physical batch. -/
def patchTop (t : TopTree) (ps : List Patch) : TopTree :=
  (t.1,t.2.1,batch (ps,t.1,t.2.1,t.2.2))

-- Sketch: Trace the last write of this index, if one exists. A
-- tail write supersedes the head; absent tail writes leave its value.
private theorem patch_observe (ps : List Patch) (w : ℕ → ℕ) (j : ℕ) :
    (j ∉ ps.map Prod.fst ∧ patchWeights w ps j = w j) ∨
      ∃ z ∈ ps, z.1=j ∧ patchWeights w ps j=z.2 := by
  induction ps generalizing w with
  | nil => exact .inl ⟨by simp,rfl⟩
  | cons z ps ih =>
    change (j ∉ (z::ps).map Prod.fst ∧ patchWeights (Function.update w z.1 z.2) ps j = w j) ∨
      ∃ p ∈ z::ps, p.1=j ∧ patchWeights (Function.update w z.1 z.2) ps j=p.2
    rcases ih (Function.update w z.1 z.2) with ⟨hn,he⟩ | ⟨p,hp,hj,he⟩
    · by_cases h : z.1=j
      · exact .inr ⟨z,by simp,h,by rw [he,h,Function.update_self]⟩
      · exact .inl ⟨by simp [Ne.symm h,hn],by rw [he,Function.update_of_ne (Ne.symm h)]⟩
    · exact .inr ⟨p,List.mem_cons_of_mem _ hp,hj,he⟩

-- Sketch: Each point replacement preserves the original allocation.
private theorem patch_length (ps : List Patch) (h N : ℕ) (t : List ℕ) :
    (batch (ps,h,N,t)).length=t.length := by
  induction ps generalizing t with
  | nil => rfl
  | cons z ps ih =>
    change (batch (ps,h,N,replace (h,N,t,z.1,z.2))).length=t.length
    rw [ih,replace_length]

-- Sketch: The literal embeddings exhaust the represented leaf families.
private theorem leaf_cases {p q : ℕ} (l : Fin (p+q+p)) :
    (∃ j : Fin p,l=Cache.priceLeaf (q:=q) j) ∨
      (∃ i : Fin q,l=Cache.blockLeaf (p:=p) i) ∨
      (∃ j : Fin p,l=Cache.colLeaf (q:=q) j) := by
  refine Fin.addCases (motive := fun l => (∃ j : Fin p,l=Cache.priceLeaf (q:=q) j) ∨
      (∃ i : Fin q,l=Cache.blockLeaf (p:=p) i) ∨
      (∃ j : Fin p,l=Cache.colLeaf (q:=q) j)) ?_ ?_ l
  · intro k
    refine Fin.addCases (motive := fun k : Fin (p+q) =>
      (∃ j : Fin p,Fin.castAdd p k=Cache.priceLeaf (q:=q) j) ∨
      (∃ i : Fin q,Fin.castAdd p k=Cache.blockLeaf (p:=p) i) ∨
      (∃ j : Fin p,Fin.castAdd p k=Cache.colLeaf (q:=q) j)) ?_ ?_ k
    · intro j; exact .inl ⟨j,rfl⟩
    · intro i; exact .inr (.inl ⟨i,rfl⟩)
  · intro j; exact .inr (.inr ⟨j,rfl⟩)

-- Sketch: batch_valid preserves the full tree from the ordered replacements.
-- Every represented key receives a value scaled to its new leaf weight;
-- untouched keys retain their original represented value. No padded leaf is
-- changed, and replace_length inductively preserves the heap's length.
theorem batch_rep {S : SaddleSystem} {σ : ℝ} {w : Fin (S.p+S.q+S.p) → ℕ}
    {r r' : Fin S.N → ℝ} {v v' : Fin S.p → ℝ} {t : TopTree}
    (ht : TopTreeRep S σ w r v t) (ps : List Patch)
    (hkey : ∀ z ∈ ps, z.1 < S.p+S.q+S.p)
    (hvalue : ∀ z ∈ ps, ∀ l : Fin (S.p+S.q+S.p), z.1=l.val →
      (z.2:ℝ)/σ = S.leafWeight r' v' l)
    (hunchanged : ∀ l : Fin (S.p+S.q+S.p), l.val ∉ ps.map Prod.fst →
      S.leafWeight r' v' l = S.leafWeight r v l) :
    TopTreeRep S σ (patchedMasses w ps) r' v' (patchTop t ps) := by
  have hpad : padded (patchedMasses w ps)=patchWeights (padded w) ps := by
    funext j
    by_cases hj : j<S.p+S.q+S.p
    · simp only [padded,dif_pos hj,patchedMasses]
    · rw [padded,dif_neg hj]
      rcases patch_observe ps (padded w) j with ⟨_,he⟩ | ⟨z,hz,he,_⟩
      · rw [he,padded,dif_neg hj]
      · exact (hj (he ▸ hkey z hz)).elim
  refine ⟨ht.scale_pos,ht.power,ht.fit,?_,?_,?_⟩
  · change 2*t.2.1≤(batch (ps,t.1,t.2.1,t.2.2)).length
    rw [patch_length]
    exact ht.size
  · intro l
    unfold patchedMasses
    rcases patch_observe ps (padded w) l.val with ⟨hn,he⟩ | ⟨z,hz,hz',he⟩
    · rw [he,padded,dif_pos l.isLt,hunchanged l hn]
      exact ht.scaled l
    · rw [he]
      exact hvalue z hz l hz'
  · change Valid (batch (ps,t.1,t.2.1,t.2.2)) (padded (patchedMasses w ps)) t.1 1 0
    rw [hpad]
    exact batch_valid _ _ ht.power ht.size ht.valid (fun z hz => (hkey z hz).trans_le ht.fit)

-- Sketch: applyPrice_heap identifies the actual finite state's heap with
-- the two writes. The stored new price affects only its price and column
-- leaves; every block leaf is independent of v. Preserve the arbitrary
-- original block partition, with no singleton-block assumption.
theorem price_apply_rep {S : SaddleSystem} {σ : ℝ} {w : Fin (S.p+S.q+S.p) → ℕ}
    {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} {h N : ℕ} {st : Mutable}
    (ht : TopTreeRep S σ w r v (tree (S.p,S.q,h,N) st))
    (j : Fin S.p) (vnew : ℝ) (out : Engine.FixedGrid.Updates.ColumnUpdate)
    (hj : out.1=j.val)
    (hp : (out.2.2.2.1:ℝ)/σ = S.priceRate r (Function.update v j vnew) j)
    (hc : (out.2.2.2.2:ℝ)/σ = 200*S.aCoef (Function.update v j vnew) j*S.colTotal j) :
    TopTreeRep S σ (patchedMasses w (priceLeaves (S.p,S.q,h,N) out))
      r (Function.update v j vnew) (tree (S.p,S.q,h,N) (applyPrice (S.p,S.q,h,N) st out)) := by
  let a : Shape := (S.p,S.q,h,N)
  have he : tree a (applyPrice a st out)=patchTop (tree a st) (priceLeaves a out) := by
    unfold tree patchTop
    rw [applyPrice_heap]
  change TopTreeRep S σ (patchedMasses w (priceLeaves a out)) r (Function.update v j vnew)
    (tree a (applyPrice a st out))
  rw [he]
  apply batch_rep ht
  · intro z hz
    change z ∈ [(out.1,out.2.2.2.1),(S.p+S.q+out.1,out.2.2.2.2)] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> simp [hj] <;> omega
  · intro z hz l hval
    change z ∈ [(out.1,out.2.2.2.1),(S.p+S.q+out.1,out.2.2.2.2)] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · have hl : l=Cache.priceLeaf j := Fin.ext (by simpa [Cache.priceLeaf,hj] using hval.symm)
      rw [hl,Cache.leaf_price]
      exact hp
    · have hl : l=Cache.colLeaf j := Fin.ext (by simpa [Cache.colLeaf,hj] using hval.symm)
      rw [hl,Cache.leaf_col]
      exact hc
  · intro l hn
    have hnot : l.val≠j.val ∧ l.val≠S.p+S.q+j.val := by
      change l.val ∉ [(out.1,out.2.2.2.1),(S.p+S.q+out.1,out.2.2.2.2)].map Prod.fst at hn
      simpa [hj] using hn
    rcases leaf_cases l with ⟨k,rfl⟩|⟨i,rfl⟩|⟨k,rfl⟩
    · have hk : k≠j := fun h => hnot.1 (by rw [h]; rfl)
      rw [Cache.leaf_price,Cache.leaf_price]
      unfold priceRate aCoef
      rw [Function.update_of_ne hk]
    · rw [Cache.leaf_block,Cache.leaf_block]
    · have hk : k≠j := fun h => hnot.2 (by rw [h]; rfl)
      rw [Cache.leaf_col,Cache.leaf_col]
      unfold aCoef
      rw [Function.update_of_ne hk]

-- Sketch: This is the heap-only facet of an arbitrary selected vector block
-- update. The emitted block and column records are exactly the keys of the
-- existing blockLeaves batch. Cache.bCoef_update, colB_update, MT_update
-- and delta_zero show that leaves for unvisited blocks and columns are
-- unchanged. Emitted columns may have zero rounded mass. Apply batch_rep.
-- The client may use this with the actual NaturalMassTree.batchPlan, or use
-- it to certify a shared heap updated by one block-leaf write followed by
-- the original fixed-grid columnWritesPlan. Do not call applyBlock for an
-- arbitrary block's primal scatter since its blockStart changes one coordinate.
theorem block_heap_rep_written {S : SaddleSystem} {σ : ℝ} {w : Fin (S.p+S.q+S.p) → ℕ}
    {r r' : Fin S.N → ℝ} {v v' : Fin S.p → ℝ} {t : TopTree}
    (ht : TopTreeRep S σ w r v t) (i : Fin S.q) (out : Engine.FixedGrid.Updates.BlockOutput)
    (hoff : ∀ c, S.blk c ≠ i → r' c = r c)
    (hv : ∀ j, (∀ u ∈ out.1, u.1 ≠ j.val) → v' j = v j)
    (hcover : ∀ j, S.mBlock i j ≠ 0 → ∃ u ∈ out.1, u.1=j.val)
    (hkey : ∀ u ∈ out.1, u.1 < S.p)
    (hb : (out.2:ℝ)/σ = 200*(S.bCoef r' i + ∑ c with S.blk c=i, |S.F 0 c|))
    (hcol : ∀ u ∈ out.1, ∀ j : Fin S.p, u.1=j.val →
      (u.2.2.2.1:ℝ)/σ = S.priceRate r' v' j ∧
      (u.2.2.2.2:ℝ)/σ = 200*S.aCoef v' j*S.colTotal j) :
    let ps := blockLeaves (S.p,S.q,t.1,t.2.1) i.val out
    TopTreeRep S σ (patchedMasses w ps) r' v' (patchTop t ps) := by
  intro ps
  have hpatch : ps = (S.p+i.val,out.2)::out.1.flatMap (priceLeaves (S.p,S.q,t.1,t.2.1)) := rfl
  have hcolkeys (j : Fin S.p) (hm : ∃ u ∈ out.1, u.1=j.val) :
      j.val ∈ ps.map Prod.fst ∧ S.p+S.q+j.val ∈ ps.map Prod.fst := by
    obtain ⟨u,hu,hj⟩ := hm
    constructor
    · apply List.mem_map.mpr
      refine ⟨(u.1,u.2.2.2.1),?_,hj⟩
      rw [hpatch]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u,hu,by simp [priceLeaves]⟩)
    · apply List.mem_map.mpr
      refine ⟨(S.p+S.q+u.1,u.2.2.2.2),?_,by simp [hj]⟩
      rw [hpatch]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u,hu,by simp [priceLeaves]⟩)
  apply batch_rep ht
  · intro z hz
    rw [hpatch] at hz
    rcases List.mem_cons.mp hz with rfl|hz
    · change S.p+i.val<S.p+S.q+S.p
      omega
    · obtain ⟨u,hu,hzu⟩ := List.mem_flatMap.mp hz
      have hp := hkey u hu
      simp only [priceLeaves,List.mem_cons,List.not_mem_nil,or_false] at hzu
      rcases hzu with rfl|rfl <;> simp <;> omega
  · intro z hz l hl
    rw [hpatch] at hz
    rcases List.mem_cons.mp hz with rfl|hz
    · have he : l=Cache.blockLeaf i := Fin.ext (by simpa [Cache.blockLeaf] using hl.symm)
      rw [he,Cache.leaf_block]
      exact hb
    · obtain ⟨u,hu,hzu⟩ := List.mem_flatMap.mp hz
      let j : Fin S.p := ⟨u.1,hkey u hu⟩
      have he := hcol u hu j rfl
      simp only [priceLeaves,List.mem_cons,List.not_mem_nil,or_false] at hzu
      rcases hzu with rfl|rfl
      · have hl' : l=Cache.priceLeaf j := Fin.ext (by simpa [Cache.priceLeaf,j] using hl.symm)
        rw [hl',Cache.leaf_price]
        exact he.1
      · have hl' : l=Cache.colLeaf j := Fin.ext (by simpa [Cache.colLeaf,j] using hl.symm)
        rw [hl',Cache.leaf_col]
        exact he.2
  · intro l hn
    rcases leaf_cases l with ⟨j,rfl⟩|⟨k,rfl⟩|⟨j,rfl⟩
    · have hunwritten : ∀ u ∈ out.1, u.1≠j.val := by
        intro u hu hj
        exact hn (by simpa [Cache.priceLeaf] using (hcolkeys j ⟨u,hu,hj⟩).1)
      have hm : S.mBlock i j=0 := by
        by_contra h
        obtain ⟨u,hu,hj⟩ := hcover j h
        exact hunwritten u hu hj
      rw [Cache.leaf_price,Cache.leaf_price]
      unfold priceRate aCoef
      rw [hv j hunwritten]
      change 200*(1+|v j|+|S.g j|+Cache.colB S r' j)=200*(1+|v j|+|S.g j|+Cache.colB S r j)
      rw [Cache.colB_update S hoff j,hm,zero_mul,add_zero]
    · have hk : k≠i := by
        intro he
        subst k
        apply hn
        rw [hpatch]
        exact List.mem_map.mpr ⟨(S.p+i.val,out.2),by simp,rfl⟩
      rw [Cache.leaf_block,Cache.leaf_block,Cache.bCoef_update S hoff k,if_neg hk,add_zero]
    · have hunwritten : ∀ u ∈ out.1, u.1≠j.val := by
        intro u hu hj
        exact hn (by simpa [Cache.colLeaf] using (hcolkeys j ⟨u,hu,hj⟩).2)
      rw [Cache.leaf_col,Cache.leaf_col]
      unfold aCoef
      rw [hv j hunwritten]

-- Sketch: The original zero-mass premise suffices because every
-- nonzero-mass column occurs in the emitted writes. The generalized
-- law also permits writes of columns whose rounded mass is zero.
theorem block_heap_rep {S : SaddleSystem} {σ : ℝ} {w : Fin (S.p+S.q+S.p) → ℕ}
    {r r' : Fin S.N → ℝ} {v v' : Fin S.p → ℝ} {t : TopTree}
    (ht : TopTreeRep S σ w r v t) (i : Fin S.q) (out : Engine.FixedGrid.Updates.BlockOutput)
    (hoff : ∀ c, S.blk c ≠ i → r' c = r c)
    (hv : ∀ j, S.mBlock i j = 0 → v' j = v j)
    (hcover : ∀ j, S.mBlock i j ≠ 0 → ∃ u ∈ out.1, u.1=j.val)
    (hkey : ∀ u ∈ out.1, u.1 < S.p)
    (hb : (out.2:ℝ)/σ = 200*(S.bCoef r' i + ∑ c with S.blk c=i, |S.F 0 c|))
    (hcol : ∀ u ∈ out.1, ∀ j : Fin S.p, u.1=j.val →
      (u.2.2.2.1:ℝ)/σ = S.priceRate r' v' j ∧
      (u.2.2.2.2:ℝ)/σ = 200*S.aCoef v' j*S.colTotal j) :
    let ps := blockLeaves (S.p,S.q,t.1,t.2.1) i.val out
    TopTreeRep S σ (patchedMasses w ps) r' v' (patchTop t ps) := by
  apply block_heap_rep_written ht i out hoff _ hcover hkey hb hcol
  intro j hn
  apply hv j
  by_contra hm
  obtain ⟨u,hu,hj⟩ := hcover j hm
  exact hn u hu hj

end BlockFlow.Ipm.Nonlinear.Words.Sampler
