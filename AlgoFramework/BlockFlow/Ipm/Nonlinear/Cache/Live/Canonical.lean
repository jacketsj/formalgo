import BlockFlow.Ipm.Nonlinear.Cache.Tree
import BlockFlow.Ipm.Nonlinear.Cache.Data

/-! # Canonical mathematical cache representations

These records witness the exact cache contract at arbitrary primal
and price vectors. They are specifications used for response
correctness; the finite trial retains its own rounded storage. -/
namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Impl BlockFlow.Rbcd SaddleSystem Finset

/-- List every nonzero coefficient exactly once. -/
noncomputable def canonicalEntries {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι→ℝ) : Entries ℝ ι := by
  classical
  exact ((univ.filter (fun j=>f j≠0)).toList).map (fun j=>(j,f j))

-- Sketch: filtering the finite index set gives exactly its nonzero
-- keys, and mapping each key retains its corresponding coefficient.
theorem canonicalEntries_rep {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι→ℝ) :
    EntriesRep (canonicalEntries f) f := by
  classical
  have hk : (canonicalEntries f).map Prod.fst = (univ.filter (fun j=>f j≠0)).toList := by
    simp [canonicalEntries,List.map_map,Function.comp_def]
  refine ⟨?_,?_,?_⟩
  · rw [hk]
    exact Finset.nodup_toList _
  · intro j
    simp [hk]
  · intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    rfl

/-- The exact static saddle data in the canonical finite enumeration.
A physical solver can instead supply its sparse represented arrays. -/
noncomputable def Data.canonical (S : SaddleSystem) : Data ℝ S.N S.p S.q where
  members i := (univ.filter (fun c=>S.blk c=i)).toList
  rows c := canonicalEntries (S.M c)
  neighbors i := canonicalEntries (S.mBlock i)
  columns j := canonicalEntries (fun i=>S.mBlock i j)
  colTotal := S.colTotal
  g := S.g
  F0 i := ∑ c with S.blk c=i, |S.F 0 c|
  lo := S.lo
  mu := S.mu

-- Sketch: each coefficient list is the finite filtered graph of its
-- prescribed map. Other fields are literally the specified values.
theorem Data.canonical_rep (S : SaddleSystem) : (Data.canonical S).Rep S := by
  exact ⟨fun _=>Finset.nodup_toList _,fun _ _=>by simp [Data.canonical],
    fun _=>canonicalEntries_rep _,fun _=>canonicalEntries_rep _,fun _=>canonicalEntries_rep _,
    fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl,rfl⟩

/-- A proof-only full cache at any exact iterate. Build the sampler
tree from the exact leaf weights via its verified initializer. -/
noncomputable def State.canonical (S : SaddleSystem) (r : Fin S.N→ℝ) (v : Fin S.p→ℝ) :
    State ℝ S.N S.p S.q where
  r := r
  v := v
  b := S.bCoef r
  a := S.aCoef v
  MTr := S.MT r
  colB := Cache.colB S r
  P := S.priceRate r v
  norm := (∑ c, |r c|)+∑ j, |v j|
  scratch := 0
  tree := evalExact (loadLeavesM (S.leafWeight r v))

-- Sketch: all scalar fields are exact by construction, and the
-- verified leaf initializer supplies both weights and tree invariant.
theorem State.canonical_rep (S : SaddleSystem) (r : Fin S.N→ℝ) (v : Fin S.p→ℝ) :
    (State.canonical S r v).Rep S r v := by
  obtain ⟨hw,ht⟩ := loadLeavesM_spec (S.leafWeight r v)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hw,ht⟩

end BlockFlow.Ipm.Nonlinear.Cache
