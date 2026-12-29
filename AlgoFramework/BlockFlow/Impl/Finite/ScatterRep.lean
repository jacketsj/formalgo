import BlockFlow.Impl.Finite.StorageRep
import Engine.FixedGridScatterRep
import Engine.FiniteCoordinates

/-!
# Sparse finite transition on the retained state

The actual local arithmetic output changes just one primal coordinate
and the supported columns. It contains the new price and exact cache
for each of these columns. The scatter law transfers this output to the
retained dynamic representation, preserving the norm without scanning
any unchanged coordinate.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Ipm.Driver Engine.FixedGrid Engine.FixedGrid.Storage
open Engine.FixedGrid.Price

variable {S : SaddleSystem}

/-- The represented primal and price columns are the materialized
coordinate views. -/
theorem DynamicRep.primal_table {t : Storage.Dynamic} {n : Nat} {st : FiniteState S}
    (ht : DynamicRep n t st) : t.1 = List.ofFn st.1 := by
  apply Engine.Coordinates.ext ht.primals (List.length_ofFn)
  funext c
  rw [show Engine.Coordinates.vector S.N t.1 c = read t.1 c.val from rfl,
    ht.primal c]
  exact (congrFun (Engine.Coordinates.vector_materialize st.1) c).symm

theorem DynamicRep.column_table {t : Storage.Dynamic} {n : Nat} {st : FiniteState S}
    (ht : DynamicRep n t st) :
    t.2.1 = List.ofFn (fun j => (st.2 j,finiteColumnCache S n st.1 j)) := by
  apply Engine.Coordinates.ext ht.columns (List.length_ofFn)
  funext j
  rw [show Engine.Coordinates.vector S.p t.2.1 j = read t.2.1 j.val from rfl,
    ht.column j]
  exact (congrFun (Engine.Coordinates.vector_materialize
    (fun j => (st.2 j,finiteColumnCache S n st.1 j))) j).symm

/-- Dividing the retained integer norm by the common grid gives exactly
the original stopping norm, including noncanonical primal records. -/
theorem DynamicRep.norm_value {t : Storage.Dynamic} {n : Nat} {st : FiniteState S}
    (ht : DynamicRep n t st) :
    (t.2.2 : ℝ)/(n : ℝ) = (∑ c, |(decoded n st).1 c|) + ∑ j, |(decoded n st).2 j| := by
  have h := ht.norm
  unfold NormValid normSum at h
  rw [h,ht.primal_table,ht.column_table]
  simp only [List.map_ofFn,List.sum_ofFn,Nat.cast_add,Nat.cast_sum,add_div,
    Finset.sum_div,Function.comp_apply,absNumerator_value,decoded]

/-- A price-only arithmetic output replaces exactly one column.
The primal and every cache retain their correct values. -/
theorem priceScatter_rep (a : ScalarData S) {d : SysData ℝ S.N S.p S.q}
    {n : Nat} {s : Static} (hs : StaticRep a d n s)
    {t : Storage.Dynamic} {st : FiniteState S} (ht : DynamicRep n t st)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (j : Fin S.p) :
    let out := Updates.priceUpdate (priceInput (s,parameters a R k g n U ss Bmin Bmax,t,j.val))
    DynamicRep n (setColumn t out)
      (finiteStep a d R k g n U ss Bmin Bmax st (Fin.castAdd S.q j)) := by
  intro out
  have hinput := priceInput_eq hs ht R k g U ss Bmin Bmax j
  let y := cachedPredict (finitePredInput S R k n st.1 st.2 j)
  have hout : out.1=j.val ∧ out.2.1=y ∧ out.2.2.1=finiteColumnCache S n st.1 j := by
    unfold out
    rw [hinput]
    exact ⟨rfl,rfl,rfl⟩
  have hnext : finiteStep a d R k g n U ss Bmin Bmax st (Fin.castAdd S.q j) =
      (st.1,Function.update st.2 j y) := by
    unfold finiteStep
    rw [Fin.addCases_left]
  rw [hnext]
  refine ⟨?_,?_,?_,?_,setColumnState_norm _ ht.norm _ _⟩
  · simpa [setColumn] using ht.primals
  · simpa [setColumn] using ht.columns
  · intro c
    simpa [setColumn] using ht.primal c
  · intro l
    unfold setColumn
    rw [read_setColumnState _ _ _ _ (ht.columns.symm ▸ l.isLt),hout.1,hout.2.1,hout.2.2]
    dsimp only
    by_cases he : l=j
    · subst l
      simp
    · simp [show l.val≠j.val from fun e => he (Fin.ext e),Function.update_of_ne he,ht.column l]

/-- The represented block step updates the chosen coordinate and only
the supported price-column records, using the actual emitted values. -/
theorem blockScatter_rep (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {n : Nat} {s : Static} (hs : StaticRep a d n s)
    {t : Storage.Dynamic} {st : FiniteState S} (ht : DynamicRep n t st)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (i : Fin S.q) :
    let out := BlockTransition.transition (gather (s,parameters a R k g n U ss Bmin Bmax,t,i.val))
    let next := finiteStep a d R k g n U ss Bmin Bmax st (Fin.natAdd S.p i)
    DynamicRep n (scatterBlock ((blockAt s i.val).1,out,t)) next := by
  intro out next
  let c := d.coord i
  let cols := List.ofFn fun l : Fin (d.rowLen c) =>
    let j := d.rowCol c l
    Updates.columnUpdate j.val n (next.2 j) (truncateReal n (S.g j))
      (finiteColumnTotal S n j) (finiteColumnCache S n next.1 j)
  have hout : out.1 = next.1 c ∧ out.2.1 = cols := by
    unfold out
    rw [gather_eq hs ht R k g U ss Bmin Bmax i,finiteTransition_eq a hd]
    exact ⟨rfl,rfl⟩
  let y := BlockSolve.solve (finiteBlockCall a d R k g n U ss Bmin Bmax st.1 st.2 i)
  let rg := finiteBlockRate (finiteBlockCall a d R k g n U ss Bmin Bmax st.1 st.2 i)
  have hnext : next = (Function.update st.1 c y,finiteBlockPrice S d R k g n st.1 st.2 i y rg) := by
    unfold next finiteStep
    rw [Fin.addCases_right]
  have hy : next.1 c = y := by rw [hnext]; exact Function.update_self c y st.1
  have hc : (blockAt s i.val).1 = c.val := congrArg Prod.fst (hs.header i)
  let t' := setPrimal t c.val y
  have he : scatterBlock ((blockAt s i.val).1,out,t) = writeColumns (cols,t') := by
    simp [scatterBlock,hc,hout.1,hout.2,hy,t']
  rw [he]
  refine ⟨?_,?_,?_,?_,writeColumns_norm _ _ (setPrimal_norm _ ht.norm _ _)⟩
  · simp [t',ht.primals]
  · simp [writeColumns_length,t',ht.columns]
  · intro c'
    rw [writeColumns_primal]
    change read (setPrimal t c.val y).1 c'.val = next.1 c'
    rw [read_setPrimal _ _ _ _ (ht.primals.symm ▸ c'.isLt),hnext]
    by_cases h : c'=c
    · subst c'; simp
    · simp [show c'.val≠c.val from fun e => h (Fin.ext e),Function.update_of_ne h,ht.primal c']
  · let target (j : Nat) : ColumnState := if h : j<S.p then
      (next.2 ⟨j,h⟩,finiteColumnCache S n next.1 ⟨j,h⟩) else default
    have htarget (j : Fin S.p) : target j.val = (next.2 j,finiteColumnCache S n next.1 j) := by
      simp [target,j.isLt]
    have hwrite (u : Updates.ColumnUpdate) (hu : u ∈ cols) :
        (u.2.1,u.2.2.1)=target u.1 := by
      obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hu
      exact (htarget (d.rowCol c l)).symm
    intro j
    rw [read_writeColumns cols t' target hwrite j.val (by simp [t',ht.columns])]
    by_cases hm : j.val ∈ cols.map Prod.fst
    · rw [if_pos hm,htarget]
    · rw [if_neg hm]
      have hz : S.M c j=0 := by
        by_contra hn
        obtain ⟨l,hl⟩ := (hd.2.2.2.1 c j).mp hn
        apply hm
        apply List.mem_map.mpr
        refine ⟨Updates.columnUpdate (d.rowCol c l).val n (next.2 (d.rowCol c l))
          (truncateReal n (S.g (d.rowCol c l))) (finiteColumnTotal S n (d.rowCol c l))
          (finiteColumnCache S n next.1 (d.rowCol c l)),List.mem_ofFn.mpr ⟨l,rfl⟩,?_⟩
        exact congrArg Fin.val hl
      have hp : next.2 j=st.2 j := by rw [hnext]; simp [finiteBlockPrice,hz,c]
      have hcache : finiteColumnCache S n next.1 j = finiteColumnCache S n st.1 j := by
        rw [hnext]
        exact finiteColumnCache_offSupport S n st.1 c y j hz
      rw [hp,hcache]
      simpa [t'] using ht.column j

end BlockFlow.Impl.Finite
