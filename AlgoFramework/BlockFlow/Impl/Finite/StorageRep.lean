import Engine.FixedGridScatter
import BlockFlow.Ipm.Driver.GridTransition

/-!
# Finite local arithmetic storage interface

Static data consist of the primitive truncated coefficients and scalar
parameters. Dynamic records carry the actual primal and price numerators
and the exact column caches. This interface is independent of the
construction of these arrays and of the sampler heap layout.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver
open Engine.FixedGrid Engine.FixedGrid.Storage

variable {S : SaddleSystem}

/-- The primitive static block and column arrays describe the original
sparse system at one common grid. Each block's row interval fits the
shared coefficient table. The interval order is the original row order. -/
structure StaticRep (a : ScalarData S) (d : SysData ℝ S.N S.p S.q) (n : Nat)
    (s : Static) : Prop where
  blocks : s.1.length = S.q
  columns : s.2.2.length = S.p
  header : ∀ i : Fin S.q, blockAt s i.val =
    ((d.coord i).val,(blockAt s i.val).2.1,d.rowLen (d.coord i),
      truncateReal n (S.F 0 (d.coord i)),truncateReal n (a.B (d.coord i)))
  fits : ∀ i : Fin S.q,
    (blockAt s i.val).2.1 + d.rowLen (d.coord i) ≤ s.2.1.length
  entry : ∀ (i : Fin S.q) (l : Fin (d.rowLen (d.coord i))),
    read s.2.1 ((blockAt s i.val).2.1+l.val) =
      ((d.rowCol (d.coord i) l).val,truncateReal n (S.M (d.coord i) (d.rowCol (d.coord i) l)))
  column : ∀ j : Fin S.p, read s.2.2 j.val =
    (truncateReal n (S.g j),finiteColumnTotal S n j)

/-- Public finite parameters for the existing selected-block arithmetic. -/
noncomputable def parameters (a : ScalarData S) (R : ℝ) (k g n : Nat)
    (U s Bmin Bmax : ℝ) : Params :=
  (n,truncateReal n S.mu,blockPriceCap R k,blockNumeratorCap R k g,truncateReal n a.h,
    scalarGridPower R k,ScalarData.upCap (cutoff U),
    ScalarData.downCap (cutoff U) U (rate U s) Bmin Bmax,scalarGridDepth R k)

/-- The mutable arrays describe the finite reference state, with cached
column totals and the exact integer stopping norm. -/
structure DynamicRep (n : Nat) (t : Storage.Dynamic) (st : FiniteState S) : Prop where
  primals : t.1.length = S.N
  columns : t.2.1.length = S.p
  primal : ∀ c : Fin S.N, read t.1 c.val = st.1 c
  column : ∀ j : Fin S.p, read t.2.1 j.val = (st.2 j,finiteColumnCache S n st.1 j)
  norm : NormValid t

/-- A represented static header has precisely its mathematical row length. -/
theorem StaticRep.rowCount {a : ScalarData S} {d : SysData ℝ S.N S.p S.q}
    {n : Nat} {s : Static} (hs : StaticRep a d n s) (i : Fin S.q) :
    rowCount s i.val = d.rowLen (d.coord i) := by
  have hh := congrArg (fun b : Block => b.2.2.1) (hs.header i)
  have hf := hs.fits i
  change (blockAt s i.val).2.2.1 = d.rowLen (d.coord i) at hh
  unfold Storage.rowCount
  rw [hh,min_eq_left]
  omega

/-- An addressed local row depends only on its primitive static record
and the one retained column state. -/
theorem StaticRep.gatherRow_eq {a : ScalarData S} {d : SysData ℝ S.N S.p S.q}
    {n : Nat} {s : Static} (hs : StaticRep a d n s)
    {t : Storage.Dynamic} {st : FiniteState S} (ht : DynamicRep n t st) (p : Params)
    (i : Fin S.q) (l : Fin (d.rowLen (d.coord i))) :
    gatherRow (s,p,t,i.val) l.val =
      let j := d.rowCol (d.coord i) l
      (j.val,truncateReal n (S.M (d.coord i) j),st.2 j,truncateReal n (S.g j),
        finiteColumnTotal S n j,finiteColumnCache S n st.1 j) := by
  unfold gatherRow rowAt observed
  dsimp only
  rw [hs.entry i l]
  dsimp only
  rw [hs.column (d.rowCol (d.coord i) l),ht.column (d.rowCol (d.coord i) l)]

/-- The concrete sparse gather agrees with the reference input at
every selected block. No fictional evaluated local coefficients
enter the memory representation. -/
theorem gather_eq {a : ScalarData S} {d : SysData ℝ S.N S.p S.q}
    {n : Nat} {s : Static} (hs : StaticRep a d n s)
    {t : Storage.Dynamic} {st : FiniteState S} (ht : DynamicRep n t st)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (i : Fin S.q) :
    gather (s,parameters a R k g n U ss Bmin Bmax,t,i.val) =
      finiteTransitionInput a d R k g n U ss Bmin Bmax st i := by
  apply Prod.ext
  · change (List.range (rowCount s i.val)).map
      (gatherRow (s,parameters a R k g n U ss Bmin Bmax,t,i.val)) = _
    unfold finiteTransitionInput finiteUpdateRows
    dsimp only
    rw [hs.rowCount i,List.ofFn_eq_map]
    apply List.ext_getElem
    · simp
    · intro l hl hl'
      have h : l < d.rowLen (d.coord i) := by simpa using hl
      simpa only [List.getElem_map,List.getElem_range,List.getElem_finRange,Fin.cast_mk] using
        hs.gatherRow_eq ht (parameters a R k g n U ss Bmin Bmax) i ⟨l,h⟩
  · unfold gather gatherControls controls finiteTransitionInput finiteBlockHeader parameters
    dsimp only
    rw [hs.header i]
    dsimp only
    rw [ht.primal (d.coord i)]

/-- The price-only predictor input uses one indexed column record and
the same public grid and cache. -/
theorem priceInput_eq {a : ScalarData S} {d : SysData ℝ S.N S.p S.q}
    {n : Nat} {s : Static} (hs : StaticRep a d n s)
    {t : Storage.Dynamic} {st : FiniteState S} (ht : DynamicRep n t st)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (j : Fin S.p) :
    priceInput (s,parameters a R k g n U ss Bmin Bmax,t,j.val) =
      (j.val,finitePredInput S R k n st.1 st.2 j,finiteColumnTotal S n j) := by
  unfold priceInput parameters finitePredInput
  dsimp only
  rw [hs.column j,ht.column j]

end BlockFlow.Impl.Finite
