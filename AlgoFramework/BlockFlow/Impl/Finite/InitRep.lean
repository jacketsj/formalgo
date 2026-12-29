import Engine.FixedGridInit
import BlockFlow.Impl.Finite.SelectedRep

/-!
# Initial finite state representation

The word initialization at zero uses the represented column sums to
obtain the exact cache. The generated top weights agree with the
rounded reference state and the generic heap loader establishes the
initial sampler invariant.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Ipm.Driver Engine.FixedGrid Engine.FixedGrid.Storage
open Engine.FixedGrid.Price Engine.NaturalMassTree BlockFlow.Gen.NaturalSampler

variable {S : SaddleSystem}

/-- All finite primal and price coordinates initially vanish. -/
def zeroState (S : SaddleSystem) : FiniteState S :=
  (fun _ => (0,0),fun _ => (0,0))

/-- Exact zero-column cache. The static sum includes the magnitudes
of all rounded coefficients, including entries that rounded to zero. -/
theorem zeroCache_eq (S : SaddleSystem) (n : Nat) (j : Fin S.p) :
    finiteColumnCache S n (zeroState S).1 j = ((0,0),n*finiteColumnTotal S n j) := by
  apply Prod.ext
  · have h := Dot.totals_raw n (finiteColumnRows S n (zeroState S).1 j)
    have hc := Dot.totals_canonical n (finiteColumnRows S n (zeroState S).1 j)
    change raw (finiteColumnCache S n (zeroState S).1 j).1 = _ at h
    have hz : raw (finiteColumnCache S n (zeroState S).1 j).1 = 0 := by
      rw [h]
      simp [finiteColumnRows,zeroState,List.map_ofFn,List.sum_ofFn,raw]
    let v := (finiteColumnCache S n (zeroState S).1 j).1
    change canonical v at hc
    change raw v=0 at hz
    change v=(0,0)
    rcases hc with he | he
    · have hv : v.2=0 := by
        unfold raw at hz
        rw [he] at hz
        norm_num at hz
        simpa using hz
      exact Prod.ext he hv
    · have hv : v.1=0 := by
        unfold raw at hz
        rw [he] at hz
        norm_num at hz
        simpa using hz
      exact Prod.ext hv he
  · unfold finiteColumnCache finiteColumnRows
    rw [Dot.totals_weight,List.map_ofFn,List.sum_ofFn]
    have hp (c : Fin S.N) :
        Dot.rowWeight n (truncateReal n (S.M c j),(0,0),(0,0)) =
          n*magnitude (truncateReal n (S.M c j)) := by
      unfold Dot.rowWeight
      rw [canonical_normalize _ (truncateReal_canonical _ _)]
      simp [Engine.FixedGrid.normalize,magnitude,Nat.mul_comm]
    change (∑ c, Dot.rowWeight n (truncateReal n (S.M c j),(0,0),(0,0))) = _
    simp_rw [hp]
    rw [← Finset.mul_sum]
    rfl

private theorem initial_column {a : ScalarData S} {d : SysData ℝ S.N S.p S.q}
    {s : Static} {n : Nat} (hs : StaticRep a d n s)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (h N : Nat) (j : Fin S.p) :
    initialColumn (s,parameters a R k g n U ss Bmin Bmax,shapeFor S h N,S.N) j.val =
      ((zeroState S).2 j,finiteColumnCache S n (zeroState S).1 j) := by
  change zeroColumn n (Storage.read s.2.2 j.val) = _
  rw [hs.column j,zeroCache_eq]
  rfl

/-- The dynamic arrays initialized by the finite source represent zero,
including the exact maintained norm. -/
theorem initialDynamic_rep {a : ScalarData S} {d : SysData ℝ S.N S.p S.q}
    {s : Static} {n : Nat} (hs : StaticRep a d n s)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (h N : Nat) :
    DynamicRep n (initialDynamic
      (s,parameters a R k g n U ss Bmin Bmax,shapeFor S h N,S.N)) (zeroState S) := by
  let x : InitInput := (s,parameters a R k g n U ss Bmin Bmax,shapeFor S h N,S.N)
  refine ⟨by simp [initialDynamic],by simp [initialDynamic,shapeFor],?_,?_,?_⟩
  · intro c
    change Storage.read (List.replicate S.N (0,0)) c.val = _
    simp [Storage.read,Engine.Coordinates.read,c.isLt,zeroState]
  · intro j
    change Storage.read ((List.range S.p).map (initialColumn x)) j.val = _
    have hj := initial_column hs R k g U ss Bmin Bmax h N j
    rw [show Storage.read ((List.range S.p).map (initialColumn x)) j.val =
      initialColumn x j.val from Engine.Coordinates.read_tabulate _ j.isLt]
    exact hj
  · unfold NormValid normSum initialDynamic
    simp [initialColumn,zeroColumn,absNumerator,magnitude,Engine.FixedGrid.normalize,shapeFor,
      List.map_map,Function.comp_def]

/-- Each generated top leaf is the original rounded system's leaf at
the zero state. -/
theorem initialLeaf_eq {a : ScalarData S} {d : SysData ℝ S.N S.p S.q}
    {s : Static} {n : Nat} (hs : StaticRep a d n s)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (h N : Nat)
    (l : Fin (S.p + S.q + S.p)) :
    initialLeaf (s,parameters a R k g n U ss Bmin Bmax,shapeFor S h N,S.N) l.val =
      finiteLeafWeights S d n (zeroState S).1 (zeroState S).2 l := by
  let x : InitInput := (s,parameters a R k g n U ss Bmin Bmax,shapeFor S h N,S.N)
  change initialLeaf x l.val = _
  refine Fin.addCases (motive := fun l => initialLeaf x l.val =
    finiteLeafWeights S d n (zeroState S).1 (zeroState S).2 l) ?_ ?_ l
  · intro i
    refine Fin.addCases (motive := fun i => initialLeaf x (Fin.castAdd S.p i).val =
      finiteLeafWeights S d n (zeroState S).1 (zeroState S).2 (Fin.castAdd S.p i)) ?_ ?_ i
    · intro j
      simp only [Fin.val_castAdd,finiteLeafWeights,Fin.addCases_left]
      unfold initialLeaf x
      dsimp only [shapeFor,parameters]
      rw [if_pos j.isLt]
      change rateRaw (n,(0,0),(Storage.read s.2.2 j.val).1,(0,0))
        (initialColumn x j.val).2 = _
      rw [hs.column j]
      have hc := initial_column hs R k g U ss Bmin Bmax h N j
      change initialColumn x j.val = _ at hc
      rw [hc]
      rfl
    · intro i
      simp only [Fin.val_castAdd,Fin.val_natAdd,finiteLeafWeights,
        Fin.addCases_left,Fin.addCases_right]
      unfold initialLeaf x
      dsimp only [shapeFor,parameters]
      rw [if_neg (by omega),if_pos (by omega),show S.p+i.val-S.p=i.val by omega,hs.header i]
      rfl
  · intro j
    simp only [Fin.val_natAdd,finiteLeafWeights,Fin.addCases_right]
    unfold initialLeaf x
    dsimp only [shapeFor,parameters]
    rw [if_neg (by omega),if_neg (by omega),show S.p+S.q+j.val-(S.p+S.q)=j.val by omega,hs.column j]
    rfl

/-- The actual initialized heap and dynamic arrays form the shared
finite state from which the trial starts. -/
theorem initialize_rep {a : ScalarData S} {d : SysData ℝ S.N S.p S.q}
    {s : Static} {n : Nat} (hs : StaticRep a d n s)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (h N : Nat)
    (hp : N=2^h) (hf : S.p+S.q+S.p≤N) :
    StateRep d n h N (initState
      (s,parameters a R k g n U ss Bmin Bmax,shapeFor S h N,S.N)) (zeroState S) := by
  let x : InitInput := (s,parameters a R k g n U ss Bmin Bmax,shapeFor S h N,S.N)
  have hl : (initialWeights x).length=S.p+S.q+S.p := by
    simp [initialWeights,leafCount,x,shapeFor]
  have hw := load_valid (h,N,initialWeights x) hp (hl.symm ▸ hf)
  have he : Engine.NaturalMassTree.read (initialWeights x) =
      padded (finiteLeafWeights S d n (zeroState S).1 (zeroState S).2) := by
    funext l
    by_cases hlt : l<S.p+S.q+S.p
    · unfold padded
      rw [dif_pos hlt]
      change Engine.Coordinates.read (Engine.Coordinates.tabulate (leafCount x) (initialLeaf x)) l = _
      rw [Engine.Coordinates.read_tabulate _ (by simpa [x,leafCount,shapeFor] using hlt)]
      exact initialLeaf_eq hs R k g U ss Bmin Bmax h N ⟨l,hlt⟩
    · unfold padded Engine.NaturalMassTree.read
      rw [dif_neg hlt,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
      rfl
  rw [he] at hw
  refine ⟨initialDynamic_rep hs R k g U ss Bmin Bmax h N,⟨hp,hf,?_,hw⟩⟩
  change 2*N≤(load (h,N,initialWeights x)).length
  rw [load_length]

end BlockFlow.Impl.Finite
