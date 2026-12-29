import Engine.FixedGridResidualCheck
import BlockFlow.Impl.Finite.StorageRep
import BlockFlow.Impl.Finite.ResidualError

/-!
# Sparse residual readout

The final finite checker reads the exact maintained price dots and
accumulates the primal dots in the original sparse row order. Entries
outside those rows vanish under static truncation, so the resulting
squared-grid values are the complete mathematical dot products.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData BlockFlow.Ipm.Driver Finset
open Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Residual

variable {S : SaddleSystem}

theorem priceArgs_eq {a : ScalarData S} {d : SysData ℝ S.N S.p S.q}
    {s : Static} {n : Nat} (hs : StaticRep a d n s)
    {t : Storage.Dynamic} {st : FiniteState S} (ht : DynamicRep n t st)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (ctrl : CheckControls) (j : Fin S.p) :
    priceArgs (s,parameters a R k g n U ss Bmin Bmax,t,ctrl) j.val =
      (n,truncateReal n S.mu,truncateReal n (S.g j),st.2 j,
        fullDot n (fun c => S.M c j) st.1,ctrl.2.2) := by
  unfold priceArgs parameters
  dsimp only
  rw [hs.column j,ht.column j]
  rfl

private theorem fold_dot_raw (x : RowInput) (is : List Nat) (p : Parts) :
    raw (is.foldl (dotStep x) p) = raw p+(is.map fun i => raw (dotTerm x i)).sum := by
  induction is generalizing p with
  | nil => simp
  | cons i rest ih =>
    rw [List.foldl_cons,ih]
    unfold dotStep
    rw [raw_add]
    simp [add_assoc]

private theorem support_sum {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    (c : Fin S.N) (f : Fin S.p → ℝ) (hzero : ∀ j, S.M c j = 0 → f j = 0) :
    (∑ l, f (d.rowCol c l)) = ∑ j, f j := by
  have hs : univ.image (d.rowCol c) = univ.filter (fun j => S.M c j≠0) := by
    ext j
    simp only [mem_image,mem_filter,mem_univ,true_and]
    exact (hd.2.2.2.1 c j).symm
  calc
    _ = ∑ j ∈ univ.image (d.rowCol c), f j :=
      (sum_image (fun l _ l' _ he => hd.2.2.1 c he)).symm
    _ = _ := by
      rw [hs,sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases h : S.M c j=0
      · simp [h,hzero j h]
      · simp [h]

/-- Sparse indexed row reduction equals the complete finite dot
numerator in signed interpretation. -/
theorem rowDot_raw_eq {a : ScalarData S} {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {s : Static} {n : Nat} (hs : StaticRep a d n s)
    {t : Storage.Dynamic} {st : FiniteState S} (ht : DynamicRep n t st)
    (p : Params) (ctrl : CheckControls) (i : Fin S.q) :
    raw (rowDot (rowArgs (primalFrame (s,p,t,ctrl) i.val))) =
      raw (fullDot n (S.M (d.coord i)) st.2) := by
  let c := d.coord i
  let x := rowArgs (primalFrame (s,p,t,ctrl) i.val)
  let f (j : Fin S.p) := raw (truncateReal n (S.M c j))*raw (st.2 j)
  have hcount : x.2.2.2=d.rowLen c := hs.rowCount i
  have hentry (l : Fin (d.rowLen c)) : raw (dotTerm x l.val)=f (d.rowCol c l) := by
    unfold x dotTerm rowArgs primalFrame
    dsimp only
    rw [hs.entry i l]
    dsimp only
    rw [ht.column (d.rowCol c l),raw_rawMul]
  have hlist : (List.range (d.rowLen c)).map (fun i => raw (dotTerm x i)) =
      List.ofFn (fun l : Fin (d.rowLen c) => f (d.rowCol c l)) := by
    rw [List.ofFn_eq_map]
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      have hh : j<d.rowLen c := by simpa using hj
      simpa only [List.getElem_map,List.getElem_range,List.getElem_finRange,Fin.cast_mk] using
        hentry ⟨j,hh⟩
  change raw (rowDot x)=_
  rw [rowDot,fold_dot_raw,hcount,hlist,List.sum_ofFn]
  rw [show raw (0,0)=0 by simp [raw],zero_add]
  rw [support_sum hd c f (by intro j hj; simp [f,hj,truncateReal,raw])]
  unfold fullDot
  rw [Dot.totals_raw,List.map_ofFn,List.sum_ofFn]
  rfl

theorem rowDot_value_eq {a : ScalarData S} {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {s : Static} {n : Nat} (hs : StaticRep a d n s)
    {t : Storage.Dynamic} {st : FiniteState S} (ht : DynamicRep n t st)
    (p : Params) (ctrl : CheckControls) (i : Fin S.q) :
    squaredValue n (rowDot (rowArgs (primalFrame (s,p,t,ctrl) i.val))) =
      squaredValue n (fullDot n (S.M (d.coord i)) st.2) := by
  unfold squaredValue value
  rw [rowDot_raw_eq hd hs ht]

/-- The other fields of the primal call are primitive truncated data
and the actual retained primal coordinate. -/
theorem primalAt_eq {a : ScalarData S} {d : SysData ℝ S.N S.p S.q}
    {s : Static} {n : Nat} (hs : StaticRep a d n s)
    {t : Storage.Dynamic} {st : FiniteState S} (ht : DynamicRep n t st)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (ctrl : CheckControls) (i : Fin S.q) :
    let p := parameters a R k g n U ss Bmin Bmax
    let dot := rowDot (rowArgs (primalFrame (s,p,t,ctrl) i.val))
    primalAt (s,p,t,ctrl) i.val =
      (n,truncateReal n S.mu,truncateReal n a.h,truncateReal n (S.F 0 (d.coord i)),
        truncateReal n (a.B (d.coord i)),st.1 (d.coord i),dot,ctrl.2.1,ctrl.2.2) := by
  intro p dot
  change primalArgs (primalContext (primalFrame (s,p,t,ctrl) i.val)) dot=_
  unfold primalArgs primalContext primalFrame p parameters
  dsimp only
  rw [hs.header i]
  dsimp only
  rw [ht.primal (d.coord i)]

end BlockFlow.Impl.Finite
