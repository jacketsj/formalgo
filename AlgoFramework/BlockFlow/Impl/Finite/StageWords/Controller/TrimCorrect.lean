import BlockFlow.Impl.Finite.StageWords.Controller.Trim

/-! The primitive singleton trim uses exactly the physical
point's three old primal arrays and the existing lower-trim
geometry. Returned raw words agree with the source load of
the three checked list lengths. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords
open Engine Engine.Library Engine.FixedGrid Engine.FixedGridTrim

-- Sketch: Split the finite enumeration at the two physical
-- offsets; the three original vectors appear in order.
theorem encodePoint_primal {n m J : ℕ} (p : PointData n m J) :
    (encodePoint p).1 = List.ofFn (fun e : Fin m => p.flow[e.val]) ++
      List.ofFn (fun e : Fin m => p.slack[e.val]) ++
      List.ofFn (fun e : Fin J => p.load[e.val]) := by
  change List.ofFn (Fin.append (fun e : Fin m => p.flow[e.val])
    (Fin.append (fun e : Fin m => p.slack[e.val]) (fun e : Fin J => p.load[e.val]))) = _
  simp [List.append_assoc]

namespace Trim

def sourceInput {n m : ℕ} (p : PointData n m m) (S nb : ℕ) : Input :=
  ((m,S,nb),encodePoint p)

private theorem read_ofFn {d : ℕ} (f : Fin d → ℕ) (i : Fin d) :
    Coordinates.read (List.ofFn f) i.val = f i := by simp [Coordinates.read,i.isLt]

-- Sketch: The actual load interval starts at 2m, which is
-- precisely the last source finite-index block.
theorem source_loadRows {n m : ℕ} (p : PointData n m m) (S nb : ℕ) :
    loadRows (sourceInput p S nb)=List.ofFn (fun j : Fin m => p.load[j.val]) := by
  apply List.ext_getElem
  · simp [loadRows,sourceInput,Trim.m]
  · intro i hi hj
    have h : i < m := by simpa only [List.length_ofFn] using hj
    let e : Fin m := ⟨i,h⟩
    simp only [loadRows,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    change Coordinates.read (List.ofFn (primalRead p)) (2*m+i) = _
    rw [show 2*m+i=(Fin.natAdd m (Fin.natAdd m e)).val by simp [e]; omega,read_ofFn]
    rw [primalRead,Fin.addCases_right,Fin.addCases_right]

-- Sketch: The first interval reads the old flow with the
-- actual common grid as its unit coefficient.
theorem source_flowRows {n m : ℕ} (p : PointData n m m) (S nb : ℕ) :
    flowRows (sourceInput p S nb)=List.ofFn (fun j : Fin m => (S,p.flow[j.val])) := by
  apply List.ext_getElem
  · simp [flowRows,sourceInput,Trim.m]
  · intro i hi hj
    have h : i < m := by simpa only [List.length_ofFn] using hj
    let e : Fin m := ⟨i,h⟩
    simp only [flowRows,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    change (S,Coordinates.read (List.ofFn (primalRead p)) (Fin.castAdd (m+m) e).val)=(S,p.flow[e.val])
    rw [read_ofFn,primalRead,Fin.addCases_left]

-- Sketch: The middle interval starts at the physical flow count.
theorem source_slacks {n m : ℕ} (p : PointData n m m) (S nb : ℕ) :
    slacks (sourceInput p S nb)=List.ofFn (fun j : Fin m => p.slack[j.val]) := by
  apply List.ext_getElem
  · simp [slacks,sourceInput,Trim.m]
  · intro i hi hj
    have h : i < m := by simpa only [List.length_ofFn] using hj
    let e : Fin m := ⟨i,h⟩
    simp only [slacks,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    change Coordinates.read (List.ofFn (primalRead p)) (m+i) = _
    rw [show m+i=(Fin.natAdd m (Fin.castAdd m e)).val by rfl,read_ofFn]
    rw [primalRead,Fin.addCases_right,Fin.addCases_left]

/-- Actual physical fill builds identical singleton trim input. -/
-- Sketch: Substitute the three interval reads and the identity
-- enumeration for singleton lengths and indices.
theorem source_lowerInput {n m : ℕ} (p : PointData n m m) (S nb : ℕ) :
    lowerInput (sourceInput p S nb)=(singletonTrimInput p S nb).value := by
  unfold lowerInput singletonTrimInput
  rw [source_loadRows,source_flowRows,source_slacks,Charged.thenDo_value,trimListsPlan_value]
  simp only [sourceInput,Trim.m,Charged.pay_value,sizes,ids]
  have hsize : (List.range m).map (fun _ => (1 : ℕ))=List.ofFn (fun _ : Fin m => 1) := by
    apply List.ext_getElem
    · simp
    · intros; simp
  have hid : List.range m=List.ofFn (fun e : Fin m => e.val) := by
    apply List.ext_getElem
    · simp
    · intros; simp
  rw [hsize,hid]

/-- The valid output guard joins the exact returned three lists
in their physical coordinate order. -/
-- Sketch: Compare every entry and split at the two declared
-- array boundaries. The guard guarantees all reads are in range.
theorem finishPrimal_append (z : Finish) (h : valid z) :
    finishPrimal z=z.1.2.1++z.1.2.2.1++z.1.2.2.2 := by
  rcases h with ⟨hf,hs,hz⟩
  apply List.ext_getElem
  · simp [finishPrimal,hf,hs,hz]; omega
  · intro i hi hj
    have hh : i < 3*z.2.1 := by simpa [finishPrimal] using hi
    simp only [finishPrimal,List.getElem_map,List.getElem_range,finishEntry]
    by_cases hi' : i < z.2.1
    · rw [if_pos hi',List.getElem_append_left,List.getElem_append_left]
      · simp [Coordinates.read,List.getElem?_eq_getElem (by omega : i < z.1.2.1.length)]
      all_goals simp [hf,hs]; omega
    · rw [if_neg hi']
      by_cases hi'' : i < 2*z.2.1
      · rw [if_pos hi'',List.getElem_append_left,List.getElem_append_right]
        · simp [hf,Coordinates.read,List.getElem?_eq_getElem (by omega : i-z.2.1 < z.1.2.2.1.length)]
        all_goals simp [hf,hs]; omega
      · rw [if_neg hi'',List.getElem_append_right]
        · simp [hf,hs,Coordinates.read,show i-(z.2.1+z.2.1)=i-2*z.2.1 by omega,
            List.getElem?_eq_getElem (by omega : i-2*z.2.1 < z.1.2.2.2.length)]
        · simp [hf,hs]; omega

/-- Exact numerical source projection for a successful or
length-rejected singleton trim. -/
def encodeReply {n m : ℕ} (p : PointData n m m) : Option (PointData n m m) → Output
  | none => (0,[],(encodePoint p).2)
  | some q => (1,encodePoint q)

-- Sketch: Discharge the three identical length guards. On
-- success the source freezes the same three returned arrays.
theorem finish_correct {n m : ℕ} (p : PointData n m m) (z : LowerComplete.Output) :
    finish (z,m,(encodePoint p).2)=encodeReply p (p.loadTrimPlan z).value := by
  by_cases h : valid (z,m,(encodePoint p).2)
  · rw [finish,if_pos h,finishPrimal_append _ h]
    rcases h with ⟨hf,hs,hz⟩
    rw [p.loadTrimPlan_value z hf hs hz]
    unfold encodeReply
    congr 2
    let q : PointData n m m :=
      ⟨⟨z.2.1.toArray,by simpa using hf⟩,⟨z.2.2.1.toArray,by simpa using hs⟩,
       ⟨z.2.2.2.toArray,by simpa using hz⟩,p.yBal,p.yCap,p.yLoad⟩
    change z.2.1++z.2.2.1++z.2.2.2 = (encodePoint q).1
    rw [encodePoint_primal]
    have hlist {as : List ℕ} (ha : as.length=m) :
        List.ofFn (fun i : Fin m => as[i.val]'(by simpa [ha] using i.isLt))=as := by
      apply List.ext_getElem
      · simpa using ha.symm
      · intros
        simp
    simp [q,hlist hf,hlist hs,hlist hz]
  · rw [finish,if_neg h]
    unfold PointData.loadTrimPlan
    simp only [Charged.thenDo_value,freezeListPlan_value,Charged.pay_value,List.size_toArray]
    by_cases hf : z.2.1.length=m
    · by_cases hs : z.2.2.1.length=m
      · have hz : z.2.2.2.length≠m := fun hz => h ⟨hf,hs,hz⟩
        simp [hf,hs,hz,encodeReply]
      · simp [hf,hs,encodeReply]
    · simp [hf,encodeReply]

/-- The complete raw singleton trim implements the source trim
on any stored source point and common scale. -/
-- Sketch: Apply the identical lower-trim input and the checked
-- source loading theorem.
theorem source_output {n m : ℕ} (p : PointData n m m) (S nb : ℕ) :
    output (sourceInput p S nb)=encodeReply p (singletonTrimPlan p S nb).value := by
  unfold output singletonTrimPlan
  rw [source_lowerInput]
  simp only [Charged.thenDo_value,Charged.pay_value,sourceInput,Trim.m]
  exact finish_correct _ _

end Trim
end BlockFlow.Impl.Finite.Outer.StageWords
