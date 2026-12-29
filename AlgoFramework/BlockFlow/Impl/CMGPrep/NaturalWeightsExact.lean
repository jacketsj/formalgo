import BlockFlow.Impl.CMGPrep.NaturalDegreeExact
import BlockFlow.Impl.CMGPrep.NaturalWeightsWords
import BlockFlow.Spec.EvalRatGather

/-! The actual, padded and total physical weight tables
agree with the original rational preparation. Degree
selection reads exactly the top and parent bits. Common
positive denominators allow padding and balance arithmetic
to be implemented on natural numerators. -/

namespace BlockFlow.Impl.CMGPrep.NaturalWeightsWords

open Engine BlockFlow.Spec BlockFlow.Gen NaturalDegree

variable {n m : Nat} (G : Digraph n m)

def source (D : Nat) (c : Fin m → Nat) (P : Fin n → Nat) (parent : Fin n → Bool) : Input :=
  (D,n,m,List.ofFn (fun e => ((G.tail e).val,(G.head e).val)),List.ofFn c,List.ofFn (fun v => if parent v then 1 else 0),List.ofFn P)

theorem selected_eq (D : Nat) (c : Fin m → Nat) (P : Fin n → Nat) (on : Fin n → Bool) (e : Fin m) :
    selected (source G D c P on) e.val = if selectedEdge G P on e then 1 else 0 := by
  have ht := (G.tail e).isLt
  have hh := (G.head e).isLt
  unfold selected selectedEdge
  simp only [source,ends,labels,parent,Coordinates.read,List.getElem?_ofFn,e.isLt,ht,hh,dif_pos,Option.getD_some]
  cases on (G.tail e) <;> cases on (G.head e) <;> simp

theorem mask_eq (D : Nat) (c : Fin m → Nat) (P : Fin n → Nat) (on : Fin n → Bool) :
    mask (source G D c P on) = List.ofFn (fun e => if selectedEdge G P on e then 1 else 0) := by
  apply List.ext_getElem
  · simp [mask,source,NaturalWeightsWords.m]
  · intro i hi hj
    simp [mask,selected_eq G D c P on ⟨i,by simpa using hj⟩]

-- Sketch: A decoded table identified with an indexed
-- function has the same in-range lookup as that function.
theorem read_eq {D n : Nat} {xs : List Nat} {f : Fin n → ℚ} (h : xs.map (numValue D)=List.ofFn f) (v : Fin n) :
    numValue D (Coordinates.read xs v.val)=f v := by
  rw [num_read,h]
  simp [EndpointCells.get,v.isLt]

-- Sketch: Summation of a common-grid list and summation
-- of its decoded entries commute with the shared division.
theorem sum_value (D : Nat) (xs : List Nat) : numValue D xs.sum=(xs.map (numValue D)).sum := by
  induction xs with
  | nil => simp [numValue]
  | cons a xs ih => simp [numValue,add_div,← ih]

theorem sum_eval {V : Type} (f : V → ℚ) (xs : List V) (a : ℚ) :
    evalRat (xs.foldlM (fun acc v => Method.ask (R := OpRet ℚ) (.add acc (f v))) a)=some (a+(xs.map f).sum) := by
  induction xs generalizing a with
  | nil => simp [List.foldlM_nil,evalRat_pure]
  | cons v xs ih =>
    rw [List.foldlM_cons,evalRat_bind]
    change (some (a+f v)).bind _ = _
    simp [ih,add_assoc]

-- Sketch: The mask is the same sparse edge predicate and
-- the degree pass already agrees exactly. The parent mask
-- zeros the same actual cells. Positive common denominator
-- translates the source comparison with one into max D.
-- Finally, the decoded total is the source addition fold.
theorem weights_exact (D : Nat) (hD : 0 < D) (c : Fin m → Nat) (P : Fin n → Nat) (on : Fin n → Bool) :
    let x := source G D c P on
    let w := (output x).2
    ∃ r, evalRat (weightsM G (numValue D ∘ c) P on) = some r ∧
      w.1.map (numValue D)=List.ofFn r.actual ∧ w.2.1.map (numValue D)=List.ofFn r.padded ∧ numValue D w.2.2=r.total := by
  let x := source G D c P on
  let z := frame x
  have he : degreeInput x (mask x)=NaturalDegree.source G c (selectedEdge G P on) := by
    unfold x; rw [mask_eq]; rfl
  obtain ⟨a,ha,hdeg⟩ := NaturalDegree.output_exact G D c (selectedEdge G P on)
  have hz : z.2.map (numValue D)=List.ofFn a := by unfold z frame; rw [he]; exact hdeg
  let actualR (v : Fin n) := if on v then a v else 0
  let paddedR (v : Fin n) := max 1 (actualR v)
  have ha' : (actual z).map (numValue D)=List.ofFn actualR := by
    apply List.ext_getElem
    · simp [actual,z,frame,x,source,NaturalWeightsWords.n]
    · intro i hi hj
      let v : Fin n := ⟨i,by simpa using hj⟩
      have hread := read_eq hz v
      have hmem : member z.1 i ↔ on v=true := by
        change Coordinates.read (parent x) i ≠ 0 ↔ _
        have hi' : i<n := v.isLt
        simp [x,source,parent,Coordinates.read,hi']
        cases on v <;> simp
      simp only [List.getElem_map,actual,List.getElem_range,List.getElem_ofFn,actualAt]
      change numValue D (if member z.1 i then Coordinates.read z.2 i else 0)=actualR v
      by_cases hv : on v=true
      · rw [if_pos (hmem.mpr hv),hread]; simp [actualR,hv]
      · rw [if_neg (fun h => hv (hmem.mp h))]; simp [numValue,actualR,hv]
  have hp : (padded (x,actual z)).map (numValue D)=List.ofFn paddedR := by
    apply List.ext_getElem
    · simp [padded,x,source,NaturalWeightsWords.n]
    · intro i hi hj
      let v : Fin n := ⟨i,by simpa using hj⟩
      have hr := read_eq ha' v
      have hmax (u : Nat) : numValue D (max D u)=max 1 (numValue D u) := by
        have hd : (0:ℚ)<D := by exact_mod_cast hD
        by_cases h : u≤D
        · have h' : (u:ℚ)≤D := by exact_mod_cast h
          have hh : numValue D u≤1 := by unfold numValue; rw [div_le_iff₀ hd,one_mul]; exact h'
          rw [max_eq_left h,max_eq_left hh]
          simp [numValue,hd.ne']
        · have h' : (D:ℚ)≤u := by exact_mod_cast (le_of_not_ge h)
          have hh : 1≤numValue D u := by unfold numValue; rw [le_div_iff₀ hd,one_mul]; exact h'
          rw [max_eq_right (le_of_not_ge h),max_eq_right hh]
      simp only [padded,List.getElem_map,List.getElem_range,paddedAt,List.getElem_ofFn]
      change numValue D (max D (Coordinates.read (actual z) i)) = _
      rw [hmax,hr]
  let r : CMGPrep.Weights ℚ n := ⟨actualR,paddedR,(List.ofFn actualR).sum⟩
  have hsum : evalRat ((List.finRange n).foldlM (fun acc v => Method.ask (R := OpRet ℚ) (.add acc (actualR v))) 0)=some r.total := by
    rw [sum_eval]
    congr 1
    rw [zero_add]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  have hpad : evalRat (Method.gather (fun v => pad 1 (actualR v)))=some paddedR := by
    apply evalRat_gather
    intro v
    by_cases h : actualR v≤1
    · simp [pad,evalRat_bind,evalRat_ask,replyRat,h,paddedR,max_eq_left h]
    · simp [pad,evalRat_bind,evalRat_ask,replyRat,h,paddedR,max_eq_right (le_of_not_ge h)]
  refine ⟨r,?_,ha',hp,by change numValue D (actual z).sum=r.total; rw [sum_value,ha']⟩
  unfold weightsM
  simp only [evalRat_bind,ha,Option.bind_some,evalRat_ask,replyRat]
  change evalRat (Method.gather (fun v => pad 1 (actualR v))) >>= _ = _
  rw [hpad]
  change (evalRat ((List.finRange n).foldlM (fun acc v => Method.ask (R := OpRet ℚ) (.add acc (actualR v))) 0)).bind _ = _
  rw [hsum]
  rfl

end BlockFlow.Impl.CMGPrep.NaturalWeightsWords
