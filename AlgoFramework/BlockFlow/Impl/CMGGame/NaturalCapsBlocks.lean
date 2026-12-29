import BlockFlow.Impl.CMGGame.NaturalCapsExact

/-! Four-block lookup correctness of the physical auxiliary
capacity fill. The local masks and every product-grid cell
are the exact source arm values on each original index. -/

namespace BlockFlow.Impl.CMGGame.NaturalCapsWords

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Gen CMGPrep.NaturalDegree

variable {n m : Nat} (G : Digraph n m)

-- Sketch: The physical source table is the Boolean mask
-- encoded as zero and one, so endpoint tests coincide.
theorem parent_eq (D : Nat) (c : Fin m → Nat) (P : Fin n → Nat) (on a b : Fin n → Bool)
    (w o : Fin n → Nat) (p : Params) (mode : Nat) (v : Fin n) :
    parent (source G D c P on a b w o p mode) v.val ↔ on v=true := by
  simp [parent,source,graph,CMGPrep.NaturalWeightsWords.member,CMGPrep.NaturalWeightsWords.source,CMGPrep.NaturalWeightsWords.parent,Coordinates.read,v.isLt]

-- Sketch: The exact scalar round formula splits into the
-- same four indexed blocks. Use the product-grid identities
-- on each branch; list output then follows in index order.
theorem round_exact (D : Nat) (c : Fin m → Nat) (P : Fin n → Nat) (on a b : Fin n → Bool)
    (w o : Fin n → Nat) (p : Params) (hD : 0 < D) (hφ : 0 < p.1.2) (hε : 0 < p.2.2) :
    let x := source G D c P on a b w o p 0
    ∃ caps, evalRat (roundCaps G (numValue D ∘ c) on a b (phi p) (eps p) (numValue D ∘ w))=some caps ∧
      (output x).2.map (numValue (output x).1)=List.ofFn caps := by
  let x := source G D c P on a b w o p 0
  let E := grid x
  let caps := assemble G (numValue D ∘ c) on 0
      ⟨fun v => if on v then (eps p*phi p/2)*numValue D (w v) else 0,
        fun v => if on v then (if a v && !b v then phi p*numValue D (w v) else 0)+eps p*phi p*numValue D (w v) else 0,
        fun v => if on v && b v then 12*phi p*numValue D (w v) else 0⟩
  have hsc := scale_exact D p hD hφ hε
  have hp (v : Fin n) : parent x v.val ↔ on v=true := parent_eq G D c P on a b w o p 0 v
  have hW (v : Fin n) : Coordinates.read (actual x) v.val=w v := by simp [x,source,actual,Coordinates.read,v.isLt]
  have hA (v : Fin n) : Coordinates.read (active x) v.val≠0 ↔ a v=true := by
    simp [x,source,active,Coordinates.read,v.isLt]
  have hB (v : Fin n) : Coordinates.read (side x) v.val≠0 ↔ b v=true := by
    simp [x,source,side,Coordinates.read,v.isLt]
  have hB' (v : Fin n) : Coordinates.read (side x) v.val=0 ↔ b v=false := by rw [← not_ne_iff, hB]; cases b v <;> simp
  have hadd (u v : Nat) : numValue E (u+v)=numValue E u+numValue E v := by simp [numValue,add_div]
  have hcell (i : Fin (m+(n+(n+n)))) : numValue E (cell x i.val)=caps i := by
    rcases IncidentPack.auxEdge_cases i with ⟨e,rfl⟩ | ⟨v,rfl⟩ | ⟨v,rfl⟩ | ⟨v,rfl⟩
    · have hc : cell x (x4e_oEdge n m e).val=oldArc x e.val := by
        unfold cell
        change (if e.val < m then _ else _) = _
        rw [if_pos e.isLt]
        rfl
      rw [hc]
      have hu : Coordinates.read (CMGPrep.NaturalWeightsWords.ends (graph x)) e.val=((G.tail e).val,(G.head e).val) := by
        simp [x,source,graph,CMGPrep.NaturalWeightsWords.source,CMGPrep.NaturalWeightsWords.ends,Coordinates.read,e.isLt]
      have hc' : Coordinates.read (CMGPrep.NaturalWeightsWords.cap (graph x)) e.val=c e := by
        simp [x,source,graph,CMGPrep.NaturalWeightsWords.source,CMGPrep.NaturalWeightsWords.cap,Coordinates.read,e.isLt]
      unfold oldArc caps
      rw [hu,hc']
      simp only [hp,assemble,x4e_oEdge,Fin.addCases_left]
      cases ht : on (G.tail e) <;> cases hh : on (G.head e) <;> simp only [ht,hh,Bool.false_eq_true,Bool.false_and,Bool.true_and,and_true,and_false,if_false,if_true,Function.comp_apply] <;> first | exact hsc.old _ | simp [numValue]
    · have hc : cell x (x4e_xEdge n m v).val=hub x v.val := by
        have hv := v.isLt
        change (if m+v.val < m then _ else if m+v.val < m+n then _ else _) = _
        rw [if_neg (by omega),if_pos (by omega)]
        change hub x (m+v.val-m)=hub x v.val
        congr 1; omega
      rw [hc]
      unfold hub caps
      simp only [hp,assemble,x4e_xEdge,Fin.addCases_right,Fin.addCases_left,hW]
      cases hv : on v
      · simp [hv,numValue]
      · simp only [hv,if_true]; exact hsc.hub _
    · have hc : cell x (x4e_sEdge n m v).val=sourceArm x v.val := by
        have hv := v.isLt
        change (if m+(n+v.val) < m then _ else if m+(n+v.val) < m+n then _ else if m+(n+v.val) < m+2*n then _ else _) = _
        rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
        change sourceArm x (m+(n+v.val)-m-n)=sourceArm x v.val
        congr 1; omega
      rw [hc]
      unfold sourceArm caps
      change numValue E (if parent x v.val then _ else 0) = _
      simp only [hp,hW,hA,hB',assemble,x4e_sEdge,Fin.addCases_right,Fin.addCases_left]
      have hm : mode x=0 := rfl
      rw [if_pos hm]
      have hl (u : Nat) : numValue E (lossScale x*u)=eps p*phi p*numValue D u := hsc.loss u
      have hsource (u : Nat) : numValue E (sourceScale x*u)=phi p*numValue D u := hsc.source u
      cases hv : on v <;> cases ha : a v <;> cases hb : b v <;>
        simp only [hv,ha,hb,Bool.false_eq_true,Bool.true_eq_false,Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,and_true,and_false,if_false,if_true,Nat.add_zero,zero_add,hadd,hl,hsource] <;> (first | (simp [numValue]; done) | ring)
    · have hc : cell x (x4e_tEdge n m v).val=sinkArm x v.val := by
        change (if m+(n+(n+v.val)) < m then _ else if m+(n+(n+v.val)) < m+n then _ else if m+(n+(n+v.val)) < m+2*n then _ else _) = _
        rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
        change sinkArm x (m+(n+(n+v.val))-m-2*n)=sinkArm x v.val
        congr 1; omega
      rw [hc]
      unfold sinkArm caps
      simp only [hp,hW,assemble,x4e_tEdge,Fin.addCases_right]
      have hm : mode x=0 := rfl
      simp only [hm,if_true,hB]
      cases hv : on v <;> cases hb : b v <;> simp only [hv,hb,Bool.false_eq_true,Bool.false_and,Bool.true_and,and_true,and_false,if_false,if_true] <;> first | exact hsc.sink _ | simp [numValue]
  refine ⟨caps,scalar_round G _ _ _ _ _ _ _,?_⟩
  change ((List.range (count x)).map (cell x)).map (numValue E)=List.ofFn caps
  apply List.ext_getElem
  · simp [count,x,source,NaturalCapsWords.n,NaturalCapsWords.m,CMGPrep.NaturalWeightsWords.source,CMGPrep.NaturalWeightsWords.n,CMGPrep.NaturalWeightsWords.m]; omega
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact hcell ⟨i,by simpa using hj⟩

end BlockFlow.Impl.CMGGame.NaturalCapsWords
