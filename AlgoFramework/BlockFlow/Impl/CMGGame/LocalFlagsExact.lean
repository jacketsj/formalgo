import BlockFlow.Impl.CMGGame.LocalFlagsWords
import BlockFlow.Impl.CMGGame.RationalWeights
import BlockFlow.Impl.CMGPrep.NaturalWeightsExact

/-! Local masks, balance and source target cells are the
same structural observations as the exact rational game.
The common degree grid makes positivity and the balance
threshold transparent to unsigned integer operations. -/

namespace BlockFlow.Impl.CMGGame.LocalFlagsWords

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen CMGPrep.NaturalDegree

variable {n : Nat}

def boolWords (f : Fin n → Bool) : List Nat := List.ofFn (fun v => if f v then 1 else 0)
def source (d : Fin n → Nat) (on removed : Fin n → Bool) : Input := (n,List.ofFn d,boolWords on,boolWords removed)

theorem bool_read (f : Fin n → Bool) (v : Fin n) : Coordinates.read (boolWords f) v.val = if f v then 1 else 0 := by
  simp [boolWords,Coordinates.read,v.isLt]

theorem bit_read (f : Fin n → Bool) (v : Fin n) : Coordinates.read (boolWords f) v.val ≠ 0 ↔ f v=true := by
  rw [bool_read]; cases f v <;> simp

theorem zero_read (f : Fin n → Bool) (v : Fin n) : Coordinates.read (boolWords f) v.val = 0 ↔ f v=false := by
  rw [bool_read]; cases f v <;> simp

-- Sketch: The unsigned degree is positive precisely when
-- its positive-denominator rational interpretation is.
theorem active_eq (D : Nat) (hD : 0 < D) (d : Fin n → Nat) (on r : Fin n → Bool) (v : Fin n) :
    isActive (source d on r) v.val ↔ (on v && !r v && decide (0 < numValue D (d v)))=true := by
  change Coordinates.read (boolWords on) v.val≠0 ∧ Coordinates.read (boolWords r) v.val=0 ∧ 0<Coordinates.read (List.ofFn d) v.val ↔ _
  rw [bit_read,zero_read]
  have hD' : (0:ℚ)<D := by exact_mod_cast hD
  simp only [Coordinates.read,List.getElem?_ofFn,v.isLt,dif_pos,Option.getD_some,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,numValue]
  rw [div_pos_iff_of_pos_right hD']
  norm_cast
  exact and_assoc.symm

-- Sketch: The stable indexed compaction visits the same
-- increasing finite vertex enumeration and uses exactly
-- the source active predicate.
theorem active_lists (D : Nat) (hD : 0 < D) (d : Fin n → Nat) (on r : Fin n → Bool) :
    let test (v : Fin n) := on v && !r v && decide (0 < numValue D (d v))
    (active (source d on r)).2.1=boolWords test ∧
      (active (source d on r)).2.2=((List.finRange n).filter test).map Fin.val := by
  intro test
  refine ⟨?_,IndexFilter.selected_eq LocalFlagsWords.n flag _ test rfl (fun v => ?_)⟩
  · apply List.ext_getElem
    · simp [active,source,LocalFlagsWords.n,boolWords]
    · intro i hi hj
      let v : Fin n := ⟨i,by simpa [boolWords] using hj⟩
      have h := active_eq D hD d on r v
      simp only [active,List.getElem_map,List.getElem_range,boolWords,List.getElem_ofFn,bit]
      change (if isActive (source d on r) v.val then 1 else 0)=(if test v then 1 else 0)
      rw [if_congr h rfl rfl]
  · unfold flag
    by_cases hv : isActive (source d on r) v.val
    · rw [if_pos hv]
      exact ((active_eq D hD d on r v).mp hv).symm
    · rw [if_neg hv]
      have hf : test v=false := Bool.eq_false_iff.mpr (fun h => hv ((active_eq D hD d on r v).mpr h))
      rw [hf]; rfl

-- Sketch: The natural fold accumulates exactly the masked
-- degree list. Shared-grid division commutes with this sum.
theorem mass_exact (D : Nat) (d : Fin n → Nat) (on r : Fin n → Bool) :
    numValue D (mass (source d on r)) = (List.ofFn (fun v => if r v then numValue D (d v) else 0)).sum := by
  let x := source d on r
  let term (v : Fin n) := if r v then d v else 0
  have hterm (v : Fin n) (a : Nat) : massStep x a v.val=a+term v := by
    unfold massStep x
    rw [show removed (source d on r)=boolWords r from rfl,show weight (source d on r)=List.ofFn d from rfl, bool_read]
    simp [Coordinates.read,v.isLt,term]
  have hvals : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  have hfold (xs : List (Fin n)) (a : Nat) : xs.foldl (fun s v => massStep x s v.val) a=a+(xs.map term).sum := by
    induction xs generalizing a with
    | nil => simp
    | cons v xs ih => rw [List.foldl_cons,hterm,ih]; simp [add_assoc]
  change numValue D ((List.range n).foldl (massStep x) 0)=_
  rw [← hvals,List.foldl_map,hfold,zero_add,CMGPrep.NaturalWeightsWords.sum_value,List.map_map]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [term,Function.comp_apply,numValue]
    split <;> simp_all

-- Sketch: For positive round budget and denominator,
-- cross multiplication in the rational threshold test
-- gives exactly the unsigned mass comparison. At zero
-- rounds the totalized division is zero, hence true.
theorem balance_eq (D T total rm : Nat) (hD : 0 < D) :
    balanced T total rm ↔ numValue D total/(6*T:ℚ)≤numValue D rm := by
  unfold balanced numValue
  by_cases hT : T=0
  · simp [hT]; positivity
  · have hT' : (0:ℚ)<6*T := by positivity
    have hD' : (0:ℚ)<D := by exact_mod_cast hD
    rw [or_iff_right hT,div_le_iff₀ hT']
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hD']
    exact_mod_cast (show total ≤ 6*T*rm ↔ total ≤ rm*(6*T) by rw [Nat.mul_comm rm])

end BlockFlow.Impl.CMGGame.LocalFlagsWords
