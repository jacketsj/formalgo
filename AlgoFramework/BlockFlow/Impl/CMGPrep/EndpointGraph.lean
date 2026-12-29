import BlockFlow.Impl.CMGPrep.EndpointRecords
import BlockFlow.Impl.CMGPrep.RationalWeights

/-! # Graph degree and inflow representation

The edge list contains exactly one physical record per original
edge. Both degree endpoints add the selected capacity, and
signed inflow subtracts at the tail and adds at the head.
The semantic record fold executes the original represented
degree and inflow methods in the same edge order.
-/

namespace BlockFlow.Impl.CMGPrep.EndpointCells

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen

variable {n m : Nat} (G : Digraph n m)

def degreeRecord (c : Fin m → ℚ) (selected : Fin m → Bool) (e : Fin m) : Record :=
  ((G.tail e).val,(G.head e).val,1,1,
    if selected e && decide (G.tail e ≠ G.head e) then c e else 0)

def inflowRecord (c : Fin m → ℚ) (e : Fin m) : Record :=
  ((G.tail e).val,(G.head e).val,2,1,c e)

-- Sketch: Reading a valid vector index through its list view
-- selects the same entry.
theorem get_vector (a : Vector ℚ n) (i : Fin n) : get a.toList i.val = a[i.val] := by
  have hi : i.val < a.toList.length := by simpa using i.isLt
  simp [get,List.getElem?_eq_getElem hi]

-- Sketch: In-range list and vector replacements are the same
-- operation on the retained packed row sequence.
theorem update_vector (a : Vector ℚ n) (i : Fin n) (tag : Nat) (x : ℚ) :
    update a.toList i.val tag x = (a.set i.val (changeValue tag a[i.val] x)).toList := by
  rw [update,get_vector a i,Vector.toList_set]

-- Sketch: The zero-valued unselected edge performs two neutral
-- updates. The selected branch performs exactly the degree
-- method's two sequential endpoint additions.
theorem degreeStep_sim (c : Fin m → ℚ) (selected : Fin m → Bool)
    (a : Vector ℚ n) (e : Fin m) :
    ∃ b, evalRat (degreeStep G c selected a e) = some b ∧
      applyRecord a.toList (degreeRecord G c selected e) = b.toList := by
  classical
  by_cases h : (selected e && decide (G.tail e ≠ G.head e)) = true
  · let b := a.set (G.tail e).val (a[(G.tail e).val] + c e)
    let b' := b.set (G.head e).val (b[(G.head e).val] + c e)
    refine ⟨b',?_,?_⟩
    · rw [degreeStep,if_pos h]
      simp only [← bind_pure_comp,evalRat_bind,evalRat_ask,replyRat,Option.bind_some,evalRat_pure]
      rfl
    · unfold applyRecord firstUpdate secondUpdate degreeRecord
      simp only [h,if_true]
      rw [update_vector,update_vector]
      rfl
  · refine ⟨a,by rw [degreeStep,if_neg h]; rfl,?_⟩
    unfold applyRecord firstUpdate secondUpdate degreeRecord
    simp only [h,if_false]
    rw [update_vector]
    simp only [changeValue,show ¬ (1:Nat) = 2 by decide,if_false,add_zero,Vector.set_getElem_self]
    rw [update_vector]
    simp [changeValue]

-- Sketch: The negative tail update and positive head update
-- preserve the order of the original signed incidence method,
-- even when both endpoints name the same vertex.
theorem inflowStep_sim (c : Fin m → ℚ) (a : Vector ℚ n) (e : Fin m) :
    ∃ b, evalRat (inflowStep G c a e) = some b ∧
      applyRecord a.toList (inflowRecord G c e) = b.toList := by
  let b := a.set (G.tail e).val (a[(G.tail e).val] - c e)
  let b' := b.set (G.head e).val (b[(G.head e).val] + c e)
  refine ⟨b',?_,?_⟩
  · simp only [inflowStep,← bind_pure_comp,evalRat_bind,evalRat_ask,replyRat,Option.bind_some,evalRat_pure]
    rfl
  · unfold applyRecord firstUpdate secondUpdate inflowRecord
    rw [update_vector,update_vector]
    rfl

-- Sketch: Induction through the shared edge order preserves
-- the list view across each pair of endpoint writes.
private theorem fold_sim {step : Vector ℚ n → Fin m → Method (OpRet ℚ) (Vector ℚ n)}
    {record : Fin m → Record}
    (hs : ∀ a e, ∃ b, evalRat (step a e) = some b ∧
      applyRecord a.toList (record e) = b.toList)
    (a : Vector ℚ n) (es : List (Fin m)) :
    ∃ b, evalRat (es.foldlM step a) = some b ∧
      (es.map record).foldl applyRecord a.toList = b.toList := by
  induction es generalizing a with
  | nil => exact ⟨a,rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨b,hb,hb'⟩ := hs a e
    obtain ⟨out,hout,hout'⟩ := ih b
    refine ⟨out,?_,?_⟩
    · rw [List.foldlM_cons,evalRat_bind,hb]
      exact hout
    · simp only [List.map_cons,List.foldl_cons,hb']
      exact hout'

private theorem list_read (b : Vector ℚ n) :
    List.ofFn (Method.readVector b) = b.toList := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [Method.readVector]

-- Sketch: Initialize zero, apply the degree-step simulation
-- throughout the edge list, and return the original method's
-- output table in vertex order.
theorem degreeM_sim (c : Fin m → ℚ) (selected : Fin m → Bool) :
    ∃ out, evalRat (degreeM G c selected) = some out ∧
      ((List.finRange m).map (degreeRecord G c selected)).foldl applyRecord
        (List.replicate n 0) = List.ofFn out := by
  obtain ⟨b,hb,ht⟩ := fold_sim (degreeStep_sim G c selected)
    (Vector.replicate n 0) (List.finRange m)
  refine ⟨Method.readVector b,?_,?_⟩
  · simp only [degreeM,evalRat_bind,evalRat_ask,replyRat,Option.bind_some,hb,evalRat_pure]
  · simpa only [Vector.toList_replicate,list_read] using ht

-- Sketch: The signed incidence method follows the same fold
-- simulation with the tail subtraction tag.
theorem inflowM_sim (c : Fin m → ℚ) :
    ∃ out, evalRat (inflowM G c) = some out ∧
      ((List.finRange m).map (inflowRecord G c)).foldl applyRecord
        (List.replicate n 0) = List.ofFn out := by
  obtain ⟨b,hb,ht⟩ := fold_sim (inflowStep_sim G c)
    (Vector.replicate n 0) (List.finRange m)
  refine ⟨Method.readVector b,?_,?_⟩
  · simp only [inflowM,evalRat_bind,evalRat_ask,replyRat,Option.bind_some,hb,evalRat_pure]
  · simpa only [Vector.toList_replicate,list_read] using ht

end BlockFlow.Impl.CMGPrep.EndpointCells
