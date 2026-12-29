import BlockFlow.Impl.Finite.StageWords.Controller.Incidence
import BlockFlow.Impl.Layout.IndexPlan

/-! Exact physical transpose of the original incidence table.
Each original edge contributes its two endpoint labels; the
generic sparse transpose removes duplicate labels even when
the two endpoints coincide. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Incidence
open Engine Engine.Library BlockFlow.Gen.BinaryRounding

private theorem pairEnds (xs : List (ℕ × ℕ)) (b : ℕ) :
    Segments.endsFrom b (xs.map (fun uv => [uv.1,uv.2])) =
      (List.range xs.length).map (fun i => b+2*(i+1)) := by
  induction xs generalizing b with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,Segments.endsFrom,List.length_cons,List.length_nil,Nat.zero_add]
    rw [ih]
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    congr 2 <;> funext i <;> simp [Function.comp_def] <;> omega

private theorem pairPayload (xs : List (ℕ × ℕ)) :
    (List.range (2*xs.length)).map (fun i => let e := Coordinates.read xs (i/2)
      if i%2=0 then e.1 else e.2)=(xs.map (fun uv => [uv.1,uv.2])).flatten := by
  let rs := xs.map (fun uv => [uv.1,uv.2])
  have hlen : rs.length=xs.length := by simp [rs]
  have hs : ∀ i (h : i < rs.length), rs[i].length=2 := by
    intro i hi
    simp [rs,List.getElem_map]
  have he := pairEnds xs 0
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range]
    change 2*xs.length=rs.flatten.length
    simp [rs,List.length_flatten,List.map_map,Function.comp_def,Nat.mul_comm]
  · intro i hi hj
    have hh : i < 2*xs.length := by simpa only [List.length_map,List.length_range] using hi
    have hk : i/2 < rs.length := by omega
    have hj' : i%2 < rs[i/2].length := by rw [hs]; omega
    have hstart : Segments.start (Segments.encode rs) (i/2)=2*(i/2) := by
      rw [Segments.start_encode (by omega)]
      simp [rs,List.map_take,List.length_flatten,List.map_map,Function.comp_def,
        List.length_take,min_eq_left (by omega : i/2≤xs.length)]
      omega
    have hg := Segments.get_encode (xs:=rs) hk (j:=i%2) hj'
    unfold Segments.get at hg
    rw [Segments.size_encode hk,if_pos hj',hstart] at hg
    have hi' : 2*(i/2)+i%2=i := by omega
    rw [hi'] at hg
    have hg' : rs.flatten[i]'(by simpa [rs] using hj)=rs[i/2][i%2] := by
      change ((rs.flatten[i]?).getD default)=_ at hg
      rw [List.getElem?_eq_getElem] at hg
      exact hg
    simp only [List.getElem_map,List.getElem_range]
    change (let e := Coordinates.read xs (i/2); if i%2=0 then e.1 else e.2)=rs.flatten[i]
    rw [hg']
    have hx : i/2<xs.length := by omega
    simp only [rs,List.getElem_map,Coordinates.read,List.getElem?_eq_getElem hx,Option.getD_some]
    by_cases hz : i%2=0
    · simp [hz]
    · have ho : i%2=1 := by omega
      simp [ho]

/-- The primitive endpoint table is the actual finite source
two-element family, in exactly original edge order. -/
-- Sketch: Its offsets advance by two and the interleaved
-- indexed payload emits the two endpoint values consecutively.
theorem transpose_source {n m : ℕ} (G : BlockFlow.Digraph n m) :
    transposeInput (NaturalIncidence.Endpoint.finiteInput G.tail G.head)=
      FamilyTranspose.finiteSource (List.ofFn (fun e : Fin m => [G.tail e,G.head e])) := by
  unfold transposeInput FamilyTranspose.finiteSource FamilyTranspose.source FamilyTranspose.finiteRows
    NaturalIncidence.Endpoint.finiteInput endRows payload
  simp only [List.length_map,List.length_ofFn,List.map_ofFn,List.map_cons,List.map_nil,Function.comp_def]
  have hf : (List.ofFn (fun i : Fin m => ((G.tail i).val,(G.head i).val))).map
      (fun uv => [uv.1,uv.2])=List.ofFn (fun i : Fin m => [(G.tail i).val,(G.head i).val]) := by
    simp [List.map_ofFn,Function.comp_def]
  have he := pairEnds (List.ofFn (fun i : Fin m => ((G.tail i).val,(G.head i).val))) 0
  have hp := pairPayload (List.ofFn (fun i : Fin m => ((G.tail i).val,(G.head i).val)))
  rw [hf] at he hp
  simp only [List.length_ofFn,Nat.zero_add] at he hp
  unfold Segments.encode
  rw [←he,hp]

/-- Complete sparse physical incidence transpose equals the
original actual layout row encoding, including all self-loops. -/
-- Sketch: The generic inverse-membership theorem chooses the
-- same increasing distinct finite edge indices as Buckets.transpose.
theorem output_source {n m : ℕ} (G : BlockFlow.Digraph n m) :
    output (NaturalIncidence.Endpoint.finiteInput G.tail G.head)=
      Segments.encode (List.ofFn (fun v : Fin n =>
        (Buckets.row (Buckets.transpose (fun e => [G.tail e,G.head e])) v).map Fin.val)) := by
  unfold output
  rw [transpose_source]
  let rs := List.ofFn (fun e : Fin m => [G.tail e,G.head e])
  rw [FamilyTranspose.finiteSource,FamilyTranspose.output_eq _ _ (FamilyTranspose.finite_valid rs)]
  unfold FamilyTranspose.inverseRows
  have hrows : FamilyTranspose.finiteRows rs=List.ofFn
      (fun e : Fin m => [(G.tail e).val,(G.head e).val]) := by
    simp only [rs,FamilyTranspose.finiteRows,List.map_ofFn,List.map_cons,List.map_nil,Function.comp_def]
  rw [hrows,List.length_ofFn]
  change Segments.encode _=Segments.encode _
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    let v : Fin n := ⟨i,by simpa only [List.length_ofFn] using hj⟩
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,Buckets.row_transpose]
    have hr : (List.finRange m).map Fin.val=List.range m := by
      apply List.ext_getElem
      · simp
      · intros; simp
    rw [←hr,List.filter_map]
    congr 1
    apply List.filter_congr
    intro e he
    simp only [Function.comp_apply,List.getElem?_ofFn,dif_pos e.isLt,Option.getD_some,Fin.eta,List.mem_cons,
      List.mem_nil_iff,false_or,or_false]
    change decide (v.val=(G.tail e).val ∨ v.val=(G.head e).val)=decide (v=G.tail e ∨ v=G.head e)
    apply Bool.decide_congr
    constructor
    · rintro (h|h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    · rintro (h|h)
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val h)

end BlockFlow.Impl.Finite.Outer.StageWords.Incidence
