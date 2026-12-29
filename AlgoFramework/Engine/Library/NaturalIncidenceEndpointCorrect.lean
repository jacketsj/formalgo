import Engine.Library.NaturalIncidenceEndpoint

/-! Exact both-endpoint incidence rows for a graph without
self-loops. Interleaving the two occurrences of each edge and
then projecting back to edge IDs preserves the ascending edge
order. Distinct endpoints imply each edge appears at most once
in each vertex row.
-/

namespace Engine.Library.NaturalIncidence.Endpoint

open Engine Engine.Library

variable {n m : Nat}

def finiteInput (left right : Fin m → Fin n) : Input :=
  (n,m,List.ofFn (fun i => ((left i).val,(right i).val)))

private theorem edge_finite (left right : Fin m → Fin n) (i : Fin m) :
    edge (finiteInput left right) i.val = ((left i).val,(right i).val) := by
  simp [edge,finiteInput,i.isLt]

private theorem keyInput_label (x : Input) (j : Nat) (hj : j < 2*x.2.1) :
    label (keyInput x) j = occurrence x j := by
  have h : j < ((List.range (2*x.2.1)).map (occurrence x)).length := by simpa using hj
  simp [label,keyInput,Coordinates.read,List.getElem?_eq_getElem h]

private theorem label_even (left right : Fin m → Fin n) (i : Fin m) :
    label (keyInput (finiteInput left right)) (2*i.val) = (left i).val := by
  rw [keyInput_label _ _ (by change 2*i.val < 2*m; omega)]
  unfold occurrence
  rw [show 2*i.val/2 = i.val by omega,show 2*i.val%2 = 0 by omega]
  simp [edge_finite]

private theorem label_odd (left right : Fin m → Fin n) (i : Fin m) :
    label (keyInput (finiteInput left right)) (2*i.val+1) = (right i).val := by
  rw [keyInput_label _ _ (by change 2*i.val+1 < 2*m; omega)]
  unfold occurrence
  rw [show (2*i.val+1)/2 = i.val by omega,show (2*i.val+1)%2 = 1 by omega]
  simp [edge_finite]

-- Sketch: A finite occurrence index is either the even or odd
-- position of a valid edge. Its primitive endpoint is in range.
theorem finite_valid (left right : Fin m → Fin n) : Valid (keyInput (finiteInput left right)) := by
  intro i hi
  have hi' : i < 2*m := by simpa [len,keyInput_length,finiteInput] using hi
  let e : Fin m := ⟨i/2,by omega⟩
  have h : i = 2*e.val ∨ i = 2*e.val+1 := by dsimp [e]; omega
  change label (keyInput (finiteInput left right)) i < n
  rcases h with hi | hi
  · rw [hi,label_even]
    exact (left e).isLt
  · rw [hi,label_odd]
    exact (right e).isLt

private theorem range_twice (m : Nat) :
    List.range (2*m) = (List.range m).flatMap (fun i => [2*i,2*i+1]) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega,List.range_succ,List.range_succ,ih,
      List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil]
    simp [List.append_assoc]

private theorem finRange_values (m : Nat) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

-- Sketch: For every edge, filter its two occurrence positions.
-- The distinct-endpoint premise rules out selecting both.
-- The surviving occurrence, if any, projects to its original ID.
theorem row_finite (left right : Fin m → Fin n) (hne : ∀ e, left e ≠ right e) (v : Fin n) :
    (row (keyInput (finiteInput left right)) v.val).map (fun i => i/2) =
      ((List.finRange m).filter (fun e => decide (left e = v ∨ right e = v))).map Fin.val := by
  unfold row
  rw [show len (keyInput (finiteInput left right)) = 2*m from keyInput_length _,range_twice,
    List.filter_flatMap,List.map_flatMap,← finRange_values m,List.flatMap_map]
  have hs (i : Fin m) :
      ([2*i.val,2*i.val+1].filter (fun k => label (keyInput (finiteInput left right)) k = v.val)).map
        (fun i => i/2) = if left i = v ∨ right i = v then [i.val] else [] := by
    simp only [List.filter_cons,List.filter_nil,label_even,label_odd]
    by_cases hl : left i = v <;> by_cases hr : right i = v
    · exact (hne i (hl.trans hr.symm)).elim
    · have h₁ : (left i).val = v.val := congrArg Fin.val hl
      have h₂ : (right i).val ≠ v.val := fun h => hr (Fin.ext h)
      simp [hl,hr,h₁,h₂,show 2*i.val/2 = i.val by omega]
    · have h₁ : (left i).val ≠ v.val := fun h => hl (Fin.ext h)
      have h₂ : (right i).val = v.val := congrArg Fin.val hr
      simp [hl,hr,h₁,h₂,show (2*i.val+1)/2 = i.val by omega]
    · have h₁ : (left i).val ≠ v.val := fun h => hl (Fin.ext h)
      have h₂ : (right i).val ≠ v.val := fun h => hr (Fin.ext h)
      simp [hl,hr,h₁,h₂]
  have ht : (List.finRange m).flatMap
      (fun i => if left i = v ∨ right i = v then [i.val] else []) =
      ((List.finRange m).filter (fun e => decide (left e = v ∨ right e = v))).map Fin.val := by
    generalize List.finRange m = is
    induction is with
    | nil => rfl
    | cons i is ih =>
      by_cases h : left i = v ∨ right i = v <;> simp [h,ih]
  rw [← ht]
  apply List.flatMap_congr
  intro i hi
  exact hs i

private theorem encode_map (rs : List (List Nat)) :
    ((Segments.encode rs).1,(Segments.encode rs).2.map (fun i => i/2)) =
      Segments.encode (rs.map (List.map (fun i => i/2))) := by
  have hend (s : Nat) : Segments.endsFrom s rs =
      Segments.endsFrom s (rs.map (List.map (fun i => i/2))) := by
    induction rs generalizing s with
    | nil => rfl
    | cons r rs ih => simp [Segments.endsFrom,ih]
  exact Prod.ext (hend 0) (List.map_flatten)

-- Sketch: The CSR output is the encoded natural incidence
-- fibers. Mapping each payload slot preserves offsets. The
-- mapped rows coincide with the requested finite incidence rows.
theorem output_finite (left right : Fin m → Fin n) (hne : ∀ e, left e ≠ right e) :
    output (finiteInput left right) = Segments.encode (List.ofFn (fun v : Fin n =>
      ((List.finRange m).filter (fun e => decide (left e = v ∨ right e = v))).map Fin.val)) := by
  unfold output
  rw [NaturalIncidence.output_eq _ (finite_valid left right),encode_map]
  congr 1
  apply List.ext_getElem
  · simp [rows,keyInput,finiteInput]
  · intro i hi hj
    have h : i < n := by simpa using hj
    simp only [rows,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact row_finite left right hne ⟨i,h⟩

end Engine.Library.NaturalIncidence.Endpoint
