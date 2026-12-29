import Engine.Library.OrderedIncidence

/-! The physical tagged fibers retain every original occurrence
and the source's two-block edge order, including loops. -/
namespace Engine.Library.OrderedIncidence

open Engine Engine.Library

variable {n m : Nat} (f g : Fin m → Fin n)

def finiteInput : Input := NaturalIncidence.Endpoint.finiteInput f g
def role : Fin (m+m) → Fin n := Fin.addCases f g

def sourceRows : List (List Nat) :=
  List.ofFn (fun v : Fin n =>
    ((List.finRange m).filter (fun e => f e=v)).map (fun e => e.val*(n+1)+(g e).val) ++
    ((List.finRange m).filter (fun e => g e=v)).map (fun e => e.val*(n+1)+(f e).val))

private theorem end_out (e : Fin m) :
    endpoints (finiteInput f g) e.val=((f e).val,(g e).val) := by
  simp [endpoints,eIndex,finiteInput,NaturalIncidence.Endpoint.finiteInput,Coordinates.read,e.isLt]

private theorem end_in (e : Fin m) :
    endpoints (finiteInput f g) (m+e.val)=((f e).val,(g e).val) := by
  have h : ¬m+e.val < m := by omega
  simp [endpoints,eIndex,finiteInput,NaturalIncidence.Endpoint.finiteInput,Coordinates.read,e.isLt,h]

private theorem key_out (e : Fin m) : key (finiteInput f g) e.val=(f e).val := by
  have h : e.val < (finiteInput f g).2.1 := e.isLt
  simp only [key,if_pos h,end_out]

private theorem key_in (e : Fin m) : key (finiteInput f g) (m+e.val)=(g e).val := by
  have h : ¬m+e.val < (finiteInput f g).2.1 := by change ¬m+e.val < m; omega
  simp only [key,if_neg h,end_in]

private theorem tag_out (e : Fin m) :
    tag (finiteInput f g) e.val=e.val*(n+1)+(g e).val := by
  have h : e.val < (finiteInput f g).2.1 := e.isLt
  simp only [tag,eIndex,if_pos h,end_out]
  rfl

private theorem tag_in (e : Fin m) :
    tag (finiteInput f g) (m+e.val)=e.val*(n+1)+(f e).val := by
  have h : ¬m+e.val < (finiteInput f g).2.1 := by change ¬m+e.val < m; omega
  simp only [tag,eIndex,if_neg h,end_in]
  change (m+e.val-m)*(n+1)+(f e).val=_
  rw [Nat.add_sub_cancel_left]

theorem keys_finite : keys (finiteInput f g)=NaturalIncidence.finiteInput (role f g) := by
  have h (i : Fin (m+m)) : key (finiteInput f g) i.val = (role f g i).val := by
    refine Fin.addCases (fun e => ?_) (fun e => ?_) i
    · rw [role,Fin.addCases_left]
      exact key_out f g e
    · rw [role,Fin.addCases_right]
      exact key_in f g e
  refine Prod.ext rfl ?_
  change (List.range (2*m)).map (key (finiteInput f g)) =
    List.ofFn (fun i => (role f g i).val)
  apply List.ext_getElem
  · simp
    omega
  · intro i hi hj
    have hh : i < m+m := by simpa using hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact h ⟨i,hh⟩

private theorem finRange_blocks (m : Nat) :
    List.finRange (m+m)=(List.finRange m).map (Fin.castAdd m)++
      (List.finRange m).map (Fin.natAdd m) := by
  rw [← List.ofFn_id,List.ofFn_add,List.ofFn_eq_map,List.ofFn_eq_map]
  rfl

private theorem taggedRow (v : Fin n) :
    ((((List.finRange (m+m)).filter (fun e => role f g e=v)).map Fin.val).map
      (tag (finiteInput f g))) =
      ((List.finRange m).filter (fun e => f e=v)).map (fun e => e.val*(n+1)+(g e).val) ++
      ((List.finRange m).filter (fun e => g e=v)).map (fun e => e.val*(n+1)+(f e).val) := by
  rw [finRange_blocks,List.filter_append,List.filter_map,List.filter_map,
    List.map_append,List.map_map,List.map_map,List.map_append,List.map_map,List.map_map]
  have hi (e : Fin m) : Fin.addCases f g (e.addNat m)=g e := by
    rw [show e.addNat m = Fin.natAdd m e by apply Fin.ext; simp [Nat.add_comm],Fin.addCases_right]
  have ht (e : Fin m) : tag (finiteInput f g) (e.val+m)=e.val*(n+1)+(f e).val := by
    rw [Nat.add_comm e.val m,tag_in]
  simp [Function.comp_def,role,tag_out,hi,ht]

private theorem encode_map (r : List (List Nat)) (h : Nat → Nat) :
    ((Segments.encode r).1,(Segments.encode r).2.map h)=
      Segments.encode (r.map (List.map h)) := by
  have he (s : Nat) : Segments.endsFrom s r = Segments.endsFrom s (r.map (List.map h)) := by
    induction r generalizing s with
    | nil => rfl
    | cons a r ih => simp [Segments.endsFrom,ih]
  unfold Segments.encode
  rw [he 0,List.map_flatten]

theorem output_finite : output (finiteInput f g)=Segments.encode (sourceRows f g) := by
  rw [output,indexed,keys_finite,NaturalIncidence.output_finite,encode_map]
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext v
  exact taggedRow f g v

theorem sourceRows_bounded : ∀ r ∈ sourceRows f g, ∀ a ∈ r, a < (n+1)*(m+1) := by
  intro r hr a ha
  obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hr
  rcases List.mem_append.mp ha with ht | hh
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp ht
    have h := (g e).isLt
    have hh := Nat.mul_le_mul_right (n+1) (show e.val+1 ≤ m+1 by have := e.isLt; omega)
    rw [Nat.add_mul,Nat.one_mul] at hh
    rw [Nat.mul_comm (n+1) (m+1)]
    omega
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hh
    have h := (f e).isLt
    have hh := Nat.mul_le_mul_right (n+1) (show e.val+1 ≤ m+1 by have := e.isLt; omega)
    rw [Nat.add_mul,Nat.one_mul] at hh
    rw [Nat.mul_comm (n+1) (m+1)]
    omega

end Engine.Library.OrderedIncidence
