import Engine.Library.IndexedSortCSR
import Engine.Library.FlatRuns.CSRTraversal

/-! The physical sorted CSR enumerates the original record positions
in secondary-key order, breaking ties by the original position.
The specification below may enumerate empty key fibers; the machine
uses only the encountered compound keys. -/

namespace Engine.Library.IndexedSortCSR
open Engine Engine.Library Engine.Library.FlatRuns

def Valid (x : Input) : Prop :=
  0<x.2.1 ∧ ∀ a∈x.2.2, a.1<x.1 ∧ a.2<x.2.1

def fiber (x : Input) (r o : Nat) : List Nat :=
  (List.range (len x)).filter (fun i => decide (Coordinates.read x.2.2 i=(r,o)))

def orderRows (x : Input) (r : Nat) : List (List Nat) :=
  List.ofFn (fun o : Fin x.2.1 => fiber x r o.val)

def rowCodes (x : Input) : List (List Nat) :=
  List.ofFn (fun r : Fin x.1 => CSR.encodeRows (base x) 0 (orderRows x r.val))

def orderedRows (x : Input) : List (List Nat) :=
  List.ofFn (fun r : Fin x.1 => (orderRows x r.val).flatten)

def canonical (x : Input) : List Nat := CSR.encodeRows (x.2.1*base x) 0 (rowCodes x)

private theorem base_pos (x : Input) : 0<base x := by unfold base; omega

private theorem fiber_mem (x : Input) (r o i : Nat) :
    i∈fiber x r o ↔ i<len x ∧ Coordinates.read x.2.2 i=(r,o) := by simp [fiber]

private theorem fiber_bound (x : Input) (r o : Nat) :
    (fiber x r o).Pairwise (·<·) ∧ ∀ i∈fiber x r o,i<base x := by
  refine ⟨List.pairwise_lt_range.filter _,?_⟩
  intro i hi
  have hh := ((fiber_mem x r o i).mp hi).1
  unfold base
  omega

private theorem orderRows_bound (x : Input) (r : Nat) :
    ∀ l∈orderRows x r, l.Pairwise (·<·) ∧ ∀ i∈l,i<base x := by
  intro l hl
  obtain ⟨o,rfl⟩ := List.mem_ofFn.mp hl
  exact fiber_bound x r o.val

private theorem rowCode_mem (x : Input) (r a : Nat) :
    a∈CSR.encodeRows (base x) 0 (orderRows x r) ↔
      ∃ o<x.2.1,∃ i<len x,Coordinates.read x.2.2 i=(r,o) ∧ a=o*base x+i := by
  rw [CSR.mem_encodeRows]
  constructor
  · rintro ⟨o,i,hi,ha⟩
    have ho : o.val<x.2.1 := by simpa [orderRows] using o.isLt
    have hrow : (orderRows x r)[o.val] = fiber x r o.val := by simp [orderRows]
    rw [hrow,fiber_mem] at hi
    exact ⟨o.val,ho,i,hi.1,hi.2,by simpa using ha⟩
  · rintro ⟨o,ho,i,hi,hkey,ha⟩
    let j : Fin (orderRows x r).length := ⟨o,by simpa [orderRows] using ho⟩
    refine ⟨j,i,?_,by simpa [j] using ha⟩
    have hrow : (orderRows x r)[j.val] = fiber x r o := by simp [orderRows,j]
    rw [hrow,fiber_mem]
    exact ⟨hi,hkey⟩

private theorem rowCodes_bound (x : Input) :
    ∀ l∈rowCodes x,l.Pairwise (·<·) ∧ ∀ a∈l,a<x.2.1*base x := by
  intro l hl
  obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hl
  refine ⟨CSR.encodeRows_sorted _ _ _ (base_pos x) (orderRows_bound x r.val),?_⟩
  intro a ha
  obtain ⟨o,ho,i,hi,_,rfl⟩ := (rowCode_mem x r.val a).mp ha
  have hlt : i<base x := by unfold base; omega
  exact (show o*base x+i<(o+1)*base x by rw [Nat.succ_mul]; omega).trans_le
    (Nat.mul_le_mul_right _ ho)

private theorem canonical_sorted (x : Input) (h : Valid x) : (canonical x).Pairwise (·<·) :=
  CSR.encodeRows_sorted _ _ _ (Nat.mul_pos h.1 (base_pos x)) (rowCodes_bound x)

private theorem read_valid (x : Input) (h : Valid x) (i : Nat) (hi : i<len x) :
    (Coordinates.read x.2.2 i).1<x.1 ∧ (Coordinates.read x.2.2 i).2<x.2.1 := by
  have he : i<x.2.2.length := hi
  simp only [Coordinates.read,List.getElem?_eq_getElem he,Option.getD_some]
  exact h.2 _ (List.getElem_mem he)

private theorem key_bound (x : Input) (h : Valid x) (i : Nat) (hi : i<len x) : key x i≤bound x := by
  obtain ⟨hr,ho⟩ := read_valid x h i hi
  let a := Coordinates.read x.2.2 i
  have hri : a.1*x.2.1+a.2 < x.1*x.2.1 :=
    (show a.1*x.2.1+a.2<(a.1+1)*x.2.1 by rw [Nat.succ_mul]; exact Nat.add_lt_add_left ho _).trans_le
      (Nat.mul_le_mul_right _ hr)
  have hbi : i<base x := by unfold base; omega
  unfold key bound
  exact ((show (a.1*x.2.1+a.2)*base x+i<(a.1*x.2.1+a.2+1)*base x by rw [Nat.succ_mul]; omega).trans_le
    (Nat.mul_le_mul_right _ hri)).le

private theorem canonical_mem (x : Input) (h : Valid x) (a : Nat) :
    a∈canonical x ↔ a∈keys x := by
  unfold canonical keys
  rw [CSR.mem_encodeRows,List.mem_map]
  constructor
  · rintro ⟨r,c,hc,ha⟩
    have hrow : (rowCodes x)[r.val] = CSR.encodeRows (base x) 0 (orderRows x r.val) := by simp [rowCodes]
    rw [hrow,rowCode_mem] at hc
    obtain ⟨o,ho,i,hi,hkey,rfl⟩ := hc
    refine ⟨i,List.mem_range.mpr hi,?_⟩
    unfold key
    rw [hkey]
    simp only [Nat.zero_add] at ha
    rw [ha]
    ring
  · rintro ⟨i,hi,rfl⟩
    have hi' := List.mem_range.mp hi
    obtain ⟨hr,ho⟩ := read_valid x h i hi'
    let z := Coordinates.read x.2.2 i
    let r : Fin (rowCodes x).length := ⟨z.1,by simpa [rowCodes] using hr⟩
    refine ⟨r,z.2*base x+i,?_,?_⟩
    · have hrow : (rowCodes x)[r.val] = CSR.encodeRows (base x) 0 (orderRows x z.1) := by simp [rowCodes,r]
      rw [hrow,rowCode_mem]
      exact ⟨z.2,ho,i,hi',rfl,rfl⟩
    · change (z.1*x.2.1+z.2)*base x+i=(0+z.1)*(x.2.1*base x)+(z.2*base x+i)
      ring

theorem ranked_exact (x : Input) (h : Valid x) :
    (ranked x).2 = (canonical x).map (fun k => (k,(keys x).count k)) := by
  have hbound : ∀ k∈(rankInput x).2,k≤(rankInput x).1 := by
    intro k hk
    change k∈keys x at hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    exact key_bound x h i (List.mem_range.mp hi)
  obtain ⟨ys,hs,hm,he⟩ := FlatRuns.output_spec (rankInput x) hbound
  have hy : ys=canonical x := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => by omega) hs (canonical_sorted x h)
    apply (List.perm_ext_iff_of_nodup hs.nodup (canonical_sorted x h).nodup).mpr
    intro z
    exact (hm z).trans (canonical_mem x h z).symm
  simpa [ranked,hy,rankInput] using he

private theorem stripRows (B O s : Nat) (rs : List (List Nat)) (hB : 0<B) (hO : 0<O)
    (h : ∀ r∈rs,∀ a∈r,a<O*B) :
    (CSR.encodeRows (O*B) s rs).map (fun k => k/(O*B)*B+k%B) =
      CSR.encodeRows B s (rs.map (fun r => r.map (fun k => k%B))) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [CSR.encodeRows,List.map_append,List.map_cons,List.map_map,
      ih (s+1) (fun r hr a ha => h r (List.mem_cons_of_mem _ hr) a ha)]
    congr 1
    apply List.map_congr_left
    intro a ha
    have hd := CSR.key_decode (O*B) s a (Nat.mul_pos hO hB) (h r (by simp) a ha)
    simp only [Function.comp_apply,hd.1]
    rw [show s*(O*B)+a=B*(s*O)+a by ring,Nat.mul_add_mod]

private theorem rekey_exact (x : Input) (h : Valid x) :
    rekeys (ranked x) = CSR.encodeRows (base x) 0 (orderedRows x) := by
  unfold rekeys rekey
  change (List.range (ranked x).2.length).map
    ((fun z : Nat×Nat => z.1/(x.2.1*base x)*base x+z.1%base x) ∘ Coordinates.read (ranked x).2) = _
  rw [← List.map_map,FlatRuns.read_range,ranked_exact x h,List.map_map]
  change (canonical x).map (fun k => k/(x.2.1*base x)*base x+k%base x) = _
  unfold canonical
  rw [stripRows (base x) x.2.1 0 _ (base_pos x) h.1 (fun r hr a ha => (rowCodes_bound x r hr).2 a ha)]
  congr 1
  unfold rowCodes orderedRows
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext r
  exact CSR.decode_payload (base x) 0 (orderRows x r.val) (base_pos x)
    (fun l hl i hi => (orderRows_bound x r.val l hl).2 i hi)

private theorem orderedRows_bound (x : Input) :
    ∀ l∈orderedRows x,∀ i∈l,i<base x := by
  intro l hl i hi
  obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨row,hrow,hi⟩ := List.mem_flatten.mp hi
  exact (orderRows_bound x r.val row hrow).2 i hi

/-- Exact physical output. The secondary order is ascending and ties
are broken by original position. Empty output rows are preserved. -/
theorem output_exact (x : Input) (h : Valid x) :
    output x=Segments.encode (orderedRows x) := by
  unfold output csrInput
  rw [rekey_exact x h]
  change CSR.output (base x,x.1,CSR.encodeRows (base x) 0 (orderedRows x)) = _
  rw [← show (orderedRows x).length=x.1 from by simp [orderedRows],
    CSR.output_encodeRows _ _ (base_pos x) (orderedRows_bound x)]

end Engine.Library.IndexedSortCSR
