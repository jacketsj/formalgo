import Engine.Segments
import Engine.Coordinates
import Mathlib.Data.List.OfFn

/-! Indexed flat scans over an encoded ragged table. Global payload
positions decompose into each source row's preceding length and local
position, including empty rows. -/

namespace Engine.Segments

variable {A B : Type}

/-- A flat indexed fill is the concatenation of the corresponding
local row fills in source order. -/
theorem range_map_rows (rs : List (List A)) (f : Nat→B) :
    (List.range rs.flatten.length).map f =
      (List.ofFn (fun i : Fin rs.length =>
        (List.range rs[i.val].length).map (fun j => f (start (encode rs) i.val+j)))).flatten := by
  induction rs generalizing f with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatten_cons,List.length_append,List.range_add,List.map_append,List.map_map,
      List.ofFn_succ,List.flatten_cons]
    simp only [Fin.val_zero,List.getElem_cons_zero,show start (encode (r::rs)) 0=0 from rfl,Nat.zero_add]
    congr 1
    rw [Function.comp_def,ih]
    congr 1
    apply congrArg List.ofFn
    funext i
    have hs : start (encode (r::rs)) i.succ.val = r.length+start (encode rs) i.val := by
      rw [start_encode (by simp : i.succ.val≤(r::rs).length),start_encode i.isLt.le]
      simp
    change start (encode (r::rs)) (i.val+1) = _ at hs
    simp [hs,Nat.add_assoc]

theorem read_flat [Inhabited A] {rs : List (List A)} {i j : Nat}
    (hi : i<rs.length) (hj : j<rs[i].length) :
    Coordinates.read (encode rs).2 (start (encode rs) i+j)=rs[i][j] := by
  have ht := get_encode hi hj
  have hj' : j<size (encode rs) i := by rw [size_encode hi]; exact hj
  simpa [get,hj',Coordinates.read] using ht

/-- Adding one cell to every previous row adds the row number to
its current start offset. The element types can differ. -/
theorem starts_extra (rs : List (List A)) (f : List A→List B)
    (h : ∀ r∈rs,(f r).length=r.length+1) {i : Nat} (hi : i≤rs.length) :
    start (encode (rs.map f)) i=start (encode rs) i+i := by
  rw [start_encode (by simpa using hi),start_encode hi,← List.map_take]
  have aux (ls : List (List A)) (hs : ∀ r∈ls,(f r).length=r.length+1) :
      (ls.map f).flatten.length=ls.flatten.length+ls.length := by
    induction ls with
    | nil => rfl
    | cons r ls ih =>
      simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
      rw [hs r (by simp),ih (fun s hs' => hs s (by simp [hs']))]
      omega
  rw [aux (rs.take i) (fun r hr => h r (List.mem_of_mem_take hr)),List.length_take, min_eq_left hi]

end Engine.Segments
