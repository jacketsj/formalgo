import BlockFlow.Ipm.Nonlinear.Reachable.Validation

/-! # Packed cut guard and per-row exactness

A row's member multiplicity is irrelevant to the cut it denotes.
The timestamp makes repeated members within the same row harmless,
while repeated rows remain separate positions. -/

namespace BlockFlow.Ipm.Nonlinear.Reachable.Validation

open Engine

variable {n : Nat}

def pack (cap : Nat) (rs : List (List (Fin n))) : Input :=
  (n,cap,Segments.encode (rs.map (List.map Fin.val)))

@[simp] theorem pack_vertices (cap : Nat) (rs : List (List (Fin n))) :
    vertices (pack cap rs) = n := rfl

@[simp] theorem pack_rowCount (cap : Nat) (rs : List (List (Fin n))) :
    rowCount (pack cap rs) = rs.length := by
  simp [rowCount,pack]

private theorem size_pack_aux (cap : Nat) (rs : List (List (Fin n))) {i : Nat}
    (hi : i < rs.length) : rowSize (pack cap rs) i = rs[i].length := by
  let ys := rs.map (List.map Fin.val)
  have hj : i < ys.length := by simpa [ys]
  have h := Segments.stop_le_payload (xs := ys) hj
  rw [Segments.stop_eq_start_add hj] at h
  have hlen := Segments.size_encode (xs := ys) hj
  change min (Segments.size (Segments.encode ys) i)
    ((Segments.encode ys).2.length - Segments.start (Segments.encode ys) i) = _
  rw [hlen,min_eq_left (by omega)]
  simp [ys]

theorem size_pack (cap : Nat) (rs : List (List (Fin n))) {i : Nat}
    (hi : i < rs.length) : rowSize (pack cap rs) i = rs[i].length :=
  size_pack_aux cap rs hi

theorem member_pack (cap : Nat) (rs : List (List (Fin n))) {i j : Nat}
    (hi : i < rs.length) (hj : j < rs[i].length) :
    member (pack cap rs) i j = (rs[i][j]).val := by
  let ys := rs.map (List.map Fin.val)
  have hi' : i < ys.length := by simpa [ys]
  have hj' : j < ys[i].length := by simpa [ys] using hj
  have h := Segments.get_encode (xs := ys) hi' hj'
  have hs : j < Segments.size (Segments.encode ys) i := by rwa [Segments.size_encode hi']
  simpa [Segments.get, hs, member, pack, ys, Coordinates.read] using h

-- Sketch: One indexed update changes only the chosen cell.
theorem touch_at (s : Table) (hl : s.length = n) (tag : Nat) (u v : Fin n) :
    Coordinates.vector n (touch tag s u.val) v =
      if v = u then
        if (Coordinates.vector n s u).1 = tag then Coordinates.vector n s u
        else (tag,(Coordinates.vector n s u).2+1)
      else Coordinates.vector n s v := by
  unfold touch
  dsimp only
  change Coordinates.vector n (if (Coordinates.vector n s u).1 = tag then s else
    s.set u.val (tag,(Coordinates.vector n s u).2+1)) v = _
  by_cases htag : (Coordinates.vector n s u).1 = tag
  · rw [if_pos htag]
    by_cases huv : v = u
    · subst v
      simp [htag]
    · simp [huv]
  · rw [if_neg htag,Coordinates.vector_set hl]
    simp [htag]

-- Sketch: Induct over the actual list of members. The repeated
-- update at a matching vertex is idempotent for the current tag.
theorem touch_row (s : Table) (hl : s.length = n) (tag : Nat)
    (rs : List (Fin n)) (v : Fin n) :
    Coordinates.vector n (rs.foldl (fun t u => touch tag t u.val) s) v =
      if v ∈ rs then
        if (Coordinates.vector n s v).1 = tag then Coordinates.vector n s v
        else (tag,(Coordinates.vector n s v).2+1)
      else Coordinates.vector n s v := by
  induction rs generalizing s with
  | nil => simp
  | cons u rs ih =>
    rw [List.foldl_cons, ih _ ((touch_length tag s u.val).trans hl),touch_at s hl]
    by_cases huv : v = u
    · subst u
      by_cases htag : (Coordinates.vector n s v).1 = tag <;>
        by_cases hm : v ∈ rs <;> simp [htag,hm]
    · simp [huv]

-- Sketch: The packed row range enumerates exactly the represented
-- list of members, in its original order.
theorem rowStep_pack (cap : Nat) (rs : List (List (Fin n))) {i : Nat}
    (hi : i < rs.length) (s : Table) :
    rowStep (pack cap rs) s i = rs[i].foldl (fun t u => touch (i+1) t u.val) s := by
  have h : (List.range (rowSize (pack cap rs) i)).map (member (pack cap rs) i) =
      rs[i].map Fin.val := by
    apply List.ext_getElem
    · simp [size_pack cap rs hi]
    · intro j _ hj
      have hj' : j < rs[i].length := by simpa using hj
      simp only [List.getElem_map,List.getElem_range]
      exact member_pack cap rs hi hj'
  unfold rowStep
  change (List.range (rowSize (pack cap rs) i)).foldl
    (fun t j => touch (i+1) t (member (pack cap rs) i j)) s = _
  rw [← List.foldl_map (f := member (pack cap rs) i) (g := touch (i+1)),h,List.foldl_map]

theorem volume_pack (cap : Nat) (rs : List (List (Fin n))) :
    volume (pack cap rs) = (rs.map List.length).sum := by
  unfold volume
  congr 1
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have hi' : i < rs.length := by simpa using hi
    simp [size_pack cap rs hi']

theorem work_pack (cap : Nat) (rs : List (List (Fin n))) :
    work (pack cap rs) = 3*n+11*rs.length+2*(rs.map List.length).sum+20 := by
  simp [work,volume_pack]

end BlockFlow.Ipm.Nonlinear.Reachable.Validation
