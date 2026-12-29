import Engine.Library.CSRMapLeading
import Engine.Library.FlatRuns.ExpandCorrect

/-! The leading-cell preparation implements the canonical represented
row transform. The fill proof tracks the exact written prefix of the
single output allocation throughout both indexed traversals. -/

namespace Engine.Library.CSRMapLeading
open Engine Engine.Library

variable {A B : Type} [Inhabited A] [Inhabited B]
variable (g : A→B) (leading : B)

def rows (rs : List (List A)) : List (List B) :=
  rs.map (fun r => leading :: r.map g)

theorem size_encode {rs : List (List A)} {i : Nat} (hi : i<rs.length) :
    size (Segments.encode rs) i=rs[i].length := by
  unfold size
  rw [Segments.size_encode hi,min_eq_left]
  have hs := Segments.stop_le_payload hi
  rw [Segments.stop_eq_start_add hi] at hs
  omega

theorem sizes_encode (rs : List (List A)) :
    sizes (Segments.encode rs) = (rows g leading rs).map List.length := by
  apply List.ext_getElem
  · simp [sizes,count,rows]
  · intro i hi hj
    have hlt : i<rs.length := by simpa [rows] using hj
    simp [sizes,count,rows,size_encode hlt,Nat.add_comm]

theorem ends_encode (rs : List (List A)) :
    ends (Segments.encode rs)=(Segments.encode (rows g leading rs)).1 := by
  unfold ends
  rw [sizes_encode g leading rs,Segments.prefixEnds_eq]
  rfl

theorem total_encode (rs : List (List A)) :
    total (Segments.encode rs)=(Segments.encode (rows g leading rs)).2.length := by
  unfold total
  rw [ends_encode g leading rs]
  let ys := rows g leading rs
  change ((Segments.encode ys).1[((Segments.encode ys).1.length)-1]?).getD 0 = _
  rw [Segments.encode_count,← Segments.end_of_rows ys]
  by_cases hz : ys.length=0
  · have he : ys=[] := List.length_eq_zero_iff.mp hz
    rw [he]
    rfl
  · unfold Segments.start Segments.stop
    rw [if_neg hz]

private theorem outStart_encode (rs : List (List A)) (i : Nat) (hi : i≤rs.length) :
    outStart (Segments.encode rs,ends (Segments.encode rs)) i =
      (((rows g leading rs).take i).flatten).length := by
  rw [ends_encode g leading rs]
  change Segments.start (Segments.encode (rows g leading rs)) i = _
  exact Segments.start_encode (by simpa [rows] using hi)

private theorem cell_encode {rs : List (List A)} {i j : Nat} (hi : i<rs.length)
    (hj : j<rs[i].length+1) :
    cell g leading (Segments.encode rs) i j =
      (leading::rs[i].map g)[j]'(by simpa using hj) := by
  cases j with
  | zero => simp [cell]
  | succ j =>
    have hj' : j<rs[i].length := by omega
    have hg := Segments.get_encode hi hj'
    have hs : j<Segments.size (Segments.encode rs) i := by rw [Segments.size_encode hi]; exact hj'
    unfold Segments.get at hg
    rw [if_pos hs] at hg
    unfold cell
    simp only [Nat.succ_ne_zero,if_false,Nat.add_succ,Nat.succ_sub_one]
    have he : Coordinates.read (Segments.encode rs).2 (Segments.start (Segments.encode rs) i+j)=rs[i][j] := hg
    rw [he]
    simp

private def padded (N : Nat) (ys : List B) : List B := ys++List.replicate (N-ys.length) default

private theorem write_next (N : Nat) (ys : List B) (a : B) (h : ys.length<N) :
    (padded N ys).set ys.length a = padded N (ys++[a]) := by
  have he : N-ys.length=N-(ys.length+1)+1 := by omega
  simp only [padded,List.length_append,List.length_singleton,List.set_append_right _ _ le_rfl,he,
    List.replicate_succ,Nat.sub_self,List.set_cons_zero,List.append_assoc,List.singleton_append]

private theorem rowStep_encode (rs : List (List A)) (i : Nat) (hi : i<rs.length)
    (pre : List B) (N : Nat) (hp : pre.length=(((rows g leading rs).take i).flatten).length)
    (hn : pre.length+rs[i].length+1≤N) :
    rowStep g leading (Segments.encode rs,ends (Segments.encode rs)) (padded N pre) i =
      padded N (pre++(leading::rs[i].map g)) := by
  let r := leading::rs[i].map g
  have hlen : r.length=rs[i].length+1 := by simp [r]
  have he (j : Nat) (hj : j≤r.length) :
      (List.range j).foldl (emit g leading ((Segments.encode rs,ends (Segments.encode rs)),i))
        (padded N pre) = padded N (pre++r.take j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hlt : j<r.length := hj
      simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [ih hlt.le]
      unfold emit
      rw [outStart_encode g leading rs i hi.le,← hp]
      have hi' : j<rs[i].length+1 := by rw [← hlen]; exact hlt
      rw [cell_encode g leading hi hi']
      change (padded N (pre++r.take j)).set (pre.length+j) r[j] = _
      have hprefix : (pre++r.take j).length=pre.length+j := by simp [(Nat.min_eq_left hlt.le)]
      rw [← hprefix,write_next N _ _ (by omega)]
      rw [List.take_succ_eq_append_getElem hlt,List.append_assoc]
  unfold rowStep
  rw [size_encode hi,← hlen,he _ le_rfl,List.take_length]

theorem output_encode (rs : List (List A)) :
    output g leading (Segments.encode rs) = (Segments.encode rs,Segments.encode (rows g leading rs)) := by
  let ys := rows g leading rs
  let N := ys.flatten.length
  have hcount : count (Segments.encode rs)=rs.length := by simp [count]
  have ht : total (Segments.encode rs)=N := total_encode g leading rs
  have hfill (i : Nat) (hi : i≤rs.length) :
      (List.range i).foldl (rowStep g leading (Segments.encode rs,ends (Segments.encode rs)))
        (List.replicate N default) = padded N ((ys.take i).flatten) := by
    induction i with
    | zero => simp [padded]
    | succ i ih =>
      have hlt : i<rs.length := hi
      simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [ih hlt.le]
      have hy : i<ys.length := by simpa [ys,rows] using hlt
      have hp : ((ys.take i).flatten.length)+rs[i].length+1≤N := by
        have hs := Segments.stop_le_payload (xs := ys) hy
        rw [Segments.stop_eq_start_add hy,Segments.start_encode hy.le] at hs
        have hlen : ys[i].length=rs[i].length+1 := by simp [ys,rows]
        rw [hlen] at hs
        exact hs
      rw [rowStep_encode g leading rs i hlt _ N rfl hp]
      have hr : ys[i]=leading::rs[i].map g := by simp [ys,rows]
      rw [← hr,List.take_succ_eq_append_getElem hy,List.flatten_append]
      simp [ys]
  unfold output filled initial
  rw [hcount,ht,hfill _ le_rfl,ends_encode g leading rs]
  change (Segments.encode rs,(Segments.encode ys).1,padded N (ys.take rs.length).flatten)=_
  have hy : rs.length=ys.length := by simp [ys,rows]
  rw [hy,List.take_length]
  simp [padded,N,Segments.encode,ys]

end Engine.Library.CSRMapLeading
