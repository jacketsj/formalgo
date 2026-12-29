import BlockFlow.Impl.Level.WordArenaExact

/-! A parent partition overwrites only its own range. Both children
are the stable mask classes, and pending disjoint ranges retain their
original vertex lists. -/
namespace BlockFlow.Impl.Level.WordArena
open Engine

-- Sketch: Reads before a concatenation boundary observe the prefix.
-- Reads after an equal-length replacement see the same suffix index.
theorem replace_read (pre mid mid' post : List Nat) (h : mid.length=mid'.length) (i : Nat)
    (hi : i<pre.length ∨ pre.length+mid.length≤i) :
    Coordinates.read (pre++mid++post) i=Coordinates.read (pre++mid'++post) i := by
  unfold Coordinates.read
  rcases hi with hi | hi
  · rw [List.append_assoc,List.append_assoc,List.getElem?_append_left hi,List.getElem?_append_left hi]
  · rw [List.getElem?_append_right (by simpa using hi),List.getElem?_append_right (by simpa [← h] using hi)]
    simp [h]

-- Sketch: Complementary selected lengths sum to the original frame
-- length. Replacement preserves every read outside that frame.
theorem outside (x : Input) (h : start x.1.1+len x.1.1≤x.2.length) (i : Nat)
    (hi : i<start x.1.1 ∨ start x.1.1+len x.1.1≤i) :
    Coordinates.read (partition x).2.2 i=Coordinates.read x.2 i := by
  let b := start x.1.1
  let N := len x.1.1
  let pre := x.2.take b
  let mid := selected x.1 true N++selected x.1 false N
  let old := (x.2.drop b).take N
  let post := x.2.drop (b+N)
  have he : x.2=pre++old++post := by
    have ha := List.take_append_drop b x.2
    have hb := List.take_append_drop N (x.2.drop b)
    rw [List.drop_drop] at hb
    change pre++x.2.drop b=x.2 at ha
    change old++post=x.2.drop b at hb
    rw [← ha,← hb,List.append_assoc]
  have hn : mid.length=N := by simp [mid,(counts x.1 N).2]
  have ho : old.length=N := by simp [old]; omega
  have hpre : pre.length=b := by simp [pre]; omega
  have hnew : (partition x).2.2=pre++mid++post := by simpa [mid,List.append_assoc] using partition_exact x h
  rw [hnew,he]
  exact replace_read pre mid old post (hn.trans ho.symm) i (by rwa [hpre,hn])

-- Sketch: Both child slices are precisely the inserted contiguous
-- left/right lists. Read each at its own local index.
theorem children (x : Input) (h : start x.1.1+len x.1.1≤x.2.length) :
    let f := x.1.1
    let k := count x.1
    let y := (partition x).2.2
    read ((start f,k,0,0,0),y)=selected x.1 true (len f) ∧
    read ((start f+k,len f-k,0,0,0),y)=selected x.1 false (len f) := by
  intro f k y
  let L := selected x.1 true (len f)
  let R := selected x.1 false (len f)
  let pre := x.2.take (start f)
  let post := x.2.drop (start f+len f)
  have hh : start f+len f≤x.2.length := h
  have hL : L.length=k := (counts x.1 (len f)).1.symm
  have hsum : L.length+R.length=len f := (counts x.1 (len f)).2
  have hR : R.length=len f-k := by omega
  have hpre : pre.length=start f := by simp [pre]; omega
  have he : y=pre++L++R++post := partition_exact x h
  have hy : y.length=x.2.length := write_length ((x.1,k),x.2)
  have hk : k≤len f := count_le x.1
  constructor
  · rw [read_exact _ (by change start f+k≤y.length; omega)]
    change (y.drop (start f)).take k=L
    calc
      _ = ((pre++(L++R++post)).drop pre.length).take L.length := by rw [he,hpre,hL]; simp [List.append_assoc]
      _ = L := by simp [List.append_assoc]
  · rw [read_exact _ (by change start f+k+(len f-k)≤y.length; omega)]
    change (y.drop (start f+k)).take (len f-k)=R
    calc
      _ = (((pre++L)++(R++post)).drop (pre++L).length).take R.length := by rw [he,List.length_append,hpre,hL,hR,List.append_assoc]
      _ = R := by simp

-- Sketch: Disjoint pending slices read only outside the modified
-- range, hence their represented order is unchanged.
theorem pending (x : Input) (g : Frame) (h : start x.1.1+len x.1.1≤x.2.length)
    (hd : start g+len g≤ start x.1.1 ∨ start x.1.1+len x.1.1≤ start g) :
    read (g,(partition x).2.2)=read (g,x.2) := by
  unfold read
  apply List.map_congr_left
  intro i hi
  unfold cell
  apply outside x h
  have hil : i<len g := List.mem_range.mp hi
  change start g+i<start x.1.1 ∨ start x.1.1+len x.1.1≤ start g+i
  rcases hd with hh | hh <;> omega
end BlockFlow.Impl.Level.WordArena
