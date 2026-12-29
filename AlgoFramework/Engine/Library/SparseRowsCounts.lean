import Engine.Library.SparseRowsCorrect

/-! Sparse group compression and count-table correctness.
Each encountered row label is assigned the unique rank of its
position in the original strictly increasing group list. The
rank histogram therefore gives exactly the group lengths. -/

namespace Engine.Library.SparseRows

open Engine Engine.Library

-- Sketch: Compare the predicate that a position has the given
-- assigned rank with the predicate that it has the dictionary
-- key at that rank. Count both on the complete source range.
private theorem rank_count {n : Nat} {f : Nat → Nat} {ys rs : List Nat}
    (h : Compression.Ready n f [] ys rs) (i : Fin ys.length) :
    rs.count i.val = ((List.range n).map f).count ys[i.val] := by
  have hread : (List.range n).map (Coordinates.read rs) = rs := by
    rw [← show rs.length = n from h.size]
    exact FlatRuns.read_range rs
  calc
    _ = ((List.range n).map (Coordinates.read rs)).count i.val := by rw [hread]
    _ = _ := by
      rw [List.count_eq_countP,List.count_eq_countP,List.countP_map,List.countP_map]
      apply List.countP_congr
      intro j hj
      obtain ⟨hr,hv⟩ := h.rank j (List.mem_range.mp hj) (by simp)
      have hc : Coordinates.read rs j = rs.getD j 0 := rfl
      simp only [Function.comp_apply,beq_iff_eq,hc]
      constructor
      · intro he
        rw [he] at hv
        simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,
          Option.getD_some] using hv.symm
      · intro he
        rw [he,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hr,Option.getD_some] at hv
        exact (List.getElem_inj h.sorted.nodup).mp hv

-- Sketch: The encoded full keys project to the original
-- row labels, with exactly one repetition per cell.
private theorem label_range (x : Input) (gs : List Group) (hB : 0 < radix x)
    (h : Valid (radix x) (bound x) gs) (hk : cells x = encoded (radix x) gs) :
    (List.range (cellCount x)).map (label x) =
      gs.flatMap (fun g => List.replicate g.2.length g.1) := by
  change (List.range (cells x).length).map ((fun a : Nat => a/radix x) ∘ Coordinates.read (cells x)) = _
  rw [← List.map_map,FlatRuns.read_range,hk,encoded_labels hB h]

-- Sketch: Each nonempty group contributes its label at least
-- once; no other label is present in the encoded input.
private theorem label_mem {B U : Nat} {gs : List Group} (h : Valid B U gs) (a : Nat) :
    a ∈ gs.flatMap (fun g => List.replicate g.2.length g.1) ↔ a ∈ gs.map Prod.fst := by
  rw [List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨g,hg,ha⟩
    exact ⟨g,hg,(List.mem_replicate.mp ha).2.symm⟩
  · rintro ⟨g,hg,rfl⟩
    exact ⟨g,hg,List.mem_replicate.mpr ⟨Nat.ne_of_gt (List.length_pos_iff.mpr (h.row g hg).2.1),rfl⟩⟩

-- Sketch: Identify the compressed dictionary by its strict
-- order and exact original label image. Then compare each
-- dense counter to the corresponding original row length.
theorem counted_eq (x : Input) (gs : List Group) (hB : 0 < radix x)
    (h : Valid (radix x) (bound x) gs) (hk : cells x = encoded (radix x) gs) :
    counted (ranked x) = Segments.countEncode (gs.map Prod.snd) := by
  have hl := label_range x gs hB h hk
  have hkey (i : Nat) (hi : i < cellCount x) : label x i ≤ bound x := by
    have hm : label x i ∈ (List.range (cellCount x)).map (label x) :=
      List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    rw [hl,label_mem h] at hm
    obtain ⟨g,hg,he⟩ := List.mem_map.mp hm
    rw [← he]
    exact (h.row g hg).1
  obtain ⟨ys,rs,hcomp,hready⟩ := Compression.compress_spec cellCount bound label x hkey
  have hkeys : ys = gs.map Prod.fst := by
    have hs : (gs.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr h.labels
    apply List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => by omega) hready.sorted hs
    apply (List.perm_ext_iff_of_nodup hready.sorted.nodup hs.nodup).mpr
    intro a
    rw [hready.mem_iff,← label_mem h,← hl,List.mem_map]
    simp [eq_comm,List.mem_range]
  have hlen : ys.length = gs.length := by simp [hkeys]
  have hc : FlatRuns.counts (gs.length,rs) = (gs.map Prod.snd).map List.length := by
    apply List.ext_getElem
    · simp [FlatRuns.counts_length]
    · intro i hi hj
      have hi' : i < gs.length := by simpa using hj
      have hy' : i < ys.length := by simpa [hlen] using hi'
      have hc' := FlatRuns.counts_read (gs.length,rs) ⟨i,hi'⟩
      have hk := rank_count hready ⟨i,hy'⟩
      rw [hl] at hk
      have he : ys[i] = gs[i].1 := by simp [hkeys]
      rw [he,label_count h.labels ⟨i,hi'⟩] at hk
      rw [List.getElem_map,List.getElem_map]
      change (FlatRuns.counts (gs.length,rs))[i] = gs[i].2.length
      rw [← show Coordinates.read (FlatRuns.counts (gs.length,rs)) i =
        (FlatRuns.counts (gs.length,rs))[i] by simp [Coordinates.read,List.getElem?_eq_getElem hi]]
      exact hc'.trans hk
  unfold counted ranked
  rw [hcomp]
  change (FlatRuns.counts (ys.length,rs),(cells x).map (fun a => a%radix x)) = _
  rw [hlen,hc,hk,encoded_payload hB h]
  rfl

-- Sketch: The distinct full-key sort yields the canonical
-- encoded ordered groups. Their dense histogram and payload
-- are exactly the length-prefixed group representation, and
-- the prefix pass converts it to CSR.
theorem output_eq (x : Input) (gs : List Group) (hB : 0 < radix x)
    (h : Valid (radix x) (bound x) gs) (hm : ∀ a, a ∈ cells x ↔ a ∈ encoded (radix x) gs) :
    output x = Segments.encode (gs.map Prod.snd) := by
  unfold output
  rw [counted_eq (sorted x) gs hB h (sorted_eq x gs h hm),Segments.pack_countEncode]

end Engine.Library.SparseRows
