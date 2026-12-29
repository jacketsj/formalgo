import Engine.Library.SparseMembership

/-! Membership flags are exact at each original query occurrence.
Duplicate source members and duplicate query keys do not require any
extra assumptions. -/

namespace Engine.Library.SparseMembership
open Engine Engine.Library

variable (x : Input)

private theorem key_left (i : Nat) (hi : i < x.2.1.length) :
    key x i = x.2.1[i] := by simp [key,hi,Coordinates.read]

private theorem key_right (i : Nat) (hi : i < x.2.2.length) :
    key x (x.2.1.length+i) = x.2.2[i] := by
  unfold key
  rw [if_neg (by omega),Nat.add_sub_cancel_left]
  simp [Coordinates.read,hi]

private theorem rank_iff {ys rs : List Nat}
    (h : Compression.Ready (len x) (key x) [] ys rs)
    (i j : Nat) (hi : i < len x) (hj : j < len x) :
    Coordinates.read rs i = Coordinates.read rs j ↔ key x i = key x j := by
  obtain ⟨hi',he⟩ := h.rank i hi (by simp)
  obtain ⟨hj',hf⟩ := h.rank j hj (by simp)
  change rs.getD i 0 = rs.getD j 0 ↔ _
  constructor
  · intro hq
    rw [hq] at he
    exact he.symm.trans hf
  · intro hq
    rw [← hq] at hf
    have hh := he.trans hf.symm
    change ys.getD (rs.getD i 0) 0 = ys.getD (rs.getD j 0) 0 at hh
    have read (a : Nat) (ha : a < ys.length) : ys.getD a 0 = ys[a] := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha,Option.getD_some]
    have hh' := (read _ hi').symm.trans (hh.trans (read _ hj'))
    exact (List.getElem_inj h.sorted.nodup).mp hh'


theorem output_exact (hk : ∀ a ∈ x.2.1, a ≤ x.1) (hq : ∀ a ∈ x.2.2, a ≤ x.1) :
    output x = x.2.2.map (fun q => if q ∈ x.2.1 then 1 else 0) := by
  have hbound (i : Nat) (hi : i < len x) : key x i ≤ x.1 := by
    by_cases h : i < x.2.1.length
    · rw [key_left x i h]
      exact hk _ (List.getElem_mem h)
    · have hi' : i-x.2.1.length < x.2.2.length := by unfold len at hi; omega
      have he : i = x.2.1.length+(i-x.2.1.length) := by omega
      rw [he,key_right x _ hi']
      exact hq _ (List.getElem_mem hi')
  obtain ⟨ys,rs,he,hr⟩ := Compression.compress_spec len Prod.fst key x hbound
  unfold output ranking
  rw [he]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hj' : i < x.2.2.length := by simpa using hj
    let j := x.2.1.length+i
    have hlt : j < len x := by unfold j len; omega
    obtain ⟨hri,hval⟩ := hr.rank j hlt (by simp)
    change Coordinates.read rs j < ys.length at hri
    simp only [List.getElem_map,List.getElem_range,flag,counts,Radix.padded]
    let a := Coordinates.read rs j
    let ms := (List.range x.2.1.length).map (Coordinates.read rs)
    change (if Coordinates.read (FlatRuns.counts (ys.length,ms)) a=0 then 0 else 1) =
      if x.2.2[i] ∈ x.2.1 then 1 else 0
    rw [FlatRuns.counts_read (ys.length,ms) ⟨a,hri⟩]
    change (if ms.count a=0 then 0 else 1) = _
    have hm : a ∈ ms ↔ x.2.2[i] ∈ x.2.1 := by
      constructor
      · intro ha
        obtain ⟨k,hk,hke⟩ := List.mem_map.mp ha
        have hk' := List.mem_range.mp hk
        have hkr : k < len x := by unfold len; omega
        have hkey := (rank_iff x hr k j hkr hlt).mp hke
        rw [key_left x k hk',show key x j = x.2.2[i] from key_right x i hj'] at hkey
        rw [← hkey]
        exact List.getElem_mem hk'
      · intro hm
        obtain ⟨k,hk,hke⟩ := List.mem_iff_getElem.mp hm
        have hkr : k < len x := by unfold len; omega
        have hkey : key x k = key x j := by
          rw [key_left x k hk,show key x j = x.2.2[i] from key_right x i hj']
          exact hke
        exact List.mem_map.mpr ⟨k,List.mem_range.mpr hk,(rank_iff x hr k j hkr hlt).mpr hkey⟩
    by_cases ha : a ∈ ms
    · rw [if_pos (hm.mp ha),if_neg (by exact Nat.ne_of_gt (List.count_pos_iff.mpr ha))]
    · rw [if_neg (fun h => ha (hm.mpr h)),if_pos (List.count_eq_zero.mpr ha)]

end Engine.Library.SparseMembership
