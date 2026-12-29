import Engine.Library.SparseRows

/-! The sparse row builder preserves the exact ordered rows of
distinct labeled keys without allocating over the original row
universe. Its checked dictionary contains precisely the labels
of the nonempty groups. -/

namespace Engine.Library.SparseRows

open Engine Engine.Library

abbrev Group := Nat × List Nat

def encoded (B : Nat) (gs : List Group) : List Nat :=
  gs.flatMap (fun g => g.2.map (fun p => g.1*B+p))

structure Valid (B U : Nat) (gs : List Group) : Prop where
  labels : gs.Pairwise (fun a b => a.1 < b.1)
  row : ∀ g ∈ gs, g.1 ≤ U ∧ g.2 ≠ [] ∧ g.2.Pairwise (· < ·) ∧ ∀ p ∈ g.2,p < B

-- Sketch: Each group has strictly increasing payloads below
-- the radix. Distinct increasing row labels separate successive
-- groups, so the encoded cells form a strict total order.
theorem encoded_sorted {B U : Nat} {gs : List Group} (h : Valid B U gs) :
    (encoded B gs).Pairwise (· < ·) := by
  induction gs with
  | nil => simp [encoded]
  | cons g gs ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp h.labels
    have hg := h.row g (by simp)
    unfold encoded
    rw [List.flatMap_cons,List.pairwise_append]
    refine ⟨?_,ih ⟨ht,fun q hq => h.row q (List.mem_cons_of_mem _ hq)⟩,?_⟩
    · rw [List.pairwise_map]
      exact hg.2.2.1.imp (fun h => Nat.add_lt_add_left h _)
    · intro a ha b hb
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      obtain ⟨q,hq,hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨t,ht',rfl⟩ := List.mem_map.mp hb
      have hp' := hg.2.2.2 p hp
      have hleft : g.1*B+p < (g.1+1)*B := by rw [Nat.add_mul,Nat.one_mul]; omega
      have hright := Nat.mul_le_mul_right B (hh q hq)
      have hright' : (g.1+1)*B ≤ q.1*B := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (hh q hq))
      omega

-- Sketch: The distinct sorted dictionary of full cell keys
-- agrees with the strict canonical encoded group list.
theorem sorted_eq (x : Input) (gs : List Group) (h : Valid (radix x) (bound x) gs)
    (hm : ∀ a, a ∈ cells x ↔ a ∈ encoded (radix x) gs) :
    cells (sorted x) = encoded (radix x) gs := by
  have hk : ∀ a ∈ (sortInput x).2, a ≤ (sortInput x).1 := by
    intro a ha
    obtain ⟨g,hg,hp⟩ := List.mem_flatMap.mp ((hm a).mp ha)
    obtain ⟨p,hpMem,rfl⟩ := List.mem_map.mp hp
    have hg' := (h.row g hg).1
    have hp' := (h.row g hg).2.2.2 p hpMem
    have hm' := Nat.mul_le_mul_right (radix x) hg'
    change g.1*radix x+p ≤ bound x*radix x+radix x
    omega
  obtain ⟨ys,hs,hy,he⟩ := FlatRuns.output_spec (sortInput x) hk
  change (FlatRuns.output (sortInput x)).map Prod.fst = _
  rw [he,List.map_map]
  change ys.map id = _
  rw [List.map_id]
  have hh := encoded_sorted h
  apply List.Perm.eq_of_pairwise (fun a b _ _ hab hba => by omega) hs hh
  exact (List.perm_ext_iff_of_nodup hs.nodup hh.nodup).mpr (fun a => (hy a).trans (hm a))

-- Sketch: The quotient of every encoded cell is its group's
-- original label; the remainder recovers its payload.
theorem encoded_labels {B U : Nat} {gs : List Group} (hB : 0 < B) (h : Valid B U gs) :
    (encoded B gs).map (fun a => a/B) =
      gs.flatMap (fun g => List.replicate g.2.length g.1) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [encoded,List.flatMap_cons,List.map_append,List.map_map]
    change _ ++ (encoded B gs).map (fun a => a/B) = _
    rw [ih ⟨(List.pairwise_cons.mp h.labels).2,fun r hr => h.row r (List.mem_cons_of_mem _ hr)⟩]
    congr 1
    change _ = List.replicate g.2.length g.1
    rw [← List.map_const' (l := g.2)]
    apply List.map_congr_left
    intro p hp
    exact (FlatRuns.CSR.key_decode B g.1 p hB ((h.row g (by simp)).2.2.2 p hp)).1

theorem encoded_payload {B U : Nat} {gs : List Group} (hB : 0 < B) (h : Valid B U gs) :
    (encoded B gs).map (fun a => a%B) = (gs.map Prod.snd).flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [encoded,List.flatMap_cons,List.map_append,List.map_map,List.map_cons,List.flatten_cons]
    change _ ++ (encoded B gs).map (fun a => a%B) = _
    rw [ih ⟨(List.pairwise_cons.mp h.labels).2,fun r hr => h.row r (List.mem_cons_of_mem _ hr)⟩]
    congr 1
    calc
      _ = g.2.map id := List.map_congr_left (fun p hp =>
        (FlatRuns.CSR.key_decode B g.1 p hB ((h.row g (by simp)).2.2.2 p hp)).2)
      _ = _ := List.map_id _

-- Sketch: A group's original label occurs only in that
-- group's replicated segment, because the labels are distinct.
theorem label_count {gs : List Group} (h : gs.Pairwise (fun a b => a.1 < b.1))
    (i : Fin gs.length) :
    (gs.flatMap (fun g => List.replicate g.2.length g.1)).count gs[i.val].1 =
      gs[i.val].2.length := by
  induction gs with
  | nil => exact Fin.elim0 i
  | cons g gs ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp h
    cases i using Fin.cases with
    | zero =>
      have hz : g.1 ∉ gs.flatMap (fun q => List.replicate q.2.length q.1) := by
        intro hm
        obtain ⟨q,hq,hmem⟩ := List.mem_flatMap.mp hm
        have he := (List.mem_replicate.mp hmem).2
        exact (Nat.ne_of_lt (hh q hq)) he
      simp [List.flatMap_cons,List.count_append,List.count_replicate,List.count_eq_zero.mpr hz]
    | succ i =>
      have hne : g.1 ≠ gs[i.val].1 := Nat.ne_of_lt (hh _ (List.getElem_mem i.isLt))
      simp [List.flatMap_cons,List.count_append,List.count_replicate,hne,Ne.symm hne,ih ht i]

end Engine.Library.SparseRows
