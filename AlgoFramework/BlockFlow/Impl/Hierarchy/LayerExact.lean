import BlockFlow.Impl.Hierarchy.LayerWords
import BlockFlow.Impl.Hierarchy.Stable

/-! # Exact dense ranks and rows from one compiled suffix step

The stable grouping determines the canonical dictionary. The
second sort has just one secondary key, so every CSR fiber
enumerates its members in increasing vertex order.
-/

namespace BlockFlow.Impl.Hierarchy.LayerWords

open Engine Engine.Library
variable {N : ℕ} (f : Fin N → ℕ)

def dictionary (f : Fin N → ℕ) : Compression.Table :=
  (Radix.padded N (List.ofFn (Stable.label f)), List.ofFn (Stable.rank f))

-- Sketch: Identify the encountered labels, then read each
-- compressed rank at the index of the corresponding label.
theorem compressed_exact (x : Input) (hn : n x = N)
    (he : ∀ v : Fin N, key x v.val = f v) (hb : ∀ v, f v ≤ bound x) :
    compressed x = dictionary f := by
  have hk : ∀ i, i < n x → key x i ≤ bound x := by
    intro i hi
    rw [he ⟨i,hn ▸ hi⟩]
    apply hb
  have hc : ∀ a, (∃ i < n x, key x i = a) ↔ ∃ j, Stable.label f j = a := by
    intro a
    rw [← Stable.covers, hn]
    exact ⟨fun ⟨i,h,h'⟩ => ⟨⟨i,h⟩,(he ⟨i,h⟩).symm.trans h'⟩,
      fun ⟨v,h⟩ => ⟨v.val,v.isLt,(he v).trans h⟩⟩
  obtain ⟨hd,hr⟩ := Compression.canonical n bound key x hk (Stable.strict f) hc
  refine Prod.ext (hd.trans (by rw [hn]; rfl)) ?_
  apply Coordinates.ext (n := N) ((Compression.compress_size n bound key x).2.2.trans hn)
    (List.length_ofFn)
  funext v
  obtain ⟨j,hj,hv⟩ := Stable.rank_label f v
  have hr' := hr v.val (by rw [hn]; exact v.isLt) j ((he v).trans hj.symm)
  rw [List.getD_eq_getElem?_getD, ← hv] at hr'
  change Coordinates.read (compressed x).2 v.val =
    Coordinates.read (List.ofFn (Stable.rank f)) v.val
  simpa [Coordinates.read, compressed] using hr'

def indexed (f : Fin N → ℕ) : IndexedSortCSR.Input :=
  ((Stable.groups f).length,1,List.ofFn fun v => (Stable.rank f v,0))

theorem groupInput_exact : groupInput (dictionary f) = indexed f := by
  simp only [dictionary,groupInput,groupKeys,Radix.padded,List.length_ofFn,indexed]
  congr 2
  apply List.ext_getElem <;> simp [Coordinates.read]
  intro i hi
  rw [dif_pos hi,Option.getD_some]

theorem indexed_valid : IndexedSortCSR.Valid (indexed f) := by
  refine ⟨Nat.zero_lt_one, ?_⟩
  intro p h
  obtain ⟨v,rfl⟩ := List.mem_ofFn.mp h
  obtain ⟨j,_,h⟩ := Stable.rank_label f v
  exact ⟨h ▸ j.isLt,Nat.zero_lt_one⟩

-- Sketch: Both lists have increasing, distinct vertices. A
-- physical position belongs to the fiber iff its rank names this row.
theorem fiber_eq (i : Stable.Index f) :
    IndexedSortCSR.fiber (indexed f) i.val 0 = (Stable.members f i).map Fin.val := by
  have hd : (Stable.members f i).Nodup :=
    groupPlan_nodup (keyRecords_nodup f) (List.get_mem (Stable.groups f) i)
  have hs : (IndexedSortCSR.fiber (indexed f) i.val 0).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
    (hs.imp le_of_lt)
  · rw [List.pairwise_map]
    exact Stable.members_sorted f i
  apply (List.perm_ext_iff_of_nodup hs.nodup (hd.map Fin.val_injective)).mpr
  intro j
  simp only [IndexedSortCSR.fiber, List.mem_filter,List.mem_range,decide_eq_true_eq,
    List.mem_map,Stable.mem_rank,IndexedSortCSR.len,indexed,List.length_ofFn]
  constructor
  · rintro ⟨hj,h⟩
    exact ⟨⟨j,hj⟩,by simpa [Coordinates.read,hj] using h,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v.isLt,by simp [Coordinates.read,hv]⟩

def rows (d : LayerData N) := d.partition.rows.map (List.map Fin.val)

theorem ordered_eq :
    IndexedSortCSR.orderedRows (indexed f) = rows (layerPlan f).value := by
  change (List.ofFn (fun i : Stable.Index f =>
    (List.ofFn (fun j : Fin 1 => IndexedSortCSR.fiber (indexed f) i.val j.val)).flatten)) =
    ((Stable.groups f).map Prod.snd).map (List.map Fin.val)
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn,List.getElem_map,List.ofFn_succ,List.ofFn_zero,
      List.flatten_cons,List.flatten_nil,List.append_nil]
    exact fiber_eq f ⟨i,hi⟩

-- Sketch: The first stage determines the dictionary and
-- original-index ranks. Stable grouping determines the CSR.
theorem exact_output (x : Input) (hn : n x = N)
    (he : ∀ v : Fin N, key x v.val = f v) (hb : ∀ v, f v ≤ bound x) :
    output x = (List.ofFn (Stable.rank f), Segments.encode (rows (layerPlan f).value)) := by
  rw [output,compressed_exact f x hn he hb,grouped,groupInput_exact,
    IndexedSortCSR.output_exact _ (indexed_valid f),ordered_eq]
  rfl

end BlockFlow.Impl.Hierarchy.LayerWords
