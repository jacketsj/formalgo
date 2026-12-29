import BlockFlow.Impl.Finite.ReadoutWords.Potential
import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.Source
import BlockFlow.Impl.Finite.OuterPotential

/-! Link the physically aggregated exact signed potentials to
the source outer readout. The query table's distinct (cut,vertex)
pairs supply exactly each source transposed membership once.
Since signed addition is exact and canonical, its order can be
changed without changing any observed signed word. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine Engine.FixedGrid Engine.Library BlockFlow.Impl

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

/-- Primitive query table for signed scatter on the actual
distinct cut memberships. -/
def potentialWordsInput (q : Fin L → Parts) : PotentialWords.Input :=
  (n+m,CutEventsWords.eventQueries (CutEventsWords.sourceInput x),List.ofFn q)

/-- The actual distinct query list has exactly the original
cut membership relation after reading its finite row index. -/
-- Sketch: Substitute the represented primitive source input
-- and apply the deduplicated member-query theorem.
theorem sourceQueries_spec :
    let qs := CutEventsWords.eventQueries (CutEventsWords.sourceInput x)
    qs.Nodup ∧ ∀ q,q∈qs ↔ ∃ k : Fin L,q.1=k.val ∧ q.2∈(x.cuts k).map Fin.val := by
  intro qs
  unfold qs
  rw [CutEventsWords.sourceInput_rep]
  obtain ⟨hn,hm⟩ := CutEventsWords.eventQueries_pack n m (CutEventsWords.sourceMembers x)
    (CutEventsWords.incidenceRows (Point.original x) (Point.midpoint (n:=n)))
    (CutEventsWords.sourceMembers_bound x)
  refine ⟨hn,fun q => (hm q).trans ?_⟩
  constructor
  · rintro ⟨k,hk,hmem⟩
    have hk' : k.val<L := by simpa [CutEventsWords.sourceMembers] using k.isLt
    refine ⟨⟨k.val,hk'⟩,hk,?_⟩
    simpa [CutEventsWords.sourceMembers] using hmem
  · rintro ⟨k,hk,hmem⟩
    refine ⟨⟨k.val,by simp [CutEventsWords.sourceMembers]⟩,hk,?_⟩
    simp [CutEventsWords.sourceMembers,hmem]

/-- Selecting one vertex's actual unique query entries gives
the same set of cut indices as the source transposed row. -/
-- Sketch: Both lists are duplicate free. Their membership
-- equivalence is precisely sourceQueries_spec, so they are
-- permutations independently of their observation order.
theorem potentialQueries_perm (u : Fin (n+m)) :
    let qs := CutEventsWords.eventQueries (CutEventsWords.sourceInput x)
    ((qs.filter (fun q => decide (q.2=u.val))).map Prod.fst).Perm
      ((Buckets.row (Buckets.transpose x.cuts) u).map Fin.val) := by
  intro qs
  let a := (qs.filter (fun q => decide (q.2=u.val))).map Prod.fst
  let b := (Buckets.row (Buckets.transpose x.cuts) u).map Fin.val
  have hs := sourceQueries_spec x
  have hn : a.Nodup := by
    unfold a
    apply List.Nodup.map_on _ (hs.1.filter _)
    intro z hz w hw h
    have hz' := (List.mem_filter.mp hz).2
    have hw' := (List.mem_filter.mp hw).2
    simp only [decide_eq_true_eq] at hz' hw'
    exact Prod.ext h (hz'.trans hw'.symm)
  have hm : b.Nodup := by
    unfold b
    rw [Buckets.row_transpose]
    exact ((List.nodup_finRange _).filter _).map Fin.val_injective
  apply (List.perm_ext_iff_of_nodup hn hm).mpr
  intro k
  constructor
  · intro hk
    obtain ⟨q,hq,hkey⟩ := List.mem_map.mp hk
    obtain ⟨hqs,hu⟩ := List.mem_filter.mp hq
    obtain ⟨j,hj,hmem⟩ := (hs.2 q).mp hqs
    have hu' : q.2=u.val := by simpa using hu
    have hv : u∈x.cuts j := by
      rw [hu'] at hmem
      simpa [List.mem_map,Fin.val_inj] using hmem
    unfold b
    rw [Buckets.row_transpose]
    exact List.mem_map.mpr ⟨j,by simp [hv],hj.symm.trans hkey⟩
  · intro hk
    unfold b at hk
    rw [Buckets.row_transpose] at hk
    obtain ⟨j,hj,hkey⟩ := List.mem_map.mp hk
    have hu : u∈x.cuts j := by simpa using hj
    have hq : (j.val,u.val)∈qs := (hs.2 _).mpr
      ⟨j,rfl,List.mem_map.mpr ⟨u,hu,rfl⟩⟩
    exact List.mem_map.mpr ⟨(j.val,u.val),by simp [hq],hkey⟩

/-- The source signed summation always returns a canonical word. -/
-- Sketch: Empty sum is zero; each step normalizes the signed addition.
theorem sumSigned_canonical {A : Type} (q : A → Parts) (xs : List A) :
    canonical (sumSignedPlan q xs).value := by
  cases xs with
  | nil => simp [sumSignedPlan,Charged.free,canonical]
  | cons j js => exact normalize_canonical _

/-- The actual source potential is also canonical. -/
-- Sketch: Its indexed row callback is precisely sumSignedPlan.
theorem potential_canonical (q : Fin L → Parts) (u : Fin (n+m)) :
    canonical (potentialPlan x.cuts q).value[u.val] := by
  simp only [potentialPlan,Charged.thenDo_value,Buckets.transposePlan_value,tabulatePlan_value,Vector.getElem_ofFn]
  exact sumSigned_canonical _ _

/-- Sum a weighted selected query list with a single vertex
predicate, dropping all zero terms. -/
-- Sketch: Induct over the supplied query list.
theorem selected_sum (qs : List (ℕ × ℕ)) (u : ℕ) (f : ℕ → ℝ) :
    (qs.map (fun q => if q.2=u then f q.1 else 0)).sum =
      (((qs.filter (fun q => decide (q.2=u))).map Prod.fst).map f).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    by_cases h : q.2=u <;> simp [h,ih]

/-- Exact equality of every primitive signed potential word
with the existing represented outer price-update potential. -/
-- Sketch: The scatter is canonical and its exact signed sum
-- follows by permuting the selected query indices into the
-- source's transposed membership order. Compare signed values.
theorem potentialWords_entry (q : Fin L → Parts) (u : Fin (n+m)) :
    Coordinates.read (PotentialWords.output (potentialWordsInput x q)) u.val=
      (potentialPlan x.cuts q).value[u.val] := by
  let z := potentialWordsInput x q
  let qs := CutEventsWords.eventQueries (CutEventsWords.sourceInput x)
  apply FlatRuns.SignedSums.canonical_eq_raw
  · exact FlatRuns.SignedSums.read_canonical
      (n+m,PotentialWords.records z) u
  · exact potential_canonical x q u
  · change raw (Coordinates.read (FlatRuns.SignedSums.output (n+m,PotentialWords.records z)) u.val)=_
    rw [FlatRuns.SignedSums.read_raw (n+m,PotentialWords.records z) u]
    unfold PotentialWords.records
    rw [List.map_map]
    change (qs.map (fun r => if r.2=u.val then raw (Coordinates.read (List.ofFn q) r.1) else 0)).sum=_
    rw [selected_sum qs u.val (fun i => raw (Coordinates.read (List.ofFn q) i))]
    have hperm := (potentialQueries_perm x u).map (fun i => raw (Coordinates.read (List.ofFn q) i))
    rw [hperm.sum_eq]
    simp only [potentialPlan,Charged.thenDo_value,Buckets.transposePlan_value,
      tabulatePlan_value,Vector.getElem_ofFn]
    have hraw := sumSignedPlan_value q 1 (Buckets.row (Buckets.transpose x.cuts) u)
    simp only [value,Nat.cast_one,div_one] at hraw
    calc
      _ = (List.map (fun k => raw (q k)) (Buckets.row (Buckets.transpose x.cuts) u)).sum := by
        rw [List.map_map]
        apply congrArg List.sum
        apply List.map_congr_left
        intro k _
        simp [Coordinates.read,k.isLt]
      _ = _ := hraw.symm

end BlockFlow.Impl.Finite.Outer
