import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.Data
import Engine.Library.FlatRuns.ExpandCorrect

/-! Exact member-key expansion and deduplication. The physical
event queries enumerate each distinct (cut, vertex) membership
once while the original packed member rows remain unchanged. -/

namespace BlockFlow.Impl.Finite.Outer.CutEventsWords
open Engine Engine.Library.FlatRuns

/-- Proof-only encoding of original cut and incidence rows. -/
def pack (n m : ℕ) (rs inc : List (List ℕ)) : Input :=
  ((n,m,rs.length),Segments.encode rs,Segments.encode inc)

/-- The actual first sparse expansion retains all original
member occurrences and their exact row labels. -/
-- Sketch: Query each represented packed source row once.
theorem memberKeys_pack (n m : ℕ) (rs inc : List (List ℕ)) :
    memberKeys (pack n m rs inc)=CSR.encodeRows (n+m+1) 0 rs := by
  change Expand.output (n+m+1,Segments.encode rs,(List.range rs.length).map (fun i => (i,i)))=_
  simpa [Expand.rowQueries] using Expand.output_rows (n+m+1) 0 rs

/-- A represented labeled member always lies in the public
radix bound. -/
-- Sketch: The member index is smaller than the radix,
-- and its cut index is within the source row range.
theorem memberKeys_bound (n m : ℕ) (rs inc : List (List ℕ))
    (hr : ∀ r∈rs,∀ u∈r,u<n+m) :
    ∀ k∈memberKeys (pack n m rs inc), k≤rs.length*(n+m+1) := by
  intro z hz
  rw [memberKeys_pack,CSR.mem_encodeRows] at hz
  obtain ⟨i,u,hu,rfl⟩ := hz
  have hv := hr _ (List.getElem_mem i.isLt) u hu
  simp only [Nat.zero_add]
  calc
    _ ≤ (i.val+1)*(n+m+1) := by rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ i.isLt

/-- Quotient and remainder give a unique primitive pair key. -/
-- Sketch: Reconstruct the original key by the common radix.
theorem decodeKey_injective (B : ℕ) :
    Function.Injective (fun z : ℕ => (z/B,z%B)) := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have ha := Nat.div_add_mod a B
  have hb := Nat.div_add_mod b B
  change a/B=b/B at h₁
  change a%B=b%B at h₂
  rw [h₁,h₂,hb] at ha
  exact ha.symm

/-- Distinct event-branch queries are exactly the members of
the original cut rows, including when those rows contain
repetitions. -/
-- Sketch: The sorted sparse run table enumerates every
-- distinct encoded membership once. Decode its two key fields.
theorem eventQueries_pack (n m : ℕ) (rs inc : List (List ℕ))
    (hr : ∀ r∈rs,∀ u∈r,u<n+m) :
    let qs := eventQueries (pack n m rs inc)
    qs.Nodup ∧ (∀ q, q∈qs ↔ ∃ k : Fin rs.length, q.1=k.val ∧ q.2∈rs[k.val]) := by
  intro qs
  let B := n+m+1
  let x := pack n m rs inc
  have hk : ∀ z∈(memberRunInput x).2, z≤(memberRunInput x).1 :=
    memberKeys_bound n m rs inc hr
  obtain ⟨ys,hys,hmem,hout⟩ := output_spec (memberRunInput x) hk
  have hqs : qs=ys.map (fun z => (z/B,z%B)) := by
    unfold qs eventQueries memberRuns
    rw [hout]
    simp [List.map_map,B,x,memberBase,pack,vertices,edges,Function.comp_def]
  rw [hqs]
  refine ⟨hys.nodup.map (decodeKey_injective B),fun q => ?_⟩
  constructor
  · intro hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    have hm := (hmem z).mp hz
    change z∈memberKeys x at hm
    rw [memberKeys_pack,CSR.mem_encodeRows] at hm
    obtain ⟨k,v,hv,rfl⟩ := hm
    have he := CSR.key_decode B k.val v (by unfold B; omega)
      (by unfold B; have := hr _ (List.getElem_mem k.isLt) v hv; omega)
    refine ⟨k,?_,?_⟩
    · change ((0+k.val)*B+v)/B=k.val
      simpa only [Nat.zero_add] using he.1
    · change ((0+k.val)*B+v)%B∈rs[k.val]
      rw [Nat.zero_add,he.2]
      exact hv
  · rintro ⟨k,hk,hq⟩
    refine List.mem_map.mpr ⟨k.val*B+q.2,?_,?_⟩
    · apply (hmem _).mpr
      change k.val*B+q.2∈memberKeys x
      rw [memberKeys_pack,CSR.mem_encodeRows]
      exact ⟨k,q.2,hq,by simp [B]⟩
    · have he := CSR.key_decode B k.val q.2 (by unfold B; omega)
        (by unfold B; have := hr _ (List.getElem_mem k.isLt) q.2 hq; omega)
      exact Prod.ext (he.1.trans hk.symm) he.2

end BlockFlow.Impl.Finite.Outer.CutEventsWords
