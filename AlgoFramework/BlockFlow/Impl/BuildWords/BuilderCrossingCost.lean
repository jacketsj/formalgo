import BlockFlow.Impl.BuildWords.BuilderCrossingVolume
import Engine.Library.FlatRuns.ExpandVolume

/-! The physical cut-geometry price is linear in actual input
incidence and cut volume, times the logarithmic membership compression
factor. This public source bound is sharper than the coarse machine
word selector's polynomial envelope. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.Library Engine.Library.FlatRuns BlockFlow.Spec

variable {n₀ m₀ J L K C₀ : Nat} (x : IpmIn ℚ n₀ m₀ J L K)

def sourceSpan : Nat := n₀+m₀+J+L+K+Build.incidenceVolume x+Build.memberVolume x+Point.volume x+1

def familyLog (_ : IpmIn ℚ n₀ m₀ J L K) : Nat := (L*(n₀+m₀+1)).log2+1

theorem incidence_length :
    (incidence (pack x C₀)).2.length=Build.incidenceVolume x := by
  simp [incidence,pack,BalanceBatch.segments,BalanceBatch.keyRows,Segments.encode_length,
    List.map_ofFn,Function.comp_def,List.sum_ofFn,Build.incidenceVolume]

theorem members_length :
    (members (pack x C₀)).2.length=Build.memberVolume x := by
  simp [members,pack,LoadBatch.segments,LoadBatch.keyRows,Segments.encode_length,
    List.map_ofFn,Function.comp_def,List.sum_ofFn,Build.memberVolume]

theorem cutMembers_length :
    (cutMembers (pack x C₀)).2.length=∑ k, (x.cuts k).length := by
  simp [cutMembers,pack,CutCrossingRep.memberRows,Segments.encode_length,
    List.map_ofFn,Function.comp_def,List.sum_ofFn]

theorem cutMemberVolume_le : (∑ k, (x.cuts k).length) ≤ Point.volume x := by
  have aux (rs : List (Fin (n₀+m₀))) :
      rs.length≤(rs.map (fun u => (vinc x u).length+2)).sum := by
    induction rs with
    | nil => simp
    | cons u rs ih =>
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  exact Finset.sum_le_sum (fun k _ => aux (x.cuts k))

theorem halfIncidence_volume :
    HalfIncidence.volume (HalfIncidence.pack x)=Build.incidenceVolume x := by
  let rs := BalanceBatch.keyRows x
  have he : HalfIncidence.expandInput (HalfIncidence.pack x) =
      (m₀+1,Segments.encode rs,Expand.rowQueries rs 0) := by
    simp [HalfIncidence.expandInput,HalfIncidence.rowQueries,HalfIncidence.pack,
      BalanceBatch.segments,rs,Expand.rowQueries]
  unfold HalfIncidence.volume
  rw [he,Expand.volume_rows]
  simp [rs,BalanceBatch.keyRows,List.length_flatten,List.map_ofFn,Function.comp_def,
    List.sum_ofFn,Build.incidenceVolume]

theorem topologyWork_pack_le : topologyWork (pack x C₀)≤24*sourceSpan x := by
  unfold topologyWork
  rw [incidence_length,cutMembers_length]
  have hcut := cutMemberVolume_le x
  have hi : (incidence (pack x C₀)).1.length=n₀ := by
    simp [incidence,pack,BalanceBatch.segments,BalanceBatch.keyRows]
  have hk : (cutMembers (pack x C₀)).1.length=L := by
    simp [cutMembers,pack,CutCrossingRep.memberRows]
  rw [hi,hk]
  change 3*(n₀+Build.incidenceVolume x+L+(∑ k, (x.cuts k).length))+3*m₀+21 ≤ _
  unfold sourceSpan
  omega

private theorem halfWork_le : HalfIncidence.work (HalfIncidence.pack x) ≤ 80*sourceSpan x := by
  unfold HalfIncidence.work
  rw [halfIncidence_volume]
  have hi : (HalfIncidence.pack x).2.2.2.1.length=n₀ := by
    simp [HalfIncidence.pack,BalanceBatch.segments,BalanceBatch.keyRows]
  rw [hi]
  change 42*(Build.incidenceVolume x+m₀)+16*n₀+2*(n₀+m₀)+60 ≤ _
  unfold sourceSpan
  omega

private theorem crossingShape (C₀ : Nat) :
    SparseCrossings.rowCount (CutCrossingWord.prepare (crossingInput (pack x C₀)))=L ∧
      SparseCrossings.nodeBase (CutCrossingWord.prepare (crossingInput (pack x C₀)))=n₀+m₀+1 := by
  rw [crossingInput_pack]
  constructor
  · simp [CutCrossingWord.prepare,CutCrossingWord.pack,SparseCrossings.rowCount,SparseCrossings.members,
      CutCrossingRep.memberRows]
  · rfl

set_option maxHeartbeats 4000000 in
-- Rewrite the exact sparse region charges at their represented source tables.
/-- Actual sparse crossing work including all raw-copy and
membership-join costs. -/
theorem crossingWork_pack_le :
    crossingWork (pack x C₀) ≤ 400*sourceSpan x*familyLog x := by
  let y := CutCrossingWord.prepare (crossingInput (pack x C₀))
  have hmem : SparseCrossings.memberVolume y ≤ Point.volume x :=
    (crossingMemberVolume (C₀ := C₀) x).le.trans (cutMemberVolume_le x)
  have hc : SparseCrossings.candidateVolume y ≤ 2*Point.volume x := crossingCandidateVolume_le x
  have htop := topologyWork_pack_le (C₀ := C₀) x
  have hhalf := halfWork_le x
  have hrow : SparseCrossings.rowCount y=L := (crossingShape x C₀).1
  have hbase : SparseCrossings.nodeBase y=n₀+m₀+1 := (crossingShape x C₀).2
  have hspan : 1 ≤ sourceSpan x := by unfold sourceSpan; omega
  have hlog : 1 ≤ familyLog x := by unfold familyLog; omega
  have hv : SparseCrossings.memberVolume y+SparseCrossings.candidateVolume y ≤ 3*sourceSpan x := by
    unfold sourceSpan
    omega
  have hl : L ≤ sourceSpan x := by unfold sourceSpan; omega
  have hw : SparseCrossings.work y ≤
      familyLog x*(5*(3*sourceSpan x)+18)+40*(3*sourceSpan x)+20*sourceSpan x+120 := by
    unfold SparseCrossings.work
    rw [hrow,hbase,← show familyLog x=(L*(n₀+m₀+1)).log2+1 from rfl]
    gcongr
  have he : (crossingInput (pack x C₀)).1=HalfIncidence.pack x :=
    congrArg Prod.fst (crossingInput_pack x (C₀ := C₀))
  unfold crossingWork CutCrossingWord.work
  rw [he]
  calc
    _ ≤ 24*sourceSpan x+(80*sourceSpan x+2+
      (familyLog x*(5*(3*sourceSpan x)+18)+40*(3*sourceSpan x)+20*sourceSpan x+120))+1 := by
        exact Nat.add_le_add_right (Nat.add_le_add htop (Nat.add_le_add (Nat.add_le_add_right hhalf 2) hw)) 1
    _ ≤ 400*sourceSpan x*familyLog x := by
      have h := Nat.mul_le_mul hspan hlog
      have h' := Nat.mul_le_mul_left (sourceSpan x) hlog
      have h'' := Nat.mul_le_mul_right (familyLog x) hspan
      nlinarith

end BlockFlow.Impl.BuildWords.BuilderFrame
