import BlockFlow.Impl.Hierarchy.MemberMachine
import BlockFlow.Impl.Hierarchy.SuffixCost
import Engine.Library.FlatRuns.ExpandVolume

/-! # Size and cost of the exact inverse table

Every layer partitions the vertex set. Hence L layers have
exactly LN memberships, even if a cut occurs in many layers.
-/

namespace BlockFlow.Impl.Hierarchy.MemberWords
open Engine Engine.Library
variable {N : ℕ}

theorem payload_size (ds : List (LayerData N)) :
    (SuffixWords.payload ds).length ≤ ds.length*N ∧
    (SuffixWords.payload ds).flatten.length = ds.length*N := by
  induction ds with
  | nil => simp [SuffixWords.payload]
  | cons d ds ih =>
    have he := d.partition.perm.length_eq
    have hn := d.partition.length_le
    rw [List.length_finRange] at he
    simp only [SuffixWords.payload,List.flatMap_cons,List.map_append,List.length_append,
      List.length_cons,Nat.succ_mul,List.flatten_append] at *
    rw [List.length_map, ← List.map_flatten (f := Fin.val) (L := d.partition.rows),
      List.length_map]
    simp only [List.length_map] at ih ⊢
    omega

theorem volume (rs : List (List ℕ)) :
    FamilyTranspose.volume (FamilyTranspose.source N rs) = rs.flatten.length := by
  open FamilyTranspose in
    simpa [FamilyTranspose.volume,expandInput,source,FamilyTranspose.base,table,queries,cutCount,vertexCount,
      FlatRuns.Expand.rowQueries] using FlatRuns.Expand.volume_rows (N+1) 0 rs

def budget (N L : ℕ) :=
  let V := L*N
  ((N*(V+1)+V).log2+1)*(5*V+18)+42*V+5*N+83

-- Sketch: The transpose's radix is one plus the actual
-- number of rows. Bound it by the exact membership volume.
theorem cost (s : PrefixData N) (c : ℕ) :
    indexPrice (SuffixWords.input s c,SuffixWords.familyTable s) ≤ budget N s.length := by
  let rs := FamilyTranspose.finiteRows (refinementDataPlan s).value.rows
  have hh := payload_size (refinementDataPlan s).value.layers
  rw [(refinementDataPlan s).value.length] at hh
  have hl : rs.length ≤ s.length*N := hh.1
  have hv : rs.flatten.length = s.length*N := hh.2
  have hb : N*(rs.length+1)+rs.length ≤ N*(s.length*N+1)+s.length*N :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right hl 1)) hl
  have hk : (N*(rs.length+1)+rs.length).log2 ≤ (N*(s.length*N+1)+s.length*N).log2 := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) hb
  have hm := Nat.mul_le_mul_right (5*(s.length*N)+18) (Nat.add_le_add_right hk 1)
  rw [indexPrice, request_eq]
  change 1 + FamilyTranspose.work (FamilyTranspose.source N rs) + (N+1+(2*N+3)+1) ≤ _
  rw [FamilyTranspose.work,volume,hv]
  simp only [FamilyTranspose.keyBound, FamilyTranspose.vertexCount, FamilyTranspose.radix,
    FamilyTranspose.cutCount,FamilyTranspose.source,budget]
  omega

theorem work_le (s : PrefixData N) (c : ℕ) (hc : FrameWords.Bounded c s) :
    work (SuffixWords.input s c) ≤ SuffixWords.budget N c s.length + budget N s.length := by
  rw [work,SuffixWords.exact_output s c hc]
  exact Nat.add_le_add (SuffixWords.work_le _) (cost s c)

end BlockFlow.Impl.Hierarchy.MemberWords
