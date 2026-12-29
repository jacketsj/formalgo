import BlockFlow.Impl.Level.WordArena
import MachineKit.RowChanges

/-! Fixed arena allocations are preserved under arbitrary mask and
vertex replies. Array reads supply only values already present or
the default zero. Every scatter or partition uses bounded writes. -/
namespace BlockFlow.Impl.Level.WordArena
open Engine MachineKit.Control

-- Sketch: The copied source positions either name an existing cell
-- or default to zero, which fits every positive bound.
theorem read_values {M : Nat} (hm : 0<M) (x : Slice) (h : SizeOK M x.2) : ∀ v∈read x,v<M := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  exact SizeOK.nat_iff.mp (SizeOK.get (i := start x.1+i) h hm)

-- Sketch: Every visited leaf write uses the same bounded prefix.
theorem scatter_live {M : Nat} (x : Leaf) (hl : label x.1.1<M) (h : SizeOK M x.2) : SizeOK M (scatter x) := by
  have aux (is : List Nat) (s : List Nat) (hs : SizeOK M s) : SizeOK M (is.foldl (scatterStep x.1) s) := by
    induction is generalizing s with
    | nil => exact hs
    | cons i is ih => rw [List.foldl_cons]; exact ih _ (SizeOK.set hs (SizeOK.nat_iff.mpr hl))
  exact aux _ _ h

-- Sketch: The stable write loop stores only copied local vertices.
-- The two counters change no storage lengths or existing values.
theorem partition_live {M : Nat} (hm : 0<M) (x : Input) (hv : ∀ v∈x.1.2.1,v<M) (ha : SizeOK M x.2) : SizeOK M (partition x).2.2 := by
  have hg (i : Nat) : Coordinates.read x.1.2.1 i<M := by
    unfold Coordinates.read
    cases h : x.1.2.1[i]? with
    | none => exact hm
    | some v => exact hv v (List.mem_of_getElem? h)
  have aux (is : List Nat) (s : Acc) (hs : SizeOK M s.2.2) : SizeOK M (is.foldl (step x.1) s).2.2 := by
    induction is generalizing s with
    | nil => exact hs
    | cons i is ih =>
      rw [List.foldl_cons]
      apply ih
      unfold step
      split <;> exact SizeOK.set hs (SizeOK.nat_iff.mpr (hg i))
  exact aux _ _ ha

end BlockFlow.Impl.Level.WordArena
