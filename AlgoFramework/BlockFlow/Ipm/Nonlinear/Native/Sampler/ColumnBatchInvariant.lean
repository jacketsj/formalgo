import BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatchStep

/-!
# Previously initialized compact columns survive the next write

The physical heap prefix is a concatenation of disjoint compact
tree reservations, and the metadata rows use fixed six-word
intervals. Writing one new column therefore preserves every
previous column's represented heap and descriptor.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatch
open Formalgo Engine Engine.NativeReal BlockFlow.Impl
open BlockFlow.Ipm.Nonlinear.Cache BlockFlow.Rbcd SaddleSystem

def BuiltBefore {S : SaddleSystem} (a : Layout) (cols : Fin S.p → ColumnTree ℝ S.q)
    (j : Nat) (t : Memory) : Prop :=
  ∀ l : Fin S.p, l.val<j →
    HeapRep (a.heaps+span cols l.val) (cols l).len (cols l).tree.tree t ∧
    ColumnBuild.RecordRep (a.table+6*l.val) (a.heaps+span cols l.val)
      (a.keys+volume cols l.val) (cols l).len (S.colTotal l) t

-- Sketch: The selected column is supplied by the successful
-- local construction. Earlier heap intervals end before its
-- heap base, and earlier descriptor rows end before its row.
-- The universal array ordering excludes cross-region writes.
theorem BuiltBefore.advance {S : SaddleSystem} {r : Nat} {a : Layout}
    {cols : Fin S.p → ColumnTree ℝ S.q} {j : Fin S.p} {t u : Memory}
    (h : BuiltBefore a cols j.val t) (hf : Fits r a cols)
    (hheap : HeapRep (a.heaps+span cols j.val) (cols j).len (cols j).tree.tree u)
    (hrecord : ColumnBuild.RecordRep (a.table+6*j.val) (a.heaps+span cols j.val)
      (a.keys+volume cols j.val) (cols j).len (S.colTotal j) u)
    (hframe : PreservesOutside t u (stepCell r a cols j)) :
    BuiltBefore a cols (j.val+1) u := by
  intro l hl
  by_cases he : l=j
  · subst l
    exact ⟨hheap,hrecord⟩
  have hlt : l.val<j.val := by
    have hn : l.val≠j.val := fun h => he (Fin.ext h)
    omega
  obtain ⟨hprev,hprevRow⟩ := h l hlt
  have hspan : span cols (l.val+1)=span cols l.val+treeSpan (cols l).len :=
    prefix_succ (fun j => treeSpan (cols j).len) l
  have hspanle : span cols (l.val+1) ≤ span cols j.val :=
    prefix_mono (fun j => treeSpan (cols j).len) (by omega)
  have hlo := hf.workspace
  have hend := hf.ends
  have hk := hf.keys
  have hw := hf.weights
  have htable := hf.table
  have hj := j.isLt
  have hlp := l.isLt
  refine ⟨?_,?_⟩
  · intro d hd i hi
    have haddr := node_bound (a.heaps+span cols l.val) (cols l).len d i hd hi
    exact (hframe _ (by
      unfold stepCell ColumnBuild.treeCell
      rintro (hh | hh | hh) <;> omega)).trans (hprev d hd i hi)
  · have hobs (i : Nat) (hi : i<6) :
        u.read (a.table+6*l.val+i)=t.read (a.table+6*l.val+i) :=
      hframe _ (by unfold stepCell ColumnBuild.treeCell; rintro (hh | hh | hh) <;> omega)
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hprevRow
    exact ⟨(by simpa only [Nat.add_zero] using (hobs 0 (by decide)).trans h₀),
      (hobs 1 (by decide)).trans h₁,(hobs 2 (by decide)).trans h₂,
      (hobs 3 (by decide)).trans h₃,(hobs 4 (by decide)).trans h₄,(hobs 5 (by decide)).trans h₅⟩

end BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatch
