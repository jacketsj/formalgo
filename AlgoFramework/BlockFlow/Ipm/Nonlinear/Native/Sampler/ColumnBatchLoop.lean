import BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatchInvariant

/-!
# Linear traversal of all compact columns

The real RAM loops until its actual remaining column count is
zero. Each iteration uses a local cost proportional to that
column's compact cardinality. The prefix-volume identity sums
these costs without dense column scans.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatch
open Formalgo Engine Engine.NativeReal BlockFlow.Impl
open BlockFlow.Ipm.Nonlinear.Cache BlockFlow.Rbcd SaddleSystem

def code (r : Nat) : Engine.NativeReal.Code := CodeFragment.repeatUntil (equal r (r+8)) (step r)

-- Sketch: The zero counter returns the full represented prefix.
-- Otherwise initialize one selected column, preserve the source
-- and earlier columns, then apply the induction hypothesis.
-- The exact prefix increment pays only for the current compact
-- cardinality; one native equality test is charged per step.
theorem loop_runs (r : Nat) {S : SaddleSystem} (a : Layout)
    (cols : Fin S.p → ColumnTree ℝ S.q) (hc : ∀ j, (cols j).Rep S j)
    (j k : Nat) (t : Memory) (hj : j+k=S.p)
    (h : Ready r a cols j t) (hf : Fits r a cols)
    (hsrc : SourceRep a cols t) (hb : BuiltBefore a cols j t) :
    ∃ u n, (code r).Runs sem t u n ∧ n ≤ 35*(volume cols S.p-volume cols j)+112*k+1 ∧
      BuiltBefore a cols S.p u ∧ SourceRep a cols u ∧
      PreservesOutside t u (writes r a cols) := by
  induction k generalizing j t with
  | zero =>
    have he : j=S.p := by omega
    subst j
    have ht : sem.exec (equal r (r+8)) t=(some true,t) := by
      apply equal_true
      rw [h.remaining,h.zero,Nat.sub_self,Nat.cast_zero]
    exact ⟨t,1,CodeFragment.until_stop ht,by simp,hb,hsrc,fun _ _ => rfl⟩
  | succ k ih =>
    let l : Fin S.p := ⟨j,by omega⟩
    have ht : sem.exec (equal r (r+8)) t=(some false,t) := by
      apply equal_false
      rw [h.remaining,h.zero]
      exact_mod_cast (show S.p-j≠0 by omega)
    obtain ⟨v,n,hv,hcost,hready,hheap,hrecord,hframe⟩ := step_runs r a cols hc l t h hf hsrc
    have hkeep := hframe.mono (stepCell_subset l)
    have hsrcV := hsrc.frame hf hkeep
    have hbV := hb.advance hf hheap hrecord hframe
    obtain ⟨u,m,hu,hwork,hfull,hsource,hrest⟩ := ih (j+1) v (by omega) hready hsrcV hbV
    refine ⟨u,n+m+1,CodeFragment.until_step ht hv hu,?_,hfull,hsource,
      fun i hi => (hrest i hi).trans (hkeep i hi)⟩
    have hvol : volume cols (j+1)=volume cols j+(cols l).len :=
      prefix_succ (fun l => (cols l).len) l
    have hm : volume cols (j+1) ≤ volume cols S.p := prefix_mono (fun l => (cols l).len) (by omega)
    omega

end BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatch
