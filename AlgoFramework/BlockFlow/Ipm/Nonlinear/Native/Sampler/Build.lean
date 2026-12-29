import BlockFlow.Ipm.Nonlinear.Native.Sampler.BuildLeaves
import BlockFlow.Ipm.Nonlinear.Cache.Tree

/-!
# Complete linear-time physical sum tree construction

The actual input weights occupy a contiguous array. Two native
scans materialize the original and padded leaves. The subsequent
descending internal-node scan builds the entire heap. The result
represents the existing loadLeavesM state, and its physical
allocation and work are linear in the declared leaf count.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Build
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram
open BlockFlow.Impl BlockFlow.Ipm.Nonlinear.Cache

def initAbove : Lines :=
  [.literal 5 1, .literal 6 2, .literal 7 0, .binary 2 .sub 1 5]

def loadTree (r : Nat) : Engine.NativeReal.Code :=
  ((leaves r).thenDo (emit initAbove r)).thenDo (code r)

-- Sketch: Padded leaf count is positive. Thus subtracting one
-- initializes its final internal heap index by exact subtraction.
theorem initialized (s : State) (B n : Nat)
    (hb : s 0=(B:ℝ)) (hl : s 1=(STLeafStart n:ℝ)) :
    Ready (run initAbove s) B (STLeafStart n-1) := by
  have hp : 1≤STLeafStart n := Nat.succ_le_of_lt (by unfold STLeafStart; positivity)
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp +decide [initAbove,Descend.read_step,Step.target,Step.value,evalOp,
      hb,hl,Nat.cast_sub hp]

-- Sketch: Build the physical leaves and the internal heap.
-- Each traversal is linear in the original or padded leaf
-- count. The existing loadLeavesM law supplies the same
-- canonical node sums as this physical construction.
theorem loadTree_runs (r B n S : Nat) (w : Fin n → ℝ) (s : State) (t : Memory)
    (hb : s 0=(B:ℝ)) (hl : s 1=(STLeafStart n:ℝ)) (hn : s 3=(n:ℝ)) (hs : s 4=(S:ℝ))
    (hB : r+16≤B) (hS : r+16≤S) (hdis : S+n≤B ∨ B+treeSpan n≤S)
    (ht : (registers r).Rep s t) (hweights : ∀ j : Fin n, t.read (S+j.val)=w j) :
    let st := BlockFlow.Spec.evalExact (loadLeavesM w)
    ∃ u k, (loadTree r).Runs sem t u k ∧ k≤31*n+42 ∧ HeapRep B n st.tree u ∧
      PreservesOutside t u (fun a => (registers r).contains a ∨ (B≤a ∧ a<B+treeSpan n)) := by
  obtain ⟨v,hv,hleaf,hbase,hL,hframe⟩ := leaves_runs r B n S w s t hb hl hn hs hB hS hdis ht hweights
  let sv : State := fun j => v.read (r+j.val)
  have hrep : (registers r).Rep sv v := fun _ => rfl
  obtain ⟨q,hq,hstate,hrest⟩ := emit_runs initAbove sv r v hrep
  have hready := initialized sv B n hbase hL
  have hleaf' (j : Nat) (hj : j<STLeafStart n) :
      q.read (nodeAddr B (STLevels n) j)=STLeafVal n w j :=
    (hrest _ (bank_outside r _ (hB.trans (node_bound B n _ _ le_rfl hj).1))).trans (hleaf j hj)
  have hp : 0<STLeafStart n := by unfold STLeafStart; positivity
  obtain ⟨u,hu,hnew,hbuild⟩ := runs r B n (STLeafStart n-1) w (run initAbove sv) q hB
    (by omega) hready hstate (above_initial B n w q hleaf')
  obtain ⟨hw,htree⟩ := loadLeavesM_spec w
  refine ⟨u,5*n+3*(STLeafStart n-n)+11+4+(10*(STLeafStart n-1)+1),?_,?_,?_,?_⟩
  · exact (hv.thenDo hq).thenDo hu
  · have hL := STLeafStart_le n
    omega
  · intro d hd j hj
    rw [htree _ hd _ hj,hw]
    exact hnew d hd j hj
  · intro a ha
    have hbank : ¬(registers r).contains a := fun h => ha (.inl h)
    have hout : ¬(B≤a ∧ a<B+treeSpan n) := fun h => ha (.inr h)
    apply (hbuild a ?_).trans ((hrest a hbank).trans (hframe a ?_))
    · rintro (hh | hh)
      · exact hbank hh
      · exact hout (by unfold treeSpan; omega)
    · rintro (hh | hh)
      · exact hbank hh
      · exact hout (by unfold treeSpan leafCell at *; omega)

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Build
