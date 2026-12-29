import BlockFlow.Ipm.Nonlinear.Native.Sampler.Dispatch

/-!
# Complete native two-level cached sampling

Perform the actual top tree traversal and the physical direct-axis
or compact-column dispatch. The result is exactly the cached
selectM method and hence the saddle-system sel2 law. Only the
fixed register workspace is writable.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection
open Formalgo Engine Engine.NativeReal BlockFlow.Impl BlockFlow.Spec
open BlockFlow.Ipm.Nonlinear.Cache BlockFlow.Rbcd SaddleSystem

/-- The complete physical two-level draw. -/
def select (r : Nat) : Engine.NativeReal.Code := (top r).thenDo (dispatch r)

-- Sketch: The top draw leaves the outer pair and metadata controls
-- unchanged. Dispatch reads that actual option word and at most
-- one compact column descriptor and heap. Both programs preserve
-- all represented tree and key arrays.
theorem select_runs (r : Nat) {N p q D cap Btop : Nat} (a : Columns p)
    (d : Data ℝ N p q) (cols : Fin p → ColumnTree ℝ q)
    (st : BlockFlow.Ipm.Nonlinear.Cache.State ℝ N p q) (B : ℝ) (x : Fin D × Fin D)
    (s : Control) (t : Memory)
    (h : Inputs s Btop p q D a.table B x)
    (hB : r+32≤Btop) (ho : ColumnsOutside r a) (ht : (workspace r).Rep s t)
    (hrep : HeapRep Btop (p+q+p) st.tree.tree t) (hcols : ColumnsRep a cols d.colTotal t)
    (hi : STTreeInv (p+q+p) st.tree.weights st.tree.tree)
    (hw : ∀ k, 0 ≤ st.tree.weights k)
    (hc : ∀ j, STTreeInv (cols j).len (cols j).tree.weights (cols j).tree.tree)
    (hcw : ∀ j k, 0 ≤ (cols j).tree.weights k) (hcap : ∀ j, (cols j).len≤cap) :
    ∃ u n, (select r).Runs sem t u n ∧
      n≤9*(STLevels (p+q+p)+STLevels cap)+104 ∧
      u.read (r+12)=(Descend.pickWord (evalExact (selectM d cols st B x)):ℝ) ∧
      PreservesOutside t u (workspace r).contains := by
  obtain ⟨v,hv,hout,hkeep,hframe⟩ := top_runs r h hB ht hrep hi hw
  let sv : Control := fun j => v.read (r+j.val)
  have hstate : (workspace r).Rep sv v := fun _ => rfl
  obtain ⟨u,n,hu,hcost,hresult,hrest⟩ := dispatch_runs (cap:=cap) r a cols d.colTotal x.2
    (drawSpec st.tree.weights (((x.1.val:ℝ)+1)*B/D)) sv v hout
    ((hkeep 7 (by decide)).trans h.prices)
    ((hkeep 8 (by decide)).trans h.blocks)
    ((hkeep 4 (by decide)).trans h.denom)
    ((hkeep 6 (by decide)).trans h.second)
    ((hkeep 9 (by decide)).trans h.columns)
    hstate ho (hcols.frame ho hframe) hc hcw hcap
  refine ⟨u,9*STLevels (p+q+p)+25+n,hv.thenDo hu,by omega,?_,
    fun a ha => (hrest a ha).trans (hframe a ha)⟩
  rwa [model_eval d cols st B x hi hw hc hcw]

-- Sketch: The maintained cache invariant provides the top tree
-- weights and nonnegativity; each compact column representation
-- provides its own nonnegative weights. Apply the physical draw
-- and the existing exact two-level saddle sampling law.
theorem select_spec (r : Nat) {S : SaddleSystem} {D cap Btop : Nat} [NeZero D]
    (a : Columns S.p) (data : Data ℝ S.N S.p S.q)
    (cols : Fin S.p → ColumnTree ℝ S.q)
    (st : BlockFlow.Ipm.Nonlinear.Cache.State ℝ S.N S.p S.q) {rvec vvec}
    (B : ℝ) (x : Fin D × Fin D) (s : Control) (t : Memory)
    (hd : data.Rep S) (hc : ∀ j, (cols j).Rep S j) (hst : st.Rep S rvec vvec)
    (hRate : 0<B) (h : Inputs s Btop S.p S.q D a.table B x)
    (hB : r+32≤Btop) (ho : ColumnsOutside r a) (ht : (workspace r).Rep s t)
    (hrep : HeapRep Btop (S.p+S.q+S.p) st.tree.tree t)
    (hcols : ColumnsRep a cols data.colTotal t) (hcap : ∀ j, (cols j).len≤cap) :
    ∃ u n, (select r).Runs sem t u n ∧
      n≤9*(STLevels (S.p+S.q+S.p)+STLevels cap)+104 ∧
      u.read (r+12)=(Descend.pickWord (S.sel2 B D rvec vvec x):ℝ) ∧
      PreservesOutside t u (workspace r).contains := by
  have hw : ∀ k, 0 ≤ st.tree.weights k := by
    rw [hst.leaf_eq]
    exact leafWeight_nonneg S rvec vvec
  have hcw (j : Fin S.p) (k : Fin (cols j).len) : 0≤(cols j).tree.weights k := by
    rw [(hc j).weight]
    exact mBlock_nonneg S _ _
  obtain ⟨u,n,hu,hcost,hout,hframe⟩ := select_runs (cap:=cap) r a data cols st B x s t
    h hB ho ht hrep hcols hst.tree_inv hw (fun j => (hc j).tree) hcw hcap
  exact ⟨u,n,hu,hcost,by rwa [selectM_spec hd hc hst hRate x] at hout,hframe⟩

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection
