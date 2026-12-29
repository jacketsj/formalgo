import BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnRecord

/-!
# Complete native compact-column initialization

Construct the heap from actual compact weight storage, then
materialize its actual descriptor, including the root total.
Both arrays have explicit address reservations and the original
key and weight arrays can be retained by the caller.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBuild
open Formalgo Engine Engine.NativeReal BlockFlow.Impl
open BlockFlow.Ipm.Nonlinear.Cache BlockFlow.Rbcd SaddleSystem Finset
open Selection (Control workspace outside)

def buildColumn (r : Nat) : Engine.NativeReal.Code := (heap r).thenDo (record r)

-- Sketch: Build the physical compact heap, use its represented
-- root to publish the total, and write the six-word descriptor.
-- The heap and descriptor reservations are disjoint, so the
-- complete represented tree survives metadata publication.
theorem buildColumn_runs (r : Nat) {B K W n R : Nat} (w : Fin n → ℝ) (s : Control) (t : Memory)
    (h : Inputs s B K W n R) (hB : r+32≤B) (hW : r+32≤W) (hR : r+32≤R)
    (hsrc : W+n≤B ∨ B+treeSpan n≤W) (hrow : R+6≤B ∨ B+treeSpan n≤R)
    (ht : (workspace r).Rep s t) (hweights : ∀ j : Fin n, t.read (W+j.val)=w j) :
    let st := BlockFlow.Spec.evalExact (loadLeavesM w)
    ∃ u k, (buildColumn r).Runs sem t u k ∧ k≤35*n+96 ∧
      HeapRep B n st.tree u ∧ RecordRep R B K n (∑ j, w j) u ∧
      PreservesOutside t u (fun a => (workspace r).contains a ∨ treeCell B n a ∨ (R≤a ∧ a<R+6)) := by
  obtain ⟨v,k,hv,hcost,hheap,hkeep,hL,hl,hframe⟩ := heap_runs r w s t h hB hW hsrc ht hweights
  let sv : Control := fun j => v.read (r+j.val)
  have hstate : (workspace r).Rep sv v := fun _ => rfl
  have hinput : Inputs sv B K W n R :=
    ⟨(hkeep 0 (by decide)).trans h.tree,(hkeep 1 (by decide)).trans h.keys,
      (hkeep 2 (by decide)).trans h.weights,(hkeep 3 (by decide)).trans h.count,
      (hkeep 4 (by decide)).trans h.row⟩
  obtain ⟨hwt,hinv⟩ := loadLeavesM_spec w
  have hroot := HeapRep.total hheap hinv
  rw [hwt] at hroot
  obtain ⟨u,hu,hrecord,hrest⟩ := record_runs r sv v hinput hL hl hroot hB hR hstate
  refine ⟨u,k+43,hv.thenDo hu,by omega,?_,hrecord,?_⟩
  · intro d hd j hj
    have haddr := node_bound B n d j hd hj
    exact (hrest _ (by
      rintro (hh | hh)
      · exact outside r _ (hB.trans haddr.1) hh
      · omega)).trans (hheap d hd j hj)
  · intro a ha
    have hno : ¬((workspace r).contains a ∨ (R≤a ∧ a<R+6)) := by
      rintro (hh | hh)
      · exact ha (.inl hh)
      · exact ha (.inr (.inr hh))
    have hno' : ¬((workspace r).contains a ∨ treeCell B n a) := by
      rintro (hh | hh)
      · exact ha (.inl hh)
      · exact ha (.inr (.inl hh))
    exact (hrest a hno).trans (hframe a hno')

-- Sketch: The compact key map is injective by its increasing
-- order, and every omitted block has zero weight. Summing over
-- the represented keys gives the original complete column total.
theorem column_total {S : SaddleSystem} {j : Fin S.p} {c : ColumnTree ℝ S.q}
    (hc : c.Rep S j) : (∑ k, c.tree.weights k)=S.colTotal j := by
  classical
  rw [hc.weight]
  unfold SaddleSystem.colTotal
  calc
    _ = ∑ i ∈ univ.image c.keys.get, S.mBlock i j :=
      (sum_image (fun _ _ _ _ h => hc.ordered.injective h)).symm
    _ = _ := sum_subset (subset_univ _) (by
      intro i hi hnone
      exact hc.support i (fun k he => hnone (mem_image.mpr ⟨k,mem_univ _,he⟩)))

-- Sketch: The existing compressed column invariant supplies the
-- weight and key model. The physically rebuilt tree therefore
-- has the identical node values, and the root total equals the
-- original uncompressed column sum.
theorem representedColumn_runs (r : Nat) {S : SaddleSystem} {j : Fin S.p}
    {c : ColumnTree ℝ S.q} {B K W R : Nat}
    (hc : c.Rep S j) (s : Control) (t : Memory)
    (h : Inputs s B K W c.len R) (hB : r+32≤B) (hW : r+32≤W)
    (hR : r+32≤R) (hK : r+32≤K)
    (hsrc : W+c.len≤B ∨ B+treeSpan c.len≤W) (hrow : R+6≤B ∨ B+treeSpan c.len≤R)
    (hkeyHeap : K+c.len≤B ∨ B+treeSpan c.len≤K)
    (hkeyRow : K+c.len≤R ∨ R+6≤K)
    (ht : (workspace r).Rep s t) (hweights : ∀ k : Fin c.len, t.read (W+k.val)=c.tree.weights k)
    (hkeys : ∀ k : Fin c.len, t.read (K+k.val)=((c.keys.get k).val:ℝ)) :
    ∃ u k, (buildColumn r).Runs sem t u k ∧ k≤35*c.len+96 ∧
      HeapRep B c.len c.tree.tree u ∧ RecordRep R B K c.len (S.colTotal j) u ∧
      (∀ k : Fin c.len, u.read (K+k.val)=((c.keys.get k).val:ℝ)) ∧
      PreservesOutside t u (fun a => (workspace r).contains a ∨ treeCell B c.len a ∨ (R≤a ∧ a<R+6)) := by
  obtain ⟨u,k,hu,hcost,hheap,hrecord,hframe⟩ :=
    buildColumn_runs r c.tree.weights s t h hB hW hR hsrc hrow ht hweights
  obtain ⟨hw,hi⟩ := loadLeavesM_spec c.tree.weights
  refine ⟨u,k,hu,hcost,?_,by rwa [column_total hc] at hrecord,?_,hframe⟩
  · intro d hd l hl
    rw [hc.tree _ hd _ hl,← hw,← hi _ hd _ hl]
    exact hheap _ hd _ hl
  · intro k
    exact (hframe _ (by
      rintro (hh | hh | hh)
      · exact outside r _ (by omega) hh
      · unfold treeCell at hh
        have := k.isLt
        omega
      · have := k.isLt
        omega)).trans (hkeys k)

end BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBuild
