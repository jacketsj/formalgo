import BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatchAdvance

/-!
# Build one sparse column during the actual outer scan

The prepared compact input invokes the verified physical column
builder. The published descriptor is read to advance the heap
allocation cursor. The step's writable cells are precisely the
workspace and the selected disjoint metadata/heap reservations.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatch
open Formalgo Engine Engine.NativeReal BlockFlow.Impl
open BlockFlow.Ipm.Nonlinear.Cache BlockFlow.Rbcd SaddleSystem

/-- Writable cells of a single column initialization. -/
def stepCell {p q : Nat} (r : Nat) (a : Layout) (cols : Fin p → ColumnTree ℝ q)
    (j : Fin p) (i : Nat) : Prop :=
  (r ≤ i ∧ i<r+48) ∨ ColumnBuild.treeCell (a.heaps+span cols j.val) (cols j).len i ∨
    (a.table+6*j.val ≤ i ∧ i<a.table+6*j.val+6)

-- Sketch: The selected prefix and its next endpoint are within
-- the total volume/span; this places both written intervals
-- inside the public output reservations.
theorem stepCell_subset {p q r : Nat} {a : Layout} {cols : Fin p → ColumnTree ℝ q}
    (j : Fin p) (i : Nat) (h : stepCell r a cols j i) : writes r a cols i := by
  have hs := prefix_succ (fun j => treeSpan (cols j).len) j
  have hm := prefix_mono (fun j => treeSpan (cols j).len) (show j.val+1 ≤ p from j.isLt)
  have hj := j.isLt
  change span cols (j.val+1)=span cols j.val+treeSpan (cols j).len at hs
  change span cols (j.val+1) ≤ span cols p at hm
  rcases h with h | h | h
  · exact .inl h
  · right
    right
    unfold ColumnBuild.treeCell at h
    omega
  · right
    left
    omega

/-- One actual end-table read, compact heap/descriptor build and
cursor advance. -/
def step (r : Nat) : Engine.NativeReal.Code :=
  ((prepare r).thenDo (ColumnBuild.buildColumn (r+16))).thenDo (advance r)

-- Sketch: Compute the next compact source slices by actual
-- cursor arithmetic. The public ordered array reservations
-- discharge every local heap/descriptor and source disjointness
-- condition. Then execute column construction and cursor advance.
theorem step_runs (r : Nat) {S : SaddleSystem} (a : Layout)
    (cols : Fin S.p → ColumnTree ℝ S.q) (hc : ∀ j, (cols j).Rep S j)
    (j : Fin S.p) (t : Memory) (h : Ready r a cols j.val t)
    (hf : Fits r a cols) (hsrc : SourceRep a cols t) :
    ∃ u k, (step r).Runs sem t u k ∧ k ≤ 35*(cols j).len+111 ∧
      Ready r a cols (j.val+1) u ∧
      HeapRep (a.heaps+span cols j.val) (cols j).len (cols j).tree.tree u ∧
      ColumnBuild.RecordRep (a.table+6*j.val) (a.heaps+span cols j.val)
        (a.keys+volume cols j.val) (cols j).len (S.colTotal j) u ∧
      PreservesOutside t u (stepCell r a cols j) := by
  let B := a.heaps+span cols j.val
  let K := a.keys+volume cols j.val
  let W := a.weights+volume cols j.val
  let R := a.table+6*j.val
  have hvs : volume cols (j.val+1)=volume cols j.val+(cols j).len :=
    prefix_succ (fun j => (cols j).len) j
  have hvm : volume cols (j.val+1) ≤ volume cols S.p :=
    prefix_mono (fun j => (cols j).len) j.isLt
  have hlo := hf.workspace
  have he := hf.ends
  have hkey := hf.keys
  have hweight := hf.weights
  have hrow := hf.table
  have hj := j.isLt
  have hB : r+48 ≤ B := by unfold B; omega
  have hK : r+48 ≤ K := by unfold K; omega
  have hW : r+48 ≤ W := by unfold W; omega
  have hR : r+48 ≤ R := by unfold R; omega
  have hWB : W+(cols j).len ≤ B := by unfold W B; omega
  have hRB : R+6 ≤ B := by unfold R B; omega
  have hKB : K+(cols j).len ≤ B := by unfold K B; omega
  have hKR : K+(cols j).len ≤ R := by unfold K R; omega
  obtain ⟨v,s,hv,hstate,hinput,hready,hend,hprep⟩ := prepare_runs r a cols j t h hsrc
  have hsrcV := hsrc.frame hf (hprep.mono (by
    intro i hi
    left
    exact hi))
  obtain ⟨w,k,hw,hcost,hheap,hrecord,_,hbuild⟩ :=
    ColumnBuild.representedColumn_runs (r+16) (hc j) s v hinput (by omega) (by omega)
      (by omega) (by omega) (.inl hWB) (.inl hRB) (.inl hKB) (.inl hKR) hstate
      (hsrcV.weights j) (hsrcV.keys j)
  have hkeep (i : Nat) (hi : i<16) : w.read (r+i)=v.read (r+i) := hbuild _ (by
    rintro (hh | hh | hh)
    · change r+16 ≤ r+i ∧ r+i<r+16+32 at hh
      omega
    · unfold ColumnBuild.treeCell at hh
      omega
    · omega)
  have hreadyW := hready.keep (fun i hi => hkeep i (by omega))
  have hendW := (hkeep 10 (by decide)).trans hend
  obtain ⟨u,hu,hnew,hfinal⟩ := advance_runs r a cols j w hreadyW hendW hrecord.2.1 (by omega)
  have hheapU : HeapRep B (cols j).len (cols j).tree.tree u := by
    intro d hd l hl
    exact (hfinal _ (bank_outside r _ (by have := (node_bound B _ d l hd hl).1; omega))).trans
      (hheap d hd l hl)
  have hrecordU : ColumnBuild.RecordRep R B K (cols j).len (S.colTotal j) u := by
    have hobs (i : Nat) : u.read (R+i)=w.read (R+i) := hfinal _ (bank_outside r _ (by omega))
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hrecord
    exact ⟨(by simpa [B] using (hobs 0).trans h₀),(hobs 1).trans h₁,(hobs 2).trans h₂,
      (hobs 3).trans h₃,(hobs 4).trans h₄,(hobs 5).trans h₅⟩
  refine ⟨u,6+k+9,(hv.thenDo hw).thenDo hu,by omega,hnew,hheapU,hrecordU,?_⟩
  intro i hi
  have h₁ : ¬(registers r).contains i := by
    intro hh
    apply hi
    left
    change r ≤ i ∧ i<r+16 at hh
    omega
  have h₂ : ¬(workspace r).contains i := fun hh => hi (.inl hh)
  have h₃ : ¬((Selection.workspace (r+16)).contains i ∨
      ColumnBuild.treeCell B (cols j).len i ∨ (R ≤ i ∧ i<R+6)) := by
    rintro (hh | hh | hh)
    · apply hi
      left
      change r+16 ≤ i ∧ i<r+16+32 at hh
      omega
    · exact hi (.inr (.inl hh))
    · exact hi (.inr (.inr hh))
  exact (hfinal i h₁).trans ((hbuild i h₃).trans (hprep i h₂))

end BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatch
