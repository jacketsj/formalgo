import BlockFlow.Ipm.Nonlinear.Native.Sampler.UpdateStep
import BlockFlow.Ipm.Nonlinear.Native.Sampler.DescendLoop

/-!
# Logarithmic in-place update of the unique enclosing path

The selected leaf index decomposes into current node position and
relative offset. At every level the exact physical write changes
the one enclosing node. The partial canonical-sum representation
then advances one level. The final leaf write completes the new
tree without a full rebuild.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Set
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode BlockFlow.Impl

/-- Writable tree addresses for the selected leaf's ancestor path. -/
def pathCell (B n : Nat) (i : Fin n) (a : Nat) : Prop :=
  ∃ d≤STLevels n, a=nodeAddr B d (i.val/2^(STLevels n-d))

/-- Runtime ancestor traversal, stopping just before the leaf. -/
def code : LocalCode.Block := fun r =>
  CodeFragment.repeatUntil (equal (r+4) (r+7)) (step r)

/-- Include the final write of the leaf itself. -/
def writePath : LocalCode.Block := LocalCode.seq code addNode

-- Sketch: At positive remaining fuel, update precisely the current
-- enclosing interval and advance the position/offset decomposition.
-- Induct down the dyadic levels while retaining the physical frame.
theorem walk_runs (r : Nat) {B n : Nat} {w : Fin n → ℝ} (i : Fin n) (x : ℝ)
    (k pos off : Nat) (s : State) (t : Memory)
    (hk : k≤STLevels n) (hp : pos<2^(STLevels n-k))
    (hoff : off<2^k) (hdecomp : i.val=pos*2^k+off)
    (hB : r+16≤B)
    (hs : Ready s B k (2^(STLevels n-k)+pos) off (x-w i))
    (ht : (registers r).Rep s t)
    (hrep : PrefixRep B n w (Function.update w i x) (STLevels n-k) t) :
    ∃ v q, (code r).Runs sem t q (13*k+1) ∧ (registers r).Rep v q ∧
      Ready v B 0 (STLeafStart n+i.val) 0 (x-w i) ∧
      PrefixRep B n w (Function.update w i x) (STLevels n) q ∧
      PreservesOutside t q (fun a => (registers r).contains a ∨ pathCell B n i a) := by
  induction k generalizing pos off s t with
  | zero =>
    have hoff' : off=0 := by simpa using hoff
    have hpos : pos=i.val := by simpa [hoff'] using hdecomp.symm
    have hf : sem.exec (equal (r+4) (r+7)) t=(some true,t) := by
      apply equal_true
      rw [show t.read (r+4)=s 4 from ht (4:Fin 16),
        show t.read (r+7)=s 7 from ht (7:Fin 16),hs.fuel,hs.zero]
      norm_num
    exact ⟨s,t,CodeFragment.until_stop hf,ht,
      by simpa only [Nat.sub_zero,STLeafStart,hpos,hoff'] using hs,
      by simpa only [Nat.sub_zero] using hrep,fun _ _ => rfl⟩
  | succ k ih =>
    have hf : sem.exec (equal (r+4) (r+7)) t=(some false,t) := by
      apply equal_false
      rw [show t.read (r+4)=s 4 from ht (4:Fin 16),
        show t.read (r+7)=s 7 from ht (7:Fin 16),hs.fuel,hs.zero]
      exact_mod_cast (show k+1≠0 by omega)
    let d := STLevels n-(k+1)
    have hdepth : STLevels n-d=k+1 := by unfold d; omega
    have hparent : pos=i.val/2^(STLevels n-d) := by
      rw [hdepth]
      exact ancestor_of_offset hdecomp hoff
    obtain ⟨hwidx,hchild⟩ := Descend.child_geometry hk hp
    obtain ⟨v,u,hu,hstate,hready,hval,hframe⟩ := step_runs r hs hB t ht
    have hcell : B+(2^(STLevels n-(k+1))+pos)=nodeAddr B d pos := by
      unfold nodeAddr d
      omega
    rw [hcell] at hval hframe
    have hrep' := hrep.advance (r:=r) (d:=d) (pos:=pos) (x:=x) (i:=i)
      (by unfold d; omega) hp hparent hB hval hframe
    let child := if off<2^k then 2*pos else 2*pos+1
    have hc : child<2^(STLevels n-k) := by unfold child; split <;> omega
    have hnext : nextIndex (2^(STLevels n-(k+1))+pos) off k=2^(STLevels n-k)+child := by
      unfold nextIndex child
      split <;> omega
    rw [hnext] at hready
    have hnrep : PrefixRep B n w (Function.update w i x) (STLevels n-k) u := by
      have he : d+1=STLevels n-k := by unfold d; omega
      rwa [he] at hrep'
    have hcgeom : i.val=child*2^k+nextOffset off k ∧ nextOffset off k<2^k :=
      child_offset hdecomp hoff
    obtain ⟨z,q,hq,hz,hout,hfinal,hrest⟩ :=
      ih child (nextOffset off k) v u (by omega) hc hcgeom.2 hcgeom.1 hready hstate hnrep
    refine ⟨z,q,?_,hz,hout,hfinal,fun a ha => (hrest a ha).trans (hframe a ?_)⟩
    · simpa only [code,show 12+(13*k+1)+1=13*(k+1)+1 by omega] using CodeFragment.until_step hf hu hq
    · rintro (hh | hh)
      · exact ha (.inl hh)
      · exact ha (.inr ⟨d,by unfold d; omega,by rw [← hparent]; exact hh⟩)

-- Sketch: After walking the internal levels, the remaining node
-- is exactly the originally selected leaf. One more indexed
-- increment completes the canonical array.
theorem writePath_runs (r : Nat) {B n : Nat} {w : Fin n → ℝ}
    (i : Fin n) (x : ℝ) (s : State) (t : Memory)
    (hB : r+16≤B) (hi : i.val<STLeafStart n)
    (hs : Ready s B (STLevels n) 1 i.val (x-w i))
    (ht : (registers r).Rep s t)
    (hrep : PrefixRep B n w (Function.update w i x) 0 t) :
    ∃ u, (writePath r).Runs sem t u (13*STLevels n+5) ∧
      HeapRep B n (STNodeSum n (Function.update w i x)) u ∧
      PreservesOutside t u (fun a => (registers r).contains a ∨ pathCell B n i a) := by
  obtain ⟨v,q,hq,hstate,hready,hprefix,hframe⟩ := walk_runs r i x (STLevels n) 0 i.val
    s t le_rfl (by simp) hi (by simp) hB
    (by simpa using hs) ht (by simpa using hrep)
  obtain ⟨_,u,hu,_,_,hval,hrest⟩ :=
    addNode_runs r B (STLeafStart n+i.val) (x-w i) v q hready.base
      hready.index hready.delta hB hstate
  have hcell : B+(STLeafStart n+i.val)=nodeAddr B (STLevels n) i.val := by
    unfold nodeAddr STLeafStart
    omega
  rw [hcell] at hval hrest
  have hnew := hprefix.advance (r:=r) (d:=STLevels n) (pos:=i.val) (x:=x) (i:=i)
    le_rfl hi (by simp) hB hval hrest
  refine ⟨u,?_,hnew.finished,fun a ha => (hrest a ?_).trans (hframe a ha)⟩
  · simpa only [writePath,LocalCode.seq,show 13*STLevels n+1+4=13*STLevels n+5 by omega]
      using hq.thenDo hu
  · rintro (hh | hh)
    · exact ha (.inl hh)
    · apply ha
      right
      exact ⟨STLevels n,le_rfl,by simpa using hh⟩

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Set
