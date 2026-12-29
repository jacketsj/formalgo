import BlockFlow.Ipm.Nonlinear.Native.Sampler.DescendStep

/-!
# Physical heap descent agrees with the original level-index tree

One actual body is reused until the fuel cell reaches zero.
Every descent uses the original stored node sums. The invariant
relates the heap index to the level-position indices used in
the existing mathematical sampler.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Descend
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode BlockFlow.Impl

/-- Runtime-sized descent with a fixed finite control graph. -/
def code : LocalCode.Block := fun r =>
  CodeFragment.repeatUntil (equal (r+4) (r+7)) (step r)

-- Sketch: The next level doubles both the dyadic level offset
-- and the left child position. A valid parent has two valid children.
theorem child_geometry {n k pos : Nat} (hk : k+1≤STLevels n)
    (hp : pos<2^(STLevels n-(k+1))) :
    2*(2^(STLevels n-(k+1))+pos)=2^(STLevels n-k)+2*pos ∧
      2*pos+1<2^(STLevels n-k) := by
  rw [show STLevels n-k=STLevels n-(k+1)+1 by omega,pow_succ]
  omega

-- Sketch: At each step, the doubled heap index addresses the
-- left child of the currently represented level-position node.
-- The native transition chooses exactly the same residual and
-- child as modelDescend. Induction maintains the valid index,
-- original tree representation and the complete physical frame.
theorem runs (r : Nat) {B n : Nat} {tree : Nat → Nat → ℝ}
    (k pos : Nat) (u : ℝ) (s : State) (t : Memory)
    (hk : k≤STLevels n) (hp : pos<2^(STLevels n-k))
    (hB : r+16≤B) (hs : Ready s B n k (2^(STLevels n-k)+pos) u)
    (ht : (registers r).Rep s t) (hrep : HeapRep B n tree t) :
    let z := modelDescend tree (STLevels n) k pos u
    ∃ v q, (code r).Runs sem t q (9*k+1) ∧ (registers r).Rep v q ∧
      Ready v B n 0 (STLeafStart n+z.1) z.2 ∧ z.1<STLeafStart n ∧
      HeapRep B n tree q ∧ PreservesOutside t q (registers r).contains := by
  induction k generalizing pos u s t with
  | zero =>
    have hf : sem.exec (equal (r+4) (r+7)) t = (some true,t) := by
      apply equal_true
      rw [show t.read (r+4)=s 4 from ht (4:Fin 16),
        show t.read (r+7)=s 7 from ht (7:Fin 16),hs.fuel,hs.zero]
      norm_num
    refine ⟨s,t,CodeFragment.until_stop hf,ht,?_,?_,hrep,fun _ _ => rfl⟩
    · simpa only [modelDescend,Nat.sub_zero,STLeafStart] using hs
    · simpa only [modelDescend,Nat.sub_zero,STLeafStart] using hp
  | succ k ih =>
    have hf : sem.exec (equal (r+4) (r+7)) t = (some false,t) := by
      apply equal_false
      rw [show t.read (r+4)=s 4 from ht (4:Fin 16),show t.read (r+7)=s 7 from ht (7:Fin 16),hs.fuel,hs.zero]
      exact_mod_cast (show k+1≠0 by omega)
    obtain ⟨hidx,hchild⟩ := child_geometry hk hp
    have hleft : t.read (B+2*(2^(STLevels n-(k+1))+pos))=tree (STLevels n-k) (2*pos) := by
      rw [hidx]
      simpa only [nodeAddr,Nat.add_assoc] using hrep (STLevels n-k) (by omega) (2*pos) (by omega)
    obtain ⟨v,w,hw,hr,hready,hframe⟩ := step_runs r hs hB t ht
    rw [hleft] at hready
    let left := tree (STLevels n-k) (2*pos)
    let child := if u≤left then 2*pos else 2*pos+1
    have hchild' : child<2^(STLevels n-k) := by unfold child; split <;> omega
    have hi : nextIndex (2^(STLevels n-(k+1))+pos) u left=2^(STLevels n-k)+child := by
      unfold nextIndex child
      split <;> omega
    have hready' : Ready v B n k (2^(STLevels n-k)+child) (nextResidual u left) := by
      change Ready v B n k (nextIndex (2^(STLevels n-(k+1))+pos) u left) (nextResidual u left) at hready
      rwa [hi] at hready
    obtain ⟨z,q,hq,hz,hout,hbound,hrep',hrest⟩ := ih child (nextResidual u left) v w
      (by omega) hchild' hready' hr (hrep.frame hframe hB)
    have hmodel : modelDescend tree (STLevels n) (k+1) pos u =
        modelDescend tree (STLevels n) k child (nextResidual u left) := by
      by_cases he : u≤left <;> simp [modelDescend,child,nextResidual,left,he]
    refine ⟨z,q,?_,hz,?_,?_,hrep',fun a ha => (hrest a ha).trans (hframe a ha)⟩
    · simpa only [code,show 8+(9*k+1)+1=9*(k+1)+1 by omega] using CodeFragment.until_step hf hw hq
    · simpa only [hmodel] using hout
    · simpa only [hmodel] using hbound

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Descend
