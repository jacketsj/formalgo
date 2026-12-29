import BlockFlow.Ipm.Nonlinear.Native.Sampler.UpdateLoop
import BlockFlow.Ipm.Nonlinear.Cache.Tree

/-!
# Complete native set-leaf operation

Read the old leaf from the actual tree, compute its increment
from the supplied new scalar, and apply the verified physical
ancestor path. The resulting heap represents the exact cached
setLeafM state and touches only the selected ancestor addresses.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Set
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram
open BlockFlow.Impl BlockFlow.Ipm.Nonlinear.Cache

/-- Initialize the path controls and compute the original leaf
address. Runtime inputs occupy slots 0,1,3,4,15. -/
def initSet : Lines :=
  [.literal 2 1, .literal 5 1, .literal 6 2, .literal 7 0, .move 12 1,
   .binary 8 .add 0 1, .binary 8 .add 8 3]

def deltaLine : Lines := [.binary 13 .sub 15 9]

def setup : LocalCode.Block :=
  LocalCode.seq (LocalCode.seq (emit initSet) (readCell 9 8)) (emit deltaLine)

def set : LocalCode.Block := LocalCode.seq setup writePath

-- Sketch: Exact arithmetic on the runtime base, padded leaf
-- count and selected natural index yields the old leaf pointer.
theorem init_pointer (s : State) (B n : Nat) (i : Fin n)
    (hb : s 0=(B:ℝ)) (hl : s 1=(STLeafStart n:ℝ)) (hi : s 3=(i.val:ℝ)) :
    (run initSet s) 8=(nodeAddr B (STLevels n) i.val:ℝ) := by
  simp +decide [initSet,Descend.read_step,Step.target,Step.value,evalOp,
    hb,hl,hi,nodeAddr,STLeafStart,Nat.cast_add]

-- Sketch: The delta is computed only after physically reading
-- the old weight. Constant initialization leaves all input
-- controls intact and supplies the root, width and fuel.
theorem init_ready (s : State) (B n : Nat) (i : Fin n) (x old : ℝ)
    (hb : s 0=(B:ℝ)) (hl : s 1=(STLeafStart n:ℝ)) (hi : s 3=(i.val:ℝ))
    (hk : s 4=(STLevels n:ℝ)) (hx : s 15=x) :
    Ready (run deltaLine (Function.update (run initSet s) (9:Fin 16) old))
      B (STLevels n) 1 i.val (x-old) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp +decide [initSet,deltaLine,Descend.read_step,Step.target,Step.value,evalOp,
      Function.update_apply,hb,hl,hi,hk,hx,STLeafStart]

-- Sketch: Nine actual instructions initialize the controls and
-- form the leaf increment. Since the leaf is represented and
-- the tree invariant holds, its loaded value is the old weight.
theorem setup_runs (r B n : Nat) (s : State) (t : Memory)
    (st : SumTreeState ℝ n) (i : Fin n) (x : ℝ)
    (hb : s 0=(B:ℝ)) (hl : s 1=(STLeafStart n:ℝ)) (hi : s 3=(i.val:ℝ))
    (hk : s 4=(STLevels n:ℝ)) (hx : s 15=x)
    (hB : r+16≤B) (ht : (registers r).Rep s t)
    (hrep : HeapRep B n st.tree t) (hinv : STTreeInv n st.weights st.tree) :
    ∃ v u, (setup r).Runs sem t u 9 ∧ (registers r).Rep v u ∧
      Ready v B (STLevels n) 1 i.val (x-st.weights i) ∧
      PreservesOutside t u (registers r).contains := by
  obtain ⟨t₁,hr₁,hs₁,hf₁⟩ := emit_runs initSet s r t ht
  let a := nodeAddr B (STLevels n) i.val
  obtain ⟨t₂,hr₂,hs₂,hf₂⟩ := readCell_runs r a (run initSet s) t₁ hs₁ 9 8
    (init_pointer s B n i hb hl hi)
  have hp : i.val<STLeafStart n := i.isLt.trans (n_lt_STLeafStart n)
  have hcell : t₁.read a=st.weights i := by
    rw [hf₁ _ (bank_outside r _ (hB.trans (node_bound B n _ _ le_rfl hp).1))]
    change t.read (nodeAddr B (STLevels n) i.val)=_
    rw [hrep _ le_rfl _ hp,hinv _ le_rfl _ hp,STNodeSum_leaf,STLeafVal]
    rw [dif_pos i.isLt]
  rw [hcell] at hs₂
  obtain ⟨u,hu,hstate,hrest⟩ := emit_runs deltaLine
    (Function.update (run initSet s) (9:Fin 16) (st.weights i)) r t₂ hs₂
  exact ⟨_,u,(hr₁.thenDo hr₂).thenDo hu,hstate,init_ready s B n i x _ hb hl hi hk hx,
    fun a ha => (hrest a ha).trans ((hf₂ a ha).trans (hf₁ a ha))⟩

-- Sketch: Compute the actual old-leaf increment and run the
-- verified dyadic ancestor path. The existing setLeafM law
-- establishes the same canonical node values as the physical
-- updated heap.
theorem set_runs (r B n : Nat) (s : State) (t : Memory)
    (st : SumTreeState ℝ n) (i : Fin n) (x : ℝ)
    (hb : s 0=(B:ℝ)) (hl : s 1=(STLeafStart n:ℝ)) (hi : s 3=(i.val:ℝ))
    (hk : s 4=(STLevels n:ℝ)) (hx : s 15=x)
    (hB : r+16≤B) (ht : (registers r).Rep s t)
    (hrep : HeapRep B n st.tree t) (hinv : STTreeInv n st.weights st.tree) :
    let st' := BlockFlow.Spec.evalExact (setLeafM st i x)
    ∃ u, (set r).Runs sem t u (13*STLevels n+14) ∧ HeapRep B n st'.tree u ∧
      PreservesOutside t u (fun a => (registers r).contains a ∨ pathCell B n i a) := by
  obtain ⟨v,q,hq,hstate,hready,hframe⟩ := setup_runs r B n s t st i x
    hb hl hi hk hx hB ht hrep hinv
  have hprefix : PrefixRep B n st.weights (Function.update st.weights i x) 0 q :=
    prefix_initial (hrep.frame hframe hB) hinv
  obtain ⟨u,hu,hnew,hrest⟩ := writePath_runs r i x v q hB
    (i.isLt.trans (n_lt_STLeafStart n)) hready hstate hprefix
  obtain ⟨hw,htree⟩ := setLeafM_spec st i x hinv
  refine ⟨u,?_,?_,fun a ha => (hrest a ha).trans (hframe a (fun h => ha (.inl h)))⟩
  · simpa only [set,LocalCode.seq,show 9+(13*STLevels n+5)=13*STLevels n+14 by omega]
      using hq.thenDo hu
  · intro d hd j hj
    rw [htree _ hd _ hj,hw]
    exact hnew _ hd _ hj

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Set
