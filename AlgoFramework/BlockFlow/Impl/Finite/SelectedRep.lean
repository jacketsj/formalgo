import BlockFlow.Impl.Finite.ScatterRep
import BlockFlow.Impl.Finite.SamplerRep
import BlockFlow.Ipm.Driver.GridPriceTree
import Engine.FixedGridSelectedStep

/-!
# Selected finite transition on the maintained heap and records

The selected arithmetic call is the original finite transition.
The same emitted records restore the exact mutable-state view and
update the top sampler heap. All leaf and cache changes are
accounted for by the previous sparse patch lemmas.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData BlockFlow.Ipm.Driver
open Engine.FixedGrid Engine.FixedGrid.Storage
open Engine.NaturalMassTree BlockFlow.Gen.NaturalSampler

variable {S : SaddleSystem}

def shapeFor (S : SaddleSystem) (h N : Nat) : Shape := (S.p,S.q,h,N)

/-- The retained state represents the finite numerical state, its exact
stopping norm and its mutable sampling tree. -/
structure StateRep (d : SysData ℝ S.N S.p S.q) (n h N : Nat)
    (s : Mutable) (st : FiniteState S) : Prop where
  dynamic : DynamicRep n s.1 st
  top : TopTreeRep d n (tree (shapeFor S h N) s) st

private theorem batch_length (ps : List Patch) (h N : Nat) (t : List Nat) :
    (batch (ps,h,N,t)).length=t.length := by
  induction ps generalizing t with
  | nil => rfl
  | cons p rest ih =>
    change (batch (rest,h,N,replace (h,N,t,p.1,p.2))).length=t.length
    rw [ih,replace_length]

/-- A price-only selected call preserves the full finite storage invariant. -/
theorem priceStep_rep (a : ScalarData S) {d : SysData ℝ S.N S.p S.q}
    {n h N : Nat} {s : Static} (hs : StaticRep a d n s)
    {t : Mutable} {st : FiniteState S} (ht : StateRep d n h N t st)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (j : Fin S.p) :
    StateRep d n h N (priceStep (s,parameters a R k g n U ss Bmin Bmax,
      shapeFor S h N,t,j.val)) (finiteStep a d R k g n U ss Bmin Bmax st (Fin.castAdd S.q j)) := by
  let x : SelectedInput := (s,parameters a R k g n U ss Bmin Bmax,shapeFor S h N,t,j.val)
  let out := selectedPriceOutput x
  let next := finiteStep a d R k g n U ss Bmin Bmax st (Fin.castAdd S.q j)
  have he : out = Updates.priceUpdate
      (j.val,finitePredInput S R k n st.1 st.2 j,finiteColumnTotal S n j) := by
    unfold out selectedPriceOutput selectedPriceInput x
    rw [priceInput_eq hs ht.dynamic R k g U ss Bmin Bmax j]
  have hdyn := priceScatter_rep a hs ht.dynamic R k g U ss Bmin Bmax j
  change StateRep d n h N (applyPrice (shapeFor S h N) t out) next
  refine ⟨hdyn,⟨ht.top.power,ht.top.fit,?_,?_⟩⟩
  · change 2*N≤(applyPrice (shapeFor S h N) t out).2.length
    rw [applyPrice_heap,batch_length]
    exact ht.top.size
  · change Valid (applyPrice (shapeFor S h N) t out).2
      (padded (finiteLeafWeights S d n next.1 next.2)) h 1 0
    rw [applyPrice_heap,he]
    exact finitePrice_tree_valid a d R k g n U ss Bmin Bmax st j h N t.2
      ht.top.power ht.top.size ht.top.fit ht.top.valid

/-- A block-selected call preserves records, norm and the complete
top-tree invariant using only the supported emitted writes. -/
theorem blockStep_rep (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {n h N : Nat} {s : Static} (hs : StaticRep a d n s)
    {t : Mutable} {st : FiniteState S} (ht : StateRep d n h N t st)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (i : Fin S.q) :
    StateRep d n h N (blockStep (s,parameters a R k g n U ss Bmin Bmax,
      shapeFor S h N,t,S.p+i.val)) (finiteStep a d R k g n U ss Bmin Bmax st (Fin.natAdd S.p i)) := by
  let x : SelectedInput := (s,parameters a R k g n U ss Bmin Bmax,shapeFor S h N,t,S.p+i.val)
  let out := selectedBlockOutput x
  let next := finiteStep a d R k g n U ss Bmin Bmax st (Fin.natAdd S.p i)
  have hi : selectedBlock x=i.val := by simp [selectedBlock,x,shapeFor]
  have he : out=BlockTransition.transition (finiteTransitionInput a d R k g n U ss Bmin Bmax st i) := by
    unfold out selectedBlockOutput blockRequest
    rw [hi]
    exact congrArg BlockTransition.transition (gather_eq hs ht.dynamic R k g U ss Bmin Bmax i)
  let arg : BlockWrite := (shapeFor S h N,(blockAt s i.val).1,i.val,out,t)
  have harg : blockWriteInput x=arg := by
    unfold blockWriteInput blockCoordinate arg
    rw [hi]
  change StateRep d n h N (applyBlock (blockWriteInput x)) next
  rw [harg]
  refine ⟨?_,⟨ht.top.power,ht.top.fit,?_,?_⟩⟩
  · rw [applyBlock_dynamic]
    dsimp only [arg]
    rw [he,← gather_eq hs ht.dynamic R k g U ss Bmin Bmax i]
    exact blockScatter_rep a hd hs ht.dynamic R k g U ss Bmin Bmax i
  · change 2*N≤(applyBlock arg).2.length
    rw [applyBlock_heap,batch_length]
    exact ht.top.size
  · change Valid (applyBlock arg).2 (padded (finiteLeafWeights S d n next.1 next.2)) h 1 0
    rw [applyBlock_heap]
    dsimp only [arg]
    rw [he]
    exact finiteTransition_tree_valid a hd R k g n U ss Bmin Bmax st i h N t.2
      ht.top.power ht.top.size ht.top.fit ht.top.valid

/-- Selecting any valid option invokes exactly its corresponding
finite-state transition, preserving the same shared representation. -/
theorem selectedStep_rep (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {n h N : Nat} {s : Static} (hs : StaticRep a d n s)
    {t : Mutable} {st : FiniteState S} (ht : StateRep d n h N t st)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (l : Fin (S.p + S.q)) :
    StateRep d n h N (selectedStep (s,parameters a R k g n U ss Bmin Bmax,
      shapeFor S h N,t,l.val)) (finiteStep a d R k g n U ss Bmin Bmax st l) := by
  refine Fin.addCases (motive := fun l =>
    StateRep d n h N (selectedStep (s,parameters a R k g n U ss Bmin Bmax,
      shapeFor S h N,t,l.val)) (finiteStep a d R k g n U ss Bmin Bmax st l)) ?_ ?_ l
  · intro j
    unfold selectedStep
    change StateRep d n h N
      (if j.val<S.p then priceStep _ else _) _
    rw [if_pos j.isLt]
    exact priceStep_rep a hs ht R k g U ss Bmin Bmax j
  · intro i
    unfold selectedStep
    change StateRep d n h N
      (if S.p+i.val<S.p then priceStep _ else
        if S.p+i.val<S.p+S.q then blockStep _ else _) _
    rw [if_neg (by omega),if_pos (by omega)]
    exact blockStep_rep a hd hs ht R k g U ss Bmin Bmax i

end BlockFlow.Impl.Finite
