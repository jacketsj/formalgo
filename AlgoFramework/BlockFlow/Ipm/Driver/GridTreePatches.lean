import BlockFlow.Ipm.Driver.GridTransition
import BlockFlow.Rbcd.Scalar.GridSampler.Selector
import Engine.NaturalMassTreeBatch

/-! Apply the selected block's reported exact leaf numerators to the
maintained sampler tree. The writes cover only the singleton block
leaf and the two leaves of each supported price column. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow BlockFlow.Impl BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData BlockFlow.Gen.NaturalSampler
open Engine.FixedGrid Engine.FixedGrid.Price Engine.NaturalMassTree Finset
variable {S : SaddleSystem}

/-- Actual tree requests from the local finite transition output. -/
def blockPatches (p q i : Nat) (out : Updates.BlockOutput) : List Engine.NaturalMassTree.Patch :=
  (p+i,out.2) :: out.1.flatMap fun z => [(z.1,z.2.2.2.1),(p+q+z.1,z.2.2.2.2)]

/-- Each supported price column contributes two distinct leaf keys. -/
def blockKeys (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (i : Fin S.q) : List Nat :=
  (S.p+i.val) :: (List.ofFn fun l : Fin (d.rowLen (d.coord i)) =>
    (d.rowCol (d.coord i) l).val).flatMap fun j => [j,S.p+S.q+j]

private theorem keys_bounds (d : SysData ℝ S.N S.p S.q) (i : Fin S.q) {j : Nat}
    (h : j ∈ blockKeys S d i) : j < S.p+S.q+S.p := by
  unfold blockKeys at h
  rcases List.mem_cons.mp h with h | h
  · subst j; omega
  · obtain ⟨l,hl,hj⟩ := List.mem_flatMap.mp h
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> omega

private theorem supported_keys {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    (i : Fin S.q) (j : Fin S.p) (hm : S.M (d.coord i) j ≠ 0) :
    j.val ∈ blockKeys S d i ∧ S.p+S.q+j.val ∈ blockKeys S d i := by
  obtain ⟨l,hl⟩ := (hd.2.2.2.1 _ _).mp hm
  have hk : j.val ∈ (List.ofFn fun l : Fin (d.rowLen (d.coord i)) =>
      (d.rowCol (d.coord i) l).val) := List.mem_ofFn.mpr ⟨l,congrArg Fin.val hl⟩
  unfold blockKeys
  exact ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j.val,hk,by simp⟩),
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j.val,hk,by simp⟩)⟩

private theorem patchWeights_keys (keys : List Nat) (w w' : Nat → Nat) :
    patchWeights w (keys.map fun i => (i,w' i)) = fun i => if i ∈ keys then w' i else w i := by
  induction keys generalizing w with
  | nil => simp [patchWeights]
  | cons a rest ih =>
    unfold patchWeights
    simp only [List.map_cons,List.foldl_cons]
    change patchWeights (Function.update w a (w' a)) (rest.map fun i => (i,w' i)) = _
    rw [ih]
    funext i
    by_cases hi : i ∈ rest
    · simp [hi]
    · by_cases he : i=a
      · subst i; simp [hi]
      · simp [hi,he,Function.update_of_ne he]

/-- The finite transition emits exactly the new weights for its sparse
leaf keys. This checks both the index and weight of every write. -/
theorem finiteTransition_patches (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    (R : ℝ) (k g n : Nat) (U s Bmin Bmax : ℝ) (st : FiniteState S) (i : Fin S.q) :
    let next := finiteStep a d R k g n U s Bmin Bmax st (Fin.natAdd S.p i)
    let weights := padded (finiteLeafWeights S d n next.1 next.2)
    blockPatches S.p S.q i.val (BlockTransition.transition (finiteTransitionInput a d R k g n U s Bmin Bmax st i)).2 =
      (blockKeys S d i).map (fun j => (j,weights j)) := by
  intro next weights
  rw [finiteTransition_eq a hd]
  dsimp only
  unfold blockPatches blockKeys
  simp only [List.map_cons,List.map_flatMap]
  have hb : weights (S.p+i.val) = blockLeaf n (next.1 (d.coord i)) (truncateReal n (S.F 0 (d.coord i))) := by
    have hi : S.p+i.val<S.p+S.q+S.p := by omega
    change padded (finiteLeafWeights S d n next.1 next.2) _ = _
    unfold padded
    rw [dif_pos hi]
    have he : (⟨S.p+i.val,hi⟩ : Fin (S.p+S.q+S.p)) = Fin.castAdd S.p (Fin.natAdd S.p i) := Fin.ext rfl
    rw [he]
    simp only [finiteLeafWeights,Fin.addCases_left,Fin.addCases_right]
  rw [hb]
  congr 1
  rw [List.ofFn_eq_map,List.ofFn_eq_map,List.flatMap_map,List.flatMap_map]
  apply congrArg (fun f => (List.finRange (d.rowLen (d.coord i))).flatMap f)
  funext l
  let j := d.rowCol (d.coord i) l
  have hj : j.val<S.p+S.q+S.p := by omega
  have hj' : S.p+S.q+j.val<S.p+S.q+S.p := by omega
  have h1 : weights j.val = rateRaw (finitePriceHeader S n next.2 j) (finiteColumnCache S n next.1 j) := by
    change padded (finiteLeafWeights S d n next.1 next.2) _ = _
    unfold padded
    rw [dif_pos hj]
    have he : (⟨j.val,hj⟩ : Fin (S.p+S.q+S.p)) = Fin.castAdd S.p (Fin.castAdd S.q j) := Fin.ext rfl
    rw [he]
    simp only [finiteLeafWeights,Fin.addCases_left]
  have h2 : weights (S.p+S.q+j.val) = columnLeaf n (next.2 j) (finiteColumnTotal S n j) := by
    change padded (finiteLeafWeights S d n next.1 next.2) _ = _
    unfold padded
    rw [dif_pos hj']
    have he : (⟨S.p+S.q+j.val,hj'⟩ : Fin (S.p+S.q+S.p)) = Fin.natAdd (S.p+S.q) j := Fin.ext rfl
    rw [he]
    simp only [finiteLeafWeights,Fin.addCases_right]
  change [(j.val,_),(S.p+S.q+j.val,_)] = [(j.val,weights j.val),(S.p+S.q+j.val,weights (S.p+S.q+j.val))]
  rw [h1,h2]
  rfl

/-- Every leaf omitted from the block's sparse key list is unchanged. -/
theorem finiteTransition_unwritten (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    (R : ℝ) (k g n : Nat) (U s Bmin Bmax : ℝ) (st : FiniteState S) (i : Fin S.q) (b : Nat)
    (hkey : b ∉ blockKeys S d i) :
    let next := finiteStep a d R k g n U s Bmin Bmax st (Fin.natAdd S.p i)
    padded (finiteLeafWeights S d n next.1 next.2) b = padded (finiteLeafWeights S d n st.1 st.2) b := by
  intro next
  let x := finiteBlockCall a d R k g n U s Bmin Bmax st.1 st.2 i
  let y := BlockSolve.solve x
  have hnext : next = (Function.update st.1 (d.coord i) y,
    finiteBlockPrice S d R k g n st.1 st.2 i y (finiteBlockRate x)) := by
    unfold next finiteStep
    rw [Fin.addCases_right]
  have hprice (j : Fin S.p) (h : S.M (d.coord i) j=0) : next.2 j=st.2 j := by
    rw [hnext]
    change finiteBlockPrice S d R k g n st.1 st.2 i y (finiteBlockRate x) j = _
    simp [finiteBlockPrice,h]
  by_cases hb : b<S.p+S.q+S.p
  · unfold padded
    rw [dif_pos hb,dif_pos hb]
    let l : Fin (S.p+S.q+S.p) := ⟨b,hb⟩
    have hl : l.val ∉ blockKeys S d i := hkey
    change finiteLeafWeights S d n next.1 next.2 l = finiteLeafWeights S d n st.1 st.2 l
    refine (Fin.addCases (motive := fun l => l.val ∉ blockKeys S d i →
      finiteLeafWeights S d n next.1 next.2 l = finiteLeafWeights S d n st.1 st.2 l) ?_ ?_ l) hl
    · intro p
      refine Fin.addCases (motive := fun p => (Fin.castAdd S.p p).val ∉ blockKeys S d i →
        finiteLeafWeights S d n next.1 next.2 (Fin.castAdd S.p p) =
        finiteLeafWeights S d n st.1 st.2 (Fin.castAdd S.p p)) ?_ ?_ p
      · intro j hj
        have hz : S.M (d.coord i) j=0 := by
          by_contra hne
          exact hj (supported_keys hd i j hne).1
        simp only [finiteLeafWeights,Fin.addCases_left]
        have hc : finiteColumnCache S n next.1 j=finiteColumnCache S n st.1 j := by
          rw [hnext]
          exact finiteColumnCache_offSupport S n st.1 _ y j hz
        rw [hc]
        unfold finitePriceHeader
        rw [hprice j hz]
      · intro i' hi'
        have hne : i'≠i := by
          intro he
          subst i'
          exact hi' (by unfold blockKeys; simp)
        have hc : d.coord i'≠d.coord i := by
          intro he
          apply hne
          exact (hd.1 i').symm.trans ((congrArg S.blk he).trans (hd.1 i))
        simp only [finiteLeafWeights,Fin.addCases_left,Fin.addCases_right]
        have hp : next.1 (d.coord i')=st.1 (d.coord i') := by
          rw [hnext]
          exact Function.update_of_ne hc _ _
        rw [hp]
    · intro j hj
      have hz : S.M (d.coord i) j=0 := by
        by_contra hne
        exact hj (supported_keys hd i j hne).2
      simp only [finiteLeafWeights,Fin.addCases_right]
      rw [hprice j hz]
  · simp [padded,hb]

/-- Apply the actual emitted sparse patch batch. The resulting sampler
heap represents the exact next finite-state leaf weights. -/
theorem finiteTransition_tree_valid (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    (R : ℝ) (k g n : Nat) (U s Bmin Bmax : ℝ) (st : FiniteState S) (i : Fin S.q)
    (h N : Nat) (t : List Nat) (hN : N=2^h) (hsize : 2*N ≤ t.length) (hfit : S.p+S.q+S.p ≤ N)
    (hv : Valid t (padded (finiteLeafWeights S d n st.1 st.2)) h 1 0) :
    let next := finiteStep a d R k g n U s Bmin Bmax st (Fin.natAdd S.p i)
    let output := BlockTransition.transition (finiteTransitionInput a d R k g n U s Bmin Bmax st i)
    let ps := blockPatches S.p S.q i.val output.2
    Valid (batch (ps,h,N,t)) (padded (finiteLeafWeights S d n next.1 next.2)) h 1 0 := by
  intro next output ps
  let old := padded (finiteLeafWeights S d n st.1 st.2)
  let new := padded (finiteLeafWeights S d n next.1 next.2)
  have he : ps = (blockKeys S d i).map (fun j => (j,new j)) := finiteTransition_patches a hd R k g n U s Bmin Bmax st i
  have hf : ∀ p ∈ ps, p.1<N := by
    intro p hp
    rw [he] at hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact (keys_bounds d i hj).trans_le hfit
  have hbatch := batch_valid (ps,h,N,t) old hN hsize hv hf
  have hw : patchWeights old ps=new := by
    rw [he,patchWeights_keys]
    funext b
    by_cases hb : b ∈ blockKeys S d i
    · rw [if_pos hb]
    · rw [if_neg hb]
      exact (finiteTransition_unwritten a hd R k g n U s Bmin Bmax st i b hb).symm
  change Valid (batch (ps,h,N,t)) (patchWeights old ps) h 1 0 at hbatch
  rwa [hw] at hbatch

end BlockFlow.Ipm.Driver
