import BlockFlow.Impl.BuildSpec

/-!
# Correctness of `buildDataM`: block coordinates (task L3r-Coord)

Frozen (manager-written).
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Ipm.Saddle Finset

private def l3rcCoordOfBlock {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (i : Fin (m + (m + K))) : Fin (m + (m + J)) :=
  match finSumFinEquiv.symm i with
  | Sum.inl e => Fin.castAdd (m + J) e
  | Sum.inr rest =>
      match finSumFinEquiv.symm rest with
      | Sum.inl e => Fin.natAdd m (Fin.castAdd J e)
      | Sum.inr k => Fin.natAdd m (Fin.natAdd m (x.blockInv k))

private def l3rcBlockOfCoord {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (c : Fin (m + (m + J))) : Fin (m + (m + K)) :=
  match finSumFinEquiv.symm c with
  | Sum.inl e => Fin.castAdd (m + K) e
  | Sum.inr rest =>
      match finSumFinEquiv.symm rest with
      | Sum.inl e => Fin.natAdd m (Fin.castAdd K e)
      | Sum.inr j => Fin.natAdd m (Fin.natAdd m (x.blockOf j))

private lemma l3rc_finSum_symm_bFlow {m K : ℕ} (e : Fin m) :
    finSumFinEquiv.symm (l3a_bFlow (K := K) e) = Sum.inl e := by
  simp [l3a_bFlow]

private lemma l3rc_finSum_symm_bSlack {m K : ℕ} (e : Fin m) :
    finSumFinEquiv.symm (l3a_bSlack (m := m) (K := K) e) =
      Sum.inr (Fin.castAdd K e) := by
  simp [l3a_bSlack]

private lemma l3rc_finSum_symm_bLoad {m K : ℕ} (k : Fin K) :
    finSumFinEquiv.symm (l3a_bLoad (m := m) k) =
      Sum.inr (Fin.natAdd m k) := by
  simp [l3a_bLoad]

private lemma l3rc_block_coord_coord {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))} {α h mu : ℝ}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (i : Fin (I.m + (I.m + I.K))) :
    l3rcBlockOfCoord x (l3rcCoordOfBlock x i) = i := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblkInv1, hxblkInv2, hxinc, hxincnd,
    hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad,
    hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩
  cases h : finSumFinEquiv.symm i with
  | inl e =>
      have hi : i = l3a_bFlow e := by
        apply finSumFinEquiv.symm.injective
        rw [h, l3rc_finSum_symm_bFlow]
      rw [hi]
      simp [l3rcBlockOfCoord, l3rcCoordOfBlock, l3a_finSum_symm_cFlow, l3a_cFlow,
        l3a_bFlow]
  | inr rest =>
      cases h2 : finSumFinEquiv.symm rest with
      | inl e =>
          have hi : i = l3a_bSlack e := by
            apply finSumFinEquiv.symm.injective
            rw [h]
            congr 1
            have hrest : rest = Fin.castAdd I.K e := by
              simpa using congrArg finSumFinEquiv h2
            rw [hrest, l3rc_finSum_symm_bSlack]
          rw [hi]
          simp [l3rcBlockOfCoord, l3rcCoordOfBlock, l3rc_finSum_symm_bSlack,
            l3a_finSum_symm_cSlack, l3a_finSum_symm_cSlack', l3a_cSlack, l3a_bSlack]
      | inr k =>
          have hi : i = l3a_bLoad k := by
            apply finSumFinEquiv.symm.injective
            rw [h]
            congr 1
            have hrest : rest = Fin.natAdd I.m k := by
              simpa using congrArg finSumFinEquiv h2
            rw [hrest, l3rc_finSum_symm_bLoad]
          rw [hi]
          simp only [l3rcBlockOfCoord, l3rcCoordOfBlock, l3rc_finSum_symm_bLoad,
            l3a_finSum_symm_cLoad, l3a_finSum_symm_cLoad', l3a_cLoad, l3a_bLoad]
          rw [hxblk, hxblkInv1 k]

private lemma l3rc_coord_block_block {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))} {α h mu : ℝ}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (c : Fin (I.m + (I.m + I.J))) :
    l3rcCoordOfBlock x (l3rcBlockOfCoord x c) = c := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblkInv1, hxblkInv2, hxinc, hxincnd,
    hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad,
    hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩
  cases h : finSumFinEquiv.symm c with
  | inl e =>
      have hc : c = l3a_cFlow e := by
        apply finSumFinEquiv.symm.injective
        rw [h, l3a_finSum_symm_cFlow]
      rw [hc]
      simp [l3rcBlockOfCoord, l3rcCoordOfBlock, l3a_finSum_symm_cFlow,
        l3rc_finSum_symm_bFlow, l3a_bFlow, l3a_cFlow]
  | inr rest =>
      cases h2 : finSumFinEquiv.symm rest with
      | inl e =>
          have hc : c = l3a_cSlack e := by
            apply finSumFinEquiv.symm.injective
            rw [h]
            congr 1
            have hrest : rest = Fin.castAdd I.J e := by
              simpa using congrArg finSumFinEquiv h2
            rw [hrest, l3a_finSum_symm_cSlack]
          rw [hc]
          simp [l3rcBlockOfCoord, l3rcCoordOfBlock, l3a_finSum_symm_cSlack,
            l3a_finSum_symm_cSlack', l3rc_finSum_symm_bSlack, l3a_bSlack, l3a_cSlack]
      | inr j =>
          have hc : c = l3a_cLoad j := by
            apply finSumFinEquiv.symm.injective
            rw [h]
            congr 1
            have hrest : rest = Fin.natAdd I.m j := by
              simpa using congrArg finSumFinEquiv h2
            rw [hrest, l3a_finSum_symm_cLoad]
          rw [hc]
          simp only [l3rcBlockOfCoord, l3rcCoordOfBlock, l3a_finSum_symm_cLoad,
            l3a_finSum_symm_cLoad', l3rc_finSum_symm_bLoad, l3a_cLoad, l3a_bLoad]
          rw [hxblk, hxblkInv2 j]

private lemma l3rc_sysE_blk_formula {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))} {α h mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (c : Fin (I.m + (I.m + I.J))) :
    (sysE I X y st w 𝒞 hyp hτ).blk c = numB I (blkOf I ((numC I).symm c)) := by
  unfold sysE SaddleSystem.reindexE system systemWith
  simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]

private lemma l3rc_sysE_blk {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    {st : I.Stage} {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))} {α h mu : ℝ}
    {hyp : Hyp I X 𝒞 (fun _ => w) h α mu} {hτ : 0 ≤ st.tau}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (c : Fin (I.m + (I.m + I.J))) :
    (sysE I X y st w 𝒞 hyp hτ).blk c = l3rcBlockOfCoord x c := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblkInv1, hxblkInv2, hxinc, hxincnd,
    hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal, hxyCap, hxyLoad,
    hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem, hxcap⟩
  rw [l3rc_sysE_blk_formula]
  cases h : finSumFinEquiv.symm c with
  | inl e =>
      have hc : c = l3a_cFlow e := by
        apply finSumFinEquiv.symm.injective
        rw [h, l3a_finSum_symm_cFlow]
      rw [hc]
      simp only [l3a_numC_symm_flow, blkOf, l3a_numB_flow, l3rcBlockOfCoord,
        l3a_finSum_symm_cFlow, l3a_bFlow]
  | inr rest =>
      cases h2 : finSumFinEquiv.symm rest with
      | inl e =>
          have hc : c = l3a_cSlack e := by
            apply finSumFinEquiv.symm.injective
            rw [h]
            congr 1
            have hrest : rest = Fin.castAdd I.J e := by
              simpa using congrArg finSumFinEquiv h2
            rw [hrest, l3a_finSum_symm_cSlack]
          rw [hc]
          simp only [l3a_numC_symm_slack, blkOf, l3a_numB_slack, l3rcBlockOfCoord,
            l3a_finSum_symm_cSlack, l3a_finSum_symm_cSlack', l3a_bSlack]
      | inr j =>
          have hc : c = l3a_cLoad j := by
            apply finSumFinEquiv.symm.injective
            rw [h]
            congr 1
            have hrest : rest = Fin.natAdd I.m j := by
              simpa using congrArg finSumFinEquiv h2
            rw [hrest, l3a_finSum_symm_cLoad]
          rw [hc]
          simp only [l3a_numC_symm_load, blkOf, l3a_numB_load, l3rcBlockOfCoord,
            l3a_finSum_symm_cLoad, l3a_finSum_symm_cLoad', hxblk, l3a_bLoad]

-- Sketch: Blocks are singletons (`I.block` bijective via `x.blockInv`); `coord` maps a block to its coordinate along `numB`/`numC`. Work with `buildVal x = evalExact (buildDataM x)` (`evalExact_bind`,
-- `evalExact_ask`, `evalExact_pure` simp lemmas, Spec/Eval.lean) and the helper lemmas already
-- proved in Impl/BuildData.lean; the system's fields via `sysE`, `reindexE`, `system`, `colQ`,
-- `priceOf`, `loadPrice`, `AT` (`Equiv.symm_apply_apply` cancels `Fintype.equivFin`).
theorem buildRep_coord (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) :
    let S := sysE I X y st w 𝒞 hyp hτ
    let d := (buildVal x).1
    (∀ i, S.blk (d.coord i) = i) ∧ (∀ c, d.coord (S.blk c) = c) := by
  dsimp only
  have hcoord : (buildVal x).1.coord = l3a_coordOfBlock x := by
    with_unfolding_all simp only [buildVal, buildDataM, l3a_buildDataM, l3a_mkOut,
      evalExact_bind, evalExact_pure, evalExact_ask]
  have hcoord' : (buildVal x).1.coord = l3rcCoordOfBlock x := by
    rw [hcoord]
    rfl
  constructor
  · intro i
    rw [hcoord', l3rc_sysE_blk x hx]
    exact l3rc_block_coord_coord x hx i
  · intro c
    rw [hcoord', l3rc_sysE_blk x hx]
    exact l3rc_coord_block_block x hx c

end BlockFlow.Impl
