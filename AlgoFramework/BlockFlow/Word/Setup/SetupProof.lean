import BlockFlow.Word.Setup.Build
import BlockFlow.Word.Setup.BlocksProof
import BlockFlow.Word.Setup.EvalF0Proof
import BlockFlow.Word.Setup.CutsSweepProof
import BlockFlow.Word.Setup.MatrixProof
import BlockFlow.Word.Setup.TablesProof
import BlockFlow.Word.BlockStep.Sizes

/-!
# End-to-end mathematical bridges for `Word/Setup.lean`

Provides the four master proof ingredients for `Setup.setup_region`:
1. `evalF0_of_build`: correctness and evaluator cost bound of Stage C (`EvalF0.evalF0 E`).
2. `wordsSmall_of_build`: `WordsSmall c.saddle.q V ctx` on the constructed block context.
3. `gatherBounded_of_headOf`: `GatherBounded V` on `Trial.headOf` given `ctxGood_of_words`.
4. `work_bound_of_volume`: total `Build.buildRegion E` work bounded by
   `A * (volume + 1) * V ^ 2 + I.K * T`.
-/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.SetupProof

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Rbcd.Ellipsoid.Solver BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Applications.Circuit.Precision.Physical.Width
open BlockFlow.Impl BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Ipm.Nonlinear.Words.Sampler
open BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep
open BlockFlow.Word.Eval BlockFlow.Word.BlockStep BlockFlow.Word.BlockStep.Sizes
open BlockFlow.Word.Trial
open BlockFlow.Word.Setup.Arith BlockFlow.Word.Setup.Bucket
open BlockFlow.Word.Setup.Blocks BlockFlow.Word.Setup.EvalF0 BlockFlow.Word.Setup.Cuts
open BlockFlow.Word.Setup.Matrix BlockFlow.Word.Setup.Tables BlockFlow.Word.Setup.Build
open BlockFlow.Word.Setup.BlocksProof BlockFlow.Word.Setup.EvalF0Proof
open BlockFlow.Word.Setup.CutsSweepProof BlockFlow.Word.Setup.MatrixProof
open BlockFlow.Word.Setup.TablesProof
open SaddleSystem BlockSolver Finset

set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192

noncomputable section

/-! ## Helper lemmas on `grid`, `magnitude`, `SignedRatio.Fits`, and `Nat.log2` -/

theorem grid_three (B : ℕ) : 64 * 2 ^ (2 * B + 6) = grid 3 B := by
  unfold grid gridBits
  have hclog : Nat.clog 2 (3 + 1) = 2 := by decide
  rw [hclog]
  have h1 : 2 ^ (2 * B + 6 + 3 * 2) = 2 ^ 6 * 2 ^ (2 * B + 6) := by
    rw [← pow_add]; congr 1; omega
  rw [h1]; norm_num

theorem grid_succ_two (sz B : ℕ) :
    2 ^ (2 * B + 6) * (2 ^ Nat.clog 2 (sz + 3)) * (2 ^ Nat.clog 2 (sz + 3)) *
      (2 ^ Nat.clog 2 (sz + 3)) = grid (sz + 2) B := by
  unfold grid gridBits
  have h1 : sz + 2 + 1 = sz + 3 := by omega
  rw [h1]
  calc 2 ^ (2 * B + 6) * 2 ^ Nat.clog 2 (sz + 3) * 2 ^ Nat.clog 2 (sz + 3) *
        2 ^ Nat.clog 2 (sz + 3)
      = 2 ^ (2 * B + 6 + Nat.clog 2 (sz + 3) + Nat.clog 2 (sz + 3) + Nat.clog 2 (sz + 3)) := by
        simp only [pow_add]
    _ = 2 ^ (2 * B + 6 + 3 * Nat.clog 2 (sz + 3)) := by congr 1; omega

theorem magnitude_truncateReal_le_mul (n : ℕ) (r : ℝ) :
    (magnitude (truncateReal n r) : ℝ) ≤ (n : ℝ) * |r| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [truncateReal, magnitude]
  · have htr := (truncateReal_bound hn r).1
    have hval : |FixedGrid.value n (truncateReal n r)| =
        (magnitude (truncateReal n r) : ℝ) / (n : ℝ) := by
      unfold FixedGrid.value
      rw [abs_div, abs_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)]
      congr 1
      unfold truncateReal raw magnitude
      by_cases hr : 0 ≤ r
      · simp [hr]
      · simp [hr]
    rw [hval, div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)] at htr
    linarith

theorem magnitude_truncateReal_le_nat (n M : ℕ) (r : ℝ) (hr : |r| ≤ (M : ℝ)) :
    magnitude (truncateReal n r) ≤ n * M := by
  have h1 := magnitude_truncateReal_le_mul n r
  have h2 : (n : ℝ) * |r| ≤ (n : ℝ) * (M : ℝ) :=
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n)
  exact_mod_cast h1.trans h2

theorem fits_of_parts_le {r : Ratio} {V : ℕ}
    (h12 : r.1.1 + r.1.2 ≤ 2 ^ V) (h3 : r.2 ≤ 2 ^ V) :
    SignedRatio.Fits r V where
  num := by unfold magnitude; exact h12
  den := h3

theorem nat_log2_le_of_le_pow {x k : ℕ} (h : x ≤ 2 ^ k) : Nat.log2 x ≤ k := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · by_contra hgt
    have hlt : k + 1 ≤ Nat.log2 x := by omega
    have h1 := Nat.log2_self_le hx.ne'
    have h2 : 2 ^ (k + 1) ≤ 2 ^ Nat.log2 x := Nat.pow_le_pow_right (by decide) hlt
    have h3 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
    omega

theorem nat_clog2_le_of_le_pow {x k : ℕ} (h : x ≤ 2 ^ k) : Nat.clog 2 x ≤ k :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr h

/-! ## Step 1: `evalF0_of_build` -/

private theorem localCost_at_base_eq {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (hnum_coord : ∀ a, Oracle.coordAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le (coordIx c a) = a)
    (hnum_block : ∀ b, Oracle.blockAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le (blockIx c b) = b)
    (B : Fin I.K) {k : ℕ} (index : Fiber c.saddle (blockIx c (.inr (.inr B))) ≃ Fin k) :
    let i := blockIx c (.inr (.inr B))
    localC c i index (src c i index).base = I.cost B (I.loadOf c.t.X) ∧
    ∀ (f : Fiber c.saddle i) (l : Fin I.J),
      f.val = coordIx c (.inr (.inr l)) →
      costGrad (localC c i index) (src c i index).base (index f) =
        costGrad I.totalCost (I.loadOf c.t.X) l := by
  intro i
  have hBi : Oracle.blockAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i = .inr (.inr B) :=
    hnum_block (.inr (.inr B))
  have hext_eq : ∀ j : Fin I.J, I.block j = B →
      Oracle.extendLoad (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i index (src c i index).base j =
        I.loadOf c.t.X j := by
    intro j hjB
    have hmem : c.saddle.blk (coordNum I (.inr (.inr j))) = i := by
      change blockNum I (blkOf I ((coordNum I).symm
        (coordNum I (.inr (.inr j))))) = i
      rw [Equiv.symm_apply_apply]
      change blockNum I (.inr (.inr (I.block j)) : Fin I.m ⊕ Fin I.m ⊕ Fin I.K) = i
      rw [hjB, ← hBi]
      exact Equiv.apply_symm_apply _ _
    unfold Oracle.extendLoad
    dsimp only
    simp only [Call.saddle] at hmem
    rw [dif_pos hmem]
    change c.t.X (Oracle.coordAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le
      (index.symm (index ⟨coordNum I (.inr (.inr j)), hmem⟩)).val) = I.loadOf c.t.X j
    rw [Equiv.symm_apply_apply]
    change c.t.X ((coordNum I).symm (coordNum I (.inr (.inr j)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  constructor
  · unfold localC Oracle.localCost
    rw [hBi]
    exact I.cost_local B _ _ hext_eq
  · intro f l hfl
    have hf_coord : Oracle.coordAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le f.val = .inr (.inr l) := by
      rw [hfl]; exact hnum_coord (.inr (.inr l))
    have hbase_pos : ∀ r, 0 < (src c i index).base r :=
      Oracle.source_base_pos (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i index
    refine (Oracle.local_gradient (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le d.curvature i index
      (src c i index).base hbase_pos f hf_coord).trans ?_
    have hload_pos : ∀ j, 0 < I.loadOf c.t.X j := fun j => c.hyp.pos (.inr (.inr j))
    apply c.hyp.hlocal _ _ (Oracle.extendLoad_pos (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i index hbase_pos)
      hload_pos
    intro j' hj'
    have hfk := Oracle.fiber_key (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i f
    rw [hf_coord, hBi] at hfk
    have hlB : I.block l = B := Sum.inr.inj (Sum.inr.inj hfk)
    exact hext_eq j' (hj'.trans hlB)

set_option maxHeartbeats 800000 in
theorem evalF0_of_build {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (F : Family) (s : S) (κ : ℝ) (W₀ : ℕ) (T Hx : ℕ → ℕ → ℕ)
    (hE : Implements E F s κ W₀ T Hx)
    {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)
    (x : Build.Words)
    -- `Numbered` fields
    (hcoord : ∀ a, Oracle.coordAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le (coordIx c a) = a)
    (hblock : ∀ b, Oracle.blockAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le (blockIx c b) = b)
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (hF0 : ∀ a, c.saddle.F 0 (coordIx c a) = c.t.X a / (c.params.alpha * c.params.h) *
      (I.gradPsi (costGrad I.totalCost) c.s.st c.t.X a - I.AT c.s.y a))
    -- `CostBlocks`
    (hcost : F.K = I.K ∧ ∀ i : Fin c.saddle.q, (src c i (ascOrder c i)).loads = true → 0 < ascSize c i →
      ∃ (B : Fin F.K) (hw : F.width B = ascSize c i), I.m + I.m + B.val = i.val ∧
        localC c i ((ascOrder c i).trans (finCongr hw.symm)) = F.cost B ∧
        ∃ L₀, CurvatureBound L₀ (localC c i ((ascOrder c i).trans (finCongr hw.symm))))
    -- `Represents` fields
    (hdims : x.1.1 = (I.n, I.m, I.J, I.K))
    (hends : x.1.2.1 = List.ofFn fun e => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val))
    (hblocks : x.1.2.2.1 = List.ofFn fun j => (I.block j).val)
    (hDpos : 0 < x.1.2.2.2.2.1)
    (hcoeff : x.1.2.2.2.2.2.1.length = I.m ∧
      ∀ e : Fin I.m, FixedGrid.value x.1.2.2.2.2.1 (x.1.2.2.2.2.2.1.getD e.val default) = I.coeff e)
    (hSpos : 0 < x.2.1.1)
    (hlens : x.2.1.2.1.1.length = I.m ∧ x.2.1.2.1.2.1.length = I.m ∧ x.2.1.2.1.2.2.length = I.J ∧
      x.2.1.2.2.1.length = I.n ∧ x.2.1.2.2.2.1.length = I.m ∧ x.2.1.2.2.2.2.length = I.J)
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (x.2.1.2.1.1.getD e.val 0 : ℝ) / x.2.1.1)
    (hslack : ∀ e : Fin I.m, c.t.X (.inr (.inl e)) = (x.2.1.2.1.2.1.getD e.val 0 : ℝ) / x.2.1.1)
    (hload : ∀ j : Fin I.J, c.t.X (.inr (.inr j)) = (x.2.1.2.1.2.2.getD j.val 0 : ℝ) / x.2.1.1)
    (hyBal : ∀ v : Fin I.n, c.s.y (.inl v) = FixedGrid.value x.2.1.1 (x.2.1.2.2.1.getD v.val default))
    (hyCap : ∀ e : Fin I.m, c.s.y (.inr (.inl e)) = FixedGrid.value x.2.1.1 (x.2.1.2.2.2.1.getD e.val default))
    (hyLoad : ∀ j : Fin I.J, c.s.y (.inr (.inr j)) = FixedGrid.value x.2.1.1 (x.2.1.2.2.2.2.getD j.val default))
    (htau : 0 < x.2.2.1.1.2 ∧ c.s.st.tau = (x.2.2.1.1.1 : ℝ) / x.2.2.1.1.2)
    (hlin : ∀ a, 0 < (x.2.2.1.2.getD (numC I a).val (0, 0)).2 ∧
      c.s.st.c a = ((x.2.2.1.2.getD (numC I a).val (0, 0)).1 : ℝ) / (x.2.2.1.2.getD (numC I a).val (0, 0)).2)
    -- `Fine` fields
    (hnG_pos : 0 < x.2.2.2.2.1.1)
    (hgridBase : x.2.2.2.2.1.2.2.1.1 = 2 ^ (2 * x.2.2.2.2.1.2.1.2.1.1 + 6))
    (hstepH : 0 < x.2.2.2.2.1.2.2.2.1.1.2 ∧ c.params.h = (x.2.2.2.2.1.2.2.2.1.1.1 : ℝ) / x.2.2.2.2.1.2.2.2.1.1.2)
    (hstepA : 0 < x.2.2.2.2.1.2.2.2.1.2.2 ∧ c.params.alpha = (x.2.2.2.2.1.2.2.2.1.2.1 : ℝ) / x.2.2.2.2.1.2.2.2.1.2.2)
    (hfineBits : 1 ≤ x.2.2.2.2.1.2.2.2.2.2.1.1 ∧
      x.2.2.2.2.1.2.2.2.2.2.1.2.1 = BlockFlow.Applications.Circuit.Precision.scale x.2.2.2.2.1.2.2.2.2.2.1.1)
    (hfineWidth : W₀ ≤ x.2.2.2.2.1.2.2.2.2.2.1.2.2 ∧
      ∀ i : Fin I.J, SignedRatio.Fits
        (((x.2.1.2.1.2.2.getD i.val 0, 0), x.2.1.1) : Ratio) x.2.2.2.2.1.2.2.2.2.2.1.2.2)
    (hfineMargin : 0 < decode x.2.2.2.2.1.2.2.2.2.2.2.1 ∧
      4 * (decode x.2.2.2.2.1.2.2.2.2.2.2.1 : ℝ) ≤ 1 / (x.2.2.2.2.1.1 : ℝ))
    (hfineCost : ∃ cbar : ℝ, (∀ B, I.cost B (I.loadOf c.t.X) ≤ cbar) ∧
      κ * max 1 (c.s.st.tau * cbar / (c.params.alpha * c.params.h * decode x.2.2.2.2.1.2.2.2.2.2.2.1)) ≤
        2 ^ x.2.2.2.2.1.2.2.2.2.2.1.1 ∧
      ∀ i : Fin I.J, (|costGrad I.totalCost (I.loadOf c.t.X) i| +
        cbar / c.t.X (.inr (.inr i))) * x.2.2.2.2.1.2.2.2.2.2.1.2.1 ≤ x.2.2.2.2.1.2.2.2.2.2.2.2) :
    let p1 := Build.pureStage1 x
    let cOut := EvalF0.evalF0 E (s, p1.1)
    let nG := x.2.2.2.2.1.1
    cOut.1 = s ∧
    (∃ primalFn : Fin c.saddle.N → ℕ,
      (∀ a : Fin c.saddle.N, Coordinates.read cOut.2.1 a.val = primalFn a) ∧
      (∀ a : Fin c.saddle.N,
        (primalFn a : ℝ) / nG ≤ |c.saddle.F 0 a| ∧
        |c.saddle.F 0 a| - (primalFn a : ℝ) / nG ≤ 2 / (nG : ℝ)) ∧
      cOut.2.2.length = c.saddle.q ∧
      (∀ i < I.m + I.m + I.K,
        (cOut.2.2.getD i default).1 = if i < I.m + I.m then 0 else i - (I.m + I.m)) ∧
      (∀ i < I.m + I.m + I.K,
        (cOut.2.2.getD i default).2.1 = if i < I.m + I.m then 0 else 1) ∧
      (∀ i : Fin c.saddle.q,
        (cOut.2.2.getD i.val default).2.2.1 =
          grid (ascSize c i + 2) x.2.2.2.2.1.2.1.2.1.1) ∧
      (∀ i : Fin c.saddle.q,
        (cOut.2.2.getD i.val default).2.2.2 = ∑ a with c.saddle.blk a = i, primalFn a)) ∧
    (∀ B < I.K, 0 < Coordinates.read p1.1.2.2.2.2.2.1 B →
      E.region.plan.cost (s, EvalF0.reqOfBlock B
        (EvalF0.makeStaticC2 p1.1 (Arith.powTable (EvalF0.computeZ p1.1)) (EvalF0.computeZ p1.1))) ≤
        T x.2.2.2.2.1.2.2.2.2.2.1.2.2 x.2.2.2.2.1.2.2.2.2.2.1.1) := by
  intro p1 cOut nG
  -- Shorthands for pureStage1 / Blocks output
  set statDummy := staticWithInc (staticNoInc x.1) ([], [])
  set bOut := Blocks.buildBlocks (statDummy, x.2.1, x.2.2.1)
  have hsd_dims : statDummy.1 = (I.n, I.m, I.J, I.K) := hdims
  have hsd_ends : statDummy.2.1 = List.ofFn fun e => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val) := hends
  have hsd_blks : statDummy.2.2.1 = List.ofFn fun j => (I.block j).val := hblocks
  have hgrp := buildBlocks_group_spec (statDummy, x.2.1, x.2.2.1) hsd_dims hsd_ends
  have hblk_sp := buildBlocks_block_spec c (statDummy, x.2.1, x.2.2.1) hsd_dims hsd_blks hblk
  dsimp only at hgrp hblk_sp
  obtain ⟨hgs_len, _, _, hgs_read, _⟩ := hgrp
  obtain ⟨hbs_len, hbe_len, hbl_len, _, hbs_read, hbl_slice, _⟩ := hblk_sp
  -- Step ratios positivity
  have hh_pos : 0 < c.params.h := c.hyp.h_pos
  have hα_pos : 0 < c.params.alpha := c.hyp.α_pos
  have hhN_pos : 0 < x.2.2.2.2.1.2.2.2.1.1.1 := by
    by_contra h0
    have heq : x.2.2.2.2.1.2.2.2.1.1.1 = 0 := by omega
    rw [heq, Nat.cast_zero, zero_div] at hstepH; linarith
  have hαN_pos : 0 < x.2.2.2.2.1.2.2.2.1.2.1 := by
    by_contra h0
    have heq : x.2.2.2.2.1.2.2.2.1.2.1 = 0 := by omega
    rw [heq, Nat.cast_zero, zero_div] at hstepA; linarith
  -- δ ratio positivity and representation
  set δ := x.2.2.2.2.1.2.2.2.2.2.2.1
  have hδ_pos_q : (0 : ℚ) < RationalWords.decode δ := hfineMargin.1
  have hδ_den_pos : 0 < δ.2 := by
    by_contra h0
    have heq : δ.2 = 0 := by omega
    have hdec0 : RationalWords.decode δ = 0 := by
      rw [RationalWords.decode_eq, heq, Nat.cast_zero, div_zero]
    rw [hdec0] at hδ_pos_q; exact lt_irrefl 0 hδ_pos_q
  have hδ_lt : δ.1.2 < δ.1.1 := by
    by_contra hge
    have hdec_le : RationalWords.decode δ ≤ 0 := by
      rw [RationalWords.decode_eq]
      have hsub : ((MachineKit.Signed.domain.decode δ.1 : ℤ) : ℚ) ≤ 0 := by
        change (((δ.1.1 : ℤ) - (δ.1.2 : ℤ) : ℤ) : ℚ) ≤ 0
        push_cast
        have : (δ.1.1 : ℚ) ≤ (δ.1.2 : ℚ) := by exact_mod_cast (show δ.1.1 ≤ δ.1.2 by omega)
        linarith
      exact div_nonpos_of_nonpos_of_nonneg hsub (Nat.cast_nonneg _)
    linarith
  have hδ_cast : (RationalWords.decode δ : ℝ) = ((δ.1.1 - δ.1.2 : ℕ) : ℝ) / (δ.2 : ℝ) := by
    have hq : RationalWords.decode δ = ((δ.1.1 - δ.1.2 : ℕ) : ℚ) / (δ.2 : ℚ) := by
      rw [RationalWords.decode_eq]
      change (((δ.1.1 : ℤ) - (δ.1.2 : ℤ) : ℤ) : ℚ) / (δ.2 : ℚ) = _
      push_cast
      rw [Nat.cast_sub hδ_lt.le]
    rw [hq]; push_cast; rfl
  -- Unpack `prepC1` and `loopRun_spec`
  set inp := p1.1
  set Z := EvalF0.computeZ inp
  set ptab := Arith.powTable Z
  set stat := EvalF0.makeStaticC2 inp ptab Z
  set p0 := EvalF0.primalInit (EvalF0.toPrimalInitIn inp)
  set zerosK := (List.range I.K).map fun _ => (0 : ℕ)
  have hm_eq : inp.1.1.2.1 = I.m := by rw [show inp.1 = statDummy from rfl, hsd_dims]
  have hJ_eq : inp.1.1.2.2.1 = I.J := by rw [show inp.1 = statDummy from rfl, hsd_dims]
  have hK_eq : inp.1.1.2.2.2 = I.K := by rw [show inp.1 = statDummy from rfl, hsd_dims]
  have hplen0 : p0.length = stat.1.1.1 + stat.1.1.1 + stat.2.1.1.length := by
    change (EvalF0.primalInit (EvalF0.toPrimalInitIn inp)).length = inp.1.1.2.1 + inp.1.1.2.1 + x.2.1.2.1.2.2.length
    unfold EvalF0.primalInit EvalF0.primalInitLen
    simp only [List.length_map, List.length_range, EvalF0.toPrimalInitIn, hlens.2.2.1, hm_eq, hJ_eq]
  -- Properties of `blockEnds` / `blockLoads` from `Bucket.bucketIndices_spec`
  have hbl_idx_lt : ∀ i < statDummy.2.2.1.length, Coordinates.read statDummy.2.2.1 i < I.K := by
    intro i hi
    have hlen : statDummy.2.2.1.length = I.J := by simp [hsd_blks]
    rw [hlen] at hi
    simp only [Coordinates.read, hsd_blks, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
    exact (I.block ⟨i, hi⟩).isLt
  have hslice_read : ∀ (B : Fin I.K) (r : ℕ) (hr : r < ascSize c (blockIx c (.inr (.inr B)))),
      Coordinates.read bOut.2.1.2.1.2 (EvalF0.blockStart bOut.2.1.2.1.1 B.val + r) =
        (Segments.slice bOut.2.1.2.1 B.val).getD r 0 := by
    intro B r hr
    have hr_sl : r < (Segments.slice bOut.2.1.2.1 B.val).length := by
      rw [hbl_slice B, ← (fiber_cost c hblk B).1]; exact hr
    have hst_eq : EvalF0.blockStart bOut.2.1.2.1.1 B.val = Segments.start bOut.2.1.2.1 B.val := by
      unfold EvalF0.blockStart Segments.start Segments.stop
      split_ifs <;> rfl
    have hst_lt : EvalF0.blockStart bOut.2.1.2.1.1 B.val + r < bOut.2.1.2.1.2.length := by
      rw [hst_eq]
      have : (Segments.slice bOut.2.1.2.1 B.val).length ≤ bOut.2.1.2.1.2.length - Segments.start bOut.2.1.2.1 B.val := by
        unfold Segments.slice; simp [List.length_take, List.length_drop]
      omega
    have hst_lt' : Segments.start bOut.2.1.2.1 B.val + r < bOut.2.1.2.1.2.length := hst_eq ▸ hst_lt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_sl, Option.getD_some]
    unfold Segments.slice
    rw [List.getElem_take, List.getElem_drop]
    unfold Coordinates.read
    rw [hst_eq, List.getElem?_eq_getElem hst_lt', Option.getD_some]
  -- Exact load index `(B, r) ↦ l : Fin I.J` matching `ascOrder`!
  have hload_of_Br : ∀ (B : Fin I.K) (r : Fin (ascSize c (blockIx c (.inr (.inr B))))),
      ∃ l : Fin I.J,
        Coordinates.read bOut.2.1.2.1.2 (EvalF0.blockStart bOut.2.1.2.1.1 B.val + r.val) = l.val ∧
        I.block l = B ∧
        ((ascOrder c (blockIx c (.inr (.inr B)))).symm r).val = coordIx c (.inr (.inr l)) := by
    intro B r
    obtain ⟨l, hl_val, hl_blk, hsymm⟩ := (fiber_cost c hblk B).2 r
    refine ⟨l, ?_, hl_blk, hsymm⟩
    rw [hslice_read B r.val r.isLt, hbl_slice B]
    exact hl_val.symm
  -- Satisfy `hJ` and `hdisj` for `loopRun_spec`
  have hJ_loop : ∀ B < I.K, ∀ r < Coordinates.read stat.2.2.1.1 B,
      Coordinates.read stat.2.2.1.2.2 (EvalF0.blockStart stat.2.2.1.2.1 B + r) < stat.2.1.1.length := by
    intro B hB r hr
    change Coordinates.read bOut.2.1.2.1.2 (EvalF0.blockStart bOut.2.1.2.1.1 B + r) < x.2.1.2.1.2.2.length
    have hr' : r < ascSize c (blockIx c (.inr (.inr ⟨B, hB⟩))) := by
      rwa [show stat.2.2.1.1 = bOut.2.1.1 from rfl, hbs_read ⟨B, hB⟩] at hr
    obtain ⟨l, hl, _, _⟩ := hload_of_Br ⟨B, hB⟩ ⟨r, hr'⟩
    rw [hl, hlens.2.2.1]; exact l.isLt
  have hdisj_loop : ∀ B₁ < I.K, ∀ r₁ < Coordinates.read stat.2.2.1.1 B₁,
      ∀ B₂ < I.K, ∀ r₂ < Coordinates.read stat.2.2.1.1 B₂,
      Coordinates.read stat.2.2.1.2.2 (EvalF0.blockStart stat.2.2.1.2.1 B₁ + r₁) =
        Coordinates.read stat.2.2.1.2.2 (EvalF0.blockStart stat.2.2.1.2.1 B₂ + r₂) →
      B₁ = B₂ ∧ r₁ = r₂ := by
    intro B₁ hB₁ r₁ hr₁ B₂ hB₂ r₂ hr₂ heq
    have hr₁' : r₁ < ascSize c (blockIx c (.inr (.inr ⟨B₁, hB₁⟩))) := by
      rwa [show stat.2.2.1.1 = bOut.2.1.1 from rfl, hbs_read ⟨B₁, hB₁⟩] at hr₁
    have hr₂' : r₂ < ascSize c (blockIx c (.inr (.inr ⟨B₂, hB₂⟩))) := by
      rwa [show stat.2.2.1.1 = bOut.2.1.1 from rfl, hbs_read ⟨B₂, hB₂⟩] at hr₂
    obtain ⟨l₁, hl₁, hlb₁, hsym₁⟩ := hload_of_Br ⟨B₁, hB₁⟩ ⟨r₁, hr₁'⟩
    obtain ⟨l₂, hl₂, hlb₂, hsym₂⟩ := hload_of_Br ⟨B₂, hB₂⟩ ⟨r₂, hr₂'⟩
    have heq' : Coordinates.read bOut.2.1.2.1.2 (EvalF0.blockStart bOut.2.1.2.1.1 B₁ + r₁) =
        Coordinates.read bOut.2.1.2.1.2 (EvalF0.blockStart bOut.2.1.2.1.1 B₂ + r₂) := heq
    rw [hl₁, hl₂] at heq'
    have hll : l₁ = l₂ := Fin.ext heq'
    subst hll
    have hBB : (⟨B₁, hB₁⟩ : Fin I.K) = ⟨B₂, hB₂⟩ := hlb₁.symm.trans hlb₂
    have hB_eq : B₁ = B₂ := congrArg Fin.val hBB
    subst hB_eq
    have hsym_eq : (ascOrder c (blockIx c (.inr (.inr ⟨B₁, hB₁⟩)))).symm ⟨r₁, hr₁'⟩ =
        (ascOrder c (blockIx c (.inr (.inr ⟨B₁, hB₁⟩)))).symm ⟨r₂, hr₂'⟩ :=
      Subtype.ext (hsym₁.trans hsym₂.symm)
    have hr_fin := (ascOrder c (blockIx c (.inr (.inr ⟨B₁, hB₁⟩)))).symm.injective hsym_eq
    exact ⟨rfl, congrArg Fin.val hr_fin⟩
  -- Run `loopRun_spec`
  have hloop := EvalF0Proof.loopRun_spec E I.K s p0 zerosK stat hplen0 (by simp [zerosK])
    (fun B hB => by simp [zerosK, Coordinates.read, hB]) hJ_loop hdisj_loop I.K le_rfl
  simp only [Nat.sub_self] at hloop
  obtain ⟨hL_s, hL_plen, hL_blen, hL_stat, hL_fs, hL_load, hL_bsum⟩ := hloop
  -- Obtain `cbar` and evaluator guarantee for every nonempty block `B < I.K`
  obtain ⟨cbar, hcbar_le, hfine_b, hfine_cap⟩ := hfineCost
  have heval_block : ∀ (B : Fin I.K), 0 < ascSize c (blockIx c (.inr (.inr B))) →
      E.region.plan.cost (s, EvalF0.reqOfBlock B.val stat) ≤
        T x.2.2.2.2.1.2.2.2.2.2.1.2.2 x.2.2.2.2.1.2.2.2.2.2.1.1 ∧
      ∀ (r : Fin (ascSize c (blockIx c (.inr (.inr B))))) (l : Fin I.J),
        Coordinates.read bOut.2.1.2.1.2 (EvalF0.blockStart bOut.2.1.2.1.1 B.val + r.val) = l.val →
        I.block l = B →
        ((ascOrder c (blockIx c (.inr (.inr B)))).symm r).val = coordIx c (.inr (.inr l)) →
        let fw := Coordinates.read (E.run (s, EvalF0.reqOfBlock B.val stat)).2.2 r.val
        Valid x.2.2.2.2.1.2.2.2.2.2.1.1 fw.2 ∧
        |signedReal x.2.2.2.2.1.2.2.2.2.2.1.1 fw| * (x.2.2.2.2.1.2.2.2.2.2.1.2.1 : ℝ) ≤
          (x.2.2.2.2.1.2.2.2.2.2.2.2 : ℝ) ∧
        |signedReal x.2.2.2.2.1.2.2.2.2.2.1.1 fw - costGrad I.totalCost (I.loadOf c.t.X) l| *
          c.t.X (.inr (.inr l)) * c.s.st.tau / (c.params.alpha * c.params.h) ≤
          (decode δ : ℝ) := by
    intro B hpos
    set i := blockIx c (.inr (.inr B))
    have hld_true : (src c i (ascOrder c i)).loads = true := by
      change Oracle.isLoadKey I (Oracle.blockAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i) = true
      rw [hblock]; rfl
    obtain ⟨BF, hBF_w, hBF_val, hBF_cost, _⟩ := hcost.2 i hld_true hpos
    have hB_eq_BF : B.val = BF.val := by
      have hi_val : i.val = I.m + I.m + B.val := blockIx_cost_val c B
      omega
    set idx := (ascOrder c i).trans (finCongr hBF_w.symm)
    set z : Fin (F.width BF) → ℝ := (src c i idx).base
    have hz_pos : z ∈ posOrthant := Oracle.source_base_pos (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i idx
    have hloc := localCost_at_base_eq c hcoord hblock B idx
    have hF_cost_eq : F.cost BF z = I.cost B (I.loadOf c.t.X) := by
      rw [← hBF_cost]; exact hloc.1
    have hidx_symm : ∀ a : Fin (F.width BF),
        (idx.symm a).val = ((ascOrder c i).symm (finCongr hBF_w a)).val := fun _ => rfl
    have hxs_rep : Eval.Represents x.2.2.2.2.1.2.2.2.2.2.1.2.2
        (EvalF0.loadRatioList (EvalF0.blockStart bOut.2.1.2.1.1 B.val)
          (Coordinates.read bOut.2.1.1 B.val) x.2.1.1 x.2.1.2.1.2.2 bOut.2.1.2.1.2) z := by
      refine ⟨fun r =>
        let r' : Fin (ascSize c i) := finCongr hBF_w r
        let j := Coordinates.read bOut.2.1.2.1.2 (EvalF0.blockStart bOut.2.1.2.1.1 B.val + r'.val)
        (((Coordinates.read x.2.1.2.1.2.2 j, 0), x.2.1.1) : Ratio), ?_, ?_, ?_⟩
      · apply List.ext_getElem
        · simp only [EvalF0.loadRatioList, List.length_map, List.length_range, List.length_ofFn, hBF_w]
          exact hbs_read B
        · intro k hk1 hk2
          simp [EvalF0.loadRatioList, Fin.val_cast]
      · intro r
        set r' : Fin (ascSize c i) := finCongr hBF_w r
        obtain ⟨l, hl, _, hsymm⟩ := hload_of_Br B r'
        dsimp only
        rw [hl]
        have hmod : SignedRatio.model (((Coordinates.read x.2.1.2.1.2.2 l.val, 0), x.2.1.1) : Ratio) =
            c.t.X (.inr (.inr l)) := by
          rw [hload l, SignedRatio.model]
          simp [Coordinates.read, List.getD_eq_getElem?_getD, raw]
        rw [hmod]
        unfold z src Oracle.sourceData
        change c.t.X (.inr (.inr l)) =
          c.t.X (Oracle.coordAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le (idx.symm r).val)
        rw [hidx_symm r, hsymm, hcoord]
      · intro r
        set r' : Fin (ascSize c i) := finCongr hBF_w r
        obtain ⟨l, hl, _, _⟩ := hload_of_Br B r'
        dsimp only
        rw [hl]
        simpa [Coordinates.read, List.getD_eq_getElem?_getD] using hfineWidth.2 l
    have hreq_eq : EvalF0.reqOfBlock B.val stat =
        (BF.val, x.2.2.2.2.1.2.2.2.2.2.1.1, BlockFlow.Applications.Circuit.Precision.scale x.2.2.2.2.1.2.2.2.2.2.1.1,
          x.2.2.2.2.1.2.2.2.2.2.1.2.2,
          EvalF0.loadRatioList (EvalF0.blockStart bOut.2.1.2.1.1 B.val)
            (Coordinates.read bOut.2.1.1 B.val) x.2.1.1 x.2.1.2.1.2.2 bOut.2.1.2.1.2) := by
      unfold EvalF0.reqOfBlock
      dsimp only [stat, EvalF0.makeStaticC2, inp, p1, Build.pureStage1]
      rw [hB_eq_BF, hfineBits.2]
    have hEv := hE.eval BF x.2.2.2.2.1.2.2.2.2.2.1.1 x.2.2.2.2.1.2.2.2.2.2.1.2.2 z _
      hfineBits.1 hfineWidth.1 hz_pos hxs_rep
    rw [← hreq_eq] at hEv
    obtain ⟨hcost_B, hfits_B, hacc_B⟩ := hEv
    refine ⟨hcost_B, fun r l hl hlB hsymm => ?_⟩
    set rF : Fin (F.width BF) := finCongr hBF_w.symm r
    have hr_lt_ans : r.val < (E.run (s, EvalF0.reqOfBlock B.val stat)).2.2.length := by
      rw [hfits_B.2.1, hBF_w]; exact r.isLt
    set fw := Coordinates.read (E.run (s, EvalF0.reqOfBlock B.val stat)).2.2 r.val
    have hfw_mem : fw ∈ (E.run (s, EvalF0.reqOfBlock B.val stat)).2.2 := by
      unfold fw Coordinates.read
      rw [List.getElem?_eq_getElem hr_lt_ans, Option.getD_some]
      exact List.getElem_mem hr_lt_ans
    have hfw_val : Valid x.2.2.2.2.1.2.2.2.2.2.1.1 fw.2 := (hfits_B.2.2 fw hfw_mem).2.1
    -- Choose ε := min 1 ((α * h * δ) / max (τ * cbar) (α * h * δ))
    have hτ_nn : 0 ≤ c.s.st.tau := c.active.ipm.1.tau_pos.le
    have hδr_pos : (0 : ℝ) < (decode δ : ℝ) := by exact_mod_cast hδ_pos_q
    have hαhδ_pos : 0 < c.params.alpha * c.params.h * (decode δ : ℝ) := by positivity
    set den_ε := max (1 : ℝ) (c.s.st.tau * cbar / (c.params.alpha * c.params.h * (decode δ : ℝ)))
    have hden_ge1 : 1 ≤ den_ε := le_max_left _ _
    set ε : ℝ := 1 / den_ε
    have hε_le1 : ε ≤ 1 := div_le_one_of_le₀ hden_ge1 (by linarith)
    have hε_κ : κ ≤ ε * 2 ^ x.2.2.2.2.1.2.2.2.2.2.1.1 := by
      have hrew : ε * (2 : ℝ) ^ x.2.2.2.2.1.2.2.2.2.2.1.1 =
          (2 : ℝ) ^ x.2.2.2.2.1.2.2.2.2.2.1.1 / den_ε := by
        dsimp only [ε]; rw [one_div_mul_eq_div]
      rw [hrew, le_div_iff₀ (by linarith)]
      exact hfine_b
    have hacc := hacc_B ε hε_le1 hε_κ
    have hgrad_at : gradientAt x.2.2.2.2.1.2.2.2.2.2.1.1 (E.run (s, EvalF0.reqOfBlock B.val stat)).2 rF.val =
        signedReal x.2.2.2.2.1.2.2.2.2.2.1.1 fw := by
      unfold gradientAt fw Coordinates.read
      rw [List.getD_eq_getElem?_getD]; rfl
    have hgrad_eq : costGrad (F.cost BF) z rF = costGrad I.totalCost (I.loadOf c.t.X) l := by
      rw [← hBF_cost]
      have hidx_rF : idx ((ascOrder c i).symm r) = rF := by
        simp [idx, rF]
      rw [← hidx_rF]
      exact hloc.2 ((ascOrder c i).symm r) l hsymm
    have hz_rF : z rF = c.t.X (.inr (.inr l)) := by
      unfold z src Oracle.sourceData
      change c.t.X (Oracle.coordAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le (idx.symm rF).val) = _
      rw [hidx_symm rF]
      have hfc : finCongr hBF_w rF = r := by simp [rF]
      rw [hfc, hsymm, hcoord]
    have hga := hacc.2 rF
    rw [hgrad_at, hgrad_eq, hz_rF, hF_cost_eq] at hga
    have hcost_nn : 0 ≤ I.cost B (I.loadOf c.t.X) :=
      I.cost_nonneg B _ (fun j => (c.hyp.pos (.inr (.inr j))).le)
    have hcbar_nn : 0 ≤ cbar := hcost_nn.trans (hcbar_le B)
    have hε_pos : 0 < ε := by unfold ε; positivity
    have hga_cbar : |signedReal x.2.2.2.2.1.2.2.2.2.2.1.1 fw - costGrad I.totalCost (I.loadOf c.t.X) l| *
        c.t.X (.inr (.inr l)) ≤ ε * cbar :=
      hga.trans (mul_le_mul_of_nonneg_left (hcbar_le B) hε_pos.le)
    refine ⟨hfw_val, ?_, ?_⟩
    · -- Exponent cap: `|signedReal b fw| * S_fine ≤ expCap`
      have hXl_pos : 0 < c.t.X (.inr (.inr l)) := c.hyp.pos (.inr (.inr l))
      have hdiff_le : |signedReal x.2.2.2.2.1.2.2.2.2.2.1.1 fw - costGrad I.totalCost (I.loadOf c.t.X) l| ≤
          cbar / c.t.X (.inr (.inr l)) := by
        rw [le_div_iff₀ hXl_pos]
        exact hga_cbar.trans (mul_le_of_le_one_left hcbar_nn hε_le1)
      have habs_le : |signedReal x.2.2.2.2.1.2.2.2.2.2.1.1 fw| ≤
          |costGrad I.totalCost (I.loadOf c.t.X) l| + cbar / c.t.X (.inr (.inr l)) := by
        have htri := abs_add_le (costGrad I.totalCost (I.loadOf c.t.X) l)
          (signedReal x.2.2.2.2.1.2.2.2.2.2.1.1 fw - costGrad I.totalCost (I.loadOf c.t.X) l)
        have : costGrad I.totalCost (I.loadOf c.t.X) l +
            (signedReal x.2.2.2.2.1.2.2.2.2.2.1.1 fw - costGrad I.totalCost (I.loadOf c.t.X) l) =
            signedReal x.2.2.2.2.1.2.2.2.2.2.1.1 fw := by ring
        rw [this] at htri; linarith
      exact (mul_le_mul_of_nonneg_right habs_le (Nat.cast_nonneg _)).trans (hfine_cap l)
    · -- Weighted gradient error `≤ δ`
      have hden_ge2 : c.s.st.tau * cbar / (c.params.alpha * c.params.h * (decode δ : ℝ)) ≤ den_ε :=
        le_max_right _ _
      have hε_tau_cbar : ε * cbar * c.s.st.tau / (c.params.alpha * c.params.h) ≤ (decode δ : ℝ) := by
        have h1 : c.s.st.tau * cbar ≤ den_ε * (c.params.alpha * c.params.h * (decode δ : ℝ)) := by
          rwa [div_le_iff₀ hαhδ_pos] at hden_ge2
        rw [div_le_iff₀ (mul_pos hα_pos hh_pos)]
        unfold ε
        rw [one_div_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < den_ε)]
        linarith
      calc |signedReal x.2.2.2.2.1.2.2.2.2.2.1.1 fw - costGrad I.totalCost (I.loadOf c.t.X) l| *
              c.t.X (.inr (.inr l)) * c.s.st.tau / (c.params.alpha * c.params.h)
          ≤ (ε * cbar) * c.s.st.tau / (c.params.alpha * c.params.h) := by
            apply div_le_div_of_nonneg_right _ (mul_pos hα_pos hh_pos).le
            exact mul_le_mul_of_nonneg_right hga_cbar hτ_nn
        _ ≤ (decode δ : ℝ) := hε_tau_cbar
  -- Now establish `cOut.1 = s`, `primalFn`, `blockHeads`, and evaluator cost bound!
  have hloopOut_eq : EvalF0.loopOut E ((EvalF0.prepC1 inp).1.1, s, (EvalF0.prepC1 inp).1.2) =
      EvalF0.loopRun E I.K ((0, I.K), s, (p0, zerosK, stat)) := by
    unfold EvalF0.loopOut EvalF0.prepC1
    dsimp only
    rw [hK_eq, Nat.sub_zero]
  have hout_eq : cOut.1 = s := by
    change (EvalF0.evalF0 E (s, inp)).1 = s
    unfold EvalF0.evalF0
    dsimp only
    rw [hloopOut_eq]
    exact hL_s
  have hprimal_eq : cOut.2.1 = (EvalF0.loopRun E I.K ((0, I.K), s, (p0, zerosK, stat))).2.2.1 := by
    change (EvalF0.evalF0 E (s, inp)).2.1 = _
    unfold EvalF0.evalF0 EvalF0.finishC3
    dsimp only
    rw [hloopOut_eq]
  have hbh_eq : cOut.2.2 = EvalF0.blockHeads ((I.m, I.K, x.2.2.2.2.1.2.2.1.1),
      (EvalF0.loopRun E I.K ((0, I.K), s, (p0, zerosK, stat))).2.2.1,
      (EvalF0.loopRun E I.K ((0, I.K), s, (p0, zerosK, stat))).2.2.2.1,
      stat.2.2.1.1, EvalF0.ceilPowTable (I.J + 3)) := by
    change (EvalF0.evalF0 E (s, inp)).2.2 = _
    unfold EvalF0.evalF0 EvalF0.finishC3
    dsimp only
    rw [hloopOut_eq, hL_stat]
    unfold EvalF0.prepC1
    dsimp only
    rw [hm_eq, hJ_eq, hK_eq]
    rfl
  have hbsum_eq : ∀ B < I.K,
      Coordinates.read (EvalF0.loopRun E I.K ((0, I.K), s, (p0, zerosK, stat))).2.2.2.1 B =
        ((List.range (Coordinates.read stat.2.2.1.1 B)).map fun r =>
          let j := Coordinates.read stat.2.2.1.2.2 (EvalF0.blockStart stat.2.2.1.2.1 B + r)
          EvalF0.decodeAndFloor stat j (Coordinates.read (E.run (s, EvalF0.reqOfBlock B stat)).2.2 r)).sum :=
    fun B hB => hL_bsum B (Nat.zero_le _) hB
  set primalFn : Fin c.saddle.N → ℕ := fun a => Coordinates.read cOut.2.1 a.val
  refine ⟨hout_eq, ⟨primalFn, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- Accuracy of `primalFn a` for every `a : Fin c.saddle.N`
    intro a
    obtain ⟨y, rfl⟩ := exists_coordIx c a
    rcases y with e | e | l
    · -- Flow coordinate `e`
      have hval_e : primalFn (coordIx c (.inl e)) = EvalF0.flowF0Word (EvalF0.toPrimalInitIn inp) e.val := by
        dsimp only [primalFn]
        rw [hprimal_eq, coordIx_flow_val, hL_fs e.val (by change e.val < inp.1.1.2.1 + inp.1.1.2.1; rw [hm_eq]; omega)]
        unfold p0 EvalF0.primalInit EvalF0.primalInitEntry EvalF0.primalInitLen
        simp only [Coordinates.read, List.getElem?_map, EvalF0.toPrimalInitIn, hm_eq, hJ_eq]
        rw [List.getElem?_range (by omega)]
        simp only [Option.map_some, Option.getD_some, e.isLt, ↓reduceIte]
      rw [hval_e]
      have hlin_e := hlin (.inl e)
      have hnumC_e : (numC I (.inl e)).val = e.val := by simp [numC, finSumFinEquiv]
      rw [hnumC_e] at hlin_e
      have hF0_e : c.saddle.F 0 (coordIx c (.inl e)) =
          c.t.X (.inl e) / (c.params.alpha * c.params.h) *
            (c.s.st.c (.inl e) - 1 / c.t.X (.inl e) -
              ((c.s.y (.inl (I.G.head e)) - c.s.y (.inl (I.G.tail e))) +
                c.s.y (.inr (.inl e)) - I.coeff e * c.s.y (.inr (.inr (I.group e))))) := by
        rw [hF0 (.inl e)]; rfl
      have hed_e : Coordinates.read (EvalF0.toPrimalInitIn inp).2.2.1 e.val =
          ((I.G.tail e).val, (I.G.head e).val, (I.group e).val) := by
        change Coordinates.read statDummy.2.1 e.val = _
        simp [Coordinates.read, hsd_ends, e.isLt]
      have hbd := EvalF0Proof.flowF0Word_bounds (EvalF0.toPrimalInitIn inp) e.val
        (c.t.X (.inl e)) (c.s.st.c (.inl e)) (c.s.y (.inl (I.G.head e)))
        (c.s.y (.inl (I.G.tail e))) (c.s.y (.inr (.inl e))) (c.s.y (.inr (.inr (I.group e))))
        (I.coeff e) c.params.h c.params.alpha (c.saddle.F 0 (coordIx c (.inl e)))
        hDpos hSpos hnG_pos hhN_pos hstepH.1 hαN_pos hstepA.1
        (by
          change 0 < (x.2.2.1.2[e.val]?.getD (0, 0)).2
          simpa [List.getD_eq_getElem?_getD] using hlin_e.1)
        (by
          change c.t.X (.inl e) = ((x.2.1.2.1.1[e.val]?.getD 0 : ℕ) : ℝ) / x.2.1.1
          simpa [List.getD_eq_getElem?_getD] using hflow e)
        (c.hyp.pos (.inl e))
        (by
          change c.s.st.c (.inl e) = ((x.2.2.1.2[e.val]?.getD (0, 0)).1 : ℝ) / (x.2.2.1.2[e.val]?.getD (0, 0)).2
          simpa [List.getD_eq_getElem?_getD] using hlin_e.2)
        (by
          rw [hed_e]; change c.s.y (.inl (I.G.head e)) = FixedGrid.value x.2.1.1 (x.2.1.2.2.1[(I.G.head e).val]?.getD default)
          simpa [List.getD_eq_getElem?_getD] using hyBal (I.G.head e))
        (by
          rw [hed_e]; change c.s.y (.inl (I.G.tail e)) = FixedGrid.value x.2.1.1 (x.2.1.2.2.1[(I.G.tail e).val]?.getD default)
          simpa [List.getD_eq_getElem?_getD] using hyBal (I.G.tail e))
        (by
          change c.s.y (.inr (.inl e)) = FixedGrid.value x.2.1.1 (x.2.1.2.2.2.1[e.val]?.getD default)
          simpa [List.getD_eq_getElem?_getD] using hyCap e)
        (by
          rw [hed_e]; change c.s.y (.inr (.inr (I.group e))) = FixedGrid.value x.2.1.1 (x.2.1.2.2.2.2[(I.group e).val]?.getD default)
          simpa [List.getD_eq_getElem?_getD] using hyLoad (I.group e))
        (by
          change I.coeff e = FixedGrid.value x.1.2.2.2.2.1 (x.1.2.2.2.2.2.1[e.val]?.getD default)
          simpa [List.getD_eq_getElem?_getD] using (hcoeff.2 e).symm)
        hstepH.2 hstepA.2 hF0_e
      refine ⟨hbd.1, hbd.2.trans ?_⟩
      exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
    · -- Slack coordinate `e`
      have hval_e : primalFn (coordIx c (.inr (.inl e))) =
          EvalF0.slackF0Word (EvalF0.toPrimalInitIn inp) e.val := by
        dsimp only [primalFn]
        rw [hprimal_eq, coordIx_slack_val,
          hL_fs (I.m + e.val) (by change I.m + e.val < inp.1.1.2.1 + inp.1.1.2.1; rw [hm_eq]; omega)]
        unfold p0 EvalF0.primalInit EvalF0.primalInitEntry EvalF0.primalInitLen
        simp only [Coordinates.read, List.getElem?_map, EvalF0.toPrimalInitIn, hm_eq, hJ_eq]
        rw [List.getElem?_range (by omega)]
        simp only [Option.map_some, Option.getD_some]
        rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
      rw [hval_e]
      have hlin_e := hlin (.inr (.inl e))
      have hnumC_e : (numC I (.inr (.inl e))).val = I.m + e.val := by simp [numC, finSumFinEquiv]
      rw [hnumC_e] at hlin_e
      have hF0_e : c.saddle.F 0 (coordIx c (.inr (.inl e))) =
          c.t.X (.inr (.inl e)) / (c.params.alpha * c.params.h) *
            (c.s.st.c (.inr (.inl e)) - 1 / c.t.X (.inr (.inl e)) - c.s.y (.inr (.inl e))) := by
        rw [hF0 (.inr (.inl e))]; rfl
      have hbd := EvalF0Proof.slackF0Word_bounds (EvalF0.toPrimalInitIn inp) e.val
        (c.t.X (.inr (.inl e))) (c.s.st.c (.inr (.inl e))) (c.s.y (.inr (.inl e)))
        c.params.h c.params.alpha (c.saddle.F 0 (coordIx c (.inr (.inl e))))
        hSpos hnG_pos hhN_pos hstepH.1 hαN_pos hstepA.1
        (by
          change 0 < (x.2.2.1.2[inp.1.1.2.1 + e.val]?.getD (0, 0)).2
          rw [hm_eq]; simpa [List.getD_eq_getElem?_getD] using hlin_e.1)
        (by
          change c.t.X (.inr (.inl e)) = ((x.2.1.2.1.2.1[e.val]?.getD 0 : ℕ) : ℝ) / x.2.1.1
          simpa [List.getD_eq_getElem?_getD] using hslack e)
        (c.hyp.pos (.inr (.inl e)))
        (by
          change c.s.st.c (.inr (.inl e)) =
            ((x.2.2.1.2[inp.1.1.2.1 + e.val]?.getD (0, 0)).1 : ℝ) /
            (x.2.2.1.2[inp.1.1.2.1 + e.val]?.getD (0, 0)).2
          rw [hm_eq]; simpa [List.getD_eq_getElem?_getD] using hlin_e.2)
        (by
          change c.s.y (.inr (.inl e)) = FixedGrid.value x.2.1.1 (x.2.1.2.2.2.1[e.val]?.getD default)
          simpa [List.getD_eq_getElem?_getD] using hyCap e)
        hstepH.2 hstepA.2 hF0_e
      refine ⟨hbd.1, hbd.2.trans ?_⟩
      exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
    · -- Load coordinate `l`
      set B := I.block l
      set i := blockIx c (.inr (.inr B))
      have hl_mem : c.saddle.blk (coordIx c (.inr (.inr l))) = i := by rw [hblk]; rfl
      set r := ascOrder c i ⟨coordIx c (.inr (.inr l)), hl_mem⟩
      have hsz_pos : 0 < ascSize c i := lt_of_le_of_lt (Nat.zero_le _) r.isLt
      obtain ⟨l', hl'_read, hl'_blk, hsymm⟩ := hload_of_Br B r
      have hll : l' = l := by
        have h1 : ((ascOrder c i).symm r).val = coordIx c (.inr (.inr l)) := by
          dsimp only [r]; rw [Equiv.symm_apply_apply]
        have h2 := (coordIx_bijective c).1 (hsymm.symm.trans h1)
        exact Sum.inr.inj (Sum.inr.inj h2)
      rcases hll with rfl
      have hr_lt_bs : r.val < Coordinates.read stat.2.2.1.1 B.val := by
        change r.val < Coordinates.read bOut.2.1.1 B.val
        rw [hbs_read B]; exact r.isLt
      have hval_l : primalFn (coordIx c (.inr (.inr l'))) =
          EvalF0.decodeAndFloor stat l'.val
            (Coordinates.read (E.run (s, EvalF0.reqOfBlock B.val stat)).2.2 r.val) := by
        dsimp only [primalFn]
        rw [hprimal_eq, coordIx_load_val]
        have hll_eq := hL_load B.val (Nat.zero_le _) B.isLt r.val hr_lt_bs
        have hsm : stat.1.1.1 = I.m := hm_eq
        have hread_eq : Coordinates.read stat.2.2.1.2.2 (EvalF0.blockStart stat.2.2.1.2.1 B.val + r.val) = l'.val :=
          hl'_read
        rw [hread_eq, hsm] at hll_eq
        exact hll_eq
      rw [hval_l]
      obtain ⟨_, hfw_spec⟩ := heval_block B hsz_pos
      obtain ⟨hfw_val, hfw_cap, hfw_err⟩ := hfw_spec r l' hl'_read hl'_blk hsymm
      have hlin_l := hlin (.inr (.inr l'))
      have hnumC_l : (numC I (.inr (.inr l'))).val = I.m + I.m + l'.val := by
        simp [numC, finSumFinEquiv]; omega
      rw [hnumC_l] at hlin_l
      have hF0_l : c.saddle.F 0 (coordIx c (.inr (.inr l'))) =
          c.t.X (.inr (.inr l')) / (c.params.alpha * c.params.h) *
            (c.s.st.tau * costGrad I.totalCost (I.loadOf c.t.X) l' + c.s.st.c (.inr (.inr l')) -
              ((Coordinates.read stat.2.1.2.1 l'.val : ℕ) : ℝ) / c.t.X (.inr (.inr l')) -
              c.s.y (.inr (.inr l'))) := by
        rw [hF0 (.inr (.inr l'))]
        change _ = c.t.X (.inr (.inr l')) / (c.params.alpha * c.params.h) *
          (c.s.st.tau * costGrad I.totalCost (I.loadOf c.t.X) l' + c.s.st.c (.inr (.inr l')) -
            ((Coordinates.read bOut.1.1 l'.val : ℕ) : ℝ) / c.t.X (.inr (.inr l')) - c.s.y (.inr (.inr l')))
        rw [hgs_read l']; rfl
      have hld_le_max : Coordinates.read stat.2.1.1 l'.val ≤ EvalF0.maxLoadOf x.2.1.2.1.2.2 :=
        (EvalF0Proof.maxLoadOf_spec x.2.1.2.1.2.2).2 l'.val (hlens.2.2.1.symm ▸ l'.isLt)
      exact EvalF0Proof.decodeAndFloor_bounds stat l'.val
        (Coordinates.read (E.run (s, EvalF0.reqOfBlock B.val stat)).2.2 r.val)
        x.2.2.2.2.1.2.2.2.2.2.1.1 x.2.2.2.2.1.2.2.2.2.2.2.2 (EvalF0.maxLoadOf x.2.1.2.1.2.2)
        (c.t.X (.inr (.inr l'))) (c.s.st.c (.inr (.inr l'))) (c.s.y (.inr (.inr l')))
        c.s.st.tau c.params.h c.params.alpha (costGrad I.totalCost (I.loadOf c.t.X) l')
        (c.saddle.F 0 (coordIx c (.inr (.inr l'))))
        hSpos hnG_pos htau.1 hhN_pos hstepH.1 hαN_pos hstepA.1 hfineBits.2 hδ_den_pos
        rfl (le_max_left _ _) (le_max_right _ _) hld_le_max
        (by
          change 0 < (x.2.2.1.2[inp.1.1.2.1 + inp.1.1.2.1 + l'.val]?.getD (0, 0)).2
          rw [hm_eq]; simpa [List.getD_eq_getElem?_getD] using hlin_l.1)
        (by
          change c.t.X (.inr (.inr l')) = ((x.2.1.2.1.2.2[l'.val]?.getD 0 : ℕ) : ℝ) / x.2.1.1
          simpa [List.getD_eq_getElem?_getD] using hload l')
        (c.hyp.pos (.inr (.inr l')))
        (by
          change c.s.st.c (.inr (.inr l')) =
            ((x.2.2.1.2[inp.1.1.2.1 + inp.1.1.2.1 + l'.val]?.getD (0, 0)).1 : ℝ) /
            (x.2.2.1.2[inp.1.1.2.1 + inp.1.1.2.1 + l'.val]?.getD (0, 0)).2
          rw [hm_eq]; simpa [List.getD_eq_getElem?_getD] using hlin_l.2)
        (by
          change c.s.y (.inr (.inr l')) = FixedGrid.value x.2.1.1 (x.2.1.2.2.2.2[l'.val]?.getD default)
          simpa [List.getD_eq_getElem?_getD] using hyLoad l')
        htau.2 hstepH.2 hstepA.2 hF0_l hfw_val hfw_cap
        (by
          change 4 * (((δ.1.1 - δ.1.2 : ℕ) : ℝ) / (δ.2 : ℝ)) ≤ 1 / (x.2.2.2.2.1.1 : ℝ)
          rw [← hδ_cast]; exact hfineMargin.2)
        (by
          change _ ≤ ((δ.1.1 - δ.1.2 : ℕ) : ℝ) / (δ.2 : ℝ)
          rw [← hδ_cast]; exact hfw_err)
  · -- `cOut.2.2.length = c.saddle.q`
    rw [hbh_eq]
    unfold EvalF0.blockHeads EvalF0.blockHeadCount
    simp only [List.length_map, List.length_range]
    have := card_q c; omega
  · -- `(cOut.2.2.getD i default).1 = if i < I.m + I.m then 0 else i - (I.m + I.m)`
    intro i hi
    rw [hbh_eq]
    unfold EvalF0.blockHeads EvalF0.blockHeadEntry EvalF0.blockHeadCount
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    split_ifs <;> rfl
  · -- `(cOut.2.2.getD i default).2.1 = if i < I.m + I.m then 0 else 1`
    intro i hi
    rw [hbh_eq]
    unfold EvalF0.blockHeads EvalF0.blockHeadEntry EvalF0.blockHeadCount
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    split_ifs <;> rfl
  · -- `(cOut.2.2.getD i.val default).2.2.1 = grid (ascSize c i + 2) B_rad`
    intro i
    have hi : i.val < I.m + I.m + I.K := by have := card_q c; omega
    rw [hbh_eq]
    unfold EvalF0.blockHeads EvalF0.blockHeadEntry EvalF0.blockHeadCount
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    rcases blockIx_cases c i with ⟨e, rfl, he⟩ | ⟨e, rfl, he⟩ | ⟨B, rfl, hB⟩
    · rw [if_pos (by omega)]
      have hsz1 : ascSize c (blockIx c (.inl e)) = 1 := (fiber_flow c hblk e).1
      rw [hsz1, show (1 : ℕ) + 2 = 3 from rfl]
      exact (congrArg (64 * ·) hgridBase).trans (grid_three _)
    · rw [if_pos (by omega)]
      have hsz1 : ascSize c (blockIx c (.inr (.inl e))) = 1 := (fiber_slack c hblk e).1
      rw [hsz1, show (1 : ℕ) + 2 = 3 from rfl]
      exact (congrArg (64 * ·) hgridBase).trans (grid_three _)
    · rw [if_neg (by omega)]
      have hsub : (blockIx c (.inr (.inr B))).val - (I.m + I.m) = B.val := by omega
      rw [hsub]
      have hszB : Coordinates.read stat.2.2.1.1 B.val = ascSize c (blockIx c (.inr (.inr B))) := hbs_read B
      rw [hszB]
      have hsz_le_J : ascSize c (blockIx c (.inr (.inr B))) ≤ I.J := by
        rw [(fiber_cost c hblk B).1]
        exact (List.length_filter_le _ _).trans (by simp)
      have hcp := EvalF0.ceilPowTable_spec (I.J + 3) (ascSize c (blockIx c (.inr (.inr B))) + 3) (by omega)
      rw [hcp]
      change x.2.2.2.2.1.2.2.1.1 * _ * _ * _ = _
      rw [hgridBase]
      exact grid_succ_two _ _
  · -- `(cOut.2.2.getD i.val default).2.2.2 = ∑ a with c.saddle.blk a = i, primalFn a`
    intro i
    have hi : i.val < I.m + I.m + I.K := by have := card_q c; omega
    rw [hbh_eq]
    unfold EvalF0.blockHeads EvalF0.blockHeadEntry EvalF0.blockHeadCount
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    rcases blockIx_cases c i with ⟨e, rfl, he⟩ | ⟨e, rfl, he⟩ | ⟨B, rfl, hB⟩
    · rw [if_pos (by omega)]
      have hsing : univ.filter (fun a => c.saddle.blk a = blockIx c (.inl e)) = {coordIx c (.inl e)} := by
        ext a; obtain ⟨y, rfl⟩ := exists_coordIx c a
        simp only [mem_filter, mem_univ, true_and, mem_singleton, hblk y,
          (blockIx_bijective c).1.eq_iff, (coordIx_bijective c).1.eq_iff]
        rcases y with e' | e' | l <;> simp [blkOf]
      rw [hsing, Finset.sum_singleton]
      dsimp only [primalFn]
      rw [hprimal_eq, coordIx_flow_val, he]
    · rw [if_pos (by omega)]
      have hsing : univ.filter (fun a => c.saddle.blk a = blockIx c (.inr (.inl e))) =
          {coordIx c (.inr (.inl e))} := by
        ext a; obtain ⟨y, rfl⟩ := exists_coordIx c a
        simp only [mem_filter, mem_univ, true_and, mem_singleton, hblk y,
          (blockIx_bijective c).1.eq_iff, (coordIx_bijective c).1.eq_iff]
        rcases y with e' | e' | l <;> simp [blkOf]
      rw [hsing, Finset.sum_singleton]
      dsimp only [primalFn]
      rw [hprimal_eq, coordIx_slack_val, he]
    · rw [if_neg (by omega)]
      have hsub : (blockIx c (.inr (.inr B))).val - (I.m + I.m) = B.val := by omega
      rw [hsub]
      change Coordinates.read (EvalF0.loopRun E I.K ((0, I.K), s, (p0, zerosK, stat))).2.2.2.1 B.val = _
      rw [hbsum_eq B.val B.isLt]
      have hszB : Coordinates.read stat.2.2.1.1 B.val = ascSize c (blockIx c (.inr (.inr B))) := hbs_read B
      rw [hszB]
      have hnat_sum : ∑ a with c.saddle.blk a = blockIx c (.inr (.inr B)), primalFn a =
          ∑ r : Fin (ascSize c (blockIx c (.inr (.inr B)))),
            primalFn ((ascOrder c (blockIx c (.inr (.inr B)))).symm r).val := by
        rw [(ascOrder c (blockIx c (.inr (.inr B)))).symm.sum_comp (fun f : Fiber c.saddle _ => primalFn f.val)]
        exact Finset.sum_subtype (univ.filter fun a => c.saddle.blk a = blockIx c (.inr (.inr B)))
          (fun a => by simp) primalFn
      rw [hnat_sum, ← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro r hr1 hr2
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        have hr : r < ascSize c (blockIx c (.inr (.inr B))) := by simpa using hr1
        obtain ⟨l, hl_read, _, hsymm⟩ := hload_of_Br B ⟨r, hr⟩
        rw [hsymm]
        dsimp only [primalFn]
        rw [hprimal_eq, coordIx_load_val]
        have hll_eq := hL_load B.val (Nat.zero_le _) B.isLt r (hszB.symm ▸ hr)
        have hsm : stat.1.1.1 = I.m := hm_eq
        rw [hsm] at hll_eq
        change _ = Coordinates.read (EvalF0.loopRun E I.K ((0, I.K), s, (p0, zerosK, stat))).2.2.1 (I.m + I.m + l.val)
        rw [← hl_read]
        exact hll_eq.symm
  · -- Evaluator cost bound for every nonempty block `B < I.K`
    intro B hB hpos
    have hpos' : 0 < ascSize c (blockIx c (.inr (.inr ⟨B, hB⟩))) := by
      rwa [show p1.1.2.2.2.2.2.1 = bOut.2.1.1 from rfl, hbs_read ⟨B, hB⟩] at hpos
    exact (heval_block ⟨B, hB⟩ hpos').1

/-! ## Step 2: `wordsSmall_of_build` -/

theorem wordsSmall_of_build {S : Type} {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (s : S) (x : Build.Words) (blockHeads : List BlockHead)
    (w v j a A : ℕ)
    (hA : 16 ≤ A)
    (hdims : x.1.1 = (I.n, I.m, I.J, I.K))
    (hends : x.1.2.1 = List.ofFn fun e => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val))
    (hblocks : x.1.2.2.1 = List.ofFn fun l => (I.block l).val)
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    -- Bounds from `x.Bounded w v`
    (hm_w : I.m ≤ 2 ^ w) (hJ_w : I.J ≤ 2 ^ w) (hK_w : I.K ≤ 2 ^ w)
    (hD_w : x.1.2.2.2.2.1 ≤ 2 ^ w) (hS_w : x.2.1.1 ≤ 2 ^ w)
    (hcoeff_w : ∀ p ∈ x.1.2.2.2.2.2.1, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w)
    (hflow_w : ∀ u ∈ x.2.1.2.1.1, u ≤ 2 ^ w)
    (hslack_w : ∀ u ∈ x.2.1.2.1.2.1, u ≤ 2 ^ w)
    (hload_w : ∀ u ∈ x.2.1.2.1.2.2, u ≤ 2 ^ w)
    (hyBal_w : ∀ p ∈ x.2.1.2.2.1, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w)
    (hyCap_w : ∀ p ∈ x.2.1.2.2.2.1, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w)
    (hyLoad_w : ∀ p ∈ x.2.1.2.2.2.2, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w)
    (hlin_w : ∀ p ∈ x.2.2.1.2, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w)
    (hcs_words_v : ∀ t ∈ [x.2.2.2.2.1.2.1.1.1, x.2.2.2.2.1.2.1.1.2.1, x.2.2.2.2.1.2.1.1.2.2,
      x.2.2.2.2.1.2.1.2.1.1, x.2.2.2.2.1.2.1.2.1.2.1, x.2.2.2.2.1.2.1.2.1.2.2,
      x.2.2.2.2.1.2.1.2.2.1.1, x.2.2.2.2.1.2.1.2.2.1.2], t ≤ 2 ^ v)
    (hcs_ratios_v : ∀ t ∈ [x.2.2.2.2.1.2.1.2.2.2.1.1, x.2.2.2.2.1.2.1.2.2.2.1.2.1,
      x.2.2.2.2.1.2.1.2.2.2.1.2.2, x.2.2.2.2.1.2.1.2.2.2.2.1,
      x.2.2.2.2.1.2.1.2.2.2.2.2.1, x.2.2.2.2.1.2.1.2.2.2.2.2.2],
      t.1.1 ≤ 2 ^ v ∧ t.1.2 ≤ 2 ^ v ∧ t.2 ≤ 2 ^ v)
    (hgridBase_eq : x.2.2.2.2.1.2.2.1.1 = 2 ^ (2 * x.2.2.2.2.1.2.1.2.1.1 + 6))
    (hgridBase_v : x.2.2.2.2.1.2.2.1.1 ≤ 2 ^ v)
    -- `blockHeads` specs
    (hbh_id : ∀ i < I.m + I.m + I.K,
      (blockHeads.getD i default).1 = if i < I.m + I.m then 0 else i - (I.m + I.m))
    (hbh_ld : ∀ i < I.m + I.m + I.K,
      (blockHeads.getD i default).2.1 = if i < I.m + I.m then 0 else 1)
    (hbh_grid : ∀ i : Fin c.saddle.q,
      (blockHeads.getD i.val default).2.2.1 = grid (ascSize c i + 2) x.2.2.2.2.1.2.1.2.1.1) :
    let V := A * (j + 1) * (w + v + scaleBits d.R + a + 1)
    let statDummy := staticWithInc (staticNoInc x.1) ([], [])
    let bOut := Blocks.buildBlocks (statDummy, x.2.1, x.2.2.1)
    let ctx : Ctx S := (s, (x.2.2.2.2.1.2.1, blockHeads, bOut.2.2))
    WordsSmall c.saddle.q V ctx := by
  intro V statDummy bOut ctx
  have hV_ge : 16 * (w + v + 1) ≤ V := by
    have h1 : 1 ≤ j + 1 := Nat.succ_pos j
    have h2 : w + v + 1 ≤ w + v + scaleBits d.R + a + 1 := by omega
    have h3 : 16 * 1 * (w + v + 1) ≤ A * (j + 1) * (w + v + scaleBits d.R + a + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul hA h1) h2
    dsimp only [V]; omega
  have hw_le_V : w ≤ V := by omega
  have hv_le_V : v ≤ V := by omega
  have h2w_le_2V : 2 ^ w ≤ 2 ^ V := Nat.pow_le_pow_right (by decide) hw_le_V
  have h2v_le_2V : 2 ^ v ≤ 2 ^ V := Nat.pow_le_pow_right (by decide) hv_le_V
  have h2v1_le_2V : 2 ^ v + 2 ^ v ≤ 2 ^ V := by
    have h1 : 2 ^ v + 2 ^ v = 2 ^ (v + 1) := by rw [pow_succ]; ring
    rw [h1]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1_le_2V : 1 ≤ 2 ^ V := Nat.one_le_two_pow
  -- Helper: reading an element from a bounded list gives `≤ 2 ^ w`
  have read_nat_le : ∀ (l : List ℕ) (i : ℕ), (∀ u ∈ l, u ≤ 2 ^ w) → Coordinates.read l i ≤ 2 ^ w := by
    intro l i hl
    unfold Coordinates.read
    cases h : l[i]? with
    | none => simp
    | some u => exact hl u (List.mem_of_getElem? h)
  have read_parts_le : ∀ (l : List Parts) (i : ℕ), (∀ p ∈ l, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w) →
      (Coordinates.read l i).1 ≤ 2 ^ w ∧ (Coordinates.read l i).2 ≤ 2 ^ w := by
    intro l i hl
    unfold Coordinates.read
    cases h : l[i]? with
    | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | some p => exact hl p (List.mem_of_getElem? h)
  have normRatio_fits : ∀ (p : Parts) (D : ℕ), p.1 ≤ 2 ^ V → p.2 ≤ 2 ^ V → D ≤ 2 ^ V →
      SignedRatio.Fits (normRatio p D) V := by
    intro p D h1 h2 h3
    unfold normRatio
    refine ⟨?_, h3⟩
    unfold FixedGrid.normalize magnitude
    dsimp only
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `heads`
    intro i
    have hi : i.val < I.m + I.m + I.K := by have := card_q c; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hbh_id i.val hi]
      split_ifs
      · exact Nat.zero_le _
      · exact (show i.val - (I.m + I.m) ≤ I.K by omega).trans (hK_w.trans h2w_le_2V)
    · rw [hbh_ld i.val hi]
      split_ifs
      · exact Nat.zero_le _
      · exact h1_le_2V
    · rw [hbh_grid i]
      have h2B6_le_v : 2 * x.2.2.2.2.1.2.1.2.1.1 + 6 ≤ v := by
        rw [hgridBase_eq] at hgridBase_v
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hgridBase_v
      have hsz_le : ascSize c i ≤ I.J + 1 := by
        rcases blockIx_cases c i with ⟨e, rfl, _⟩ | ⟨e, rfl, _⟩ | ⟨B, rfl, _⟩
        · rw [(fiber_flow c hblk e).1]; omega
        · rw [(fiber_slack c hblk e).1]; omega
        · rw [(fiber_cost c hblk B).1]
          exact ((List.length_filter_le _ _).trans (by simp)).trans (Nat.le_succ _)
      have hclog_le : Nat.clog 2 (ascSize c i + 2 + 1) ≤ w + 3 := by
        apply nat_clog2_le_of_le_pow
        have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
        have hpow : 2 ^ (w + 3) = 8 * 2 ^ w := by rw [pow_add]; ring
        omega
      unfold grid gridBits
      apply Nat.pow_le_pow_right (by decide)
      omega
  · -- `words`
    intro t ht
    exact (hcs_words_v t ht).trans h2v_le_2V
  · -- `ratios`
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hcs_ratios_v t ht
    exact fits_of_parts_le (by omega) (h3.trans h2v_le_2V)
  · -- `members`
    intro mem hmem
    have hgrp := buildBlocks_group_spec (statDummy, x.2.1, x.2.2.1) hdims hends
    dsimp only at hgrp
    have h4w_V : 2 * w + 4 ≤ V := by omega
    have hpow2w : 8 * (2 ^ w * 2 ^ w) ≤ 2 ^ V := by
      have : 8 * (2 ^ w * 2 ^ w) = 2 ^ (2 * w + 3) := by
        rw [pow_add, two_mul, pow_add]; ring
      rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2w2 : 2 ^ w * 2 ^ w ≤ 2 ^ V := by
      have : 2 ^ w * 2 ^ w = 2 ^ (2 * w) := by rw [← pow_add, two_mul]
      rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
    -- `bOut.2.2.2` is `Blocks.memberRows`
    dsimp only [ctx] at hmem
    unfold bOut Blocks.buildBlocks Blocks.memberRows at hmem
    dsimp only [Blocks.toRowInput] at hmem
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hmem
    unfold Blocks.memberRowEntry
    dsimp only
    split_ifs with h1 h2
    · -- Flow member
      unfold Blocks.flowMemberR
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact fits_of_parts_le (by dsimp only; rw [Nat.add_zero]; exact (read_nat_le _ _ hflow_w).trans h2w_le_2V) (hS_w.trans h2w_le_2V)
      · have hl := read_parts_le _ idx hlin_w
        exact fits_of_parts_le (by dsimp only; rw [Nat.add_zero]; exact hl.1.trans h2w_le_2V) (hl.2.trans h2w_le_2V)
      · -- `flowPriceR`
        set pH := Coordinates.read x.2.1.2.2.1 (Coordinates.read statDummy.2.1 idx).2.1
        set pT := Coordinates.read x.2.1.2.2.1 (Coordinates.read statDummy.2.1 idx).1
        set pC := Coordinates.read x.2.1.2.2.2.1 idx
        set pL := Coordinates.read x.2.1.2.2.2.2 (Coordinates.read statDummy.2.1 idx).2.2
        set cf := Coordinates.read statDummy.2.2.2.2.2.1 idx
        have hH : pH.1 ≤ 2 ^ w ∧ pH.2 ≤ 2 ^ w := read_parts_le _ (Coordinates.read statDummy.2.1 idx).2.1 hyBal_w
        have hT : pT.1 ≤ 2 ^ w ∧ pT.2 ≤ 2 ^ w := read_parts_le _ (Coordinates.read statDummy.2.1 idx).1 hyBal_w
        have hC : pC.1 ≤ 2 ^ w ∧ pC.2 ≤ 2 ^ w := read_parts_le _ idx hyCap_w
        have hL : pL.1 ≤ 2 ^ w ∧ pL.2 ≤ 2 ^ w := read_parts_le _ (Coordinates.read statDummy.2.1 idx).2.2 hyLoad_w
        have hcf : cf.1 ≤ 2 ^ w ∧ cf.2 ≤ 2 ^ w := read_parts_le _ idx hcoeff_w
        have hSD : x.2.1.1 * statDummy.2.2.2.2.1 ≤ 2 ^ V :=
          (Nat.mul_le_mul hS_w hD_w).trans hpow2w2
        have hpos_le : statDummy.2.2.2.2.1 * (pH.1 + pT.2 + pC.1) + (cf.1 * pL.2 + cf.2 * pL.1) ≤ 2 ^ V := by
          have ha1 : statDummy.2.2.2.2.1 * (pH.1 + pT.2 + pC.1) ≤ 3 * (2 ^ w * 2 ^ w) := by
            calc statDummy.2.2.2.2.1 * (pH.1 + pT.2 + pC.1)
                ≤ 2 ^ w * (3 * 2 ^ w) := Nat.mul_le_mul hD_w (by omega)
              _ = 3 * (2 ^ w * 2 ^ w) := by ring
          have ha2 : cf.1 * pL.2 + cf.2 * pL.1 ≤ 2 * (2 ^ w * 2 ^ w) := by
            have := Nat.mul_le_mul hcf.1 hL.2
            have := Nat.mul_le_mul hcf.2 hL.1
            omega
          omega
        have hneg_le : statDummy.2.2.2.2.1 * (pH.2 + pT.1 + pC.2) + (cf.1 * pL.1 + cf.2 * pL.2) ≤ 2 ^ V := by
          have ha1 : statDummy.2.2.2.2.1 * (pH.2 + pT.1 + pC.2) ≤ 3 * (2 ^ w * 2 ^ w) := by
            calc statDummy.2.2.2.2.1 * (pH.2 + pT.1 + pC.2)
                ≤ 2 ^ w * (3 * 2 ^ w) := Nat.mul_le_mul hD_w (by omega)
              _ = 3 * (2 ^ w * 2 ^ w) := by ring
          have ha2 : cf.1 * pL.1 + cf.2 * pL.2 ≤ 2 * (2 ^ w * 2 ^ w) := by
            have := Nat.mul_le_mul hcf.1 hL.1
            have := Nat.mul_le_mul hcf.2 hL.2
            omega
          omega
        exact normRatio_fits _ _ hpos_le hneg_le hSD
      · exact fits_of_parts_le (by dsimp only; omega) h1_le_2V
    · -- Slack member
      unfold Blocks.slackMemberR
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact fits_of_parts_le (by dsimp only; rw [Nat.add_zero]; exact (read_nat_le _ _ hslack_w).trans h2w_le_2V) (hS_w.trans h2w_le_2V)
      · have hl := read_parts_le _ (statDummy.1.2.1 + (idx - statDummy.1.2.1)) hlin_w
        exact fits_of_parts_le (by dsimp only; rw [Nat.add_zero]; exact hl.1.trans h2w_le_2V) (hl.2.trans h2w_le_2V)
      · have hC := read_parts_le _ (idx - statDummy.1.2.1) hyCap_w
        exact normRatio_fits _ _ (hC.1.trans h2w_le_2V) (hC.2.trans h2w_le_2V) (hS_w.trans h2w_le_2V)
      · exact fits_of_parts_le (by dsimp only; omega) h1_le_2V
    · -- Load member
      unfold Blocks.loadMemberR
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact fits_of_parts_le (by dsimp only; rw [Nat.add_zero]; exact (read_nat_le _ _ hload_w).trans h2w_le_2V) (hS_w.trans h2w_le_2V)
      · have hl := read_parts_le _ (statDummy.1.2.1 + statDummy.1.2.1 +
          Coordinates.read (Bucket.bucketIndices statDummy.1.2.2.2 statDummy.2.2.1).2.2.1
            (idx - (statDummy.1.2.1 + statDummy.1.2.1))) hlin_w
        exact fits_of_parts_le (by dsimp only; rw [Nat.add_zero]; exact hl.1.trans h2w_le_2V) (hl.2.trans h2w_le_2V)
      · have hL := read_parts_le _
          (Coordinates.read (Bucket.bucketIndices statDummy.1.2.2.2 statDummy.2.2.1).2.2.1
            (idx - (statDummy.1.2.1 + statDummy.1.2.1))) hyLoad_w
        exact normRatio_fits _ _ (hL.1.trans h2w_le_2V) (hL.2.trans h2w_le_2V) (hS_w.trans h2w_le_2V)
      · -- groupSize ≤ I.m ≤ 2 ^ w ≤ 2 ^ V
        have hgs_le : Coordinates.read (Bucket.bucketIndices statDummy.1.2.2.1 (edgeGroups statDummy.2.1)).1
            (Coordinates.read (Bucket.bucketIndices statDummy.1.2.2.2 statDummy.2.2.1).2.2.1
              (idx - (statDummy.1.2.1 + statDummy.1.2.1))) ≤ I.m := by
          set j_idx := Coordinates.read (Bucket.bucketIndices statDummy.1.2.2.2 statDummy.2.2.1).2.2.1
            (idx - (statDummy.1.2.1 + statDummy.1.2.1))
          by_cases hj : j_idx < I.J
          · have hr := hgrp.2.2.2.1 ⟨j_idx, hj⟩
            change Coordinates.read bOut.1.1 j_idx ≤ I.m
            rw [hr]
            exact (Finset.card_le_univ _).trans (by simp)
          · unfold Coordinates.read
            have hlen : (Bucket.bucketIndices statDummy.1.2.2.1 (edgeGroups statDummy.2.1)).1.length = I.J :=
              hgrp.1
            rw [List.getElem?_eq_none (by omega)]
            simp
        exact fits_of_parts_le (by dsimp only; have := (hgs_le.trans hm_w).trans h2w_le_2V; omega) h1_le_2V

/-! ## Step 3: `gatherBounded_of_headOf` -/

theorem gatherBounded_of_headOf {S : Type} [Layout S] [Formalgo.Code S ℕ]
    {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    (c : Call d q overlap) (hk : BlockWidth I k)
    (ctx : Ctx S) (l : CallSetup.ApproxLocal c hk) (z : Mutable) (i : Fin c.saddle.q) (fuel : ℕ)
    (j a w v A : ℕ)
    (hA : 40 ≤ A)
    (henv : BlockFlow.Ipm.Nonlinear.Size.ParameterEnvelope c j)
    (hn_w : l.n ≤ 2 ^ w)
    (hmu_le : 0 ≤ c.saddle.mu ∧ c.saddle.mu ≤ (2 ^ v : ℕ))
    (hpkt : (BlockStep.gather ctx.2
      (staticOf c l.n (slotsBy c.saddle (ascSize c) (ascOrder c)) (offsetWords l.words.primal))
      z i.val).Bounded (A * (j + 1) * (w + v + scaleBits d.R + a + 1)))
    (hprim : ∀ p ∈ z.1.1, magnitude p ≤ 2 ^ (A * (j + 1) * (w + v + scaleBits d.R + a + 1)))
    (hcol : ∀ u ∈ z.1.2.1,
      magnitude u.1 ≤ 2 ^ (A * (j + 1) * (w + v + scaleBits d.R + a + 1)) ∧
      magnitude u.2.1 ≤ 2 ^ (A * (j + 1) * (w + v + scaleBits d.R + a + 1)) ∧
      u.2.2 ≤ 2 ^ (A * (j + 1) * (w + v + scaleBits d.R + a + 1))) :
    let V := A * (j + 1) * (w + v + scaleBits d.R + a + 1)
    let fixed := (Trial.headOf ctx l (slotsBy c.saddle (ascSize c) (ascOrder c))).fixed
    GatherBounded V (ctx, selectedAt fixed z i.val fuel) := by
  intro V fixed
  have hblk_eq : blockOf (selectedAt fixed z i.val fuel) = i.val := by
    unfold blockOf selectedAt; exact Nat.add_sub_cancel_left _ _
  have hstat_eq : (selectedAt fixed z i.val fuel).2 =
      staticOf c l.n (slotsBy c.saddle (ascSize c) (ascOrder c)) (offsetWords l.words.primal) := rfl
  have hV_w : w ≤ V := by
    have h1 : 1 ≤ j + 1 := Nat.succ_pos j
    have h2 : w ≤ w + v + scaleBits d.R + a + 1 := by omega
    have h3 : 1 * 1 * w ≤ A * (j + 1) * (w + v + scaleBits d.R + a + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) h1) h2
    dsimp only [V]; omega
  have hV_wv : w + v ≤ V := by
    have h1 : 1 ≤ j + 1 := Nat.succ_pos j
    have h2 : w + v ≤ w + v + scaleBits d.R + a + 1 := by omega
    have h3 : 1 * 1 * (w + v) ≤ A * (j + 1) * (w + v + scaleBits d.R + a + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) h1) h2
    dsimp only [V]; omega
  have hV_g : w + (j + 20) * scaleBits d.R ≤ V := by
    have h1 : w ≤ (j + 1) * (w + v + scaleBits d.R + a + 1) := by
      calc w ≤ 1 * (w + v + scaleBits d.R + a + 1) := by omega
        _ ≤ (j + 1) * (w + v + scaleBits d.R + a + 1) :=
          Nat.mul_le_mul_right _ (Nat.succ_pos j)
    have h2 : (j + 20) * scaleBits d.R ≤ 20 * (j + 1) * (w + v + scaleBits d.R + a + 1) := by
      calc (j + 20) * scaleBits d.R
          ≤ (20 * (j + 1)) * (w + v + scaleBits d.R + a + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ = 20 * (j + 1) * (w + v + scaleBits d.R + a + 1) := by ring
    have h3 : 21 * (j + 1) * (w + v + scaleBits d.R + a + 1) ≤ V :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    dsimp only [V] at h3 ⊢; linarith
  refine ⟨?_, hprim, hcol, ?_, ?_, ?_, ?_⟩
  · -- `packet`
    unfold packetAt
    rw [hblk_eq, hstat_eq]
    exact hpkt
  · -- `prices`
    intro u hu
    change u ∈ List.ofFn (PriceTable.column c.saddle l.n) at hu
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hu
    dsimp only [PriceTable.column]
    obtain ⟨_, _, _, hu_init⟩ := call_initial c
    have hg_le_U : |c.saddle.g idx| ≤ initialBound c :=
      (Finset.single_le_sum (f := fun j' => |c.saddle.g j'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ idx)).trans hu_init.price
    have hU_le : initialBound c ≤ ((2 ^ ((j + 20) * scaleBits d.R) : ℕ) : ℝ) := by
      have h1 := henv.U_upper
      have hB : BlockFlow.Ipm.Nonlinear.Size.B (d := d) ^ (j + 20) =
          ((2 ^ ((j + 20) * scaleBits d.R) : ℕ) : ℝ) := by
        unfold BlockFlow.Ipm.Nonlinear.Size.B dyadicScale
        rw [← pow_mul, Nat.mul_comm]; push_cast; rfl
      exact h1.trans_eq hB
    have hmag := magnitude_truncateReal_le_nat l.n (2 ^ ((j + 20) * scaleBits d.R))
      (c.saddle.g idx) (hg_le_U.trans hU_le)
    calc magnitude (truncateReal l.n (c.saddle.g idx))
        ≤ l.n * 2 ^ ((j + 20) * scaleBits d.R) := hmag
      _ ≤ 2 ^ w * 2 ^ ((j + 20) * scaleBits d.R) := Nat.mul_le_mul_right _ hn_w
      _ = 2 ^ (w + (j + 20) * scaleBits d.R) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ V := Nat.pow_le_pow_right (by decide) hV_g
  · -- `grid`
    change l.n ≤ 2 ^ V
    exact hn_w.trans (Nat.pow_le_pow_right (by decide) hV_w)
  · -- `mu`
    change magnitude (truncateReal l.n c.saddle.mu) ≤ 2 ^ V
    have hmag := magnitude_truncateReal_le_nat l.n (2 ^ v) c.saddle.mu
      (by rw [abs_of_nonneg hmu_le.1]; exact hmu_le.2)
    calc magnitude (truncateReal l.n c.saddle.mu)
        ≤ l.n * 2 ^ v := hmag
      _ ≤ 2 ^ w * 2 ^ v := Nat.mul_le_mul_right _ hn_w
      _ = 2 ^ (w + v) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ V := Nat.pow_le_pow_right (by decide) hV_wv
  · -- `static`
    intro col hcol
    rw [hblk_eq, hstat_eq, BlockStep.Sizes.columnsAt_static] at hcol
    unfold Incident.columns at hcol
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hcol
    unfold Incident.column
    dsimp only
    constructor
    · -- `blockGridMass c.saddle l.n i idx ≤ 2 ^ V`
      have hbm : (blockGridMass c.saddle l.n i idx : ℝ) ≤ (l.n : ℝ) := by
        unfold blockGridMass
        push_cast
        calc ∑ b with c.saddle.blk b = i, (magnitude (truncateReal l.n (c.saddle.M b idx)) : ℝ)
            ≤ ∑ b with c.saddle.blk b = i, (l.n : ℝ) * |c.saddle.M b idx| :=
              Finset.sum_le_sum fun b _ => magnitude_truncateReal_le_mul l.n _
          _ = (l.n : ℝ) * c.saddle.mBlock i idx := by
              rw [← Finset.mul_sum]; rfl
          _ ≤ (l.n : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (BlockStep.Sizes.mBlock_le_one c i idx) (Nat.cast_nonneg _)
          _ = (l.n : ℝ) := mul_one _
      have hbm_nat : blockGridMass c.saddle l.n i idx ≤ l.n := by exact_mod_cast hbm
      exact hbm_nat.trans (hn_w.trans (Nat.pow_le_pow_right (by decide) hV_w))
    · -- `∀ row ∈ ..., magnitude row.2.2 ≤ 2 ^ V`
      intro row hrow
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hrow
      dsimp only
      have hM_le1 : |c.saddle.M b idx| ≤ 1 :=
        (Finset.single_le_sum (f := fun b' => |c.saddle.M b' idx|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ b)).trans (c.saddle.col_sum idx)
      have hmag := magnitude_truncateReal_le_nat l.n 1 (c.saddle.M b idx) (by simpa using hM_le1)
      rw [mul_one] at hmag
      exact hmag.trans (hn_w.trans (Nat.pow_le_pow_right (by decide) hV_w))

/-! ## Step 4: `work_bound_of_volume` -/

private theorem filter_range_card {J K : ℕ} (f : Fin J → Fin K) (B : Fin K) :
    ((List.range J).filter fun j =>
      if h : j < J then decide (f ⟨j, h⟩ = B) else false).length =
    (univ.filter fun l : Fin J => f l = B).card := by
  have hnd : ((List.finRange J).filter fun l => decide (f l = B)).Nodup :=
    (List.nodup_finRange J).filter _
  have hrng : List.range J = (List.finRange J).map Fin.val := by
    apply List.ext_getElem <;> simp
  have hlen : ((List.range J).filter fun j =>
        if h : j < J then decide (f ⟨j, h⟩ = B) else false).length =
      ((List.finRange J).filter fun l => decide (f l = B)).length := by
    rw [hrng, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro l _
    simp [l.isLt]
  rw [hlen, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext l
  simp

set_option maxHeartbeats 800000 in
-- `work_bound_of_volume` expands `Build.buildRegion_cost` and combines 10+ volume bounds.
theorem work_bound_of_volume {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)
    (T : ℕ) (s : S) (x : Build.Words) (j a w v A : ℕ)
    (hA : 3000 ≤ A)
    (hdims : x.1.1 = (I.n, I.m, I.J, I.K))
    (hends : x.1.2.1 = List.ofFn fun e => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val))
    (hblocks : x.1.2.2.1 = List.ofFn fun l => (I.block l).val)
    (hinc_len : x.1.2.2.2.1.1.length = I.n)
    (hinc : ∀ u : Fin I.n, (Segments.slice x.1.2.2.2.1 u.val).Nodup ∧
      (∀ e ∈ Segments.slice x.1.2.2.2.1 u.val, e < I.m) ∧
      ∀ e : Fin I.m, e.val ∈ Segments.slice x.1.2.2.2.1 u.val ↔ I.G.tail e = u ∨ I.G.head e = u)
    (hcoeff_len : x.1.2.2.2.2.2.1.length = I.m)
    (hdem_len : x.1.2.2.2.2.2.2.1.length = I.n)
    (hcap_len : x.1.2.2.2.2.2.2.2.length = I.m)
    (hlens : x.2.1.2.1.1.length = I.m ∧ x.2.1.2.1.2.1.length = I.m ∧ x.2.1.2.1.2.2.length = I.J ∧
      x.2.1.2.2.1.length = I.n ∧ x.2.1.2.2.2.1.length = I.m ∧ x.2.1.2.2.2.2.length = I.J)
    (hlin_len : x.2.2.1.2.length = I.m + (I.m + I.J))
    (hcuts_len : x.2.2.2.1.1.length = c.cuts.length)
    (hcuts : ∀ kk : Fin c.cuts.length, (Segments.slice x.2.2.2.1 kk.val).Nodup ∧
      (∀ u ∈ Segments.slice x.2.2.2.1 kk.val, u < I.n + I.m) ∧
      ∀ u : Fin (I.n + I.m), u.val ∈ Segments.slice x.2.2.2.1 kk.val ↔ u ∈ c.cuts.get kk)
    -- Data / scale word bounds for `Nat.clog 2 q` and `Nat.log2 computeZ`
    (hm_w : I.m ≤ 2 ^ w) (hK_w : I.K ≤ 2 ^ w) (hnG_w : x.2.2.2.2.1.1 ≤ 2 ^ w)
    (hload_w : ∀ u ∈ x.2.1.2.1.2.2, u ≤ 2 ^ w) (hτN_w : x.2.2.1.1.1 ≤ 2 ^ w)
    (hhD_v : x.2.2.2.2.1.2.2.2.1.1.2 ≤ 2 ^ v) (hαD_v : x.2.2.2.2.1.2.2.2.1.2.2 ≤ 2 ^ v)
    (hexpCap_v : x.2.2.2.2.1.2.2.2.2.2.2.2 ≤ 2 ^ v)
    -- `buildCuts` row-flat length equals expected cut nnz
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (hcutNnz_eq : (Cuts.buildCuts (Build.makeCutsIn (Build.pureStage1 x).2.2.2)).2.2.2.length =
      ((List.range (2 * I.m)).flatMap (expectedCutRow c x.2.2.2.2.1.1)).length)
    (hT : ∀ B < I.K, 0 < Coordinates.read (Build.pureStage1 x).1.2.2.2.2.2.1 B →
      E.region.plan.cost (s, EvalF0.reqOfBlock B
        (EvalF0.makeStaticC2 (Build.pureStage1 x).1
          (Arith.powTable (EvalF0.computeZ (Build.pureStage1 x).1))
          (EvalF0.computeZ (Build.pureStage1 x).1))) ≤ T) :
    let vol := I.n + I.m + I.J + I.K +
      (c.cuts.map fun C => ∑ u ∈ C, (1 +
        if h : u.val < I.n then
          (univ.filter fun e => I.G.tail e = ⟨u.val, h⟩ ∨ I.G.head e = ⟨u.val, h⟩).card
        else 2)).sum +
      (univ.filter fun a : Fin c.saddle.N × Fin c.saddle.p => c.saddle.M a.1 a.2 ≠ 0).card
    let V := A * (j + 1) * (w + v + scaleBits d.R + a + 1)
    (Build.buildRegion E).plan.cost (s, x) ≤ A * (vol + 1) * V ^ 2 + I.K * T := by
  intro vol V
  -- Check hypotheses of `Build.buildRegion_cost`
  have h1 : x.1.1.1 = I.n := by rw [hdims]
  have h2 : x.1.1.2.1 = I.m := by rw [hdims]
  have h3 : x.1.1.2.2.1 = I.J := by rw [hdims]
  have h4 : x.1.1.2.2.2 = I.K := by rw [hdims]
  have hsum_bs : ((List.range x.1.1.2.2.2).map fun B =>
      Coordinates.read (Build.pureStage1 x).1.2.2.2.2.2.1 B).sum = x.1.1.2.2.1 := by
    rw [h3, h4]
    have hsp := buildBlocks_block_spec c (staticWithInc (staticNoInc x.1) ([], []), x.2.1, x.2.2.1)
      hdims hblocks hblk
    dsimp only at hsp
    have hread_eq : ∀ B : Fin I.K,
        Coordinates.read (Build.pureStage1 x).1.2.2.2.2.2.1 B.val =
          ascSize c (blockIx c (.inr (.inr B))) := hsp.2.2.2.2.1
    generalize (Build.pureStage1 x).1.2.2.2.2.2.1 = bs at hread_eq ⊢
    have h1' : ((List.range I.K).map fun B => Coordinates.read bs B) =
        List.ofFn fun B : Fin I.K => ascSize c (blockIx c (.inr (.inr B))) := by
      apply List.ext_getElem
      · simp
      · intro B hB1 hB2
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        exact hread_eq ⟨B, by simpa using hB1⟩
    rw [h1', List.sum_ofFn]
    have hcard_B : ∀ B : Fin I.K, ascSize c (blockIx c (.inr (.inr B))) =
        (univ.filter fun l : Fin I.J => I.block l = B).card := by
      intro B
      rw [(fiber_cost c hblk B).1]
      exact filter_range_card I.block B
    simp_rw [hcard_B]
    have := Finset.card_eq_sum_card_fiberwise (f := I.block) (s := (univ : Finset (Fin I.J)))
      (t := (univ : Finset (Fin I.K))) (fun _ _ => mem_univ _)
    simpa using this.symm
  have hcost := Build.buildRegion_cost E T s x
    (by rw [h2]; simp [hends]) (by rw [h3]; simp [hblocks])
    (h2.symm ▸ hcoeff_len) (h1.symm ▸ hdem_len) (h2.symm ▸ hcap_len)
    (h2.symm ▸ hlens.1) (h2.symm ▸ hlens.2.1) (h3.symm ▸ hlens.2.2.1)
    (h1.symm ▸ hlens.2.2.2.1) (h2.symm ▸ hlens.2.2.2.2.1) (h3.symm ▸ hlens.2.2.2.2.2)
    (by rw [h2, h3]; exact hlin_len) hsum_bs (h4.symm ▸ hT)
  dsimp only at hcost
  rw [h1, h2, h3, h4, hcuts_len, hcutNnz_eq] at hcost
  -- Bound each summand by `vol` and `V`
  have hL_le : c.cuts.length ≤ vol :=
    (cuts_length_le_volume_part c).trans (by dsimp only [vol]; omega)
  have hcw_le : Cuts.cutWorkSum I.n x.1.2.2.2.1.1 x.1.2.2.2.1.2 x.2.2.2.1.1 x.2.2.2.1.2 ≤ vol := by
    have hcw := CutsSweepProof.cutWorkSum_le_cuts_sum c.cuts x.1.2.2.2.1.1 x.1.2.2.2.1.2
      x.2.2.2.1.1 x.2.2.2.1.2 hinc hcuts_len hcuts
    exact hcw.trans (by dsimp only [vol]; omega)
  have hnnz_le : ((List.range (2 * I.m)).flatMap (expectedCutRow c x.2.2.2.2.1.1)).length + I.m + I.J ≤ vol := by
    rw [cutNnz_add_le_nnz c x.2.2.2.2.1.1 hM]
    dsimp only [vol]; omega
  have hclog_q : Nat.clog 2 (2 * I.m + I.K) ≤ w + 2 := by
    apply nat_clog2_le_of_le_pow
    have hpow : 2 ^ (w + 2) = 4 * 2 ^ w := by rw [pow_add]; ring
    omega
  have hlog_pqp : Nat.log2 (c.cuts.length + I.J + (2 * I.m + I.K) + (c.cuts.length + I.J)) ≤ 4 * vol := by
    exact (Nat.log2_le_self _).trans (by dsimp only [vol]; omega)
  have hlog_q : Nat.log2 (2 * I.m + I.K) ≤ 2 * vol := by
    exact (Nat.log2_le_self _).trans (by dsimp only [vol]; omega)
  have hlog_Z : Nat.log2 (EvalF0.computeZ (Build.pureStage1 x).1) ≤ 3 * w + 2 * v + 6 := by
    apply nat_log2_le_of_le_pow
    unfold EvalF0.computeZ
    dsimp only [Build.pureStage1]
    have hml : EvalF0.maxLoadOf x.2.1.2.1.2.2 ≤ 2 ^ w := by
      unfold EvalF0.maxLoadOf
      have aux : ∀ k ≤ x.2.1.2.1.2.2.length,
          (List.range k).foldl (EvalF0.maxListStep x.2.1.2.1.2.2) 1 ≤ 2 ^ w := by
        intro k
        induction k with
        | zero => intro _; exact Nat.one_le_two_pow
        | succ k ih =>
          intro hk
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          unfold EvalF0.maxListStep
          apply max_le (ih (by omega))
          unfold Coordinates.read
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact hload_w _ (List.getElem_mem (by omega))
      exact aux _ le_rfl
    apply max_le
    · exact hexpCap_v.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · have hprod : 32 * x.2.2.2.2.1.1 * EvalF0.maxLoadOf x.2.1.2.1.2.2 * x.2.2.1.1.1 *
          x.2.2.2.2.1.2.2.2.1.2.2 * x.2.2.2.2.1.2.2.2.1.1.2 ≤
          32 * 2 ^ w * 2 ^ w * 2 ^ w * 2 ^ v * 2 ^ v := by
        refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 32 hnG_w) hml) hτN_w) hαD_v) hhD_v
      have hpow : 32 * 2 ^ w * 2 ^ w * 2 ^ w * 2 ^ v * 2 ^ v + 1 ≤ 2 ^ (3 * w + 2 * v + 6) := by
        have h1' : 32 * 2 ^ w * 2 ^ w * 2 ^ w * 2 ^ v * 2 ^ v = 2 ^ (3 * w + 2 * v + 5) := by
          have : 3 * w + 2 * v + 5 = 5 + w + w + w + v + v := by omega
          rw [this]; simp only [pow_add]; ring
        have h2' : 2 ^ (3 * w + 2 * v + 6) = 2 * 2 ^ (3 * w + 2 * v + 5) := by
          rw [show 3 * w + 2 * v + 6 = (3 * w + 2 * v + 5) + 1 by omega, pow_succ, Nat.mul_comm]
        have h3' : 1 ≤ 2 ^ (3 * w + 2 * v + 5) := Nat.one_le_two_pow
        omega
      omega
  have hV_ge1 : 1 ≤ V := by
    have : 1 * 1 * 1 ≤ V := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.succ_pos j)) (by omega)
    omega
  have hV_ge_wv : 3 * w + 2 * v + 6 ≤ V := by
    have : 6 * 1 * (w + v + 1) ≤ A * (j + 1) * (w + v + scaleBits d.R + a + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.succ_pos j)) (by omega)
    dsimp only [V]; omega
  have hV_le_V2 : V ≤ V ^ 2 := by
    calc V = V * 1 := (Nat.mul_one V).symm
      _ ≤ V * V := Nat.mul_le_mul_left V hV_ge1
      _ = V ^ 2 := (sq V).symm
  have hclog_V : Nat.clog 2 (2 * I.m + I.K) ≤ V := by omega
  have hlogZ_V : Nat.log2 (EvalF0.computeZ (Build.pureStage1 x).1) ≤ V := by omega
  -- Generalize heavy expressions so arithmetic is instant
  have hn_le : I.n ≤ vol := by dsimp only [vol]; omega
  have hm_le : I.m ≤ vol := by dsimp only [vol]; omega
  have hJ_le : I.J ≤ vol := by dsimp only [vol]; omega
  have hK_le : I.K ≤ vol := by dsimp only [vol]; omega
  generalize (Build.buildRegion E).plan.cost (s, x) = costTotal at hcost ⊢
  generalize Cuts.cutWorkSum I.n x.1.2.2.2.1.1 x.1.2.2.2.1.2 x.2.2.2.1.1 x.2.2.2.1.2 = cw at hcost hcw_le
  generalize ((List.range (2 * I.m)).flatMap (expectedCutRow c x.2.2.2.2.1.1)).length = cNnz at hcost hnnz_le
  generalize Nat.log2 (c.cuts.length + I.J + (2 * I.m + I.K) + (c.cuts.length + I.J)) = l1 at hcost hlog_pqp
  generalize Nat.log2 (2 * I.m + I.K) = l2 at hcost hlog_q
  generalize Nat.log2 (EvalF0.computeZ (Build.pureStage1 x).1) = l3 at hcost hlogZ_V
  generalize Nat.clog 2 (2 * I.m + I.K) = cl at hcost hclog_V
  generalize vol = v0 at hn_le hm_le hJ_le hK_le hL_le hcw_le hnnz_le hlog_pqp hlog_q ⊢
  generalize V = V0 at hV_ge1 hV_le_V2 hclog_V hlogZ_V ⊢
  have hV2_ge1 : 1 ≤ V0 ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hV_ge1 hV_ge1
  have h1_term : 2 * (c.cuts.length + I.J + (cNnz + I.m + I.J)) * cl ≤ 6 * (v0 + 1) * V0 ^ 2 := by
    have ha' : c.cuts.length + I.J + (cNnz + I.m + I.J) ≤ 3 * (v0 + 1) := by omega
    calc 2 * (c.cuts.length + I.J + (cNnz + I.m + I.J)) * cl
        ≤ 2 * (3 * (v0 + 1)) * V0 ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha') (hclog_V.trans hV_le_V2)
      _ = 6 * (v0 + 1) * V0 ^ 2 := by ring
  have h2_term : 9 * l3 ≤ 9 * (v0 + 1) * V0 ^ 2 := by
    calc 9 * l3 ≤ 9 * V0 ^ 2 := Nat.mul_le_mul_left 9 (hlogZ_V.trans hV_le_V2)
      _ ≤ 9 * (v0 + 1) * V0 ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 9 (Nat.succ_pos v0))
  have hlin_bound : 70 * I.n + 650 * I.m + 500 * I.J + 180 * I.K + 210 * c.cuts.length +
      24 * cw + 150 * (cNnz + I.m + I.J) + 6 * l1 + 6 * l2 + 1300 ≤ 2985 * (v0 + 1) * V0 ^ 2 := by
    have hsum_vol : 70 * I.n + 650 * I.m + 500 * I.J + 180 * I.K + 210 * c.cuts.length +
        24 * cw + 150 * (cNnz + I.m + I.J) + 6 * l1 + 6 * l2 + 1300 ≤ 2985 * (v0 + 1) := by omega
    calc _ ≤ 2985 * (v0 + 1) := hsum_vol
      _ = 2985 * (v0 + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ 2985 * (v0 + 1) * V0 ^ 2 := Nat.mul_le_mul_left _ hV2_ge1
  have h3000 : 3000 * (v0 + 1) * V0 ^ 2 ≤ A * (v0 + 1) * V0 ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA)
  calc costTotal
      ≤ 2985 * (v0 + 1) * V0 ^ 2 + 6 * (v0 + 1) * V0 ^ 2 + 9 * (v0 + 1) * V0 ^ 2 + I.K * T := by
        omega
    _ = 3000 * (v0 + 1) * V0 ^ 2 + I.K * T := by ring
    _ ≤ A * (v0 + 1) * V0 ^ 2 + I.K * T := Nat.add_le_add_right h3000 _

end

end BlockFlow.Word.Setup.SetupProof
