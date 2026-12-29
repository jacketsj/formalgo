import BlockFlow.Word.Program.Types
import BlockFlow.Ipm.Nonlinear.Cache.Live.ExactLocal

/-! # Proof of `joined_costBlocks`: `Setup.CostBlocks` from `CoreInstance.view_asc` -/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.StartupImpl.CostBlocks

open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.BlockInstance BlockFlow.Ipm BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Saddle
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Setup
open BlockFlow.Rbcd.BlockSolver

private theorem smooth_joinWith {Store : Type} (ci : CoreInstance Store)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k) :
    (ci.inst.joinWith ci.net.startFlow num).SmoothCosts ci.L :=
  ci.smooth

/-- For a load block `i = blockNum I (.inr (.inr B'))`, `ascOrder c i` lists
the coordinates `coordNum I (.inr (.inr j))` for `I.block j = B'` in ascending order of `j`,
matching `WordSpec.member I.block B'`. -/
private theorem load_fiber_order {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (B' : Fin I.K) :
    let i : Fin c.saddle.q := blockNum I (.inr (.inr B'))
    ∃ (hcard : (members I.block B').card = ascSize c i),
      ∀ (t : Fin (ascSize c i)),
        (coordNum I).symm ((ascOrder c i).symm t).val =
          .inr (.inr (member I.block B' (Fin.cast hcard.symm t))) := by
  intro i
  have hblk_load : ∀ j : Fin I.J,
      c.saddle.blk (coordNum I (.inr (.inr j))) = i ↔ I.block j = B' := by
    intro j
    have h1 : c.saddle.blk (coordNum I (.inr (.inr j))) = blockNum I (.inr (.inr (I.block j))) := by
      change blockNum I (blkOf I ((coordNum I).symm (coordNum I (.inr (.inr j))))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [h1]
    constructor
    · intro h
      exact Sum.inr.inj (Sum.inr.inj ((blockNum I).injective h))
    · intro h
      rw [h]
  have hmem_is_load : ∀ a : Fiber c.saddle i,
      ∃ j : Fin I.J, (coordNum I).symm a.val = .inr (.inr j) ∧ I.block j = B' := by
    intro a
    have ha : blockNum I (blkOf I ((coordNum I).symm a.val)) = blockNum I (.inr (.inr B')) :=
      a.property
    have h2 := (blockNum I).injective ha
    cases hco : (coordNum I).symm a.val with
    | inl e => simp [blkOf, hco] at h2
    | inr u =>
      cases u with
      | inl e => simp [blkOf, hco] at h2
      | inr j =>
        simp [blkOf, hco] at h2
        exact ⟨j, rfl, h2⟩
  let toFun : (members I.block B') → Fiber c.saddle i := fun j =>
    ⟨coordNum I (.inr (.inr j.1)), (hblk_load j.1).mpr (Finset.mem_filter.mp j.2).2⟩
  let invFun : Fiber c.saddle i → (members I.block B') := fun a =>
    ⟨(hmem_is_load a).choose,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_is_load a).choose_spec.2⟩⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro j
    apply Subtype.ext
    have hsp : (coordNum I).symm (toFun j).val = .inr (.inr (invFun (toFun j)).val) :=
      (hmem_is_load (toFun j)).choose_spec.1
    have h1 : (coordNum I).symm (toFun j).val = .inr (.inr j.1) :=
      Equiv.symm_apply_apply (coordNum I) (.inr (.inr j.1))
    exact Sum.inr.inj (Sum.inr.inj (hsp.symm.trans h1))
  have hright : Function.RightInverse invFun toFun := by
    intro a
    apply Subtype.ext
    change coordNum I (.inr (.inr (hmem_is_load a).choose)) = a.val
    rw [← (hmem_is_load a).choose_spec.1, Equiv.apply_symm_apply]
  have hmono : ∀ j₁ j₂ : members I.block B', toFun j₁ ≤ toFun j₂ ↔ j₁ ≤ j₂ := by
    intro j₁ j₂
    change (coordNum I (.inr (.inr j₁.1))).val ≤ (coordNum I (.inr (.inr j₂.1))).val ↔
      j₁.1.val ≤ j₂.1.val
    simp [coordNum_val, BlockFlow.Impl.numC]
  let e : (members I.block B') ≃o Fiber c.saddle i :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := @hmono }
  have hcard : (members I.block B').card = ascSize c i := by
    unfold ascSize
    simpa [Fintype.card_coe] using Fintype.card_congr e.toEquiv
  refine ⟨hcard, fun t => ?_⟩
  let iso1 : Fin (ascSize c i) ≃o Fiber c.saddle i :=
    Fintype.orderIsoFinOfCardEq (Fiber c.saddle i) rfl
  let iso2 : Fin (ascSize c i) ≃o Fiber c.saddle i :=
    (Fin.castOrderIso hcard.symm).trans
      (((members I.block B').orderIsoOfFin rfl).trans e)
  have hiso : iso1 = iso2 := Subsingleton.elim _ _
  have ht : (ascOrder c i).symm t = iso2 t := by
    change iso1 t = iso2 t
    rw [hiso]
  rw [ht]
  change (coordNum I).symm (coordNum I (.inr (.inr (member I.block B' (Fin.cast hcard.symm t))))) = _
  rw [Equiv.symm_apply_apply]

theorem costBlocks_of_view {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) {L : ℝ} (hsmooth : I.SmoothCosts L)
    (F : Eval.Family) (V : Exit.BlockView I F)
    (h_asc : ∀ B : Fin F.K,
      List.ofFn (fun t => (V.member B t).val) =
        List.ofFn (fun t => (member I.block (Fin.cast V.count B) t).val)) :
    Setup.CostBlocks c F := by
  refine ⟨V.count, fun i hloads hpos => ?_⟩
  have hl : Oracle.isLoadKey I
      (Oracle.blockAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i) = true := hloads
  cases hba : Oracle.blockAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i with
  | inl e => rw [hba] at hl; contradiction
  | inr u =>
    cases u with
    | inl e => rw [hba] at hl; contradiction
    | inr B' =>
      have hi_eq : i = blockNum I (.inr (.inr B')) := by
        have h := congrArg (blockNum I) hba
        rw [Oracle.blockAt, Equiv.apply_symm_apply] at h
        exact h
      let B : Fin F.K := Fin.cast V.count.symm B'
      have hB_cast : Fin.cast V.count B = B' := by
        ext; rfl
      have hvasc := h_asc B
      rw [hB_cast] at hvasc
      have hlen_asc : F.width B = (members I.block B').card := by
        have h := congrArg List.length hvasc
        simpa only [List.length_ofFn] using h
      obtain ⟨hcard, hord⟩ := load_fiber_order c B'
      have hcard' : (members I.block B').card = ascSize c i := by
        rw [hi_eq]; exact hcard
      have hw : F.width B = ascSize c i := hlen_asc.trans hcard'
      refine ⟨B, hw, ?_, ?_, ?_⟩
      · rw [hi_eq, blockNum_val]
        change I.m + I.m + B'.val = I.m + (I.m + B'.val)
        omega
      · funext z
        unfold localC Oracle.localCost
        rw [hba]
        dsimp only
        have hvc := V.cost B (Oracle.extendLoad (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i
          ((ascOrder c i).trans (finCongr hw.symm)) z)
        rw [hB_cast] at hvc
        rw [hvc]
        congr 1
        funext t
        have hmem_eq : V.member B t = member I.block B' (Fin.cast hlen_asc t) := by
          apply Fin.ext
          have hget := congrArg (fun l => l.getD t.val 0) hvasc
          have ht1 : t.val < F.width B := t.isLt
          have ht2 : t.val < (members I.block B').card := hlen_asc ▸ ht1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos ht1, dif_pos ht2,
            Option.getD_some] at hget
          exact hget
        set j : Fin I.J := V.member B t
        have hjB : I.block j = B' := by
          have hcov := (V.covers B j).mpr ⟨t, rfl⟩
          rwa [hB_cast] at hcov
        have hblk_j : c.saddle.blk (coordNum I (.inr (.inr j))) = i := by
          rw [hi_eq]
          change blockNum I (blkOf I ((coordNum I).symm (coordNum I (.inr (.inr j))))) = _
          rw [Equiv.symm_apply_apply]
          change blockNum I (.inr (.inr (I.block j))) = _
          rw [hjB]
        unfold Oracle.extendLoad
        dsimp only
        simp only [Call.saddle] at hblk_j
        rw [dif_pos hblk_j]
        congr 1
        apply ((ascOrder c i).trans (finCongr hw.symm)).symm.injective
        refine Eq.trans (Equiv.symm_apply_apply ((ascOrder c i).trans (finCongr hw.symm)) _) ?_
        apply Subtype.ext
        apply (coordNum I).symm.injective
        refine Eq.trans (Equiv.symm_apply_apply (coordNum I) (.inr (.inr j))) ?_
        have heq_symm :
            (((ascOrder c i).trans (finCongr hw.symm)).symm t).val =
            ((ascOrder c (blockNum I (.inr (.inr B')))).symm
              (Fin.cast (by subst hi_eq; exact hw) t)).val := by
          subst hi_eq
          rfl
        rw [heq_symm, hord]
        exact congrArg (fun x => Sum.inr (Sum.inr x)) (hmem_eq.trans (by congr 1))
      · exact ⟨L, local_curvature c hsmooth i _ hloads⟩

theorem joined_costBlocks_aux {Store : Type} (ci : CoreInstance Store)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k)
    {d : Problem (ci.inst.joinWith ci.net.startFlow num)}
    {q : ℝ} {overlap : ℕ} (c : Call d q overlap) :
    Setup.CostBlocks c ci.family :=
  costBlocks_of_view c (smooth_joinWith ci num) ci.family
    ⟨ci.view.count, ci.view.member, ci.view.injective, ci.view.covers, ci.view.cost⟩
    ci.view_asc

end BlockFlow.Word.Program.StartupImpl.CostBlocks
