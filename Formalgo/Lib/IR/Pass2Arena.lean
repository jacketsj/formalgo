import Formalgo.Lib.IR.Pass2.Streams
import Formalgo.Lib.IR.Pass2.Locals
import Formalgo.Lib.IR.Pass2.Heap
import Formalgo.Lib.IR.Pass2.Calls

/-!
# Correctness of the arena compiler

LLM-generated; not checked by a human.
-/

namespace Formalgo.Lib.IR

open Arena

/-- Main inductive simulation theorem over `BlockRun`. -/
private theorem blockRun_sim {bp : BlockProg} {W W' maxMem maxTape : ℕ}
    {inS : List ℕ} {initTape : ℕ → ℕ}
    {mF mH mO mM : ℕ}
    (hF : 1 ≤ bp.initFrame)
    (hwfF : ∀ ins ∈ bp.code, ins.wfFrame bp.initFrame)
    (hwfT : ∀ ins ∈ bp.code, ins.wfTargets bp.code.length bp.retTable.length)
    (hW1 : 1 ≤ W) (hWW' : W ≤ W')
    (hmaxW : maxMem ≤ W') (htapeW : maxTape ≤ W')
    (hConst : natProgMaxConst (compileNat bp) < W')
    (hMF : 6 * (mF * (bp.initFrame + 2)) ≤ maxMem)
    (hMH : 6 * mH + 3 ≤ maxMem)
    (hMO : 6 * mO + 4 ≤ maxMem)
    (hMM : 6 * (2 * mM) + 5 ≤ maxMem)
    (hMR : 6 * (maxCallRetArity bp + 1) + 6 ≤ maxMem)
    (hTapeBound : 3 + 3 * inS.length + 3 * mO + 4 ≤ maxTape)
    (hInitTape : ∀ i (hi : i < inS.length),
      initTape (3 + 3 * i) = 1 ∧ initTape (3 + 3 * i + 1) = inS[i] ∧
      initTape (3 + 3 * i + 2) = 0)
    {bs bf : BlockState} {k : ℕ}
    (hRun : BlockRun bp W bs bf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM bs bf k := by
  have lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM :=
    ⟨hF, hwfF, hwfT, hW1, hWW', hmaxW, htapeW, hConst,
      hMF, hMH, hMO, hMM, hMR, hTapeBound, hInitTape⟩
  induction hRun with
  | halt st hget =>
      exact sim_halt lim st hget
  | setConst hget hvalW _ ih =>
      exact sim_setConst lim hget hvalW ih
  | copy hget _ ih =>
      exact sim_copy lim hget ih
  | bin hget hop _ ih =>
      exact sim_bin lim hget hop ih
  | alloc hget hheapW _ ih =>
      exact sim_alloc lim hget hheapW ih
  | load hget hheap haidx hvalW _ ih =>
      exact sim_load lim hget hheap haidx hvalW ih
  | store hget hheap haidx _ ih =>
      exact sim_store lim hget hheap haidx ih
  | lenOf hget hheap hszW _ ih =>
      exact sim_lenOf lim hget hheap hszW ih
  | branchTrue hget hne _ ih =>
      exact sim_branchTrue lim hget hne ih
  | branchFalse hget heq _ ih =>
      exact sim_branchFalse lim hget heq ih
  | jump hget _ ih =>
      exact sim_jump lim hget ih
  | callFrame hget _ ih =>
      exact sim_callFrame lim hget ih
  | retFrame hget hframes hrt hretW _ ih =>
      exact sim_retFrame lim hget hframes hrt hretW ih
  | recvRets hget _ ih =>
      exact sim_recvRets lim hget ih
  | enterArena hget _ ih =>
      exact sim_enterArena lim hget ih
  | exitArena hget hmarks _ ih =>
      exact sim_exitArena lim hget hmarks ih
  | readIn hget hin hxW _ ih =>
      exact sim_readIn lim hget hin hxW ih
  | writeOut hget _ ih =>
      exact sim_writeOut lim hget ih

/-- Pass 2 soundness with arbitrary initial memory `initMem` whose initial local-frame slots
`6 * x` (`x < bp.initFrame`) are zero. -/
theorem compileNat_sound_mem (bp : BlockProg)
    (hF : 1 ≤ bp.initFrame)
    (hwfF : ∀ ins ∈ bp.code, ins.wfFrame bp.initFrame)
    (hwfT : ∀ ins ∈ bp.code, ins.wfTargets bp.code.length bp.retTable.length)
    (_hRT : ∀ pc ∈ bp.retTable, pc < bp.code.length)
    {W : ℕ} (hW1 : 1 ≤ W)
    {inS : List ℕ} {bf : BlockState} {k : ℕ}
    (hRun : BlockRun bp W
      ⟨0, [(Array.replicate bp.initFrame 0, none)], [], [], [], inS, []⟩ bf k)
    (initTape initMem : ℕ → ℕ)
    (hInitTape : ∀ i (hi : i < inS.length),
      initTape (3 + 3 * i) = 1 ∧ initTape (3 + 3 * i + 1) = inS[i] ∧
      initTape (3 + 3 * i + 2) = 0)
    (hInitMem : ∀ a ≤ 6 * bp.initFrame + 5, initMem a = 0)
    {W' maxMem maxTape : ℕ}
    (hWW' : W ≤ W')
    (hMemW' : maxMem ≤ W')
    (hTapeW' : maxTape ≤ W')
    (hConstW' : natProgMaxConst (compileNat bp) < W')
    (hMem : compileNatMaxMem bp k ≤ maxMem)
    (hTape : 3 + 3 * inS.length + 3 * k + 4 ≤ maxTape) :
    ∃ (stf : NatState) (k' : ℕ),
      NatRun (compileNat bp) W' maxMem maxTape
        ⟨0, fun _ => 0, initMem, fun i => if i < maxTape then initTape i else 0⟩ stf k' ∧
      k' ≤ compileNatStepFactor bp * k + 100 ∧
      bf.inStream.length ≤ inS.length ∧
      (∀ i < 3 + 3 * (inS.length - bf.inStream.length), stf.tape i = initTape i) ∧
      (∀ j (hj : j < bf.outStream.length),
        let base := 3 + 3 * (inS.length - bf.inStream.length)
        stf.tape (base + 3 * j) = 1 ∧
        stf.tape (base + 3 * j + 1) = bf.outStream[j] ∧
        stf.tape (base + 3 * j + 2) = 0) ∧
      (∀ i, 3 + 3 * (inS.length - bf.inStream.length) + 3 * bf.outStream.length ≤ i →
        stf.tape i = initTape i ∨ stf.tape i = 0) := by
  have hPro := compileNat_codeAt_prologue bp
  have h0 : (compileNat bp)[0]? = some (.const rOne 1) := hPro.head
  have h1 : (compileNat bp)[1]? = some (.const rInPtr 3) := hPro.tail.head
  have h2 : (compileNat bp)[2]? = some (.const rSP bp.initFrame) := hPro.tail.tail.head
  have h1W : 1 < W' := NatCodeAt.const_lt h0 hConstW'
  have h3W : 3 < W' := NatCodeAt.const_lt h1 hConstW'
  have hFW : bp.initFrame < W' := NatCodeAt.const_lt h2 hConstW'
  set reg1 := Function.update (fun _ : NReg => 0) rOne 1
  set reg2 := Function.update reg1 rInPtr 3
  set reg3 := Function.update reg2 rSP bp.initFrame
  have hMF : 6 * ((k + 1) * (bp.initFrame + 2)) ≤ maxMem := by
    unfold compileNatMaxMem compileNatMemSlope compileNatMemConst at hMem
    have hmul : (k + 1) * (bp.initFrame + 2) = k * (bp.initFrame + 2) + (bp.initFrame + 2) :=
      Nat.succ_mul _ _
    rw [hmul, Nat.mul_add]
    have hcomm : 6 * (k * (bp.initFrame + 2)) = 6 * (bp.initFrame + 2) * k := by
      rw [Nat.mul_comm k (bp.initFrame + 2), Nat.mul_assoc]
    omega
  have hMH : 6 * k + 3 ≤ maxMem := by
    unfold compileNatMaxMem compileNatMemSlope compileNatMemConst at hMem
    have hmul : 6 * (bp.initFrame + 2) * k ≥ 18 * k := Nat.mul_le_mul_right k (by omega)
    omega
  have hMO : 6 * k + 4 ≤ maxMem := by
    unfold compileNatMaxMem compileNatMemSlope compileNatMemConst at hMem
    have hmul : 6 * (bp.initFrame + 2) * k ≥ 18 * k := Nat.mul_le_mul_right k (by omega)
    omega
  have hMM : 6 * (2 * k) + 5 ≤ maxMem := by
    unfold compileNatMaxMem compileNatMemSlope compileNatMemConst at hMem
    have hmul : 6 * (bp.initFrame + 2) * k ≥ 18 * k := Nat.mul_le_mul_right k (by omega)
    omega
  have hMR : 6 * (maxCallRetArity bp + 1) + 6 ≤ maxMem := by
    unfold compileNatMaxMem compileNatMemSlope compileNatMemConst at hMem; omega
  have hSim0 : SimRel bp W W' maxMem maxTape inS initTape (k + 1) k k k k
      ⟨0, [(Array.replicate bp.initFrame 0, none)], [], [], [], inS, []⟩
      ⟨3, reg3, initMem, fun i => if i < maxTape then initTape i else 0⟩ :=
    { hpc := by simp [blockPC]
      hOne := by simp [reg3, reg2, reg1]
      hZero := by simp [reg3, reg2, reg1]
      hFramesNonEmpty := by simp
      hFramesShape := by
        intro j hj
        dsimp only at hj ⊢
        simp only [List.length_singleton] at hj
        have hj0 : j = 0 := by omega
        subst hj0
        refine ⟨by simp, fun x _ => ?_,
          fun _ => rfl, fun h => by omega⟩
        change (Array.replicate bp.initFrame 0).getD x 0 < W
        rw [array_getD_replicate_zero]
        exact hW1
      hFP := by simp [reg3, reg2, reg1]
      hSP := by simp [reg3, reg2, reg1]
      hLane0Locals := by
        intro j hj
        dsimp only at hj ⊢
        intro x hx
        simp only [List.length_singleton] at hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        rw [hInitMem (6 * x) (by omega)]
        exact (array_getD_replicate_zero bp.initFrame x).symm
      hLane0Links := by
        intro j hj hjpos
        simp only [List.length_singleton] at hj
        omega
      hNextBlk := by simp [reg3, reg2, reg1]
      hHP := by simp [reg3, reg2, reg1, heapWords]
      hLane1 := fun b hb => by simp at hb
      hLane2 := fun b hb => by simp at hb
      hOutCnt := by simp [reg3, reg2, reg1]
      hOutLt := by simp
      hLane3 := fun j hj => by simp at hj
      hMarkSP := by simp [reg3, reg2, reg1]
      hMarksMono := by simp
      hMarksLe := by simp
      hLane4 := fun idx hidx => by simp at hidx
      hRetLen := by simp
      hRetLt := by simp
      hLane5Len := by simpa using hInitMem 5 (by omega)
      hLane5Vals := fun i hi => by simp at hi
      hInLen := le_rfl
      hInDrop := by simp
      hInPtr := by simp [reg3, reg2]
      hTape := fun _ => rfl
      hBudgetFrames := by simp; omega
      hBudgetHeap := by simp [heapWords]
      hBudgetOut := by simp
      hBudgetMarks := by simp }
  obtain ⟨stf, k', hrun, hk', hin, hpre, hpost, htail⟩ :=
    blockRun_sim hF hwfF hwfT hW1 hWW' hMemW' hTapeW' hConstW'
      hMF hMH hMO hMM hMR hTape hInitTape hRun hSim0
  refine ⟨stf, k' + 3, ?_, by simp at hk'; omega, hin, hpre, hpost, htail⟩
  refine nstep_const h0 h1W ?_
  refine nstep_const h1 h3W ?_
  exact nstep_const h2 hFW hrun

/-- Main soundness theorem of Pass 2: every halting `BlockRun` of a well-formed `BlockProg` is
faithfully simulated by `compileNat bp` on `NatRAM` with linear step count and linear memory/tape
bounds, preserving the initial tape prefix and writing all output values as `(1, v, 0)` triples. -/
theorem compileNat_sound (bp : BlockProg)
    (hF : 1 ≤ bp.initFrame)
    (hwfF : ∀ ins ∈ bp.code, ins.wfFrame bp.initFrame)
    (hwfT : ∀ ins ∈ bp.code, ins.wfTargets bp.code.length bp.retTable.length)
    (hRT : ∀ pc ∈ bp.retTable, pc < bp.code.length)
    {W : ℕ} (hW1 : 1 ≤ W)
    {inS : List ℕ} {bf : BlockState} {k : ℕ}
    (hRun : BlockRun bp W
      ⟨0, [(Array.replicate bp.initFrame 0, none)], [], [], [], inS, []⟩ bf k)
    (initTape : ℕ → ℕ)
    (hInitTape : ∀ i (hi : i < inS.length),
      initTape (3 + 3 * i) = 1 ∧ initTape (3 + 3 * i + 1) = inS[i] ∧
      initTape (3 + 3 * i + 2) = 0)
    {W' maxMem maxTape : ℕ}
    (hWW' : W ≤ W')
    (hMemW' : maxMem ≤ W')
    (hTapeW' : maxTape ≤ W')
    (hConstW' : natProgMaxConst (compileNat bp) < W')
    (hMem : compileNatMaxMem bp k ≤ maxMem)
    (hTape : 3 + 3 * inS.length + 3 * k + 4 ≤ maxTape) :
    ∃ (stf : NatState) (k' : ℕ),
      NatRun (compileNat bp) W' maxMem maxTape
        ⟨0, fun _ => 0, fun _ => 0, fun i => if i < maxTape then initTape i else 0⟩ stf k' ∧
      k' ≤ compileNatStepFactor bp * k + 100 ∧
      bf.inStream.length ≤ inS.length ∧
      (∀ i < 3 + 3 * (inS.length - bf.inStream.length), stf.tape i = initTape i) ∧
      (∀ j (hj : j < bf.outStream.length),
        let base := 3 + 3 * (inS.length - bf.inStream.length)
        stf.tape (base + 3 * j) = 1 ∧
        stf.tape (base + 3 * j + 1) = bf.outStream[j] ∧
        stf.tape (base + 3 * j + 2) = 0) ∧
      (∀ i, 3 + 3 * (inS.length - bf.inStream.length) + 3 * bf.outStream.length ≤ i →
        stf.tape i = initTape i ∨ stf.tape i = 0) :=
  compileNat_sound_mem bp hF hwfF hwfT hRT hW1 hRun initTape (fun _ => 0) hInitTape
    (fun _ _ => rfl) hWW' hMemW' hTapeW' hConstW' hMem hTape

end Formalgo.Lib.IR
