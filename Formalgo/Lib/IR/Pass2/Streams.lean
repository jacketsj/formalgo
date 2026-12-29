import Formalgo.Lib.IR.Pass2.Contract

/-!
# Arenas and stream operations

LLM-generated; not checked by a human.
-/

namespace Formalgo.Lib.IR.Arena

variable {bp : BlockProg} {W W' maxMem maxTape : ℕ}
    {inS : List ℕ} {initTape : ℕ → ℕ}
    {mF mH mO mM : ℕ}

theorem sim_halt (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    (st : BlockState)
    (hget : bp.code[st.pc]? = some .halt) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM st st 1 := by
  obtain ⟨hF, hwfF, hwfT, hW1, hWW', hmaxW, htapeW, hConst,
    hMF, hMH, hMO, hMM, hMR, hTapeBound, hInitTape⟩ := lim
  unfold Simulates at *
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  have hW'_20 : 20 < W' := lt_of_le_of_lt (twenty_le_natProgMaxConst _) hConst
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .halt := (List.getElem?_eq_some_iff.mp hget).2
  have hc := compileNat_codeAt_instr bp hlt
  rw [hins] at hc
  have hjmp : (compileNat bp)[ns.pc]? = some (.jump (haltEpiloguePC bp)) := by
    rw [hSim.hpc]; exact hc.singleton
  have hep := compileNat_codeAt_haltEpilogue bp
  have hcopy : (compileNat bp)[haltEpiloguePC bp]? = some (.copy rT0 rZero) := hep.head
  set base := 3 + 3 * (inS.length - st.inStream.length)
  have hOutLe : st.outStream.length ≤ mO := by have := hSim.hBudgetOut; omega
  have hBaseLe : base ≤ 3 + 3 * inS.length := by
    have := hSim.hInLen; dsimp only [base]; omega
  obtain ⟨stf, k_ep, hrun_ep, hk_ep, hpre, hpost, htail⟩ :=
    haltEpilogueLoop_sound (bp := bp) hmaxW htapeW st.outStream base (by omega)
      (by omega) (by omega) (fun v hv => lt_of_lt_of_le (hSim.hOutLt v hv) hWW')
      st.outStream.length (j := 0) (reg := Function.update ns.reg rT0 0)
      (mem := ns.mem) (tape := ns.tape) (by omega)
      (by simp [hSim.hOne]) (by simp [hSim.hZero]) (by simp [hSim.hOutCnt])
      (by simp) (by simp [hSim.hInPtr, base]) hSim.hLane3
  refine ⟨stf, k_ep + 2, ?_, by omega, hSim.hInLen, ?_, ?_, ?_⟩
  · refine nstep_jump hjmp ?_
    refine nstep_copy hcopy ?_
    rw [hSim.hZero]
    exact hrun_ep
  · intro i hi
    rw [hpre i (by omega), hSim.hTape i, if_pos (by omega)]
  · intro j hj
    simpa using hpost j hj
  · intro i hi
    rw [htail i (by simpa [base] using hi), hSim.hTape i]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem sim_enterArena (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    {st stf : BlockState} {k : ℕ}
    (hget : bp.code[st.pc]? = some .enterArena)
    (ih : Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      { st with pc := st.pc + 1, marks := st.heap.length :: st.marks } stf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM st stf (k + 1) := by
  obtain ⟨hF, hwfF, hwfT, hW1, hWW', hmaxW, htapeW, hConst,
    hMF, hMH, hMO, hMM, hMR, hTapeBound, hInitTape⟩ := lim
  unfold Simulates at *
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  have hW'_20 : 20 < W' := lt_of_le_of_lt (twenty_le_natProgMaxConst _) hConst
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .enterArena := (List.getElem?_eq_some_iff.mp hget).2
  have hc := compileNat_codeAt_instr bp hlt
  rw [hins] at hc
  have hc0 := hc.append_left
  have hc1 := hc0.append_left
  have hcSt1 : NatCodeAt (compileNat bp) ns.pc (emitStoreLane rMarkSP rNextBlk 4) := by
    rw [hSim.hpc]; exact hc1.append_left
  have hcInc1 : (compileNat bp)[ns.pc + 7]? = some (.bin .add rMarkSP rMarkSP rOne) := by
    rw [hSim.hpc]; simpa [emitStoreLane_length] using hc1.append_right.singleton
  have hcSt2 : NatCodeAt (compileNat bp) (ns.pc + 8) (emitStoreLane rMarkSP rHP 4) := by
    rw [hSim.hpc]; simpa [emitStoreLane_length, Nat.add_assoc] using hc0.append_right
  have hcInc2 : (compileNat bp)[ns.pc + 15]? = some (.bin .add rMarkSP rMarkSP rOne) := by
    rw [hSim.hpc]; simpa [emitStoreLane_length, Nat.add_assoc] using hc.append_right.singleton
  set mlen := st.marks.length
  have hmlen_lt : mlen + 1 ≤ mM := by have := hSim.hBudgetMarks; omega
  have hstep := emitStoreLane_sound (maxTape := maxTape)
    (by decide : rNextBlk ≠ rT4) (by decide : rNextBlk ≠ rT5)
    hcSt1 (reg := ns.reg) (mem := ns.mem) (tape := ns.tape)
    (B := S * k + 16 * st.outStream.length + 4 + 9)
    (Post := FinalTapeOK inS initTape stf)
    (by rw [hSim.hMarkSP]; omega) hmaxW
    (fun reg1 hr1_oth => by
      set mem1 := Function.update ns.mem (6 * (2 * mlen) + 4) st.heap.length
      have hmem1_eq : Function.update ns.mem (6 * ns.reg rMarkSP + 4) (ns.reg rNextBlk) =
          mem1 := by rw [hSim.hMarkSP, hSim.hNextBlk]
      rw [hmem1_eq]
      have hr1_msp : reg1 rMarkSP = 2 * mlen := by
        rw [hr1_oth rMarkSP (by decide) (by decide), hSim.hMarkSP]
      have hr1_one : reg1 rOne = 1 := by
        rw [hr1_oth rOne (by decide) (by decide)]; exact hSim.hOne
      set reg2 := Function.update reg1 rMarkSP (2 * mlen + 1)
      have hstep2 := emitStoreLane_sound (maxTape := maxTape)
        (by decide : rHP ≠ rT4) (by decide : rHP ≠ rT5) hcSt2
        (reg := reg2) (mem := mem1) (tape := ns.tape)
        (B := S * k + 16 * st.outStream.length + 4 + 1)
        (Post := FinalTapeOK inS initTape stf)
        (by simp [reg2]; omega) hmaxW
        (fun reg3 hr3_oth => by
          set mem2 := Function.update mem1 (6 * (2 * mlen + 1) + 4) (heapWords st.heap)
          have hmem2_eq : Function.update mem1 (6 * reg2 rMarkSP + 4) (reg2 rHP) = mem2 := by
            simp only [reg2, Function.update_of_ne (by decide : rHP ≠ rMarkSP),
              Function.update_self, hr1_oth rHP (by decide) (by decide), hSim.hHP, mem2]
          rw [hmem2_eq]
          have hr3_msp : reg3 rMarkSP = 2 * mlen + 1 := by
            rw [hr3_oth rMarkSP (by decide) (by decide)]; simp [reg2]
          have hr3_one : reg3 rOne = 1 := by
            rw [hr3_oth rOne (by decide) (by decide)]; simp [reg2, hr1_one]
          set reg4 := Function.update reg3 rMarkSP (2 * mlen + 2)
          have hr4_state : ∀ r : NReg, r ≠ rMarkSP → r ≠ rT4 → r ≠ rT5 → reg4 r = ns.reg r := by
            intro r hm h4 h5
            simp only [reg4, Function.update_of_ne hm]
            rw [hr3_oth r h4 h5]
            simp only [reg2, Function.update_of_ne hm]
            exact hr1_oth r h4 h5
          have hmem2_non4 : ∀ a, a % 6 ≠ 4 → mem2 a = ns.mem a := by
            intro a ha
            unfold mem2 mem1
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          have hSim' : SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k
              { st with pc := st.pc + 1, marks := st.heap.length :: st.marks }
              ⟨ns.pc + 15 + 1, reg4, mem2, ns.tape⟩ :=
            { hpc := by
                rw [hSim.hpc, blockPC_succ bp hlt, hins]; simp [lowerInstrLen]
              hOne := by
                dsimp only
                rw [hr4_state rOne (by decide) (by decide) (by decide)]
                exact hSim.hOne
              hZero := by
                dsimp only
                rw [hr4_state rZero (by decide) (by decide) (by decide)]; exact hSim.hZero
              hFramesNonEmpty := hSim.hFramesNonEmpty
              hFramesShape := hSim.hFramesShape
              hFP := by
                dsimp only
                rw [hr4_state rFP (by decide) (by decide) (by decide)]
                exact hSim.hFP
              hSP := by
                dsimp only
                rw [hr4_state rSP (by decide) (by decide) (by decide),
                  hr4_state rFP (by decide) (by decide) (by decide)]; exact hSim.hSP
              hLane0Locals := fun j hj x hx => by
                dsimp only
                rw [hmem2_non4 _ (by omega)]; exact hSim.hLane0Locals j hj x hx
              hLane0Links := fun j hj hjpos => by
                dsimp only
                rw [hmem2_non4 _ (by omega), hmem2_non4 _ (by omega)]
                exact hSim.hLane0Links j hj hjpos
              hNextBlk := by
                dsimp only
                rw [hr4_state rNextBlk (by decide) (by decide) (by decide)]; exact hSim.hNextBlk
              hHP := by
                dsimp only
                rw [hr4_state rHP (by decide) (by decide) (by decide)]
                exact hSim.hHP
              hLane1 := fun b hb => by
                dsimp only
                rw [hmem2_non4 _ (by omega)]; exact hSim.hLane1 b hb
              hLane2 := fun b hb => by
                refine ⟨?_, fun i hi => ?_⟩
                · dsimp only
                  rw [hmem2_non4 _ (by omega)]; exact (hSim.hLane2 b hb).1
                · dsimp only
                  rw [hmem2_non4 _ (by omega)]; exact (hSim.hLane2 b hb).2 i hi
              hOutCnt := by
                dsimp only
                rw [hr4_state rOutCnt (by decide) (by decide) (by decide)]; exact hSim.hOutCnt
              hOutLt := hSim.hOutLt
              hLane3 := fun j hj => by
                dsimp only
                rw [hmem2_non4 _ (by omega)]; exact hSim.hLane3 j hj
              hMarkSP := by simp [reg4, mlen]; omega
              hMarksMono := List.pairwise_cons.mpr ⟨hSim.hMarksLe, hSim.hMarksMono⟩
              hMarksLe := by
                intro m hm
                rcases List.mem_cons.mp hm with rfl | hm'
                · exact le_rfl
                · exact hSim.hMarksLe m hm'
              hLane4 := by
                intro idx hidx
                simp only [List.length_cons] at hidx
                by_cases htop : idx = mlen
                · subst htop
                  dsimp only
                  simp only [mlen, reverse_top_eq, List.take_length]
                  refine ⟨?_, ?_⟩
                  · unfold mem2
                    rw [Function.update_of_ne (by omega)]
                    exact Function.update_self _ _ _
                  · exact Function.update_self _ _ _
                · have hidx' : idx < mlen := by omega
                  dsimp only
                  unfold mem2 mem1
                  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                  simpa only [reverse_lt_eq _ _ hidx'] using hSim.hLane4 idx hidx'
              hRetLen := hSim.hRetLen
              hRetLt := hSim.hRetLt
              hLane5Len := by dsimp only; rw [hmem2_non4 _ (by omega)]; exact hSim.hLane5Len
              hLane5Vals := fun i hi => by
                dsimp only
                rw [hmem2_non4 _ (by omega)]; exact hSim.hLane5Vals i hi
              hInLen := hSim.hInLen
              hInDrop := hSim.hInDrop
              hInPtr := by
                dsimp only
                rw [hr4_state rInPtr (by decide) (by decide) (by decide)]; exact hSim.hInPtr
              hTape := hSim.hTape
              hBudgetFrames := by dsimp only; have := hSim.hBudgetFrames; omega
              hBudgetHeap := by dsimp only; have := hSim.hBudgetHeap; omega
              hBudgetOut := by dsimp only; have := hSim.hBudgetOut; omega
              hBudgetMarks := by simp only [List.length_cons]; have := hSim.hBudgetMarks; omega }
          obtain ⟨nf, kn, hrun, hkn, hok⟩ := ih hSim'
          dsimp only at hkn
          refine ⟨nf, kn + 1, ?_, by omega, hok⟩
          have hpc15 : ns.pc + 8 + 7 = ns.pc + 15 := by omega
          rw [hpc15]
          exact nstep_bin hcInc2 (v := 2 * mlen + 2)
            (by simp [NatBinOp.eval, hr3_msp, hr3_one]; omega) hrun)
      rcases hstep2 with ⟨nf, kn, hrun, hkn, hok⟩
      refine ⟨nf, kn + 1, ?_, by omega, hok⟩
      exact nstep_bin hcInc1 (v := 2 * mlen + 1)
        (by simp [NatBinOp.eval, hr1_msp, hr1_one]; omega) hrun)
  rcases hstep with ⟨nf, kn, hrun, hkn, hok⟩
  refine ⟨nf, kn, hrun, ?_, hok⟩
  have hmul : S * (k + 1) = S * k + S := Nat.mul_succ S k
  omega

theorem sim_exitArena (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    {m : ℕ} {rest : List ℕ}
    {st stf : BlockState} {k : ℕ}
    (hget : bp.code[st.pc]? = some .exitArena)
    (hmarks : st.marks = m :: rest)
    (ih : Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      { st with pc := st.pc + 1, marks := rest, heap := st.heap.take m } stf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM st stf (k + 1) := by
  obtain ⟨hF, hwfF, hwfT, hW1, hWW', hmaxW, htapeW, hConst,
    hMF, hMH, hMO, hMM, hMR, hTapeBound, hInitTape⟩ := lim
  unfold Simulates at *
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  have hW'_20 : 20 < W' := lt_of_le_of_lt (twenty_le_natProgMaxConst _) hConst
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .exitArena := (List.getElem?_eq_some_iff.mp hget).2
  have hc := compileNat_codeAt_instr bp hlt
  rw [hins] at hc
  have hc0 := hc.append_left
  have hc1 := hc0.append_left
  have hcSub1 : (compileNat bp)[ns.pc]? = some (.bin .sub rMarkSP rMarkSP rOne) := by
    rw [hSim.hpc]; exact hc1.append_left.singleton
  have hcLdHP : NatCodeAt (compileNat bp) (ns.pc + 1) (emitLoadLane rHP rMarkSP 4) := by
    rw [hSim.hpc]; exact hc1.append_right
  have hcSub2 : (compileNat bp)[ns.pc + 8]? = some (.bin .sub rMarkSP rMarkSP rOne) := by
    rw [hSim.hpc]; simpa [emitLoadLane_length, Nat.add_assoc] using hc0.append_right.singleton
  have hcLdBlk : NatCodeAt (compileNat bp) (ns.pc + 9) (emitLoadLane rNextBlk rMarkSP 4) := by
    rw [hSim.hpc]; simpa [emitLoadLane_length, Nat.add_assoc] using hc.append_right
  set rlen := rest.length
  have hmsp : ns.reg rMarkSP = 2 * rlen + 2 := by
    rw [hSim.hMarkSP]; simp [hmarks, rlen]; omega
  have hrlen_lt : rlen + 1 ≤ mM := by
    have := hSim.hBudgetMarks; simp only [hmarks, List.length_cons] at *; omega
  have htopM := hSim.hLane4 rlen (by simp [hmarks, rlen])
  simp only [hmarks, rlen, reverse_top_eq] at htopM
  change ns.mem (6 * (2 * rlen) + 4) = m ∧
    ns.mem (6 * (2 * rlen + 1) + 4) = heapWords (st.heap.take m) at htopM
  have hm_le : m ≤ st.heap.length := hSim.hMarksLe m (by simp [hmarks])
  have hH_le : heapWords st.heap ≤ mH := by have := hSim.hBudgetHeap; omega
  have htake_le : heapWords (st.heap.take m) ≤ heapWords st.heap :=
    heapWords_take_le st.heap m
  have hmono := hSim.hMarksMono
  rw [hmarks, List.pairwise_cons] at hmono
  set reg1 := Function.update ns.reg rMarkSP (2 * rlen + 1)
  have hstep := emitLoadLane_sound (maxTape := maxTape)
    (by decide : rHP ≠ rT4) (by decide : rHP ≠ rT5) hcLdHP
    (reg := reg1) (mem := ns.mem) (tape := ns.tape)
    (B := S * k + 16 * st.outStream.length + 4 + 8)
    (Post := FinalTapeOK inS initTape stf)
    (by simp [reg1]; omega) hmaxW
    (by simp only [reg1, Function.update_self, htopM.2]; omega)
    (fun reg2 hr2_hp hr2_oth => by
      have hr2_hp' : reg2 rHP = heapWords (st.heap.take m) := by
        simpa only [reg1, Function.update_self, htopM.2] using hr2_hp
      have hr2_msp : reg2 rMarkSP = 2 * rlen + 1 := by
        rw [hr2_oth rMarkSP (by decide) (by decide) (by decide)]; simp [reg1]
      have hr2_one : reg2 rOne = 1 := by
        rw [hr2_oth rOne (by decide) (by decide) (by decide)]; simp [reg1, hSim.hOne]
      set reg3 := Function.update reg2 rMarkSP (2 * rlen)
      have hstep2 := emitLoadLane_sound (maxTape := maxTape)
        (by decide : rNextBlk ≠ rT4)
        (by decide : rNextBlk ≠ rT5) hcLdBlk (reg := reg3) (mem := ns.mem) (tape := ns.tape)
        (B := S * k + 16 * st.outStream.length + 4)
        (Post := FinalTapeOK inS initTape stf)
        (by simp [reg3]; omega) hmaxW
        (by simp only [reg3, Function.update_self, htopM.1]
            have := heapWords_ge_length st.heap
            omega)
        (fun reg4 hr4_blk hr4_oth => by
          have hr4_blk' : reg4 rNextBlk = m := by
            simpa only [reg3, Function.update_self, htopM.1] using hr4_blk
          have hr4_state : ∀ r : NReg, r ≠ rMarkSP → r ≠ rHP → r ≠ rNextBlk →
              r ≠ rT4 → r ≠ rT5 → reg4 r = ns.reg r := by
            intro r hm hhp hnb h4 h5
            rw [hr4_oth r hnb h4 h5]
            simp only [reg3, Function.update_of_ne hm]
            rw [hr2_oth r hhp h4 h5]
            simp only [reg1, Function.update_of_ne hm]
          have hSim' : SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k
              { st with pc := st.pc + 1, marks := rest, heap := st.heap.take m }
              ⟨ns.pc + 9 + 7, reg4, ns.mem, ns.tape⟩ :=
            { hpc := by
                rw [hSim.hpc, blockPC_succ bp hlt, hins]; simp [lowerInstrLen]
              hOne := by
                dsimp only
                rw [hr4_state rOne (by decide) (by decide) (by decide) (by decide) (by decide)]
                exact hSim.hOne
              hZero := by
                dsimp only
                rw [hr4_state rZero (by decide) (by decide) (by decide) (by decide) (by decide)]
                exact hSim.hZero
              hFramesNonEmpty := hSim.hFramesNonEmpty
              hFramesShape := hSim.hFramesShape
              hFP := by
                dsimp only
                rw [hr4_state rFP (by decide) (by decide) (by decide) (by decide) (by decide)]
                exact hSim.hFP
              hSP := by
                dsimp only
                rw [hr4_state rSP (by decide) (by decide) (by decide) (by decide) (by decide),
                  hr4_state rFP (by decide) (by decide) (by decide) (by decide) (by decide)]
                exact hSim.hSP
              hLane0Locals := hSim.hLane0Locals
              hLane0Links := hSim.hLane0Links
              hNextBlk := by dsimp only; rw [hr4_blk', List.length_take_of_le hm_le]
              hHP := by
                dsimp only
                rw [hr4_oth rHP (by decide) (by decide) (by decide)]
                simp [reg3, hr2_hp']
              hLane1 := fun b hb => by
                dsimp only at hb ⊢
                rw [List.length_take_of_le hm_le] at hb
                rw [List.take_take, Nat.min_eq_left (by omega)]
                exact hSim.hLane1 b (lt_of_lt_of_le hb hm_le)
              hLane2 := fun b hb => by
                dsimp only at hb ⊢
                rw [List.length_take_of_le hm_le] at hb
                have hblt : b < st.heap.length := lt_of_lt_of_le hb hm_le
                rw [List.take_take, Nat.min_eq_left (by omega), List.getElem_take]
                exact hSim.hLane2 b hblt
              hOutCnt := by
                dsimp only
                rw [hr4_state rOutCnt (by decide) (by decide) (by decide) (by decide)
                  (by decide)]; exact hSim.hOutCnt
              hOutLt := hSim.hOutLt
              hLane3 := hSim.hLane3
              hMarkSP := by
                dsimp only
                rw [hr4_oth rMarkSP (by decide) (by decide) (by decide)]; simp [reg3, rlen]
              hMarksMono := hmono.2
              hMarksLe := fun m' hm' => by
                dsimp only
                rw [List.length_take_of_le hm_le]; exact hmono.1 m' hm'
              hLane4 := fun idx hidx => by
                dsimp only at hidx ⊢
                have hm' : rest.reverse[idx]'(by simp [hidx]) ≤ m :=
                  hmono.1 _ (List.mem_reverse.mp (List.getElem_mem (by simp [hidx])))
                rw [List.take_take, Nat.min_eq_left hm']
                have h := hSim.hLane4 idx (by simp [hmarks]; omega)
                simpa only [hmarks, reverse_lt_eq _ _ hidx] using h
              hRetLen := hSim.hRetLen
              hRetLt := hSim.hRetLt
              hLane5Len := hSim.hLane5Len
              hLane5Vals := hSim.hLane5Vals
              hInLen := hSim.hInLen
              hInDrop := hSim.hInDrop
              hInPtr := by
                dsimp only
                rw [hr4_state rInPtr (by decide) (by decide) (by decide) (by decide)
                  (by decide)]; exact hSim.hInPtr
              hTape := hSim.hTape
              hBudgetFrames := by dsimp only; have := hSim.hBudgetFrames; omega
              hBudgetHeap := by dsimp only; have := hSim.hBudgetHeap; omega
              hBudgetOut := by dsimp only; have := hSim.hBudgetOut; omega
              hBudgetMarks := by
                have := hSim.hBudgetMarks; simp only [hmarks, List.length_cons] at *; omega }
          exact ih hSim')
      rcases hstep2 with ⟨nf, kn, hrun, hkn, hok⟩
      refine ⟨nf, kn + 1, ?_, by omega, hok⟩
      refine nstep_bin hcSub2 (v := 2 * rlen)
        (by simp only [NatBinOp.eval, hr2_msp, hr2_one]
            split_ifs <;> first | rfl | omega) ?_
      exact hrun)
  rcases hstep with ⟨nf, kn, hrun, hkn, hok⟩
  refine ⟨nf, kn + 1, ?_, ?_, hok⟩
  · refine nstep_bin hcSub1 (v := 2 * rlen + 1)
      (by simp only [NatBinOp.eval, hmsp, hSim.hOne]
          split_ifs <;> first | rfl | omega) ?_
    exact hrun
  · have hmul : S * (k + 1) = S * k + S := Nat.mul_succ S k
    omega

theorem sim_readIn (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    {dst x : ℕ} {restIn : List ℕ}
    {st stf : BlockState} {k : ℕ}
    (hget : bp.code[st.pc]? = some (.readIn dst))
    (hin : st.inStream = x :: restIn)
    (hxW : x < W)
    (ih : Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      { (st.setLocal dst x) with pc := st.pc + 1, inStream := restIn } stf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM st stf (k + 1) := by
  obtain ⟨hF, hwfF, hwfT, hW1, hWW', hmaxW, htapeW, hConst,
    hMF, hMH, hMO, hMM, hMR, hTapeBound, hInitTape⟩ := lim
  unfold Simulates at *
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  have hW'_20 : 20 < W' := lt_of_le_of_lt (twenty_le_natProgMaxConst _) hConst
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .readIn dst := (List.getElem?_eq_some_iff.mp hget).2
  have hwf : dst < bp.initFrame := by
    have h := hwfF bp.code[st.pc] (List.getElem_mem hlt); rw [hins] at h; exact h
  obtain ⟨fr, rs, rest, hf, hfr_sz, _, _, _⟩ := sim_top_frame hSim
  set consumed := inS.length - st.inStream.length
  have hInLen := hSim.hInLen
  rw [hin, List.length_cons] at hInLen
  have hcons_lt : consumed < inS.length := by
    dsimp only [consumed]
    rw [hin, List.length_cons]
    omega
  have hdrop := hSim.hInDrop
  change st.inStream = inS.drop consumed at hdrop
  rw [hin] at hdrop
  have hdrop_cons := List.drop_eq_getElem_cons hcons_lt
  rw [← hdrop] at hdrop_cons
  injection hdrop_cons with hx_eq hrest_drop
  have hrest_len : restIn.length ≤ inS.length := by omega
  have hcons_succ : inS.length - restIn.length = consumed + 1 := by
    dsimp only [consumed]
    rw [hin, List.length_cons]
    omega
  have hinPtr : ns.reg rInPtr = 3 + 3 * consumed := hSim.hInPtr
  have htape_x : ns.tape (3 + 3 * consumed + 1) = x := by
    rw [hSim.hTape (3 + 3 * consumed + 1), if_pos (by omega),
      (hInitTape consumed hcons_lt).2.1, ← hx_eq]
  have hc := compileNat_codeAt_instr bp hlt
  rw [hins] at hc
  have hcAdd1 : (compileNat bp)[ns.pc]? = some (.bin .add rT0 rInPtr rOne) := by
    rw [hSim.hpc]; exact hc.head
  have hcLdTape : (compileNat bp)[ns.pc + 1]? = some (.loadTape rT1 rT0) := by
    rw [hSim.hpc]; exact hc.tail.head
  have hcSt : NatCodeAt (compileNat bp) (ns.pc + 2) (emitStoreLocal rT1 dst) := by
    rw [hSim.hpc]; exact hc.append_left.append_right
  have hcConst3 : (compileNat bp)[ns.pc + 10]? = some (.const rT0 3) := by
    rw [hSim.hpc]; simpa [emitStoreLocal_length, Nat.add_assoc] using hc.append_right.head
  have hcAdd3 : (compileNat bp)[ns.pc + 11]? = some (.bin .add rInPtr rInPtr rT0) := by
    rw [hSim.hpc]; simpa [emitStoreLocal_length, Nat.add_assoc] using hc.append_right.tail.head
  set reg1 := Function.update ns.reg rT0 (3 + 3 * consumed + 1)
  set reg2 := Function.update reg1 rT1 x
  have hstep := emitStoreLocal_sound (maxTape := maxTape)
    (by decide : rT1 ≠ rT4) (by decide : rT1 ≠ rT5) hcSt
    (reg := reg2) (mem := ns.mem) (tape := ns.tape)
    (B := S * k + 16 * st.outStream.length + 4 + 2)
    (Post := FinalTapeOK inS initTape stf)
    (by
      simpa only [reg2, reg1, Function.update_of_ne (by decide : rFP ≠ rT1),
        Function.update_of_ne (by decide : rFP ≠ rT0)] using sim_mem_fp_bound hSim hMF hwf)
    hmaxW
    (fun reg3 hr3_oth => by
      have hr3_in : reg3 rInPtr = 3 + 3 * consumed := by
        rw [hr3_oth rInPtr (by decide) (by decide)]; simp [reg2, reg1, hinPtr]
      set reg4 := Function.update reg3 rT0 3
      set reg5 := Function.update reg4 rInPtr (3 + 3 * consumed + 3)
      have hmem_eq : Function.update ns.mem (6 * (reg2 rFP + dst)) (reg2 rT1) =
          Function.update ns.mem (6 * (ns.reg rFP + dst)) x := by
        simp [reg2, reg1]
      rw [hmem_eq]
      have hSim_loc := sim_update_top_local hSim hf hfr_sz hwf hxW
        (reg' := reg3) (pc' := ns.pc + 11 + 1)
        (fun r h0 h1 _ _ h4 h5 => by
          rw [hr3_oth r h4 h5]; simp [reg2, reg1, h1, h0])
        (by rw [hSim.hpc, blockPC_succ bp hlt, hins]; simp [lowerInstrLen])
      have hreg5 (r : NReg) (hi : r ≠ rInPtr) (ht : r ≠ rT0) : reg5 r = reg3 r := by
        simp only [reg5, reg4, Function.update_of_ne hi, Function.update_of_ne ht]
      have hSim' : SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k
          { st.setLocal dst x with pc := st.pc + 1, inStream := restIn }
          ⟨ns.pc + 11 + 1, reg5, Function.update ns.mem (6 * (ns.reg rFP + dst)) x, ns.tape⟩ :=
        { hSim_loc with
          hOne := by
            dsimp only
            rw [hreg5 rOne (by decide) (by decide)]
            exact hSim_loc.hOne
          hZero := by
            dsimp only
            rw [hreg5 rZero (by decide) (by decide)]
            exact hSim_loc.hZero
          hFP := by
            dsimp only
            rw [hreg5 rFP (by decide) (by decide)]
            exact hSim_loc.hFP
          hSP := by
            dsimp only
            rw [hreg5 rSP (by decide) (by decide), hreg5 rFP (by decide) (by decide)]
            exact hSim_loc.hSP
          hNextBlk := by
            dsimp only
            rw [hreg5 rNextBlk (by decide) (by decide)]
            exact hSim_loc.hNextBlk
          hHP := by
            dsimp only
            rw [hreg5 rHP (by decide) (by decide)]
            exact hSim_loc.hHP
          hOutCnt := by
            dsimp only
            rw [hreg5 rOutCnt (by decide) (by decide)]
            exact hSim_loc.hOutCnt
          hMarkSP := by
            dsimp only
            rw [hreg5 rMarkSP (by decide) (by decide)]
            exact hSim_loc.hMarkSP
          hInLen := hrest_len
          hInDrop := by dsimp only; rw [hcons_succ]; exact hrest_drop
          hInPtr := by simp [reg5, hcons_succ]; omega }
      obtain ⟨nf, kn, hrun, hkn, hok⟩ := ih hSim'
      dsimp only at hkn
      rw [outStream_setLocal] at hkn
      refine ⟨nf, kn + 2, ?_, by omega, hok⟩
      have hpc10 : ns.pc + 2 + 8 = ns.pc + 10 := by omega
      rw [hpc10]
      refine nstep_const hcConst3 (by omega) ?_
      refine nstep_bin hcAdd3 (v := 3 + 3 * consumed + 3)
        (by simp [NatBinOp.eval, hr3_in]; omega) ?_
      exact hrun)
  rcases hstep with ⟨nf, kn, hrun, hkn, hok⟩
  refine ⟨nf, kn + 2, ?_, ?_, hok⟩
  · refine nstep_bin hcAdd1 (v := 3 + 3 * consumed + 1)
      (by simp [NatBinOp.eval, hinPtr, hSim.hOne]; omega) ?_
    have hr1_tape : ns.tape (reg1 rT0) = x := by simp [reg1, htape_x]
    refine nstep_loadTape (maxTape := maxTape) (reg := reg1) hcLdTape
      (by simp only [reg1, Function.update_self]; omega)
      (by rw [hr1_tape]; exact lt_of_lt_of_le hxW hWW') ?_
    rw [hr1_tape]
    exact hrun
  · have hmul : S * (k + 1) = S * k + S := Nat.mul_succ S k
    omega

theorem sim_writeOut (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    {src : ℕ}
    {st stf : BlockState} {k : ℕ}
    (hget : bp.code[st.pc]? = some (.writeOut src))
    (ih : Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      { st with pc := st.pc + 1, outStream := st.outStream ++ [st.getLocal src] } stf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM st stf (k + 1) := by
  obtain ⟨hF, hwfF, hwfT, hW1, hWW', hmaxW, htapeW, hConst,
    hMF, hMH, hMO, hMM, hMR, hTapeBound, hInitTape⟩ := lim
  unfold Simulates at *
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  have hW'_20 : 20 < W' := lt_of_le_of_lt (twenty_le_natProgMaxConst _) hConst
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .writeOut src := (List.getElem?_eq_some_iff.mp hget).2
  have hwf : src < bp.initFrame := by
    have h := hwfF bp.code[st.pc] (List.getElem_mem hlt); rw [hins] at h; exact h
  obtain ⟨fr, rs, rest, hf, hfr_sz, hfr_lt, hfr_mem, hfr_get⟩ := sim_top_frame hSim
  set v := st.getLocal src
  have hv_eq : ns.mem (6 * (ns.reg rFP + src)) = v := by
    rw [show v = fr.getD src 0 from hfr_get src hwf]; simpa using hfr_mem src hwf
  have hv_W : v < W := by rw [show v = fr.getD src 0 from hfr_get src hwf]; exact hfr_lt src hwf
  set oc := st.outStream.length
  have hoc_lt : oc + 1 ≤ mO := by have := hSim.hBudgetOut; omega
  have hc := compileNat_codeAt_instr bp hlt
  rw [hins] at hc
  have hcLd : NatCodeAt (compileNat bp) ns.pc (emitLoadLocal rT0 src) := by
    rw [hSim.hpc]; exact hc.append_left.append_left
  have hcSt : NatCodeAt (compileNat bp) (ns.pc + 8) (emitStoreLane rOutCnt rT0 3) := by
    rw [hSim.hpc]; simpa [emitLoadLocal_length] using hc.append_left.append_right
  have hcInc : (compileNat bp)[ns.pc + 15]? = some (.bin .add rOutCnt rOutCnt rOne) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length, emitStoreLane_length, Nat.add_assoc] using
      hc.append_right.singleton
  have hstep := emitLoadLocal_sound (maxTape := maxTape)
    (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5) hcLd
    (reg := ns.reg) (mem := ns.mem) (tape := ns.tape)
    (B := S * k + 16 * (oc + 1) + 4 + 8)
    (Post := FinalTapeOK inS initTape stf)
    (sim_mem_fp_bound hSim hMF hwf) hmaxW
    (by rw [hv_eq]; exact lt_of_lt_of_le hv_W hWW')
    (fun reg1 hr1_t0 hr1_oth => by
      have hr1_t0' : reg1 rT0 = v := by rw [hr1_t0, hv_eq]
      have hr1_oc : reg1 rOutCnt = oc := by
        rw [hr1_oth rOutCnt (by decide) (by decide) (by decide)]; exact hSim.hOutCnt
      exact emitStoreLane_sound (maxTape := maxTape)
        (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5) hcSt
        (reg := reg1) (mem := ns.mem) (tape := ns.tape)
        (B := S * k + 16 * (oc + 1) + 4 + 1)
        (Post := FinalTapeOK inS initTape stf)
        (by rw [hr1_oc]; omega) hmaxW
        (fun reg2 hr2_oth => by
          set mem1 := Function.update ns.mem (6 * oc + 3) v
          have hmem1_eq : Function.update ns.mem (6 * reg1 rOutCnt + 3) (reg1 rT0) = mem1 := by
            rw [hr1_oc, hr1_t0']
          rw [hmem1_eq]
          have hr2_oc : reg2 rOutCnt = oc := by
            rw [hr2_oth rOutCnt (by decide) (by decide), hr1_oc]
          have hr2_one : reg2 rOne = 1 := by
            rw [hr2_oth rOne (by decide) (by decide),
              hr1_oth rOne (by decide) (by decide) (by decide)]; exact hSim.hOne
          set reg3 := Function.update reg2 rOutCnt (oc + 1)
          have hr3_state : ∀ r : NReg, r ≠ rOutCnt → r ≠ rT0 → r ≠ rT4 → r ≠ rT5 →
              reg3 r = ns.reg r := by
            intro r hoc h0 h4 h5
            simp only [reg3, Function.update_of_ne hoc]
            rw [hr2_oth r h4 h5, hr1_oth r h0 h4 h5]
          have hSim' : SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k
              { st with pc := st.pc + 1, outStream := st.outStream ++ [v] }
              ⟨ns.pc + 15 + 1, reg3, mem1, ns.tape⟩ :=
            { hpc := by
                rw [hSim.hpc, blockPC_succ bp hlt, hins]; simp [lowerInstrLen]
              hOne := by simp [reg3, hr2_one]
              hZero := by
                dsimp only
                rw [hr3_state rZero (by decide) (by decide) (by decide) (by decide)]
                exact hSim.hZero
              hFramesNonEmpty := hSim.hFramesNonEmpty
              hFramesShape := hSim.hFramesShape
              hFP := by
                dsimp only
                rw [hr3_state rFP (by decide) (by decide) (by decide) (by decide)]
                exact hSim.hFP
              hSP := by
                dsimp only
                rw [hr3_state rSP (by decide) (by decide) (by decide) (by decide),
                  hr3_state rFP (by decide) (by decide) (by decide) (by decide)]; exact hSim.hSP
              hLane0Locals := fun j hj x hx => by
                simp only [mem1]
                rw [Function.update_of_ne (by omega)]; exact hSim.hLane0Locals j hj x hx
              hLane0Links := fun j hj hjpos => by
                simp only [mem1]
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact hSim.hLane0Links j hj hjpos
              hNextBlk := by
                dsimp only
                rw [hr3_state rNextBlk (by decide) (by decide) (by decide) (by decide)]
                exact hSim.hNextBlk
              hHP := by
                dsimp only
                rw [hr3_state rHP (by decide) (by decide) (by decide) (by decide)]; exact hSim.hHP
              hLane1 := fun b hb => by
                simp only [mem1]
                rw [Function.update_of_ne (by omega)]; exact hSim.hLane1 b hb
              hLane2 := fun b hb => by
                refine ⟨?_, fun i hi => ?_⟩
                · simp only [mem1]
                  rw [Function.update_of_ne (by omega)]; exact (hSim.hLane2 b hb).1
                · simp only [mem1]
                  rw [Function.update_of_ne (by omega)]; exact (hSim.hLane2 b hb).2 i hi
              hOutCnt := by simp [reg3, oc]
              hOutLt := by
                intro u hu
                simp only [List.mem_append, List.mem_singleton] at hu
                rcases hu with hu | rfl
                · exact hSim.hOutLt u hu
                · exact hv_W
              hLane3 := by
                intro j hj
                simp only [List.length_append, List.length_singleton] at hj
                by_cases hje : j = oc
                · subst hje; simp [mem1, oc]
                · have hjlt : j < oc := by omega
                  simp only [mem1]
                  rw [Function.update_of_ne (by omega), List.getElem_append_left hjlt]
                  exact hSim.hLane3 j hjlt
              hMarkSP := by
                dsimp only
                rw [hr3_state rMarkSP (by decide) (by decide) (by decide) (by decide)]
                exact hSim.hMarkSP
              hMarksMono := hSim.hMarksMono
              hMarksLe := hSim.hMarksLe
              hLane4 := fun idx hidx => by
                simp only [mem1]
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact hSim.hLane4 idx hidx
              hRetLen := hSim.hRetLen
              hRetLt := hSim.hRetLt
              hLane5Len := by
                simp only [mem1]
                rw [Function.update_of_ne (by omega)]; exact hSim.hLane5Len
              hLane5Vals := fun i hi => by
                simp only [mem1]
                rw [Function.update_of_ne (by omega)]; exact hSim.hLane5Vals i hi
              hInLen := hSim.hInLen
              hInDrop := hSim.hInDrop
              hInPtr := by
                dsimp only
                rw [hr3_state rInPtr (by decide) (by decide) (by decide) (by decide)]
                exact hSim.hInPtr
              hTape := hSim.hTape
              hBudgetFrames := by dsimp only; have := hSim.hBudgetFrames; omega
              hBudgetHeap := by dsimp only; have := hSim.hBudgetHeap; omega
              hBudgetOut := by simp only [List.length_append, List.length_singleton]
                               have := hSim.hBudgetOut; omega
              hBudgetMarks := by dsimp only; have := hSim.hBudgetMarks; omega }
          obtain ⟨nf, kn, hrun, hkn, hok⟩ := ih hSim'
          refine ⟨nf, kn + 1, ?_, ?_, hok⟩
          · have hpc15 : ns.pc + 8 + 7 = ns.pc + 15 := by omega
            rw [hpc15]
            exact nstep_bin hcInc (v := oc + 1)
              (by simp [NatBinOp.eval, hr2_oc, hr2_one]; omega) hrun
          · dsimp only at hkn
            simp only [List.length_append, List.length_singleton] at hkn
            omega))
  rcases hstep with ⟨nf, kn, hrun, hkn, hok⟩
  refine ⟨nf, kn, hrun, ?_, hok⟩
  have hmul : S * (k + 1) = S * k + S := Nat.mul_succ S k
  omega

end Formalgo.Lib.IR.Arena
