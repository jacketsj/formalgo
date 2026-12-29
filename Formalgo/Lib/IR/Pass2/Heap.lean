import Formalgo.Lib.IR.Pass2.Contract
import Formalgo.Lib.IR.Pass2.HeapInvariant

/-!
# Allocation and heap access

LLM-generated; not checked by a human.
-/

namespace Formalgo.Lib.IR.Arena

variable {bp : BlockProg} {W W' maxMem maxTape : ℕ}
    {inS : List ℕ} {initTape : ℕ → ℕ}
    {mF mH mO mM : ℕ}

private theorem alloc_loop_code {prog : NatProg} {p dst lenS initS : ℕ}
    (hcode : NatCodeAt prog p (lowerInstr bp p (.alloc dst lenS initS))) :
    NatCodeAt prog (p + 32)
      ([.branchEq rT2 rT0 (p + 43) (p + 33)] ++ emitStoreLane rHP rT1 2 ++
        [.bin .add rHP rHP rOne, .bin .add rT2 rT2 rOne, .jump (p + 32)]) := by
  let pre := emitLoadLocal rT0 lenS ++ emitLoadLocal rT1 initS ++
    emitStoreLane rNextBlk rHP 1 ++ emitStoreLane rHP rT0 2 ++
    [.bin .add rHP rHP rOne, .copy rT2 rZero]
  let loop := [.branchEq rT2 rT0 (p + 43) (p + 33)] ++ emitStoreLane rHP rT1 2 ++
    [.bin .add rHP rHP rOne, .bin .add rT2 rT2 rOne, .jump (p + 32)]
  have hsplit : lowerInstr bp p (.alloc dst lenS initS) =
      pre ++ loop ++ (emitStoreLocal rNextBlk dst ++ [.bin .add rNextBlk rNextBlk rOne]) := by
    simp only [pre, loop, lowerInstr, List.append_assoc, List.cons_append, List.nil_append]
  rw [hsplit] at hcode
  have hlen : pre.length = 32 := by
    simp [pre, emitLoadLocal_length, emitStoreLane_length]
  simpa only [hlen] using hcode.append_left.append_right

private theorem heap_setLocal (st : BlockState) (dst v : ℕ) :
    (st.setLocal dst v).heap = st.heap := by
  unfold BlockState.setLocal
  split
  · split <;> rfl
  · rfl

theorem sim_alloc (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    {dst lenS initS : ℕ}
    {st stf : BlockState} {k : ℕ}
    (hget : bp.code[st.pc]? = some (.alloc dst lenS initS))
    (hheapW : st.heap.length < W)
    (ih : Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      { (st.setLocal dst st.heap.length) with
          pc := st.pc + 1
          heap := st.heap ++ [Array.replicate (st.getLocal lenS) (st.getLocal initS)] }
        stf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      st stf (k + st.getLocal lenS + 1) := by
  obtain ⟨hF, hwfF, hwfT, hW1, hWW', hmaxW, htapeW, hConst,
    hMF, hMH, hMO, hMM, hMR, hTapeBound, hInitTape⟩ := lim
  unfold Simulates at *
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .alloc dst lenS initS := (List.getElem?_eq_some_iff.mp hget).2
  have hwf : dst < bp.initFrame ∧ lenS < bp.initFrame ∧ initS < bp.initFrame := by
    have h := hwfF bp.code[st.pc] (List.getElem_mem hlt); rw [hins] at h; exact h
  obtain ⟨fr, rs, rest, hf, hfr_sz, hfr_lt, hfr_mem, hfr_get⟩ := sim_top_frame hSim
  set len := st.getLocal lenS
  set init := st.getLocal initS
  set oldHP := heapWords st.heap
  set oldBlk := st.heap.length
  have hlen_eq : ns.mem (6 * (ns.reg rFP + lenS)) = len := by
    rw [show len = fr.getD lenS 0 from hfr_get lenS hwf.2.1]; simpa using hfr_mem lenS hwf.2.1
  have hinit_eq : ns.mem (6 * (ns.reg rFP + initS)) = init := by
    rw [show init = fr.getD initS 0 from hfr_get initS hwf.2.2]
    simpa using hfr_mem initS hwf.2.2
  have hlen_W : len < W := by rw [show len = fr.getD lenS 0 from hfr_get lenS hwf.2.1]
                              exact hfr_lt lenS hwf.2.1
  have hinit_W : init < W := by rw [show init = fr.getD initS 0 from hfr_get initS hwf.2.2]
                                exact hfr_lt initS hwf.2.2
  have hHP_budget : oldHP + len + 1 + k ≤ mH := by
    have := hSim.hBudgetHeap; omega
  have hBlk_le : oldBlk ≤ oldHP := heapWords_ge_length st.heap
  have hc := compileNat_codeAt_instr bp hlt
  rw [hins] at hc
  have hc0 := hc.append_left
  have hc1 := hc0.append_left
  have hc2 := hc1.append_left
  have hc3 := hc2.append_left
  have hc4 := hc3.append_left
  have hc5 := hc4.append_left
  have hc6 := hc5.append_left
  have hc7 := hc6.append_left
  have hcLen : NatCodeAt (compileNat bp) ns.pc (emitLoadLocal rT0 lenS) := by
    rw [hSim.hpc]; exact hc7
  have hcInit : NatCodeAt (compileNat bp) (ns.pc + 8) (emitLoadLocal rT1 initS) := by
    rw [hSim.hpc]; simpa [emitLoadLocal_length] using hc6.append_right
  have hcDir : NatCodeAt (compileNat bp) (ns.pc + 16) (emitStoreLane rNextBlk rHP 1) := by
    rw [hSim.hpc]; simpa [emitLoadLocal_length, Nat.add_assoc] using hc5.append_right
  have hcHdr : NatCodeAt (compileNat bp) (ns.pc + 23) (emitStoreLane rHP rT0 2) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length, emitStoreLane_length, Nat.add_assoc] using hc4.append_right
  have hcMid := hc3.append_right
  have hcIncHP : (compileNat bp)[ns.pc + 30]? = some (.bin .add rHP rHP rOne) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length, emitStoreLane_length, Nat.add_assoc] using hcMid.head
  have hcZeroI : (compileNat bp)[ns.pc + 31]? = some (.copy rT2 rZero) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length, emitStoreLane_length, Nat.add_assoc] using hcMid.tail.head
  have hcLoop : NatCodeAt (compileNat bp) (ns.pc + 32)
      ([ .branchEq rT2 rT0 (ns.pc + 43) (ns.pc + 33) ] ++
       emitStoreLane rHP rT1 2 ++
       [ .bin .add rHP rHP rOne, .bin .add rT2 rT2 rOne, .jump (ns.pc + 32) ]) := by
    rw [hSim.hpc]
    exact alloc_loop_code hc
  have hcStDst : NatCodeAt (compileNat bp) (ns.pc + 43) (emitStoreLocal rNextBlk dst) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length, emitStoreLane_length, Nat.add_assoc] using hc0.append_right
  have hcIncBlk : (compileNat bp)[ns.pc + 51]? = some (.bin .add rNextBlk rNextBlk rOne) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length, emitStoreLane_length, emitStoreLocal_length,
      Nat.add_assoc] using hc.append_right.singleton
  have hstep := emitLoadLocal_sound (maxTape := maxTape)
    (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5) hcLen
    (reg := ns.reg) (mem := ns.mem) (tape := ns.tape)
    (B := S * k + 16 * st.outStream.length + 4 + 11 * len + 34)
    (Post := FinalTapeOK inS initTape stf)
    (sim_mem_fp_bound hSim hMF hwf.2.1) hmaxW
    (by rw [hlen_eq]; exact lt_of_lt_of_le hlen_W hWW')
    (fun reg1 hr1_t0 hr1_oth => by
      have hr1_fp : reg1 rFP = ns.reg rFP := hr1_oth rFP (by decide) (by decide) (by decide)
      exact emitLoadLocal_sound (by decide : rT1 ≠ rT4) (by decide : rT1 ≠ rT5) hcInit
        (reg := reg1) (mem := ns.mem) (tape := ns.tape)
        (B := S * k + 16 * st.outStream.length + 4 + 11 * len + 26)
        (Post := FinalTapeOK inS initTape stf)
        (by rw [hr1_fp]; exact sim_mem_fp_bound hSim hMF hwf.2.2) hmaxW
        (by rw [hr1_fp, hinit_eq]; exact lt_of_lt_of_le hinit_W hWW')
        (fun reg2 hr2_t1 hr2_oth => by
          have hr2_t0 : reg2 rT0 = len := by
            rw [hr2_oth rT0 (by decide) (by decide) (by decide), hr1_t0, hlen_eq]
          have hr2_t1' : reg2 rT1 = init := by rw [hr2_t1, hr1_fp, hinit_eq]
          have hr2_blk : reg2 rNextBlk = oldBlk := by
            rw [hr2_oth rNextBlk (by decide) (by decide) (by decide),
              hr1_oth rNextBlk (by decide) (by decide) (by decide)]; exact hSim.hNextBlk
          have hr2_hp : reg2 rHP = oldHP := by
            rw [hr2_oth rHP (by decide) (by decide) (by decide),
              hr1_oth rHP (by decide) (by decide) (by decide)]; exact hSim.hHP
          have hpc16 : ns.pc + 8 + 8 = ns.pc + 16 := by omega
          rw [hpc16]
          exact emitStoreLane_sound (by decide : rHP ≠ rT4) (by decide : rHP ≠ rT5) hcDir
            (reg := reg2) (mem := ns.mem) (tape := ns.tape)
            (B := S * k + 16 * st.outStream.length + 4 + 11 * len + 19)
            (Post := FinalTapeOK inS initTape stf)
            (by rw [hr2_blk]; omega) hmaxW
            (fun reg3 hr3_oth => by
              set mem1 := Function.update ns.mem (6 * oldBlk + 1) oldHP
              have hmem1_eq : Function.update ns.mem (6 * reg2 rNextBlk + 1) (reg2 rHP) =
                  mem1 := by rw [hr2_blk, hr2_hp]
              rw [hmem1_eq]
              have hr3_hp : reg3 rHP = oldHP := by
                rw [hr3_oth rHP (by decide) (by decide), hr2_hp]
              have hr3_t0 : reg3 rT0 = len := by
                rw [hr3_oth rT0 (by decide) (by decide), hr2_t0]
              have hpc23 : ns.pc + 16 + 7 = ns.pc + 23 := by omega
              rw [hpc23]
              exact emitStoreLane_sound (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5) hcHdr
                (reg := reg3) (mem := mem1) (tape := ns.tape)
                (B := S * k + 16 * st.outStream.length + 4 + 11 * len + 12)
                (Post := FinalTapeOK inS initTape stf)
                (by rw [hr3_hp]; omega) hmaxW
                (fun reg4 hr4_oth => by
                  set mem2 := Function.update mem1 (6 * oldHP + 2) len
                  have hmem2_eq : Function.update mem1 (6 * reg3 rHP + 2) (reg3 rT0) =
                      mem2 := by rw [hr3_hp, hr3_t0]
                  rw [hmem2_eq]
                  have hr4_hp : reg4 rHP = oldHP := by
                    rw [hr4_oth rHP (by decide) (by decide), hr3_hp]
                  have hr4_one : reg4 rOne = 1 := by
                    rw [hr4_oth rOne (by decide) (by decide),
                      hr3_oth rOne (by decide) (by decide),
                      hr2_oth rOne (by decide) (by decide) (by decide),
                      hr1_oth rOne (by decide) (by decide) (by decide)]; exact hSim.hOne
                  have hr4_zero : reg4 rZero = 0 := by
                    rw [hr4_oth rZero (by decide) (by decide),
                      hr3_oth rZero (by decide) (by decide),
                      hr2_oth rZero (by decide) (by decide) (by decide),
                      hr1_oth rZero (by decide) (by decide) (by decide)]; exact hSim.hZero
                  set reg5 := Function.update reg4 rHP (oldHP + 1)
                  set reg6 := Function.update reg5 rT2 0
                  have hloop := allocLoop_sound (maxTape := maxTape) (init := init) hcLoop hmaxW
                    (lt_of_lt_of_le hlen_W hWW') len (hp := oldHP + 1)
                    (reg := reg6) (mem := mem2) (tape := ns.tape)
                    (B := S * k + 16 * st.outStream.length + 4 + 9)
                    (Post := FinalTapeOK inS initTape stf)
                    (by simp [reg6, reg5, hr4_one])
                    (by simp [reg6, reg5, hr4_oth rT0 (by decide) (by decide), hr3_t0])
                    (by simp [reg6, reg5, hr4_oth rT1 (by decide) (by decide),
                          hr3_oth rT1 (by decide) (by decide), hr2_t1'])
                    (by simp [reg6]) (by simp [reg6, reg5]) (by omega)
                    (fun reg7 mem3 hr7_hp hr7_oth hfill hoth => by
                      have hr7_state : ∀ r : NReg, r ≠ rHP → r ≠ rT0 → r ≠ rT1 →
                          r ≠ rT2 → r ≠ rT4 → r ≠ rT5 → reg7 r = ns.reg r := by
                        intro r hhp h0 h1 h2 h4 h5
                        rw [hr7_oth r hhp h2 h4 h5]
                        simp only [reg6, reg5, Function.update_of_ne h2,
                          Function.update_of_ne hhp]
                        rw [hr4_oth r h4 h5, hr3_oth r h4 h5, hr2_oth r h1 h4 h5,
                          hr1_oth r h0 h4 h5]
                      have hr7_fp : reg7 rFP = ns.reg rFP :=
                        hr7_state rFP (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide)
                      have hr7_blk : reg7 rNextBlk = oldBlk := by
                        rw [hr7_state rNextBlk (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide)]; exact hSim.hNextBlk
                      exact emitStoreLocal_sound (by decide : rNextBlk ≠ rT4)
                        (by decide : rNextBlk ≠ rT5) hcStDst
                        (reg := reg7) (mem := mem3) (tape := ns.tape)
                        (B := S * k + 16 * st.outStream.length + 4 + 1)
                        (Post := FinalTapeOK inS initTape stf)
                        (by rw [hr7_fp]; exact sim_mem_fp_bound hSim hMF hwf.1) hmaxW
                        (fun reg8 hr8_oth => by
                          set mem4 := Function.update mem3 (6 * (ns.reg rFP + dst)) oldBlk
                          have hmem4_eq : Function.update mem3 (6 * (reg7 rFP + dst))
                              (reg7 rNextBlk) = mem4 := by rw [hr7_fp, hr7_blk]
                          rw [hmem4_eq]
                          set reg9 := Function.update reg8 rNextBlk (oldBlk + 1)
                          have hr8_blk : reg8 rNextBlk = oldBlk := by
                            rw [hr8_oth rNextBlk (by decide) (by decide), hr7_blk]
                          have hr8_one : reg8 rOne = 1 := by
                            rw [hr8_oth rOne (by decide) (by decide),
                              hr7_state rOne (by decide) (by decide) (by decide) (by decide)
                                (by decide) (by decide)]; exact hSim.hOne
                          have hpc' : ns.pc + 51 + 1 = blockPC bp (st.pc + 1) := by
                            rw [hSim.hpc, blockPC_succ bp hlt, hins]
                            simp [lowerInstrLen]
                          have hLocal := sim_update_top_local (reg' := ns.reg) hSim hf hfr_sz
                            hwf.1 hheapW (fun _ _ _ _ _ _ _ => rfl) hpc'
                          have hnewDir : mem4 (6 * oldBlk + 1) = oldHP := by
                            simp only [mem4]
                            rw [Function.update_of_ne (by omega),
                              hoth _ (fun i _ => by omega)]
                            simp only [mem2, Function.update_of_ne (by omega :
                              6 * oldBlk + 1 ≠ 6 * oldHP + 2), mem1, Function.update_self]
                          have hnewHeader : mem4 (6 * oldHP + 2) = len := by
                            simp only [mem4]
                            rw [Function.update_of_ne (by omega),
                              hoth _ (fun i _ => by omega)]
                            simp [mem2]
                          have hnewFill : ∀ i < len,
                              mem4 (6 * (oldHP + 1 + i) + 2) = init := by
                            intro i hi
                            simp only [mem4]
                            rw [Function.update_of_ne (by omega)]
                            exact hfill i hi
                          have hkeepMem : ∀ a, a ≠ 6 * oldBlk + 1 →
                              (∀ i ≤ len, a ≠ 6 * (oldHP + i) + 2) →
                              mem4 a =
                                Function.update ns.mem (6 * (ns.reg rFP + dst)) oldBlk a := by
                            intro a hdir hdata
                            by_cases hdst : a = 6 * (ns.reg rFP + dst)
                            · simp [mem4, hdst]
                            · simp only [mem4, Function.update_of_ne hdst]
                              rw [hoth a (fun i _ => by
                                have hi := hdata (1 + i) (by omega)
                                rwa [Nat.add_assoc])]
                              have hhead : a ≠ 6 * oldHP + 2 := by simpa using hdata 0 (by omega)
                              simp only [mem2, Function.update_of_ne hhead,
                                mem1, Function.update_of_ne hdir]
                          have hSim' := sim_append_heap (len := len) (init := init) (reg := reg9)
                            (mem := mem4) hLocal (Nat.le_add_right k len)
                            (fun r hb hh h0 h1 h2 _ h4 h5 => by
                              simp only [reg9, Function.update_of_ne hb]
                              rw [hr8_oth r h4 h5]
                              exact hr7_state r hh h0 h1 h2 h4 h5)
                            (by simp [reg9, oldBlk, heap_setLocal])
                            (by simpa [reg9, hr8_oth rHP (by decide) (by decide), oldHP,
                              heap_setLocal] using hr7_hp)
                            (by simpa [oldBlk, oldHP, heap_setLocal] using hnewDir)
                            (by simpa [oldHP, heap_setLocal] using hnewHeader)
                            (by simpa [oldHP, heap_setLocal] using hnewFill)
                            (by simpa [oldBlk, oldHP, heap_setLocal] using hkeepMem)
                            (by simpa [oldHP, heap_setLocal] using hHP_budget)
                          obtain ⟨nf, kn, hrun, hkn, hok⟩ := ih
                            (by simpa [heap_setLocal] using hSim')
                          simp only [outStream_setLocal] at hkn
                          refine ⟨nf, kn + 1, ?_, by omega, hok⟩
                          have hpc51 : ns.pc + 43 + 8 = ns.pc + 51 := by omega
                          rw [hpc51]
                          exact nstep_bin hcIncBlk (v := oldBlk + 1)
                            (by simp [NatBinOp.eval, hr8_blk, hr8_one]; omega) hrun))
                  rcases hloop with ⟨nf, kn, hrun, hkn, hok⟩
                  refine ⟨nf, kn + 2, ?_, by omega, hok⟩
                  have hpc30 : ns.pc + 23 + 7 = ns.pc + 30 := by omega
                  rw [hpc30]
                  refine nstep_bin hcIncHP (v := oldHP + 1)
                    (by simp [NatBinOp.eval, hr4_hp, hr4_one]; omega) ?_
                  refine nstep_copy (reg := reg5) hcZeroI ?_
                  have hr5_zero : reg5 rZero = 0 := by simp [reg5, hr4_zero]
                  rw [hr5_zero]
                  exact hrun))))
  rcases hstep with ⟨nf, kn, hrun, hkn, hok⟩
  refine ⟨nf, kn, hrun, ?_, hok⟩
  have h1 : S * (k + len + 1) = S * k + S * len + S := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  have h2 : 11 * len ≤ S * len := Nat.mul_le_mul_right len (by omega)
  omega

theorem sim_load (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    {dst blkS idxS : ℕ} {a : Array ℕ}
    {st stf : BlockState} {k : ℕ}
    (hget : bp.code[st.pc]? = some (.load dst blkS idxS))
    (hheap : st.heap[st.getLocal blkS]? = some a)
    (haidx : st.getLocal idxS < a.size)
    (hvalW : a[st.getLocal idxS] < W)
    (ih : Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      { (st.setLocal dst a[st.getLocal idxS]) with pc := st.pc + 1 } stf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM st stf (k + 1) := by
  obtain ⟨hF, hwfF, hwfT, hW1, hWW', hmaxW, htapeW, hConst,
    hMF, hMH, hMO, hMM, hMR, hTapeBound, hInitTape⟩ := lim
  unfold Simulates at *
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .load dst blkS idxS := (List.getElem?_eq_some_iff.mp hget).2
  have hwf : dst < bp.initFrame ∧ blkS < bp.initFrame ∧ idxS < bp.initFrame := by
    have h := hwfF bp.code[st.pc] (List.getElem_mem hlt); rw [hins] at h; exact h
  obtain ⟨fr, rs, rest, hf, hfr_sz, hfr_lt, hfr_mem, hfr_get⟩ := sim_top_frame hSim
  set b := st.getLocal blkS
  set idx := st.getLocal idxS
  have hb_lt : b < st.heap.length := (List.getElem?_eq_some_iff.mp hheap).1
  have ha_eq : st.heap[b] = a := (List.getElem?_eq_some_iff.mp hheap).2
  set off := heapWords (st.heap.take b)
  have hboundB : off + a.size + 1 ≤ heapWords st.heap := by
    simpa [off, ha_eq] using heapWords_take_succ_le st.heap hb_lt
  have hH_le : heapWords st.heap ≤ mH := by have := hSim.hBudgetHeap; omega
  have hb_eq : ns.mem (6 * (ns.reg rFP + blkS)) = b := by
    rw [show b = fr.getD blkS 0 from hfr_get blkS hwf.2.1]; simpa using hfr_mem blkS hwf.2.1
  have hidx_eq : ns.mem (6 * (ns.reg rFP + idxS)) = idx := by
    rw [show idx = fr.getD idxS 0 from hfr_get idxS hwf.2.2]
    simpa using hfr_mem idxS hwf.2.2
  have hb_W : b < W := by rw [show b = fr.getD blkS 0 from hfr_get blkS hwf.2.1]
                          exact hfr_lt blkS hwf.2.1
  have hidx_W : idx < W := by rw [show idx = fr.getD idxS 0 from hfr_get idxS hwf.2.2]
                              exact hfr_lt idxS hwf.2.2
  have hc := compileNat_codeAt_instr bp hlt
  rw [hins] at hc
  have hc0 := hc.append_left
  have hc1 := hc0.append_left
  have hc2 := hc1.append_left
  have hc3 := hc2.append_left
  have hc4 := hc3.append_left
  have hcBlk : NatCodeAt (compileNat bp) ns.pc (emitLoadLocal rT0 blkS) := by
    rw [hSim.hpc]; exact hc4
  have hcIdx : NatCodeAt (compileNat bp) (ns.pc + 8) (emitLoadLocal rT1 idxS) := by
    rw [hSim.hpc]; simpa [emitLoadLocal_length] using hc3.append_right
  have hcDir : NatCodeAt (compileNat bp) (ns.pc + 16) (emitLoadLane rT2 rT0 1) := by
    rw [hSim.hpc]; simpa [emitLoadLocal_length, Nat.add_assoc] using hc2.append_right
  have hcAdd1 : (compileNat bp)[ns.pc + 23]? = some (.bin .add rT2 rT2 rOne) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length, emitLoadLane_length, Nat.add_assoc] using hc1.append_right.head
  have hcAdd2 : (compileNat bp)[ns.pc + 24]? = some (.bin .add rT2 rT2 rT1) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length, emitLoadLane_length, Nat.add_assoc] using
      hc1.append_right.tail.head
  have hcElem : NatCodeAt (compileNat bp) (ns.pc + 25) (emitLoadLane rT3 rT2 2) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length, emitLoadLane_length, Nat.add_assoc] using hc0.append_right
  have hcSt : NatCodeAt (compileNat bp) (ns.pc + 32) (emitStoreLocal rT3 dst) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length, emitLoadLane_length, Nat.add_assoc] using hc.append_right
  have hstep := emitLoadLocal_sound (maxTape := maxTape)
    (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5) hcBlk
    (reg := ns.reg) (mem := ns.mem) (tape := ns.tape)
    (B := S * k + 16 * st.outStream.length + 4 + 32)
    (Post := FinalTapeOK inS initTape stf)
    (sim_mem_fp_bound hSim hMF hwf.2.1) hmaxW
    (by rw [hb_eq]; exact lt_of_lt_of_le hb_W hWW')
    (fun reg1 hr1_t0 hr1_oth => by
      have hr1_fp : reg1 rFP = ns.reg rFP := hr1_oth rFP (by decide) (by decide) (by decide)
      exact emitLoadLocal_sound (by decide : rT1 ≠ rT4) (by decide : rT1 ≠ rT5) hcIdx
        (reg := reg1) (mem := ns.mem) (tape := ns.tape)
        (B := S * k + 16 * st.outStream.length + 4 + 24)
        (Post := FinalTapeOK inS initTape stf)
        (by rw [hr1_fp]; exact sim_mem_fp_bound hSim hMF hwf.2.2) hmaxW
        (by rw [hr1_fp, hidx_eq]; exact lt_of_lt_of_le hidx_W hWW')
        (fun reg2 hr2_t1 hr2_oth => by
          have hr2_t0 : reg2 rT0 = b := by
            rw [hr2_oth rT0 (by decide) (by decide) (by decide), hr1_t0, hb_eq]
          have hr2_t1' : reg2 rT1 = idx := by rw [hr2_t1, hr1_fp, hidx_eq]
          have hdir_eq : ns.mem (6 * b + 1) = off := hSim.hLane1 b hb_lt
          have hpc16 : ns.pc + 8 + 8 = ns.pc + 16 := by omega
          rw [hpc16]
          exact emitLoadLane_sound (by decide : rT2 ≠ rT4) (by decide : rT2 ≠ rT5) hcDir
            (reg := reg2) (mem := ns.mem) (tape := ns.tape)
            (B := S * k + 16 * st.outStream.length + 4 + 17)
            (Post := FinalTapeOK inS initTape stf)
            (by rw [hr2_t0]; have := heapWords_ge_length st.heap; omega) hmaxW
            (by rw [hr2_t0, hdir_eq]; omega)
            (fun reg3 hr3_t2 hr3_oth => by
              have hr3_t2' : reg3 rT2 = off := by rw [hr3_t2, hr2_t0, hdir_eq]
              have hr3_one : reg3 rOne = 1 := by
                rw [hr3_oth rOne (by decide) (by decide) (by decide),
                  hr2_oth rOne (by decide) (by decide) (by decide),
                  hr1_oth rOne (by decide) (by decide) (by decide)]; exact hSim.hOne
              have hr3_t1 : reg3 rT1 = idx := by
                rw [hr3_oth rT1 (by decide) (by decide) (by decide), hr2_t1']
              set reg4 := Function.update reg3 rT2 (off + 1)
              set reg5 := Function.update reg4 rT2 (off + 1 + idx)
              have helem_eq : ns.mem (6 * (off + 1 + idx) + 2) = a[idx] := by
                have h := (hSim.hLane2 b hb_lt).2 idx (by rw [ha_eq]; exact haidx)
                simpa [off, ha_eq] using h
              have hstep2 := emitLoadLane_sound (maxTape := maxTape)
                (by decide : rT3 ≠ rT4) (by decide : rT3 ≠ rT5) hcElem
                (reg := reg5) (mem := ns.mem) (tape := ns.tape)
                (B := S * k + 16 * st.outStream.length + 4 + 8)
                (Post := FinalTapeOK inS initTape stf)
                (by simp [reg5]; omega) hmaxW
                (by
                  simpa only [reg5, Function.update_self, helem_eq] using
                    lt_of_lt_of_le hvalW hWW')
                (fun reg6 hr6_t3 hr6_oth => by
                  have hr6_t3' : reg6 rT3 = a[idx] := by
                    simpa only [reg5, Function.update_self, helem_eq] using hr6_t3
                  have hr6_fp : reg6 rFP = ns.reg rFP := by
                    rw [hr6_oth rFP (by decide) (by decide) (by decide)]
                    simp only [reg5, reg4, Function.update_of_ne (by decide : rFP ≠ rT2)]
                    rw [hr3_oth rFP (by decide) (by decide) (by decide),
                      hr2_oth rFP (by decide) (by decide) (by decide), hr1_fp]
                  have hpc32 : ns.pc + 25 + 7 = ns.pc + 32 := by omega
                  rw [hpc32]
                  exact emitStoreLocal_sound (by decide : rT3 ≠ rT4) (by decide : rT3 ≠ rT5)
                    hcSt (reg := reg6) (mem := ns.mem) (tape := ns.tape)
                    (B := S * k + 16 * st.outStream.length + 4)
                    (Post := FinalTapeOK inS initTape stf)
                    (by rw [hr6_fp]; exact sim_mem_fp_bound hSim hMF hwf.1) hmaxW
                    (fun reg7 hr7_oth => by
                      have hSim' := sim_update_top_local (reg' := reg7) hSim hf hfr_sz hwf.1 hvalW
                        (fun r h0 h1 h2 h3 h4 h5 => by
                          rw [hr7_oth r h4 h5, hr6_oth r h3 h4 h5]
                          simp only [reg5, reg4, Function.update_of_ne h2]
                          rw [hr3_oth r h2 h4 h5, hr2_oth r h1 h4 h5, hr1_oth r h0 h4 h5])
                        (pc' := ns.pc + 32 + 8)
                        (by rw [hSim.hpc, blockPC_succ bp hlt, hins]
                            simp [lowerInstrLen])
                      obtain ⟨nf, kn, hrun, hkn, hok⟩ := ih hSim'
                      have hmem_eq : Function.update ns.mem (6 * (reg6 rFP + dst)) (reg6 rT3) =
                          Function.update ns.mem (6 * (ns.reg rFP + dst)) a[idx] := by
                        rw [hr6_fp, hr6_t3']
                      rw [hmem_eq]
                      exact ⟨nf, kn, hrun, by simpa using hkn, hok⟩))
              rcases hstep2 with ⟨nf, kn, hrun, hkn, hok⟩
              refine ⟨nf, kn + 2, ?_, by omega, hok⟩
              have hpc23 : ns.pc + 16 + 7 = ns.pc + 23 := by omega
              rw [hpc23]
              refine nstep_bin hcAdd1 (v := off + 1)
                (by simp [NatBinOp.eval, hr3_t2', hr3_one]; omega) ?_
              refine nstep_bin hcAdd2 (reg := reg4) (v := off + 1 + idx)
                (by simp [NatBinOp.eval, reg4, hr3_t1]; omega) ?_
              exact hrun)))
  rcases hstep with ⟨nf, kn, hrun, hkn, hok⟩
  refine ⟨nf, kn, hrun, ?_, hok⟩
  have hmul : S * (k + 1) = S * k + S := Nat.mul_succ S k
  omega

theorem sim_store (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    {blkS idxS valS : ℕ} {a : Array ℕ}
    {st stf : BlockState} {k : ℕ}
    (hget : bp.code[st.pc]? = some (.store blkS idxS valS))
    (hheap : st.heap[st.getLocal blkS]? = some a)
    (haidx : st.getLocal idxS < a.size)
    (ih : Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      { st with
          pc := st.pc + 1
          heap := st.heap.set (st.getLocal blkS) (a.set (st.getLocal idxS) (st.getLocal valS)) }
        stf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM st stf (k + 1) := by
  obtain ⟨hF, hwfF, hwfT, hW1, hWW', hmaxW, htapeW, hConst,
    hMF, hMH, hMO, hMM, hMR, hTapeBound, hInitTape⟩ := lim
  unfold Simulates at *
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .store blkS idxS valS := (List.getElem?_eq_some_iff.mp hget).2
  have hwf : blkS < bp.initFrame ∧ idxS < bp.initFrame ∧ valS < bp.initFrame := by
    have h := hwfF bp.code[st.pc] (List.getElem_mem hlt); rw [hins] at h; exact h
  obtain ⟨fr, rs, rest, hf, hfr_sz, hfr_lt, hfr_mem, hfr_get⟩ := sim_top_frame hSim
  set b := st.getLocal blkS
  set idx := st.getLocal idxS
  set v := st.getLocal valS
  have hb_lt : b < st.heap.length := (List.getElem?_eq_some_iff.mp hheap).1
  have ha_eq : st.heap[b] = a := (List.getElem?_eq_some_iff.mp hheap).2
  set off := heapWords (st.heap.take b)
  have hboundB : off + a.size + 1 ≤ heapWords st.heap := by
    simpa [off, ha_eq] using heapWords_take_succ_le st.heap hb_lt
  have hH_le : heapWords st.heap ≤ mH := by have := hSim.hBudgetHeap; omega
  have hb_eq : ns.mem (6 * (ns.reg rFP + blkS)) = b := by
    rw [show b = fr.getD blkS 0 from hfr_get blkS hwf.1]; simpa using hfr_mem blkS hwf.1
  have hidx_eq : ns.mem (6 * (ns.reg rFP + idxS)) = idx := by
    rw [show idx = fr.getD idxS 0 from hfr_get idxS hwf.2.1]
    simpa using hfr_mem idxS hwf.2.1
  have hv_eq : ns.mem (6 * (ns.reg rFP + valS)) = v := by
    rw [show v = fr.getD valS 0 from hfr_get valS hwf.2.2]
    simpa using hfr_mem valS hwf.2.2
  have hb_W : b < W := by rw [show b = fr.getD blkS 0 from hfr_get blkS hwf.1]
                          exact hfr_lt blkS hwf.1
  have hidx_W : idx < W := by rw [show idx = fr.getD idxS 0 from hfr_get idxS hwf.2.1]
                              exact hfr_lt idxS hwf.2.1
  have hv_W : v < W := by rw [show v = fr.getD valS 0 from hfr_get valS hwf.2.2]
                          exact hfr_lt valS hwf.2.2
  have hc := compileNat_codeAt_instr bp hlt
  rw [hins] at hc
  have hc0 := hc.append_left
  have hc1 := hc0.append_left
  have hc2 := hc1.append_left
  have hc3 := hc2.append_left
  have hc4 := hc3.append_left
  have hcBlk : NatCodeAt (compileNat bp) ns.pc (emitLoadLocal rT0 blkS) := by
    rw [hSim.hpc]; exact hc4
  have hcIdx : NatCodeAt (compileNat bp) (ns.pc + 8) (emitLoadLocal rT1 idxS) := by
    rw [hSim.hpc]; simpa [emitLoadLocal_length] using hc3.append_right
  have hcVal : NatCodeAt (compileNat bp) (ns.pc + 16) (emitLoadLocal rT2 valS) := by
    rw [hSim.hpc]; simpa [emitLoadLocal_length, Nat.add_assoc] using hc2.append_right
  have hcDir : NatCodeAt (compileNat bp) (ns.pc + 24) (emitLoadLane rT3 rT0 1) := by
    rw [hSim.hpc]; simpa [emitLoadLocal_length, Nat.add_assoc] using hc1.append_right
  have hcAdd1 : (compileNat bp)[ns.pc + 31]? = some (.bin .add rT3 rT3 rOne) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length, emitLoadLane_length, Nat.add_assoc] using hc0.append_right.head
  have hcAdd2 : (compileNat bp)[ns.pc + 32]? = some (.bin .add rT3 rT3 rT1) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length, emitLoadLane_length, Nat.add_assoc] using
      hc0.append_right.tail.head
  have hcSt : NatCodeAt (compileNat bp) (ns.pc + 33) (emitStoreLane rT3 rT2 2) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length, emitLoadLane_length, Nat.add_assoc] using hc.append_right
  have hstep := emitLoadLocal_sound (maxTape := maxTape)
    (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5) hcBlk
    (reg := ns.reg) (mem := ns.mem) (tape := ns.tape)
    (B := S * k + 16 * st.outStream.length + 4 + 32)
    (Post := FinalTapeOK inS initTape stf)
    (sim_mem_fp_bound hSim hMF hwf.1) hmaxW
    (by rw [hb_eq]; exact lt_of_lt_of_le hb_W hWW')
    (fun reg1 hr1_t0 hr1_oth => by
      have hr1_fp : reg1 rFP = ns.reg rFP := hr1_oth rFP (by decide) (by decide) (by decide)
      exact emitLoadLocal_sound (by decide : rT1 ≠ rT4) (by decide : rT1 ≠ rT5) hcIdx
        (reg := reg1) (mem := ns.mem) (tape := ns.tape)
        (B := S * k + 16 * st.outStream.length + 4 + 24)
        (Post := FinalTapeOK inS initTape stf)
        (by rw [hr1_fp]; exact sim_mem_fp_bound hSim hMF hwf.2.1) hmaxW
        (by rw [hr1_fp, hidx_eq]; exact lt_of_lt_of_le hidx_W hWW')
        (fun reg2 hr2_t1 hr2_oth => by
          have hr2_fp : reg2 rFP = ns.reg rFP := by
            rw [hr2_oth rFP (by decide) (by decide) (by decide), hr1_fp]
          have hpc16 : ns.pc + 8 + 8 = ns.pc + 16 := by omega
          rw [hpc16]
          exact emitLoadLocal_sound (by decide : rT2 ≠ rT4) (by decide : rT2 ≠ rT5) hcVal
            (reg := reg2) (mem := ns.mem) (tape := ns.tape)
            (B := S * k + 16 * st.outStream.length + 4 + 16)
            (Post := FinalTapeOK inS initTape stf)
            (by rw [hr2_fp]; exact sim_mem_fp_bound hSim hMF hwf.2.2) hmaxW
            (by rw [hr2_fp, hv_eq]; exact lt_of_lt_of_le hv_W hWW')
            (fun reg3 hr3_t2 hr3_oth => by
              have hr3_t0 : reg3 rT0 = b := by
                rw [hr3_oth rT0 (by decide) (by decide) (by decide),
                  hr2_oth rT0 (by decide) (by decide) (by decide), hr1_t0, hb_eq]
              have hr3_t1 : reg3 rT1 = idx := by
                rw [hr3_oth rT1 (by decide) (by decide) (by decide), hr2_t1, hr1_fp, hidx_eq]
              have hr3_t2' : reg3 rT2 = v := by rw [hr3_t2, hr2_fp, hv_eq]
              have hdir_eq : ns.mem (6 * b + 1) = off := hSim.hLane1 b hb_lt
              have hpc24 : ns.pc + 16 + 8 = ns.pc + 24 := by omega
              rw [hpc24]
              exact emitLoadLane_sound (by decide : rT3 ≠ rT4) (by decide : rT3 ≠ rT5) hcDir
                (reg := reg3) (mem := ns.mem) (tape := ns.tape)
                (B := S * k + 16 * st.outStream.length + 4 + 9)
                (Post := FinalTapeOK inS initTape stf)
                (by rw [hr3_t0]; have := heapWords_ge_length st.heap; omega) hmaxW
                (by rw [hr3_t0, hdir_eq]; omega)
                (fun reg4 hr4_t3 hr4_oth => by
                  have hr4_t3' : reg4 rT3 = off := by rw [hr4_t3, hr3_t0, hdir_eq]
                  have hr4_one : reg4 rOne = 1 := by
                    rw [hr4_oth rOne (by decide) (by decide) (by decide),
                      hr3_oth rOne (by decide) (by decide) (by decide),
                      hr2_oth rOne (by decide) (by decide) (by decide),
                      hr1_oth rOne (by decide) (by decide) (by decide)]; exact hSim.hOne
                  have hr4_t1 : reg4 rT1 = idx := by
                    rw [hr4_oth rT1 (by decide) (by decide) (by decide), hr3_t1]
                  have hr4_t2 : reg4 rT2 = v := by
                    rw [hr4_oth rT2 (by decide) (by decide) (by decide), hr3_t2']
                  set reg5 := Function.update reg4 rT3 (off + 1)
                  set reg6 := Function.update reg5 rT3 (off + 1 + idx)
                  have hstep2 := emitStoreLane_sound (maxTape := maxTape) (by decide : rT2 ≠ rT4)
                    (by decide : rT2 ≠ rT5) hcSt (reg := reg6) (mem := ns.mem) (tape := ns.tape)
                    (B := S * k + 16 * st.outStream.length + 4)
                    (Post := FinalTapeOK inS initTape stf)
                    (by simp [reg6]; omega) hmaxW
                    (fun reg7 hr7_oth => by
                      have hr7_state : ∀ r : NReg, r ≠ rT0 → r ≠ rT1 →
                          r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → r ≠ rT5 →
                          reg7 r = ns.reg r := by
                        intro r h0 h1 h2 h3 h4 h5
                        rw [hr7_oth r h4 h5]
                        simp only [reg6, reg5, Function.update_of_ne h3]
                        rw [hr4_oth r h3 h4 h5, hr3_oth r h2 h4 h5, hr2_oth r h1 h4 h5,
                          hr1_oth r h0 h4 h5]
                      have hpc' : ns.pc + 33 + 7 = blockPC bp (st.pc + 1) := by
                        rw [hSim.hpc, blockPC_succ bp hlt, hins]
                        simp [lowerInstrLen]
                      have hLocal := sim_change_pc (target := st.pc + 1) (reg' := ns.reg) hSim
                        (fun _ _ _ _ _ _ _ => rfl)
                      have hSim' := sim_store_heap (v := v) hLocal hb_lt ha_eq haidx hr7_state
                      have hmem_eq : Function.update ns.mem (6 * reg6 rT3 + 2) (reg6 rT2) =
                          Function.update ns.mem (6 * (off + 1 + idx) + 2) v := by
                        simp [reg6, reg5, hr4_t2]
                      rw [hmem_eq, hpc']
                      exact ih hSim')
                  rcases hstep2 with ⟨nf, kn, hrun, hkn, hok⟩
                  refine ⟨nf, kn + 2, ?_, by omega, hok⟩
                  have hpc31 : ns.pc + 24 + 7 = ns.pc + 31 := by omega
                  rw [hpc31]
                  refine nstep_bin hcAdd1 (v := off + 1)
                    (by simp [NatBinOp.eval, hr4_t3', hr4_one]; omega) ?_
                  refine nstep_bin hcAdd2 (reg := reg5) (v := off + 1 + idx)
                    (by simp [NatBinOp.eval, reg5, hr4_t1]; omega) ?_
                  exact hrun))))
  rcases hstep with ⟨nf, kn, hrun, hkn, hok⟩
  refine ⟨nf, kn, hrun, ?_, hok⟩
  have hmul : S * (k + 1) = S * k + S := Nat.mul_succ S k
  omega

theorem sim_lenOf (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    {dst blkS : ℕ} {a : Array ℕ}
    {st stf : BlockState} {k : ℕ}
    (hget : bp.code[st.pc]? = some (.lenOf dst blkS))
    (hheap : st.heap[st.getLocal blkS]? = some a)
    (hszW : a.size < W)
    (ih : Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      { (st.setLocal dst a.size) with pc := st.pc + 1 } stf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM st stf (k + 1) := by
  obtain ⟨hF, hwfF, hwfT, hW1, hWW', hmaxW, htapeW, hConst,
    hMF, hMH, hMO, hMM, hMR, hTapeBound, hInitTape⟩ := lim
  unfold Simulates at *
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .lenOf dst blkS := (List.getElem?_eq_some_iff.mp hget).2
  have hwf : dst < bp.initFrame ∧ blkS < bp.initFrame := by
    have h := hwfF bp.code[st.pc] (List.getElem_mem hlt); rw [hins] at h; exact h
  obtain ⟨fr, rs, rest, hf, hfr_sz, hfr_lt, hfr_mem, hfr_get⟩ := sim_top_frame hSim
  set b := st.getLocal blkS
  have hb_lt : b < st.heap.length := (List.getElem?_eq_some_iff.mp hheap).1
  have ha_eq : st.heap[b] = a := (List.getElem?_eq_some_iff.mp hheap).2
  set off := heapWords (st.heap.take b)
  have hboundB : off + a.size + 1 ≤ heapWords st.heap := by
    simpa [off, ha_eq] using heapWords_take_succ_le st.heap hb_lt
  have hH_le : heapWords st.heap ≤ mH := by have := hSim.hBudgetHeap; omega
  have hb_eq : ns.mem (6 * (ns.reg rFP + blkS)) = b := by
    rw [show b = fr.getD blkS 0 from hfr_get blkS hwf.2]; simpa using hfr_mem blkS hwf.2
  have hb_W : b < W := by rw [show b = fr.getD blkS 0 from hfr_get blkS hwf.2]
                          exact hfr_lt blkS hwf.2
  have hc := compileNat_codeAt_instr bp hlt
  rw [hins] at hc
  have hc0 := hc.append_left
  have hc1 := hc0.append_left
  have hcBlk : NatCodeAt (compileNat bp) ns.pc (emitLoadLocal rT0 blkS) := by
    rw [hSim.hpc]; exact hc1.append_left
  have hcDir : NatCodeAt (compileNat bp) (ns.pc + 8) (emitLoadLane rT1 rT0 1) := by
    rw [hSim.hpc]; simpa [emitLoadLocal_length] using hc1.append_right
  have hcHdr : NatCodeAt (compileNat bp) (ns.pc + 15) (emitLoadLane rT2 rT1 2) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length, emitLoadLane_length, Nat.add_assoc] using hc0.append_right
  have hcSt : NatCodeAt (compileNat bp) (ns.pc + 22) (emitStoreLocal rT2 dst) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length, emitLoadLane_length, Nat.add_assoc] using hc.append_right
  have hstep := emitLoadLocal_sound (maxTape := maxTape)
    (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5) hcBlk
    (reg := ns.reg) (mem := ns.mem) (tape := ns.tape)
    (B := S * k + 16 * st.outStream.length + 4 + 22)
    (Post := FinalTapeOK inS initTape stf)
    (sim_mem_fp_bound hSim hMF hwf.2) hmaxW
    (by rw [hb_eq]; exact lt_of_lt_of_le hb_W hWW')
    (fun reg1 hr1_t0 hr1_oth => by
      have hr1_t0' : reg1 rT0 = b := by rw [hr1_t0, hb_eq]
      have hdir_eq : ns.mem (6 * b + 1) = off := hSim.hLane1 b hb_lt
      exact emitLoadLane_sound (by decide : rT1 ≠ rT4) (by decide : rT1 ≠ rT5) hcDir
        (reg := reg1) (mem := ns.mem) (tape := ns.tape)
        (B := S * k + 16 * st.outStream.length + 4 + 15)
        (Post := FinalTapeOK inS initTape stf)
        (by rw [hr1_t0']; have := heapWords_ge_length st.heap; omega) hmaxW
        (by rw [hr1_t0', hdir_eq]; omega)
        (fun reg2 hr2_t1 hr2_oth => by
          have hr2_t1' : reg2 rT1 = off := by rw [hr2_t1, hr1_t0', hdir_eq]
          have hhdr_eq : ns.mem (6 * off + 2) = a.size := by
            simpa [off, ha_eq] using (hSim.hLane2 b hb_lt).1
          have hpc15 : ns.pc + 8 + 7 = ns.pc + 15 := by omega
          rw [hpc15]
          exact emitLoadLane_sound (by decide : rT2 ≠ rT4) (by decide : rT2 ≠ rT5) hcHdr
            (reg := reg2) (mem := ns.mem) (tape := ns.tape)
            (B := S * k + 16 * st.outStream.length + 4 + 8)
            (Post := FinalTapeOK inS initTape stf)
            (by rw [hr2_t1']; omega) hmaxW
            (by rw [hr2_t1', hhdr_eq]; exact lt_of_lt_of_le hszW hWW')
            (fun reg3 hr3_t2 hr3_oth => by
              have hr3_t2' : reg3 rT2 = a.size := by rw [hr3_t2, hr2_t1', hhdr_eq]
              have hr3_fp : reg3 rFP = ns.reg rFP := by
                rw [hr3_oth rFP (by decide) (by decide) (by decide),
                  hr2_oth rFP (by decide) (by decide) (by decide),
                  hr1_oth rFP (by decide) (by decide) (by decide)]
              have hpc22 : ns.pc + 15 + 7 = ns.pc + 22 := by omega
              rw [hpc22]
              exact emitStoreLocal_sound (by decide : rT2 ≠ rT4) (by decide : rT2 ≠ rT5) hcSt
                (reg := reg3) (mem := ns.mem) (tape := ns.tape)
                (B := S * k + 16 * st.outStream.length + 4)
                (Post := FinalTapeOK inS initTape stf)
                (by rw [hr3_fp]; exact sim_mem_fp_bound hSim hMF hwf.1) hmaxW
                (fun reg4 hr4_oth => by
                  have hSim' := sim_update_top_local (reg' := reg4) hSim hf hfr_sz hwf.1 hszW
                    (fun r h0 h1 h2 _ h4 h5 => by
                      rw [hr4_oth r h4 h5, hr3_oth r h2 h4 h5, hr2_oth r h1 h4 h5,
                        hr1_oth r h0 h4 h5])
                    (pc' := ns.pc + 22 + 8)
                    (by rw [hSim.hpc, blockPC_succ bp hlt, hins]
                        simp [lowerInstrLen])
                  obtain ⟨nf, kn, hrun, hkn, hok⟩ := ih hSim'
                  have hmem_eq : Function.update ns.mem (6 * (reg3 rFP + dst)) (reg3 rT2) =
                      Function.update ns.mem (6 * (ns.reg rFP + dst)) a.size := by
                    rw [hr3_fp, hr3_t2']
                  rw [hmem_eq]
                  exact ⟨nf, kn, hrun, by simpa using hkn, hok⟩))))
  rcases hstep with ⟨nf, kn, hrun, hkn, hok⟩
  refine ⟨nf, kn, hrun, ?_, hok⟩
  have hmul : S * (k + 1) = S * k + S := Nat.mul_succ S k
  omega

end Formalgo.Lib.IR.Arena
