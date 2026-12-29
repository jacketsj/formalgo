import Formalgo.Lib.IR.Pass2.Contract

/-!
# Local computation and control flow

LLM-generated; not checked by a human.
-/

namespace Formalgo.Lib.IR.Arena

variable {bp : BlockProg} {W W' maxMem maxTape : ℕ}
    {inS : List ℕ} {initTape : ℕ → ℕ}
    {mF mH mO mM : ℕ}

theorem sim_setConst (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    {dst val : ℕ}
    {st stf : BlockState} {k : ℕ}
    (hget : bp.code[st.pc]? = some (.setConst dst val))
    (hvalW : val < W)
    (ih : Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      { (st.setLocal dst val) with pc := st.pc + 1 } stf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM st stf (k + 1) := by
  obtain ⟨hF, hwfF, hwfT, hW1, hWW', hmaxW, htapeW, hConst,
    hMF, hMH, hMO, hMM, hMR, hTapeBound, hInitTape⟩ := lim
  unfold Simulates at *
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  have hW'_20 : 20 < W' := lt_of_le_of_lt (twenty_le_natProgMaxConst _) hConst
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .setConst dst val := (List.getElem?_eq_some_iff.mp hget).2
  have hwf : dst < bp.initFrame := by
    have h := hwfF bp.code[st.pc] (List.getElem_mem hlt); rw [hins] at h; exact h
  obtain ⟨fr, rs, rest, hf, hfr_sz, _, _, _⟩ := sim_top_frame hSim
  have hc := compileNat_codeAt_instr bp hlt
  rw [hins] at hc
  have h0 : (compileNat bp)[ns.pc]? = some (.const rT0 val) := by
    rw [hSim.hpc]; exact hc.head
  have hst : NatCodeAt (compileNat bp) (ns.pc + 1) (emitStoreLocal rT0 dst) := by
    rw [hSim.hpc]; exact hc.tail
  set reg1 := Function.update ns.reg rT0 val
  have hstep := emitStoreLocal_sound (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5) hst
    (reg := reg1) (mem := ns.mem) (tape := ns.tape)
    (B := S * k + 16 * st.outStream.length + 4) (Post := FinalTapeOK inS initTape stf)
    (by exact sim_mem_fp_bound hSim hMF hwf) hmaxW
    (fun reg2 hreg2 => by
      have hSim' := sim_update_top_local (reg' := reg2) hSim hf hfr_sz hwf hvalW
        (fun r h0 _ _ _ h4 h5 => by
          rw [hreg2 r h4 h5]; exact Function.update_of_ne h0 _ _)
        (pc' := ns.pc + 1 + 8)
        (by rw [hSim.hpc, blockPC_succ bp hlt, hins]; simp [lowerInstrLen])
      obtain ⟨nf, kn, hrun, hkn, hok⟩ := ih hSim'
      simp only [outStream_setLocal] at hkn
      have hmem_eq : Function.update ns.mem (6 * (reg1 rFP + dst)) (reg1 rT0) =
          Function.update ns.mem (6 * (ns.reg rFP + dst)) val := by
        simp [reg1]
      rw [hmem_eq]
      exact ⟨nf, kn, hrun, hkn, hok⟩)
  rcases hstep with ⟨nf, kn, hrun, hkn, hok⟩
  refine ⟨nf, kn + 1, nstep_const h0 (lt_of_lt_of_le hvalW hWW') hrun, ?_, hok⟩
  have hmul : S * (k + 1) = S * k + S := Nat.mul_succ S k
  omega

theorem sim_copy (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    {dst src : ℕ}
    {st stf : BlockState} {k : ℕ}
    (hget : bp.code[st.pc]? = some (.copy dst src))
    (ih : Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      { (st.setLocal dst (st.getLocal src)) with pc := st.pc + 1 } stf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM st stf (k + 1) := by
  obtain ⟨hF, hwfF, hwfT, hW1, hWW', hmaxW, htapeW, hConst,
    hMF, hMH, hMO, hMM, hMR, hTapeBound, hInitTape⟩ := lim
  unfold Simulates at *
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  have hW'_20 : 20 < W' := lt_of_le_of_lt (twenty_le_natProgMaxConst _) hConst
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .copy dst src := (List.getElem?_eq_some_iff.mp hget).2
  have hwf : dst < bp.initFrame ∧ src < bp.initFrame := by
    have h := hwfF bp.code[st.pc] (List.getElem_mem hlt); rw [hins] at h; exact h
  obtain ⟨fr, rs, rest, hf, hfr_sz, hfr_lt, hfr_mem, hfr_get⟩ := sim_top_frame hSim
  have hc := compileNat_codeAt_instr bp hlt
  rw [hins] at hc
  have hcLoad : NatCodeAt (compileNat bp) ns.pc (emitLoadLocal rT0 src) := by
    rw [hSim.hpc]; exact hc.append_left
  have hcStore : NatCodeAt (compileNat bp) (ns.pc + 8) (emitStoreLocal rT0 dst) := by
    rw [hSim.hpc]; simpa [emitLoadLocal_length] using hc.append_right
  have hval_eq : ns.mem (6 * (ns.reg rFP + src)) = st.getLocal src := by
    rw [hfr_get src hwf.2]; simpa using hfr_mem src hwf.2
  have hval_W : st.getLocal src < W := by
    rw [hfr_get src hwf.2]; exact hfr_lt src hwf.2
  have hstep := emitLoadLocal_sound (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5) hcLoad
    (reg := ns.reg) (mem := ns.mem) (tape := ns.tape)
    (B := S * k + 16 * st.outStream.length + 4 + 8) (Post := FinalTapeOK inS initTape stf)
    (sim_mem_fp_bound hSim hMF hwf.2) hmaxW
    (by rw [hval_eq]; exact lt_of_lt_of_le hval_W hWW')
    (fun reg1 hr1_t0 hr1_oth => by
      have hr1_fp : reg1 rFP = ns.reg rFP :=
        hr1_oth rFP (by decide) (by decide) (by decide)
      exact emitStoreLocal_sound (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5) hcStore
        (reg := reg1) (mem := ns.mem) (tape := ns.tape)
        (B := S * k + 16 * st.outStream.length + 4) (Post := FinalTapeOK inS initTape stf)
        (by rw [hr1_fp]; exact sim_mem_fp_bound hSim hMF hwf.1) hmaxW
        (fun reg2 hreg2 => by
          have hSim' := sim_update_top_local (reg' := reg2) hSim hf hfr_sz hwf.1 hval_W
            (fun r h0 _ _ _ h4 h5 => by
              rw [hreg2 r h4 h5, hr1_oth r h0 h4 h5])
            (pc' := ns.pc + 8 + 8)
            (by rw [hSim.hpc, blockPC_succ bp hlt, hins]; simp [lowerInstrLen])
          obtain ⟨nf, kn, hrun, hkn, hok⟩ := ih hSim'
          simp only [outStream_setLocal] at hkn
          have hmem_eq : Function.update ns.mem (6 * (reg1 rFP + dst)) (reg1 rT0) =
              Function.update ns.mem (6 * (ns.reg rFP + dst)) (st.getLocal src) := by
            rw [hr1_fp, hr1_t0, hval_eq]
          rw [hmem_eq]
          exact ⟨nf, kn, hrun, hkn, hok⟩))
  rcases hstep with ⟨nf, kn, hrun, hkn, hok⟩
  refine ⟨nf, kn, hrun, ?_, hok⟩
  have hmul : S * (k + 1) = S * k + S := Nat.mul_succ S k
  omega

theorem sim_bin (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    {op : BinOp} {dst l r v : ℕ}
    {st stf : BlockState} {k : ℕ}
    (hget : bp.code[st.pc]? = some (.bin op dst l r))
    (hop : evalBinOp W op (st.getLocal l) (st.getLocal r) = some v)
    (ih : Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      { (st.setLocal dst v) with pc := st.pc + 1 } stf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM st stf (k + 1) := by
  obtain ⟨hF, hwfF, hwfT, hW1, hWW', hmaxW, htapeW, hConst,
    hMF, hMH, hMO, hMM, hMR, hTapeBound, hInitTape⟩ := lim
  unfold Simulates at *
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  have hW'_20 : 20 < W' := lt_of_le_of_lt (twenty_le_natProgMaxConst _) hConst
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .bin op dst l r := (List.getElem?_eq_some_iff.mp hget).2
  have hwf : dst < bp.initFrame ∧ l < bp.initFrame ∧ r < bp.initFrame := by
    have h := hwfF bp.code[st.pc] (List.getElem_mem hlt); rw [hins] at h; exact h
  obtain ⟨fr, rs, rest, hf, hfr_sz, hfr_lt, hfr_mem, hfr_get⟩ := sim_top_frame hSim
  have hc := compileNat_codeAt_instr bp hlt
  rw [hins] at hc
  have hcL : NatCodeAt (compileNat bp) ns.pc (emitLoadLocal rT0 l) := by
    rw [hSim.hpc]; exact hc.append_left.append_left.append_left
  have hcR : NatCodeAt (compileNat bp) (ns.pc + 8) (emitLoadLocal rT1 r) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length] using hc.append_left.append_left.append_right
  have hcOp : NatCodeAt (compileNat bp) (ns.pc + 16) (emitBinOp op (ns.pc + 16)) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length, Nat.add_assoc] using hc.append_left.append_right
  have hcSt : NatCodeAt (compileNat bp) (ns.pc + 16 + binOpLen op) (emitStoreLocal rT2 dst) := by
    rw [hSim.hpc]
    simpa [emitLoadLocal_length, emitBinOp_length, ← Nat.add_assoc] using hc.append_right
  have hl_eq : ns.mem (6 * (ns.reg rFP + l)) = st.getLocal l := by
    rw [hfr_get l hwf.2.1]; simpa using hfr_mem l hwf.2.1
  have hr_eq : ns.mem (6 * (ns.reg rFP + r)) = st.getLocal r := by
    rw [hfr_get r hwf.2.2]; simpa using hfr_mem r hwf.2.2
  have hl_W : st.getLocal l < W := by rw [hfr_get l hwf.2.1]; exact hfr_lt l hwf.2.1
  have hr_W : st.getLocal r < W := by rw [hfr_get r hwf.2.2]; exact hfr_lt r hwf.2.2
  have hv_W : v < W := evalBinOp_lt hop
  have hstep := emitLoadLocal_sound (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5) hcL
    (reg := ns.reg) (mem := ns.mem) (tape := ns.tape)
    (B := S * k + 16 * st.outStream.length + 4 + 8 + 5 + 8)
    (Post := FinalTapeOK inS initTape stf)
    (sim_mem_fp_bound hSim hMF hwf.2.1) hmaxW
    (by rw [hl_eq]; exact lt_of_lt_of_le hl_W hWW')
    (fun reg1 hr1_t0 hr1_oth => by
      have hr1_fp : reg1 rFP = ns.reg rFP := hr1_oth rFP (by decide) (by decide) (by decide)
      exact emitLoadLocal_sound (by decide : rT1 ≠ rT4) (by decide : rT1 ≠ rT5) hcR
        (reg := reg1) (mem := ns.mem) (tape := ns.tape)
        (B := S * k + 16 * st.outStream.length + 4 + 8 + 5)
        (Post := FinalTapeOK inS initTape stf)
        (by rw [hr1_fp]; exact sim_mem_fp_bound hSim hMF hwf.2.2) hmaxW
        (by rw [hr1_fp, hr_eq]; exact lt_of_lt_of_le hr_W hWW')
        (fun reg2 hr2_t1 hr2_oth => by
          have hr2_t0 : reg2 rT0 = st.getLocal l := by
            rw [hr2_oth rT0 (by decide) (by decide) (by decide), hr1_t0, hl_eq]
          have hr2_t1' : reg2 rT1 = st.getLocal r := by
            rw [hr2_t1, hr1_fp, hr_eq]
          have hr2_one : reg2 rOne = 1 := by
            rw [hr2_oth rOne (by decide) (by decide) (by decide),
              hr1_oth rOne (by decide) (by decide) (by decide)]; exact hSim.hOne
          have hr2_zero : reg2 rZero = 0 := by
            rw [hr2_oth rZero (by decide) (by decide) (by decide),
              hr1_oth rZero (by decide) (by decide) (by decide)]; exact hSim.hZero
          have hr2_fp : reg2 rFP = ns.reg rFP := by
            rw [hr2_oth rFP (by decide) (by decide) (by decide), hr1_fp]
          have hpc16 : ns.pc + 8 + 8 = ns.pc + 16 := by omega
          rw [hpc16]
          exact emitBinOp_sound hWW' hr2_one hr2_zero hcOp
            (by rw [hr2_t0, hr2_t1']; exact hop)
            (B := S * k + 16 * st.outStream.length + 4 + 8)
            (Post := FinalTapeOK inS initTape stf)
            (fun reg3 hr3_t2 hr3_oth => by
              have hr3_fp : reg3 rFP = ns.reg rFP := by
                rw [hr3_oth rFP (by decide), hr2_fp]
              exact emitStoreLocal_sound (by decide : rT2 ≠ rT4) (by decide : rT2 ≠ rT5) hcSt
                (reg := reg3) (mem := ns.mem) (tape := ns.tape)
                (B := S * k + 16 * st.outStream.length + 4)
                (Post := FinalTapeOK inS initTape stf)
                (by rw [hr3_fp]; exact sim_mem_fp_bound hSim hMF hwf.1) hmaxW
                (fun reg4 hreg4 => by
                  have hSim' := sim_update_top_local (reg' := reg4) hSim hf hfr_sz hwf.1 hv_W
                    (fun r h0 h1 h2 _ h4 h5 => by
                      rw [hreg4 r h4 h5, hr3_oth r h2, hr2_oth r h1 h4 h5,
                        hr1_oth r h0 h4 h5])
                    (pc' := ns.pc + 16 + binOpLen op + 8)
                    (by rw [hSim.hpc, blockPC_succ bp hlt, hins]
                        simp [lowerInstrLen]; omega)
                  obtain ⟨nf, kn, hrun, hkn, hok⟩ := ih hSim'
                  simp only [outStream_setLocal] at hkn
                  have hmem_eq : Function.update ns.mem (6 * (reg3 rFP + dst)) (reg3 rT2) =
                      Function.update ns.mem (6 * (ns.reg rFP + dst)) v := by
                    rw [hr3_fp, hr3_t2]
                  rw [hmem_eq]
                  exact ⟨nf, kn, hrun, hkn, hok⟩))))
  rcases hstep with ⟨nf, kn, hrun, hkn, hok⟩
  refine ⟨nf, kn, hrun, ?_, hok⟩
  have hmul : S * (k + 1) = S * k + S := Nat.mul_succ S k
  omega

theorem sim_branchTrue (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    {condS t f : ℕ}
    {st stf : BlockState} {k : ℕ}
    (hget : bp.code[st.pc]? = some (.branchNZ condS t f))
    (hne : st.getLocal condS ≠ 0)
    (ih : Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      { st with pc := t } stf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM st stf (k + 1) := by
  obtain ⟨hF, hwfF, hwfT, hW1, hWW', hmaxW, htapeW, hConst,
    hMF, hMH, hMO, hMM, hMR, hTapeBound, hInitTape⟩ := lim
  unfold Simulates at *
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  have hW'_20 : 20 < W' := lt_of_le_of_lt (twenty_le_natProgMaxConst _) hConst
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .branchNZ condS t f := (List.getElem?_eq_some_iff.mp hget).2
  have hwf : condS < bp.initFrame := by
    have h := hwfF bp.code[st.pc] (List.getElem_mem hlt); rw [hins] at h; exact h
  obtain ⟨fr, rs, rest, hf, hfr_sz, hfr_lt, hfr_mem, hfr_get⟩ := sim_top_frame hSim
  have hc := compileNat_codeAt_instr bp hlt
  rw [hins] at hc
  have hcLd : NatCodeAt (compileNat bp) ns.pc (emitLoadLocal rT0 condS) := by
    rw [hSim.hpc]; exact hc.append_left
  have hbr : (compileNat bp)[ns.pc + 8]? =
      some (.branchEq rT0 rZero (blockPC bp f) (blockPC bp t)) := by
    rw [hSim.hpc]; simpa [emitLoadLocal_length] using hc.append_right.singleton
  have hc_eq : ns.mem (6 * (ns.reg rFP + condS)) = st.getLocal condS := by
    rw [hfr_get condS hwf]; simpa using hfr_mem condS hwf
  have hc_W : st.getLocal condS < W := by rw [hfr_get condS hwf]; exact hfr_lt condS hwf
  have hstep := emitLoadLocal_sound (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5) hcLd
    (reg := ns.reg) (mem := ns.mem) (tape := ns.tape)
    (B := S * k + 16 * st.outStream.length + 4 + 1)
    (Post := FinalTapeOK inS initTape stf)
    (sim_mem_fp_bound hSim hMF hwf) hmaxW
    (by rw [hc_eq]; exact lt_of_lt_of_le hc_W hWW')
    (fun reg1 hr1_t0 hr1_oth => by
      have hr1_zero : reg1 rZero = 0 := by
        rw [hr1_oth rZero (by decide) (by decide) (by decide)]; exact hSim.hZero
      have hSim' := sim_change_pc (reg' := reg1) (target := t) hSim
        (fun r h0 _ _ _ h4 h5 => hr1_oth r h0 h4 h5)
      obtain ⟨nf, kn, hrun, hkn, hok⟩ := ih hSim'
      dsimp only at hkn
      refine ⟨nf, kn + 1, ?_, by omega, hok⟩
      exact nstep_branchFalse hbr (by rw [hr1_t0, hc_eq, hr1_zero]; exact hne) hrun)
  rcases hstep with ⟨nf, kn, hrun, hkn, hok⟩
  refine ⟨nf, kn, hrun, ?_, hok⟩
  have hmul : S * (k + 1) = S * k + S := Nat.mul_succ S k
  omega

theorem sim_branchFalse (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    {condS t f : ℕ}
    {st stf : BlockState} {k : ℕ}
    (hget : bp.code[st.pc]? = some (.branchNZ condS t f))
    (heq : st.getLocal condS = 0)
    (ih : Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      { st with pc := f } stf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM st stf (k + 1) := by
  obtain ⟨hF, hwfF, hwfT, hW1, hWW', hmaxW, htapeW, hConst,
    hMF, hMH, hMO, hMM, hMR, hTapeBound, hInitTape⟩ := lim
  unfold Simulates at *
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  have hW'_20 : 20 < W' := lt_of_le_of_lt (twenty_le_natProgMaxConst _) hConst
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .branchNZ condS t f := (List.getElem?_eq_some_iff.mp hget).2
  have hwf : condS < bp.initFrame := by
    have h := hwfF bp.code[st.pc] (List.getElem_mem hlt); rw [hins] at h; exact h
  obtain ⟨fr, rs, rest, hf, hfr_sz, hfr_lt, hfr_mem, hfr_get⟩ := sim_top_frame hSim
  have hc := compileNat_codeAt_instr bp hlt
  rw [hins] at hc
  have hcLd : NatCodeAt (compileNat bp) ns.pc (emitLoadLocal rT0 condS) := by
    rw [hSim.hpc]; exact hc.append_left
  have hbr : (compileNat bp)[ns.pc + 8]? =
      some (.branchEq rT0 rZero (blockPC bp f) (blockPC bp t)) := by
    rw [hSim.hpc]; simpa [emitLoadLocal_length] using hc.append_right.singleton
  have hc_eq : ns.mem (6 * (ns.reg rFP + condS)) = st.getLocal condS := by
    rw [hfr_get condS hwf]; simpa using hfr_mem condS hwf
  have hc_W : st.getLocal condS < W := by rw [hfr_get condS hwf]; exact hfr_lt condS hwf
  have hstep := emitLoadLocal_sound (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5) hcLd
    (reg := ns.reg) (mem := ns.mem) (tape := ns.tape)
    (B := S * k + 16 * st.outStream.length + 4 + 1)
    (Post := FinalTapeOK inS initTape stf)
    (sim_mem_fp_bound hSim hMF hwf) hmaxW
    (by rw [hc_eq]; exact lt_of_lt_of_le hc_W hWW')
    (fun reg1 hr1_t0 hr1_oth => by
      have hr1_zero : reg1 rZero = 0 := by
        rw [hr1_oth rZero (by decide) (by decide) (by decide)]; exact hSim.hZero
      have hSim' := sim_change_pc (reg' := reg1) (target := f) hSim
        (fun r h0 _ _ _ h4 h5 => hr1_oth r h0 h4 h5)
      obtain ⟨nf, kn, hrun, hkn, hok⟩ := ih hSim'
      dsimp only at hkn
      refine ⟨nf, kn + 1, ?_, by omega, hok⟩
      exact nstep_branchTrue hbr (by rw [hr1_t0, hc_eq, hr1_zero, heq]) hrun)
  rcases hstep with ⟨nf, kn, hrun, hkn, hok⟩
  refine ⟨nf, kn, hrun, ?_, hok⟩
  have hmul : S * (k + 1) = S * k + S := Nat.mul_succ S k
  omega

theorem sim_jump (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    {target : ℕ}
    {st stf : BlockState} {k : ℕ}
    (hget : bp.code[st.pc]? = some (.jump target))
    (ih : Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      { st with pc := target } stf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM st stf (k + 1) := by
  obtain ⟨hF, hwfF, hwfT, hW1, hWW', hmaxW, htapeW, hConst,
    hMF, hMH, hMO, hMM, hMR, hTapeBound, hInitTape⟩ := lim
  unfold Simulates at *
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  have hW'_20 : 20 < W' := lt_of_le_of_lt (twenty_le_natProgMaxConst _) hConst
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .jump target := (List.getElem?_eq_some_iff.mp hget).2
  have hc := compileNat_codeAt_instr bp hlt
  rw [hins] at hc
  have hjmp : (compileNat bp)[ns.pc]? = some (.jump (blockPC bp target)) := by
    rw [hSim.hpc]; exact hc.singleton
  have hSim' := sim_change_pc (reg' := ns.reg) (target := target) hSim (fun _ _ _ _ _ _ _ => rfl)
  obtain ⟨nf, kn, hrun, hkn, hok⟩ := ih hSim'
  dsimp only at hkn
  refine ⟨nf, kn + 1, nstep_jump hjmp hrun, ?_, hok⟩
  have hmul : S * (k + 1) = S * k + S := Nat.mul_succ S k
  omega

end Formalgo.Lib.IR.Arena
