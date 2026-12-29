import Formalgo.Lib.IR.Pass2.Base

/-!
# Pass 2 instruction macro simulation

LLM-generated; not checked by a human.
-/

namespace Formalgo.Lib.IR.Arena

/-! ## CPS Simulation Lemmas for Primitive Macros -/

theorem nstep_const {prog W maxMem maxTape pc dst val reg mem tape stf k}
    (hget : prog[pc]? = some (.const dst val)) (hval : val < W)
    (hnext : NatRun prog W maxMem maxTape ⟨pc + 1, Function.update reg dst val, mem, tape⟩ stf k) :
    NatRun prog W maxMem maxTape ⟨pc, reg, mem, tape⟩ stf (k + 1) :=
  NatRun.const hget hval hnext

theorem nstep_copy {prog W maxMem maxTape pc dst src reg mem tape stf k}
    (hget : prog[pc]? = some (.copy dst src))
    (hnext : NatRun prog W maxMem maxTape
      ⟨pc + 1, Function.update reg dst (reg src), mem, tape⟩ stf k) :
    NatRun prog W maxMem maxTape ⟨pc, reg, mem, tape⟩ stf (k + 1) :=
  NatRun.copy hget hnext

theorem nstep_bin {prog W maxMem maxTape pc op dst l r v reg mem tape stf k}
    (hget : prog[pc]? = some (.bin op dst l r))
    (heval : op.eval W (reg l) (reg r) = some v)
    (hnext : NatRun prog W maxMem maxTape ⟨pc + 1, Function.update reg dst v, mem, tape⟩ stf k) :
    NatRun prog W maxMem maxTape ⟨pc, reg, mem, tape⟩ stf (k + 1) :=
  NatRun.bin hget heval hnext

theorem nstep_loadMem {prog W maxMem maxTape pc dst ptr reg mem tape stf k}
    (hget : prog[pc]? = some (.loadMem dst ptr))
    (hptr : reg ptr < maxMem) (hval : mem (reg ptr) < W)
    (hnext : NatRun prog W maxMem maxTape
      ⟨pc + 1, Function.update reg dst (mem (reg ptr)), mem, tape⟩ stf k) :
    NatRun prog W maxMem maxTape ⟨pc, reg, mem, tape⟩ stf (k + 1) :=
  NatRun.loadMem hget hptr hval hnext

theorem nstep_storeMem {prog W maxMem maxTape pc ptr src reg mem tape stf k}
    (hget : prog[pc]? = some (.storeMem ptr src))
    (hptr : reg ptr < maxMem)
    (hnext : NatRun prog W maxMem maxTape
      ⟨pc + 1, reg, Function.update mem (reg ptr) (reg src), tape⟩ stf k) :
    NatRun prog W maxMem maxTape ⟨pc, reg, mem, tape⟩ stf (k + 1) :=
  NatRun.storeMem hget hptr hnext

theorem nstep_loadTape {prog W maxMem maxTape pc dst ptr reg mem tape stf k}
    (hget : prog[pc]? = some (.loadTape dst ptr))
    (hptr : reg ptr < maxTape) (hval : tape (reg ptr) < W)
    (hnext : NatRun prog W maxMem maxTape
      ⟨pc + 1, Function.update reg dst (tape (reg ptr)), mem, tape⟩ stf k) :
    NatRun prog W maxMem maxTape ⟨pc, reg, mem, tape⟩ stf (k + 1) :=
  NatRun.loadTape hget hptr hval hnext

theorem nstep_storeTape {prog W maxMem maxTape pc ptr src reg mem tape stf k}
    (hget : prog[pc]? = some (.storeTape ptr src))
    (hptr3 : 3 ≤ reg ptr) (hptr : reg ptr < maxTape)
    (hnext : NatRun prog W maxMem maxTape
      ⟨pc + 1, reg, mem, Function.update tape (reg ptr) (reg src)⟩ stf k) :
    NatRun prog W maxMem maxTape ⟨pc, reg, mem, tape⟩ stf (k + 1) :=
  NatRun.storeTape hget hptr3 hptr hnext

theorem nstep_branchTrue {prog W maxMem maxTape pc l r t f reg mem tape stf k}
    (hget : prog[pc]? = some (.branchEq l r t f)) (heq : reg l = reg r)
    (hnext : NatRun prog W maxMem maxTape ⟨t, reg, mem, tape⟩ stf k) :
    NatRun prog W maxMem maxTape ⟨pc, reg, mem, tape⟩ stf (k + 1) :=
  NatRun.branchTrue hget heq hnext

theorem nstep_branchFalse {prog W maxMem maxTape pc l r t f reg mem tape stf k}
    (hget : prog[pc]? = some (.branchEq l r t f)) (hne : reg l ≠ reg r)
    (hnext : NatRun prog W maxMem maxTape ⟨f, reg, mem, tape⟩ stf k) :
    NatRun prog W maxMem maxTape ⟨pc, reg, mem, tape⟩ stf (k + 1) :=
  NatRun.branchFalse hget hne hnext

theorem nstep_jump {prog W maxMem maxTape pc target reg mem tape stf k}
    (hget : prog[pc]? = some (.jump target))
    (hnext : NatRun prog W maxMem maxTape ⟨target, reg, mem, tape⟩ stf k) :
    NatRun prog W maxMem maxTape ⟨pc, reg, mem, tape⟩ stf (k + 1) :=
  NatRun.jump hget hnext

theorem emitLaneAddr_sound {prog : NatProg} {W' maxMem maxTape : ℕ}
    {pc lane : ℕ} {dstR tmpR : NReg} {reg : NReg → ℕ} {mem tape : ℕ → ℕ}
    {B : ℕ} {Post : NatState → Prop}
    (hne : dstR ≠ tmpR)
    (hcode : NatCodeAt prog pc (emitLaneAddr dstR tmpR lane))
    (hbound : 6 * reg dstR + lane < W')
    (hcont : ∀ reg' : NReg → ℕ,
      reg' dstR = 6 * reg dstR + lane →
      (∀ r : NReg, r ≠ dstR → r ≠ tmpR → reg' r = reg r) →
      ∃ stf k,
        NatRun prog W' maxMem maxTape ⟨pc + 5, reg', mem, tape⟩ stf k ∧
        k ≤ B ∧ Post stf) :
    ∃ stf k,
      NatRun prog W' maxMem maxTape ⟨pc, reg, mem, tape⟩ stf k ∧
      k ≤ B + 5 ∧ Post stf := by
  have h0 : prog[pc]? = some (.bin .add dstR dstR dstR) := hcode.head
  have h1 : prog[pc + 1]? = some (.bin .add tmpR dstR dstR) := hcode.tail.head
  have h2 : prog[pc + 2]? = some (.bin .add dstR dstR tmpR) := hcode.tail.tail.head
  have h3 : prog[pc + 3]? = some (.const tmpR lane) := hcode.tail.tail.tail.head
  have h4 : prog[pc + 4]? = some (.bin .add dstR dstR tmpR) := hcode.tail.tail.tail.tail.head
  set x := reg dstR
  set reg1 := Function.update reg dstR (x + x)
  set reg2 := Function.update reg1 tmpR (x + x + (x + x))
  set reg3 := Function.update reg2 dstR (x + x + (x + x + (x + x)))
  set reg4 := Function.update reg3 tmpR lane
  set reg5 := Function.update reg4 dstR (x + x + (x + x + (x + x)) + lane)
  have hr5_dst : reg5 dstR = 6 * x + lane := by
    simp only [reg5, Function.update_self]; omega
  have hr5_other : ∀ r : NReg, r ≠ dstR → r ≠ tmpR → reg5 r = reg r := by
    intro r hd ht
    simp [reg5, reg4, reg3, reg2, reg1, hd, ht]
  obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont reg5 hr5_dst hr5_other
  refine ⟨stf, k + 5, ?_, by omega, hpost⟩
  refine nstep_bin h0 (v := x + x) (by simp [NatBinOp.eval]; omega) ?_
  refine nstep_bin h1 (v := x + x + (x + x)) (by simp [NatBinOp.eval]; omega) ?_
  refine nstep_bin h2 (v := x + x + (x + x + (x + x)))
    (by simp [NatBinOp.eval, hne]; omega) ?_
  refine nstep_const h3 (by omega) ?_
  refine nstep_bin h4 (v := x + x + (x + x + (x + x)) + lane)
    (by simp [NatBinOp.eval, hne]; omega) ?_
  exact hrun

theorem emitLoadLocal_sound {prog : NatProg} {W' maxMem maxTape : ℕ}
    {pc slot : ℕ} {dstR : NReg} {reg : NReg → ℕ} {mem tape : ℕ → ℕ}
    {B : ℕ} {Post : NatState → Prop}
    (_hdst4 : dstR ≠ rT4) (_hdst5 : dstR ≠ rT5)
    (hcode : NatCodeAt prog pc (emitLoadLocal dstR slot))
    (hmem_lt : 6 * (reg rFP + slot) < maxMem)
    (hmaxW : maxMem ≤ W')
    (hvalW : mem (6 * (reg rFP + slot)) < W')
    (hcont : ∀ reg' : NReg → ℕ,
      reg' dstR = mem (6 * (reg rFP + slot)) →
      (∀ r : NReg, r ≠ dstR → r ≠ rT4 → r ≠ rT5 → reg' r = reg r) →
      ∃ stf k,
        NatRun prog W' maxMem maxTape ⟨pc + 8, reg', mem, tape⟩ stf k ∧
        k ≤ B ∧ Post stf) :
    ∃ stf k,
      NatRun prog W' maxMem maxTape ⟨pc, reg, mem, tape⟩ stf k ∧
      k ≤ B + 8 ∧ Post stf := by
  have h0 : prog[pc]? = some (.const rT4 slot) := hcode.head
  have h1 : prog[pc + 1]? = some (.bin .add rT4 rFP rT4) := hcode.tail.head
  have hlane : NatCodeAt prog (pc + 2) (emitLaneAddr rT4 rT5 0) :=
    hcode.append_left.append_right
  have hload : prog[pc + 7]? = some (.loadMem dstR rT4) := hcode.append_right.singleton
  set reg1 := Function.update reg rT4 slot
  set reg2 := Function.update reg1 rT4 (reg rFP + slot)
  have hr2_t4 : reg2 rT4 = reg rFP + slot := by simp [reg2]
  have hres := emitLaneAddr_sound (W' := W') (maxMem := maxMem) (maxTape := maxTape)
    (by decide : rT4 ≠ rT5) hlane
    (reg := reg2) (mem := mem) (tape := tape) (B := B + 1) (Post := Post)
    (by rw [hr2_t4]; omega) (fun reg3 hr3_t4 hr3_oth => by
      have hr3_t4' : reg3 rT4 = 6 * (reg rFP + slot) := by
        rw [hr3_t4, hr2_t4]; omega
      set reg4 := Function.update reg3 dstR (mem (6 * (reg rFP + slot)))
      obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont reg4 (by simp [reg4]) (fun r hd h4 h5 => by
        simp only [reg4, Function.update_of_ne hd]
        rw [hr3_oth r h4 h5]
        simp [reg2, reg1, h4])
      refine ⟨stf, k + 1, ?_, by omega, hpost⟩
      have hpc7 : pc + 2 + 5 = pc + 7 := by omega
      rw [hpc7]
      refine nstep_loadMem hload (by rw [hr3_t4']; exact hmem_lt)
        (by rw [hr3_t4']; exact hvalW) ?_
      simpa [hr3_t4', reg4, Nat.add_assoc] using hrun)
  rcases hres with ⟨stf, k, hrun, hk, hpost⟩
  refine ⟨stf, k + 2, ?_, by omega, hpost⟩
  refine nstep_const h0 (by omega) ?_
  have hsum : reg rFP + slot < W' := by omega
  refine nstep_bin h1 (v := reg rFP + slot)
    (by
      simp only [NatBinOp.eval, Function.update_of_ne (by decide : rFP ≠ rT4),
        Function.update_self, if_pos hsum]) ?_
  exact hrun

theorem emitStoreLocal_sound {prog : NatProg} {W' maxMem maxTape : ℕ}
    {pc slot : ℕ} {srcR : NReg} {reg : NReg → ℕ} {mem tape : ℕ → ℕ}
    {B : ℕ} {Post : NatState → Prop}
    (hsrc4 : srcR ≠ rT4) (hsrc5 : srcR ≠ rT5)
    (hcode : NatCodeAt prog pc (emitStoreLocal srcR slot))
    (hmem_lt : 6 * (reg rFP + slot) < maxMem)
    (hmaxW : maxMem ≤ W')
    (hcont : ∀ reg' : NReg → ℕ,
      (∀ r : NReg, r ≠ rT4 → r ≠ rT5 → reg' r = reg r) →
      ∃ stf k,
        NatRun prog W' maxMem maxTape
          ⟨pc + 8, reg', Function.update mem (6 * (reg rFP + slot)) (reg srcR), tape⟩ stf k ∧
        k ≤ B ∧ Post stf) :
    ∃ stf k,
      NatRun prog W' maxMem maxTape ⟨pc, reg, mem, tape⟩ stf k ∧
      k ≤ B + 8 ∧ Post stf := by
  have h0 : prog[pc]? = some (.const rT4 slot) := hcode.head
  have h1 : prog[pc + 1]? = some (.bin .add rT4 rFP rT4) := hcode.tail.head
  have hlane : NatCodeAt prog (pc + 2) (emitLaneAddr rT4 rT5 0) :=
    hcode.append_left.append_right
  have hstore : prog[pc + 7]? = some (.storeMem rT4 srcR) := hcode.append_right.singleton
  set reg1 := Function.update reg rT4 slot
  set reg2 := Function.update reg1 rT4 (reg rFP + slot)
  have hr2_t4 : reg2 rT4 = reg rFP + slot := by simp [reg2]
  have hres := emitLaneAddr_sound (W' := W') (maxMem := maxMem) (maxTape := maxTape)
    (by decide : rT4 ≠ rT5) hlane
    (reg := reg2) (mem := mem) (tape := tape) (B := B + 1) (Post := Post)
    (by rw [hr2_t4]; omega) (fun reg3 hr3_t4 hr3_oth => by
      have hr3_t4' : reg3 rT4 = 6 * (reg rFP + slot) := by
        rw [hr3_t4, hr2_t4]; omega
      have hr3_src : reg3 srcR = reg srcR := by
        rw [hr3_oth srcR hsrc4 hsrc5]; simp [reg2, reg1, hsrc4]
      obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont reg3 (fun r h4 h5 => by
        rw [hr3_oth r h4 h5]; simp [reg2, reg1, h4])
      refine ⟨stf, k + 1, ?_, by omega, hpost⟩
      have hpc7 : pc + 2 + 5 = pc + 7 := by omega
      rw [hpc7]
      refine nstep_storeMem hstore (by rw [hr3_t4']; exact hmem_lt) ?_
      simpa [hr3_t4', hr3_src, Nat.add_assoc] using hrun)
  rcases hres with ⟨stf, k, hrun, hk, hpost⟩
  refine ⟨stf, k + 2, ?_, by omega, hpost⟩
  refine nstep_const h0 (by omega) ?_
  have hsum : reg rFP + slot < W' := by omega
  refine nstep_bin h1 (v := reg rFP + slot)
    (by
      simp only [NatBinOp.eval, Function.update_of_ne (by decide : rFP ≠ rT4),
        Function.update_self, if_pos hsum]) ?_
  exact hrun

theorem emitLoadLane_sound {prog : NatProg} {W' maxMem maxTape : ℕ}
    {pc lane : ℕ} {dstR idxR : NReg} {reg : NReg → ℕ} {mem tape : ℕ → ℕ}
    {B : ℕ} {Post : NatState → Prop}
    (_hdst4 : dstR ≠ rT4) (_hdst5 : dstR ≠ rT5)
    (hcode : NatCodeAt prog pc (emitLoadLane dstR idxR lane))
    (hmem_lt : 6 * reg idxR + lane < maxMem)
    (hmaxW : maxMem ≤ W')
    (hvalW : mem (6 * reg idxR + lane) < W')
    (hcont : ∀ reg' : NReg → ℕ,
      reg' dstR = mem (6 * reg idxR + lane) →
      (∀ r : NReg, r ≠ dstR → r ≠ rT4 → r ≠ rT5 → reg' r = reg r) →
      ∃ stf k,
        NatRun prog W' maxMem maxTape ⟨pc + 7, reg', mem, tape⟩ stf k ∧
        k ≤ B ∧ Post stf) :
    ∃ stf k,
      NatRun prog W' maxMem maxTape ⟨pc, reg, mem, tape⟩ stf k ∧
      k ≤ B + 7 ∧ Post stf := by
  have h0 : prog[pc]? = some (.copy rT4 idxR) := hcode.head
  have hlane : NatCodeAt prog (pc + 1) (emitLaneAddr rT4 rT5 lane) :=
    hcode.append_left.append_right
  have hload : prog[pc + 6]? = some (.loadMem dstR rT4) := hcode.append_right.singleton
  set reg1 := Function.update reg rT4 (reg idxR)
  have hr1_t4 : reg1 rT4 = reg idxR := by simp [reg1]
  have hres := emitLaneAddr_sound (W' := W') (maxMem := maxMem) (maxTape := maxTape)
    (by decide : rT4 ≠ rT5) hlane
    (reg := reg1) (mem := mem) (tape := tape) (B := B + 1) (Post := Post)
    (by rw [hr1_t4]; omega) (fun reg2 hr2_t4 hr2_oth => by
      have hr2_t4' : reg2 rT4 = 6 * reg idxR + lane := by
        rw [hr2_t4, hr1_t4]
      set reg3 := Function.update reg2 dstR (mem (6 * reg idxR + lane))
      obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont reg3 (by simp [reg3]) (fun r hd h4 h5 => by
        simp only [reg3, Function.update_of_ne hd]
        rw [hr2_oth r h4 h5]
        simp [reg1, h4])
      refine ⟨stf, k + 1, ?_, by omega, hpost⟩
      have hpc6 : pc + 1 + 5 = pc + 6 := by omega
      rw [hpc6]
      refine nstep_loadMem hload (by rw [hr2_t4']; exact hmem_lt)
        (by rw [hr2_t4']; exact hvalW) ?_
      simpa [hr2_t4', reg3, Nat.add_assoc] using hrun)
  rcases hres with ⟨stf, k, hrun, hk, hpost⟩
  refine ⟨stf, k + 1, ?_, by omega, hpost⟩
  exact nstep_copy h0 hrun

theorem emitStoreLane_sound {prog : NatProg} {W' maxMem maxTape : ℕ}
    {pc lane : ℕ} {idxR srcR : NReg} {reg : NReg → ℕ} {mem tape : ℕ → ℕ}
    {B : ℕ} {Post : NatState → Prop}
    (hsrc4 : srcR ≠ rT4) (hsrc5 : srcR ≠ rT5)
    (hcode : NatCodeAt prog pc (emitStoreLane idxR srcR lane))
    (hmem_lt : 6 * reg idxR + lane < maxMem)
    (hmaxW : maxMem ≤ W')
    (hcont : ∀ reg' : NReg → ℕ,
      (∀ r : NReg, r ≠ rT4 → r ≠ rT5 → reg' r = reg r) →
      ∃ stf k,
        NatRun prog W' maxMem maxTape
          ⟨pc + 7, reg', Function.update mem (6 * reg idxR + lane) (reg srcR), tape⟩ stf k ∧
        k ≤ B ∧ Post stf) :
    ∃ stf k,
      NatRun prog W' maxMem maxTape ⟨pc, reg, mem, tape⟩ stf k ∧
      k ≤ B + 7 ∧ Post stf := by
  have h0 : prog[pc]? = some (.copy rT4 idxR) := hcode.head
  have hlane : NatCodeAt prog (pc + 1) (emitLaneAddr rT4 rT5 lane) :=
    hcode.append_left.append_right
  have hstore : prog[pc + 6]? = some (.storeMem rT4 srcR) := hcode.append_right.singleton
  set reg1 := Function.update reg rT4 (reg idxR)
  have hr1_t4 : reg1 rT4 = reg idxR := by simp [reg1]
  have hres := emitLaneAddr_sound (W' := W') (maxMem := maxMem) (maxTape := maxTape)
    (by decide : rT4 ≠ rT5) hlane
    (reg := reg1) (mem := mem) (tape := tape) (B := B + 1) (Post := Post)
    (by rw [hr1_t4]; omega) (fun reg2 hr2_t4 hr2_oth => by
      have hr2_t4' : reg2 rT4 = 6 * reg idxR + lane := by
        rw [hr2_t4, hr1_t4]
      have hr2_src : reg2 srcR = reg srcR := by
        rw [hr2_oth srcR hsrc4 hsrc5]; simp [reg1, hsrc4]
      obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont reg2 (fun r h4 h5 => by
        rw [hr2_oth r h4 h5]; simp [reg1, h4])
      refine ⟨stf, k + 1, ?_, by omega, hpost⟩
      have hpc6 : pc + 1 + 5 = pc + 6 := by omega
      rw [hpc6]
      refine nstep_storeMem hstore (by rw [hr2_t4']; exact hmem_lt) ?_
      simpa [hr2_t4', hr2_src, Nat.add_assoc] using hrun)
  rcases hres with ⟨stf, k, hrun, hk, hpost⟩
  refine ⟨stf, k + 1, ?_, by omega, hpost⟩
  exact nstep_copy h0 hrun

theorem emitBinOp_sound {prog : NatProg} {W W' maxMem maxTape : ℕ}
    {op : BinOp} {p v : ℕ} {reg : NReg → ℕ} {mem tape : ℕ → ℕ}
    {B : ℕ} {Post : NatState → Prop}
    (hWW' : W ≤ W')
    (hOne : reg rOne = 1) (hZero : reg rZero = 0)
    (hcode : NatCodeAt prog p (emitBinOp op p))
    (heval : evalBinOp W op (reg rT0) (reg rT1) = some v)
    (hcont : ∀ reg' : NReg → ℕ,
      reg' rT2 = v →
      (∀ r : NReg, r ≠ rT2 → reg' r = reg r) →
      ∃ stf k,
        NatRun prog W' maxMem maxTape ⟨p + binOpLen op, reg', mem, tape⟩ stf k ∧
        k ≤ B ∧ Post stf) :
    ∃ stf k,
      NatRun prog W' maxMem maxTape ⟨p, reg, mem, tape⟩ stf k ∧
      k ≤ B + 5 ∧ Post stf := by
  cases op with
  | add =>
      simp only [evalBinOp] at heval
      split_ifs at heval with h1; injection heval with hv; subst hv
      obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont (Function.update reg rT2 (reg rT0 + reg rT1))
        (by simp) (fun r hr => Function.update_of_ne hr _ _)
      refine ⟨stf, k + 1, ?_, by omega, hpost⟩
      exact nstep_bin hcode.singleton (v := reg rT0 + reg rT1)
        (by simp [NatBinOp.eval]; omega) hrun
  | sub =>
      simp only [evalBinOp] at heval
      split_ifs at heval with h1; injection heval with hv; subst hv
      obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont (Function.update reg rT2 (reg rT0 - reg rT1))
        (by simp) (fun r hr => Function.update_of_ne hr _ _)
      refine ⟨stf, k + 1, ?_, by omega, hpost⟩
      exact nstep_bin hcode.singleton (v := reg rT0 - reg rT1)
        (by simp [NatBinOp.eval]; omega) hrun
  | mul =>
      simp only [evalBinOp] at heval
      split_ifs at heval with h1; injection heval with hv; subst hv
      obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont (Function.update reg rT2 (reg rT0 * reg rT1))
        (by simp) (fun r hr => Function.update_of_ne hr _ _)
      refine ⟨stf, k + 1, ?_, by omega, hpost⟩
      exact nstep_bin hcode.singleton (v := reg rT0 * reg rT1)
        (by simp [NatBinOp.eval]; omega) hrun
  | div =>
      simp only [evalBinOp] at heval
      split_ifs at heval with h1; injection heval with hv; subst hv
      obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont (Function.update reg rT2 (reg rT0 / reg rT1))
        (by simp) (fun r hr => Function.update_of_ne hr _ _)
      refine ⟨stf, k + 1, ?_, by omega, hpost⟩
      exact nstep_bin hcode.singleton (v := reg rT0 / reg rT1)
        (by simp [NatBinOp.eval]; omega) hrun
  | less =>
      simp only [evalBinOp] at heval
      by_cases h1 : 1 < W
      · simp only [h1, ↓reduceIte, Option.some.injEq] at heval; subst heval
        obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont
          (Function.update reg rT2 (if reg rT0 < reg rT1 then 1 else 0))
          (by simp) (fun r hr => Function.update_of_ne hr _ _)
        refine ⟨stf, k + 1, ?_, by omega, hpost⟩
        exact nstep_bin hcode.singleton (v := if reg rT0 < reg rT1 then 1 else 0)
          (by simp [NatBinOp.eval]; omega) hrun
      · simp [h1] at heval
  | le =>
      simp only [evalBinOp] at heval
      by_cases h1 : 1 < W
      · simp only [h1, ↓reduceIte, Option.some.injEq] at heval; subst heval
        have h0 : prog[p]? = some (.bin .less rT2 rT1 rT0) := hcode.head
        have h1' : prog[p + 1]? = some (.bin .sub rT2 rOne rT2) := hcode.tail.head
        set b := if reg rT1 < reg rT0 then 1 else 0
        set reg1 := Function.update reg rT2 b
        set reg2 := Function.update reg1 rT2 (1 - b)
        have hv_eq : 1 - b = if reg rT0 ≤ reg rT1 then 1 else 0 := by
          dsimp only [b]; split_ifs <;> omega
        obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont reg2 (by simp [reg2, hv_eq]) (fun r hr => by
          simp [reg2, reg1, hr])
        refine ⟨stf, k + 2, ?_, by omega, hpost⟩
        refine nstep_bin h0 (v := b) (by simp [NatBinOp.eval, b]; omega) ?_
        refine nstep_bin h1' (v := 1 - b)
          (by simp only [NatBinOp.eval, Function.update_of_ne (by decide : rOne ≠ rT2),
                Function.update_self, hOne]
              split_ifs with hlt
              · rfl
              · exfalso; dsimp only [b] at hlt; split_ifs at hlt <;> omega) ?_
        exact hrun
      · simp [h1] at heval
  | eq =>
      simp only [evalBinOp] at heval
      by_cases h1 : 1 < W
      · simp only [h1, ↓reduceIte, Option.some.injEq] at heval; subst heval
        have h0 := hcode.head
        have h1' := hcode.tail.head
        have h2 := hcode.tail.tail.head
        have h3 := hcode.tail.tail.tail.head
        by_cases heq : reg rT0 = reg rT1
        · obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont (Function.update reg rT2 1)
            (by simp [heq]) (fun r hr => Function.update_of_ne hr _ _)
          refine ⟨stf, k + 3, ?_, by omega, hpost⟩
          refine nstep_branchTrue h0 heq ?_
          refine nstep_copy h1' ?_
          rw [hOne]
          exact nstep_jump h2 hrun
        · obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont (Function.update reg rT2 0)
            (by simp [heq]) (fun r hr => Function.update_of_ne hr _ _)
          refine ⟨stf, k + 2, ?_, by omega, hpost⟩
          refine nstep_branchFalse h0 heq ?_
          refine nstep_copy h3 ?_
          rw [hZero]
          exact hrun
      · simp [h1] at heval
  | ne =>
      simp only [evalBinOp] at heval
      by_cases h1 : 1 < W
      · simp only [h1, ↓reduceIte, Option.some.injEq] at heval; subst heval
        have h0 := hcode.head
        have h1' := hcode.tail.head
        have h2 := hcode.tail.tail.head
        have h3 := hcode.tail.tail.tail.head
        by_cases heq : reg rT0 = reg rT1
        · obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont (Function.update reg rT2 0)
            (by simp [heq]) (fun r hr => Function.update_of_ne hr _ _)
          refine ⟨stf, k + 3, ?_, by omega, hpost⟩
          refine nstep_branchTrue h0 heq ?_
          refine nstep_copy h1' ?_
          rw [hZero]
          exact nstep_jump h2 hrun
        · obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont (Function.update reg rT2 1)
            (by simp [heq]) (fun r hr => Function.update_of_ne hr _ _)
          refine ⟨stf, k + 2, ?_, by omega, hpost⟩
          refine nstep_branchFalse h0 heq ?_
          refine nstep_copy h3 ?_
          rw [hOne]
          exact hrun
      · simp [h1] at heval
  | and =>
      simp only [evalBinOp] at heval
      by_cases h1 : 1 < W
      · simp only [h1, ↓reduceIte, Option.some.injEq] at heval; subst heval
        have h0 := hcode.head
        have h1' := hcode.tail.head
        have h2 := hcode.tail.tail.head
        have h3 := hcode.tail.tail.tail.head
        have h4 := hcode.tail.tail.tail.tail.head
        by_cases ha : reg rT0 = 0
        · obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont (Function.update reg rT2 0)
            (by simp [ha]) (fun r hr => Function.update_of_ne hr _ _)
          refine ⟨stf, k + 2, ?_, by omega, hpost⟩
          refine nstep_branchTrue h0 (by rw [ha, hZero]) ?_
          refine nstep_copy h4 ?_
          rw [hZero]; exact hrun
        · by_cases hb : reg rT1 = 0
          · obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont (Function.update reg rT2 0)
              (by simp [hb]) (fun r hr => Function.update_of_ne hr _ _)
            refine ⟨stf, k + 3, ?_, by omega, hpost⟩
            refine nstep_branchFalse h0 (by rw [hZero]; exact ha) ?_
            refine nstep_branchTrue h1' (by rw [hb, hZero]) ?_
            refine nstep_copy h4 ?_
            rw [hZero]; exact hrun
          · obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont (Function.update reg rT2 1)
              (by simp [ha, hb]) (fun r hr => Function.update_of_ne hr _ _)
            refine ⟨stf, k + 4, ?_, by omega, hpost⟩
            refine nstep_branchFalse h0 (by rw [hZero]; exact ha) ?_
            refine nstep_branchFalse h1' (by rw [hZero]; exact hb) ?_
            refine nstep_copy h2 ?_
            rw [hOne]
            exact nstep_jump h3 hrun
      · simp [h1] at heval
  | or =>
      simp only [evalBinOp] at heval
      by_cases h1 : 1 < W
      · simp only [h1, ↓reduceIte, Option.some.injEq] at heval; subst heval
        have h0 := hcode.head
        have h1' := hcode.tail.head
        have h2 := hcode.tail.tail.head
        have h3 := hcode.tail.tail.tail.head
        have h4 := hcode.tail.tail.tail.tail.head
        by_cases ha : reg rT0 = 0
        · by_cases hb : reg rT1 = 0
          · obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont (Function.update reg rT2 0)
              (by simp [ha, hb]) (fun r hr => Function.update_of_ne hr _ _)
            refine ⟨stf, k + 3, ?_, by omega, hpost⟩
            refine nstep_branchTrue h0 (by rw [ha, hZero]) ?_
            refine nstep_branchTrue h1' (by rw [hb, hZero]) ?_
            refine nstep_copy h4 ?_
            rw [hZero]; exact hrun
          · obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont (Function.update reg rT2 1)
              (by simp [hb]) (fun r hr => Function.update_of_ne hr _ _)
            refine ⟨stf, k + 4, ?_, by omega, hpost⟩
            refine nstep_branchTrue h0 (by rw [ha, hZero]) ?_
            refine nstep_branchFalse h1' (by rw [hZero]; exact hb) ?_
            refine nstep_copy h2 ?_
            rw [hOne]
            exact nstep_jump h3 hrun
        · obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont (Function.update reg rT2 1)
            (by simp [ha]) (fun r hr => Function.update_of_ne hr _ _)
          refine ⟨stf, k + 3, ?_, by omega, hpost⟩
          refine nstep_branchFalse h0 (by rw [hZero]; exact ha) ?_
          refine nstep_copy h2 ?_
          rw [hOne]
          exact nstep_jump h3 hrun
      · simp [h1] at heval

/-! ## Loop & List-Helper Simulation Lemmas -/

/-- Fill loop inside `alloc`: writes `init` into `mem[6 * (hp + i) + 2]` for `i = 0 .. rem - 1`. -/
theorem allocLoop_sound {prog : NatProg} {W' maxMem maxTape : ℕ}
    {p len init : ℕ}
    (hcode : NatCodeAt prog (p + 32)
      ([.branchEq rT2 rT0 (p + 43) (p + 33)] ++
       emitStoreLane rHP rT1 2 ++
       [.bin .add rHP rHP rOne,
         .bin .add rT2 rT2 rOne,
         .jump (p + 32)]))
    (hmaxW : maxMem ≤ W') (hlenW : len < W') :
    ∀ (rem : ℕ) {hp : ℕ} {reg : NReg → ℕ} {mem tape : ℕ → ℕ}
      {B : ℕ} {Post : NatState → Prop},
      reg rOne = 1 →
      reg rT0 = len →
      reg rT1 = init →
      reg rT2 + rem = len →
      reg rHP = hp →
      6 * (hp + rem) + 2 ≤ maxMem →
      (∀ (reg' : NReg → ℕ) (mem' : ℕ → ℕ),
        reg' rHP = hp + rem →
        (∀ r : NReg, r ≠ rHP → r ≠ rT2 → r ≠ rT4 → r ≠ rT5 → reg' r = reg r) →
        (∀ i < rem, mem' (6 * (hp + i) + 2) = init) →
        (∀ a, (∀ i < rem, a ≠ 6 * (hp + i) + 2) → mem' a = mem a) →
        ∃ stf k,
          NatRun prog W' maxMem maxTape ⟨p + 43, reg', mem', tape⟩ stf k ∧
          k ≤ B ∧ Post stf) →
      ∃ stf k,
        NatRun prog W' maxMem maxTape ⟨p + 32, reg, mem, tape⟩ stf k ∧
        k ≤ B + 11 * rem + 1 ∧ Post stf := by
  have hbr : prog[p + 32]? = some (.branchEq rT2 rT0 (p + 43) (p + 33)) := hcode.head
  have hst : NatCodeAt prog (p + 33) (emitStoreLane rHP rT1 2) :=
    hcode.append_left.append_right
  have htail := hcode.append_right
  have hincHP : prog[p + 40]? = some (.bin .add rHP rHP rOne) := by
    simpa [emitStoreLane_length, Nat.add_assoc] using htail.head
  have hincI : prog[p + 41]? = some (.bin .add rT2 rT2 rOne) := by
    simpa [emitStoreLane_length, Nat.add_assoc] using htail.tail.head
  have hjmp : prog[p + 42]? = some (.jump (p + 32)) := by
    simpa [emitStoreLane_length, Nat.add_assoc] using htail.tail.tail.head
  intro rem
  induction rem with
  | zero =>
      intro hp reg mem tape B Post _ hT0 _ hT2 hHP _ hcont
      obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont reg mem (by omega) (fun _ _ _ _ _ => rfl)
        (fun i hi => by omega) (fun _ _ => rfl)
      refine ⟨stf, k + 1, ?_, by omega, hpost⟩
      exact nstep_branchTrue hbr (by omega) hrun
  | succ rem' ih =>
      intro hp reg mem tape B Post hOne hT0 hT1 hT2 hHP hmem hcont
      have hne : reg rT2 ≠ reg rT0 := by omega
      have hstep := emitStoreLane_sound (W' := W') (maxMem := maxMem) (maxTape := maxTape)
        (by decide : rT1 ≠ rT4) (by decide : rT1 ≠ rT5) hst
        (reg := reg) (mem := mem) (tape := tape) (B := B + 11 * rem' + 4) (Post := Post)
        (by rw [hHP]; omega) hmaxW (fun reg1 hreg1 => by
          have hr1_one : reg1 rOne = 1 := by
            rw [hreg1 rOne (by decide) (by decide)]; exact hOne
          have hr1_hp : reg1 rHP = hp := by
            rw [hreg1 rHP (by decide) (by decide)]; exact hHP
          have hr1_t2 : reg1 rT2 = reg rT2 := hreg1 rT2 (by decide) (by decide)
          set mem1 := Function.update mem (6 * hp + 2) init
          set reg2 := Function.update reg1 rHP (hp + 1)
          set reg3 := Function.update reg2 rT2 (reg rT2 + 1)
          have hrec := ih (hp := hp + 1) (reg := reg3) (mem := mem1) (tape := tape)
            (B := B) (Post := Post)
            (by simp [reg3, reg2, hr1_one])
            (by simp [reg3, reg2, hreg1 rT0 (by decide) (by decide), hT0])
            (by simp [reg3, reg2, hreg1 rT1 (by decide) (by decide), hT1])
            (by simp [reg3, reg2]; omega)
            (by simp [reg3, reg2])
            (by omega)
            (fun reg' mem' hhp' hreg' hfill' hoth' => by
              refine hcont reg' mem' (by omega)
                (fun r hrHP hrT2 hrT4 hrT5 => by
                  rw [hreg' r hrHP hrT2 hrT4 hrT5]
                  simp only [reg3, reg2, Function.update_of_ne hrT2, Function.update_of_ne hrHP]
                  exact hreg1 r hrT4 hrT5)
                (fun i hi => by
                  cases i with
                  | zero =>
                      rw [hoth' (6 * (hp + 0) + 2) (fun j _ => by omega)]
                      simp [mem1]
                  | succ i' =>
                      have h := hfill' i' (by omega)
                      have heq : hp + 1 + i' = hp + (i' + 1) := by omega
                      rwa [heq] at h)
                (fun a ha => by
                  rw [hoth' a (fun j hj => by
                    have h := ha (j + 1) (by omega)
                    have heq : hp + (j + 1) = hp + 1 + j := by omega
                    rwa [← heq])]
                  have ha0 : a ≠ 6 * hp + 2 := by simpa using ha 0 (by omega)
                  exact Function.update_of_ne ha0 _ _))
          rcases hrec with ⟨stf, k, hrun, hk, hpost⟩
          refine ⟨stf, k + 3, ?_, by omega, hpost⟩
          have hmem_eq : Function.update mem (6 * reg rHP + 2) (reg rT1) = mem1 := by
            rw [hHP, hT1]
          rw [hmem_eq]
          refine nstep_bin hincHP (v := hp + 1)
            (by simp [NatBinOp.eval, hr1_hp, hr1_one]; omega) ?_
          refine nstep_bin hincI (v := reg rT2 + 1)
            (by simp [NatBinOp.eval, hr1_t2, hr1_one]; omega) ?_
          exact nstep_jump hjmp hrun)
      rcases hstep with ⟨stf, k, hrun, hk, hpost⟩
      refine ⟨stf, k + 1, nstep_branchFalse hbr hne hrun, by omega, hpost⟩

/-- Zero-initialization loop inside `callFrame`: clears `mem[6 * (base + i) + 0]` for `i < rem`. -/
theorem zeroFrameLoop_sound {prog : NatProg} {W' maxMem maxTape : ℕ}
    {p F : ℕ}
    (hcode : NatCodeAt prog (p + 20)
      ([.branchEq rT1 rT2 (p + 31) (p + 21)] ++
       emitStoreLane rT3 rZero 0 ++
       [.bin .add rT3 rT3 rOne,
         .bin .add rT1 rT1 rOne,
         .jump (p + 20)]))
    (hmaxW : maxMem ≤ W') (hFW : F < W') :
    ∀ (rem : ℕ) {ptr : ℕ} {reg : NReg → ℕ} {mem tape : ℕ → ℕ}
      {B : ℕ} {Post : NatState → Prop},
      reg rOne = 1 →
      reg rZero = 0 →
      reg rT2 = F →
      reg rT1 + rem = F →
      reg rT3 = ptr →
      6 * (ptr + rem) ≤ maxMem →
      (∀ (reg' : NReg → ℕ) (mem' : ℕ → ℕ),
        reg' rT3 = ptr + rem →
        (∀ r : NReg, r ≠ rT1 → r ≠ rT3 → r ≠ rT4 → r ≠ rT5 → reg' r = reg r) →
        (∀ i < rem, mem' (6 * (ptr + i) + 0) = 0) →
        (∀ a, (∀ i < rem, a ≠ 6 * (ptr + i) + 0) → mem' a = mem a) →
        ∃ stf k,
          NatRun prog W' maxMem maxTape ⟨p + 31, reg', mem', tape⟩ stf k ∧
          k ≤ B ∧ Post stf) →
      ∃ stf k,
        NatRun prog W' maxMem maxTape ⟨p + 20, reg, mem, tape⟩ stf k ∧
        k ≤ B + 11 * rem + 1 ∧ Post stf := by
  have hbr : prog[p + 20]? = some (.branchEq rT1 rT2 (p + 31) (p + 21)) := hcode.head
  have hst : NatCodeAt prog (p + 21) (emitStoreLane rT3 rZero 0) :=
    hcode.append_left.append_right
  have htail := hcode.append_right
  have hincP : prog[p + 28]? = some (.bin .add rT3 rT3 rOne) := by
    simpa [emitStoreLane_length, Nat.add_assoc] using htail.head
  have hincI : prog[p + 29]? = some (.bin .add rT1 rT1 rOne) := by
    simpa [emitStoreLane_length, Nat.add_assoc] using htail.tail.head
  have hjmp : prog[p + 30]? = some (.jump (p + 20)) := by
    simpa [emitStoreLane_length, Nat.add_assoc] using htail.tail.tail.head
  intro rem
  induction rem with
  | zero =>
      intro ptr reg mem tape B Post _ _ hT2 hT1 hT3 _ hcont
      obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont reg mem (by omega) (fun _ _ _ _ _ => rfl)
        (fun i hi => by omega) (fun _ _ => rfl)
      refine ⟨stf, k + 1, nstep_branchTrue hbr (by omega) hrun, by omega, hpost⟩
  | succ rem' ih =>
      intro ptr reg mem tape B Post hOne hZero hT2 hT1 hT3 hmem hcont
      have hne : reg rT1 ≠ reg rT2 := by omega
      have hstep := emitStoreLane_sound (W' := W') (maxMem := maxMem) (maxTape := maxTape)
        (by decide : rZero ≠ rT4) (by decide : rZero ≠ rT5) hst
        (reg := reg) (mem := mem) (tape := tape) (B := B + 11 * rem' + 4) (Post := Post)
        (by rw [hT3]; omega) hmaxW (fun reg1 hreg1 => by
          have hr1_one : reg1 rOne = 1 := by
            rw [hreg1 rOne (by decide) (by decide)]; exact hOne
          have hr1_zero : reg1 rZero = 0 := by
            rw [hreg1 rZero (by decide) (by decide)]; exact hZero
          have hr1_t3 : reg1 rT3 = ptr := by
            rw [hreg1 rT3 (by decide) (by decide)]; exact hT3
          have hr1_t1 : reg1 rT1 = reg rT1 := hreg1 rT1 (by decide) (by decide)
          set mem1 := Function.update mem (6 * ptr + 0) 0
          set reg2 := Function.update reg1 rT3 (ptr + 1)
          set reg3 := Function.update reg2 rT1 (reg rT1 + 1)
          have hrec := ih (ptr := ptr + 1) (reg := reg3) (mem := mem1) (tape := tape)
            (B := B) (Post := Post)
            (by simp [reg3, reg2, hr1_one])
            (by simp [reg3, reg2, hr1_zero])
            (by simp [reg3, reg2, hreg1 rT2 (by decide) (by decide), hT2])
            (by simp [reg3, reg2]; omega)
            (by simp [reg3, reg2])
            (by omega)
            (fun reg' mem' hptr' hreg' hclr' hoth' => by
              refine hcont reg' mem' (by omega)
                (fun r hrT1 hrT3 hrT4 hrT5 => by
                  rw [hreg' r hrT1 hrT3 hrT4 hrT5]
                  simp only [reg3, reg2, Function.update_of_ne hrT1, Function.update_of_ne hrT3]
                  exact hreg1 r hrT4 hrT5)
                (fun i hi => by
                  cases i with
                  | zero =>
                      rw [hoth' (6 * (ptr + 0) + 0) (fun j _ => by omega)]
                      simp [mem1]
                  | succ i' =>
                      have h := hclr' i' (by omega)
                      have heq : ptr + 1 + i' = ptr + (i' + 1) := by omega
                      rwa [heq] at h)
                (fun a ha => by
                  rw [hoth' a (fun j hj => by
                    have h := ha (j + 1) (by omega)
                    have heq : ptr + (j + 1) = ptr + 1 + j := by omega
                    rwa [← heq])]
                  have ha0 : a ≠ 6 * ptr + 0 := by simpa using ha 0 (by omega)
                  exact Function.update_of_ne ha0 _ _))
          rcases hrec with ⟨stf, k, hrun, hk, hpost⟩
          refine ⟨stf, k + 3, ?_, by omega, hpost⟩
          have hmem_eq : Function.update mem (6 * reg rT3 + 0) (reg rZero) = mem1 := by
            rw [hT3, hZero]
          rw [hmem_eq]
          refine nstep_bin hincP (v := ptr + 1)
            (by simp [NatBinOp.eval, hr1_t3, hr1_one]; omega) ?_
          refine nstep_bin hincI (v := reg rT1 + 1)
            (by simp [NatBinOp.eval, hr1_t1, hr1_one]; omega) ?_
          exact nstep_jump hjmp hrun)
      rcases hstep with ⟨stf, k, hrun, hk, hpost⟩
      refine ⟨stf, k + 1, nstep_branchFalse hbr hne hrun, by omega, hpost⟩

/-- Helper matching `BlockState.setLocals` on a pure `Array ℕ`. -/
def arraySetMany (a : Array ℕ) : List ℕ → List ℕ → Array ℕ
  | [], _ => a
  | _, [] => a
  | x :: xs, v :: vs =>
      let a' := if h : x < a.size then a.set x v h else a
      arraySetMany a' xs vs

theorem arraySetMany_size (a : Array ℕ) (xs vs : List ℕ) :
    (arraySetMany a xs vs).size = a.size := by
  induction xs generalizing a vs with
  | nil => rfl
  | cons x xs ih =>
      cases vs with
      | nil => rfl
      | cons v vs =>
          dsimp only [arraySetMany]
          split_ifs with h
          · rw [ih, Array.size_set]
          · exact ih a vs

theorem arraySetMany_lt {W : ℕ} (a : Array ℕ) (xs vs : List ℕ)
    (ha : ∀ y < a.size, a.getD y 0 < W) (hvs : ∀ v ∈ vs, v < W) :
    ∀ y < a.size, (arraySetMany a xs vs).getD y 0 < W := by
  induction xs generalizing a vs with
  | nil => exact ha
  | cons x xs ih =>
      cases vs with
      | nil => exact ha
      | cons v vs =>
          dsimp only [arraySetMany]
          have hv : v < W := hvs v List.mem_cons_self
          have hvs' : ∀ u ∈ vs, u < W := fun u hu => hvs u (List.mem_cons_of_mem _ hu)
          split_ifs with h
          · have ha' : ∀ y < (a.set x v h).size, (a.set x v h).getD y 0 < W := by
              intro y hy
              rw [Array.size_set] at hy
              by_cases hyx : y = x
              · subst hyx; rw [array_getD_set_self_zero]; exact hv
              · rw [array_getD_set_ne_zero _ _ _ hyx]; exact ha y hy
            simpa [Array.size_set] using ih (a.set x v h) vs ha' hvs'
          · exact ih a vs ha hvs'

theorem arraySetMany_nil_right (a : Array ℕ) (xs : List ℕ) :
    arraySetMany a xs [] = a := by
  cases xs <;> rfl

theorem setLocals_eq_arraySetMany {pc : ℕ} {fr : Array ℕ} {rs : Option ℕ}
    {rest : List (Array ℕ × Option ℕ)} {rv marks : List ℕ} {heap : FullHeap}
    {inS outS : List ℕ} (xs vs : List ℕ) :
    BlockState.setLocals ⟨pc, (fr, rs) :: rest, rv, marks, heap, inS, outS⟩ xs vs =
      ⟨pc, (arraySetMany fr xs vs, rs) :: rest, rv, marks, heap, inS, outS⟩ := by
  induction xs generalizing fr vs with
  | nil => rfl
  | cons x xs ih =>
      cases vs with
      | nil => rfl
      | cons v vs =>
          simp only [BlockState.setLocals, BlockState.setLocal, arraySetMany]
          split_ifs with h
          · exact ih (fr := fr.set x v h) vs
          · exact ih (fr := fr) vs

theorem emitCopyArgs_sound {prog : NatProg} {W' maxMem maxTape F : ℕ}
    (hmaxW : maxMem ≤ W') :
    ∀ (argSrcs argDsts : List ℕ) {pc oldFP newFP : ℕ}
      {reg : NReg → ℕ} {mem tape : ℕ → ℕ} {calFr : Array ℕ}
      {B : ℕ} {Post : NatState → Prop},
      NatCodeAt prog pc (emitCopyArgs (List.zip argSrcs argDsts)) →
      reg rFP = oldFP →
      reg rT0 = newFP →
      oldFP + F ≤ newFP →
      6 * (newFP + F) ≤ maxMem →
      calFr.size = F →
      (∀ s ∈ argSrcs, s < F) →
      (∀ d ∈ argDsts, d < F) →
      (∀ s ∈ argSrcs, mem (6 * (oldFP + s) + 0) < W') →
      (∀ x < F, mem (6 * (newFP + x) + 0) = calFr.getD x 0) →
      (∀ (reg' : NReg → ℕ) (mem' : ℕ → ℕ),
        (∀ r : NReg, r ≠ rT1 → r ≠ rT2 → r ≠ rT4 → r ≠ rT5 → reg' r = reg r) →
        (∀ x < F,
          mem' (6 * (newFP + x) + 0) =
            (arraySetMany calFr argDsts
              (argSrcs.map fun s => mem (6 * (oldFP + s) + 0))).getD x 0) →
        (∀ a, (∀ x < F, a ≠ 6 * (newFP + x) + 0) → mem' a = mem a) →
        ∃ stf k,
          NatRun prog W' maxMem maxTape
            ⟨pc + 17 * min argSrcs.length argDsts.length, reg', mem', tape⟩ stf k ∧
          k ≤ B ∧ Post stf) →
      ∃ stf k,
        NatRun prog W' maxMem maxTape ⟨pc, reg, mem, tape⟩ stf k ∧
        k ≤ B + 17 * min argSrcs.length argDsts.length ∧ Post stf := by
  intro argSrcs
  induction argSrcs with
  | nil =>
      intro argDsts pc oldFP newFP reg mem tape calFr B Post _ _ _ _ _ _ _ _ _ hcal hcont
      simpa using hcont reg mem (fun _ _ _ _ _ => rfl)
        (fun x hx => by simpa [arraySetMany_nil_right] using hcal x hx) (fun _ _ => rfl)
  | cons src restSrc ih =>
      intro argDsts
      cases argDsts with
      | nil =>
          intro pc oldFP newFP reg mem tape calFr B Post _ _ _ _ _ _ _ _ _ hcal hcont
          simpa using hcont reg mem (fun _ _ _ _ _ => rfl) hcal (fun _ _ => rfl)
      | cons dst restDst =>
          intro pc oldFP newFP reg mem tape calFr B Post
            hcode hFP hT0 hdisj hmem hsz hsrcs hdsts hvals hcal hcont
          have hsrc_lt : src < F := hsrcs src List.mem_cons_self
          have hdst_lt : dst < F := hdsts dst List.mem_cons_self
          have hdst_sz : dst < calFr.size := by omega
          have hcLoad : NatCodeAt prog pc (emitLoadLocal rT1 src) :=
            hcode.append_left.append_left.append_left
          have hcMid := hcode.append_left.append_left.append_right
          have hcConst : prog[pc + 8]? = some (.const rT2 dst) := by
            simpa [emitLoadLocal_length] using hcMid.head
          have hcAdd : prog[pc + 9]? = some (.bin .add rT2 rT0 rT2) := by
            simpa [emitLoadLocal_length, Nat.add_assoc] using hcMid.tail.head
          have hcStore : NatCodeAt prog (pc + 10) (emitStoreLane rT2 rT1 0) := by
            simpa [emitLoadLocal_length, Nat.add_assoc] using hcode.append_left.append_right
          have hcRest : NatCodeAt prog (pc + 17) (emitCopyArgs (List.zip restSrc restDst)) := by
            simpa [emitLoadLocal_length, emitStoreLane_length, Nat.add_assoc,
              List.zip_eq_zipWith] using hcode.append_right
          have hstep1 := emitLoadLocal_sound (W' := W') (maxMem := maxMem) (maxTape := maxTape)
            (by decide : rT1 ≠ rT4) (by decide : rT1 ≠ rT5)
            hcLoad (reg := reg) (mem := mem) (tape := tape)
            (B := B + 17 * min restSrc.length restDst.length + 9) (Post := Post)
            (by rw [hFP]; omega) hmaxW
            (by rw [hFP]; exact hvals src List.mem_cons_self)
            (fun reg1 hr1_t1 hr1_oth => by
              set v := mem (6 * (oldFP + src) + 0)
              have hr1_t1' : reg1 rT1 = v := by rw [hr1_t1, hFP]; rfl
              have hr1_t0 : reg1 rT0 = newFP := by
                rw [hr1_oth rT0 (by decide) (by decide) (by decide)]; exact hT0
              set reg2 := Function.update reg1 rT2 dst
              set reg3 := Function.update reg2 rT2 (newFP + dst)
              have hstep2 := emitStoreLane_sound (W' := W') (maxMem := maxMem) (maxTape := maxTape)
                (by decide : rT1 ≠ rT4) (by decide : rT1 ≠ rT5)
                hcStore (reg := reg3) (mem := mem) (tape := tape)
                (B := B + 17 * min restSrc.length restDst.length) (Post := Post)
                (by simp [reg3]; omega) hmaxW
                (fun reg4 hr4_oth => by
                  set mem1 := Function.update mem (6 * (newFP + dst) + 0) v
                  set calFr1 := calFr.set dst v hdst_sz
                  have hvals_rest : ∀ s ∈ restSrc, mem1 (6 * (oldFP + s) + 0) =
                      mem (6 * (oldFP + s) + 0) := by
                    intro s hs
                    have hs_lt : s < F := hsrcs s (List.mem_cons_of_mem _ hs)
                    exact Function.update_of_ne (by omega) _ _
                  have hrec := ih restDst (pc := pc + 17) (oldFP := oldFP) (newFP := newFP)
                    (reg := reg4) (mem := mem1) (tape := tape) (calFr := calFr1)
                    (B := B) (Post := Post) hcRest
                    (by rw [hr4_oth rFP (by decide) (by decide)]
                        simp only [reg3, reg2, Function.update_of_ne (by decide : rFP ≠ rT2)]
                        rw [hr1_oth rFP (by decide) (by decide) (by decide), hFP])
                    (by rw [hr4_oth rT0 (by decide) (by decide)]
                        simp only [reg3, reg2, Function.update_of_ne (by decide : rT0 ≠ rT2)]
                        exact hr1_t0)
                    hdisj hmem (by simp [calFr1, hsz])
                    (fun s hs => hsrcs s (List.mem_cons_of_mem _ hs))
                    (fun d hd => hdsts d (List.mem_cons_of_mem _ hd))
                    (fun s hs => by
                      rw [hvals_rest s hs]; exact hvals s (List.mem_cons_of_mem _ hs))
                    (fun x hx => by
                      by_cases hxd : x = dst
                      · subst hxd; simp [mem1, calFr1]
                      · dsimp only [mem1, calFr1]
                        rw [Function.update_of_ne (by omega), hcal x hx,
                          array_getD_set_ne_zero _ _ _ hxd])
                    (fun reg' mem' hreg' hcal' hoth' => by
                      have hpc_eq : pc + 17 + 17 * min restSrc.length restDst.length =
                          pc + 17 * min (src :: restSrc).length (dst :: restDst).length := by
                        simp only [List.length_cons, Nat.add_min_add_right]; omega
                      have hmap_eq : restSrc.map (fun s => mem1 (6 * (oldFP + s) + 0)) =
                          restSrc.map (fun s => mem (6 * (oldFP + s) + 0)) :=
                        List.map_congr_left (fun s hs => hvals_rest s hs)
                      rw [hpc_eq]
                      refine hcont reg' mem'
                        (fun r h1 h2 h4 h5 => by
                          rw [hreg' r h1 h2 h4 h5, hr4_oth r h4 h5]
                          simp [reg3, reg2, h2, hr1_oth r h1 h4 h5])
                        (fun x hx => by
                          simp only [List.map_cons, arraySetMany, hdst_sz, ↓reduceDIte]
                          rw [← hmap_eq]
                          exact hcal' x hx)
                        (fun a ha => by
                          rw [hoth' a ha]
                          exact Function.update_of_ne (ha dst hdst_lt) _ _))
                  rcases hrec with ⟨stf, k, hrun, hk, hpost⟩
                  have hmem_eq : Function.update mem (6 * reg3 rT2 + 0) (reg3 rT1) = mem1 := by
                    simp [reg3, reg2, hr1_t1', mem1]
                  rw [hmem_eq]
                  exact ⟨stf, k, hrun, hk, hpost⟩)
              rcases hstep2 with ⟨stf, k, hrun, hk, hpost⟩
              refine ⟨stf, k + 2, ?_, by omega, hpost⟩
              refine nstep_const hcConst (by omega) ?_
              refine nstep_bin hcAdd (v := newFP + dst)
                (by simp [NatBinOp.eval, hr1_t0]; omega) ?_
              exact hrun)
          rcases hstep1 with ⟨stf, k, hrun, hk, hpost⟩
          refine ⟨stf, k, hrun, ?_, hpost⟩
          simp only [List.length_cons, Nat.add_min_add_right]
          omega

theorem emitSaveRets_sound {prog : NatProg} {W' maxMem maxTape F : ℕ}
    (hmaxW : maxMem ≤ W') :
    ∀ (srcs : List ℕ) (i : ℕ) {pc fp : ℕ}
      {reg : NReg → ℕ} {mem tape : ℕ → ℕ}
      {B : ℕ} {Post : NatState → Prop},
      NatCodeAt prog pc (emitSaveRets i srcs) →
      reg rFP = fp →
      6 * (fp + F) ≤ maxMem →
      6 * (i + srcs.length) + 5 < maxMem →
      (∀ s ∈ srcs, s < F) →
      (∀ s ∈ srcs, mem (6 * (fp + s) + 0) < W') →
      (∀ (reg' : NReg → ℕ) (mem' : ℕ → ℕ),
        (∀ r : NReg, r ≠ rT0 → r ≠ rT1 → r ≠ rT4 → r ≠ rT5 → reg' r = reg r) →
        (∀ j (hj : j < srcs.length),
          mem' (6 * (i + j + 1) + 5) = mem (6 * (fp + srcs[j]) + 0)) →
        (∀ a, (∀ j < srcs.length, a ≠ 6 * (i + j + 1) + 5) → mem' a = mem a) →
        ∃ stf k,
          NatRun prog W' maxMem maxTape ⟨pc + 16 * srcs.length, reg', mem', tape⟩ stf k ∧
          k ≤ B ∧ Post stf) →
      ∃ stf k,
        NatRun prog W' maxMem maxTape ⟨pc, reg, mem, tape⟩ stf k ∧
        k ≤ B + 16 * srcs.length ∧ Post stf := by
  intro srcs
  induction srcs with
  | nil =>
      intro i pc fp reg mem tape B Post _ _ _ _ _ _ hcont
      simpa using hcont reg mem (fun _ _ _ _ _ => rfl) (fun _ h => by cases h) (fun _ _ => rfl)
  | cons s rest ih =>
      intro i pc fp reg mem tape B Post hcode hFP hfpMem hretMem hsrcs hvals hcont
      have hs_lt : s < F := hsrcs s List.mem_cons_self
      have hcLoad : NatCodeAt prog pc (emitLoadLocal rT0 s) :=
        hcode.append_left.append_left.append_left
      have hcConst : prog[pc + 8]? = some (.const rT1 (i + 1)) := by
        simpa [emitLoadLocal_length] using hcode.append_left.append_left.append_right.singleton
      have hcStore : NatCodeAt prog (pc + 9) (emitStoreLane rT1 rT0 5) := by
        simpa [emitLoadLocal_length, Nat.add_assoc] using hcode.append_left.append_right
      have hcRest : NatCodeAt prog (pc + 16) (emitSaveRets (i + 1) rest) := by
        simpa [emitLoadLocal_length, emitStoreLane_length, Nat.add_assoc] using hcode.append_right
      have hstep1 := emitLoadLocal_sound (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5)
        hcLoad (reg := reg) (mem := mem) (tape := tape)
        (B := B + 16 * rest.length + 8) (Post := Post)
        (by rw [hFP]; omega) hmaxW
        (by rw [hFP]; exact hvals s List.mem_cons_self)
        (fun reg1 hr1_t0 hr1_oth => by
          set v := mem (6 * (fp + s) + 0)
          have hr1_t0' : reg1 rT0 = v := by rw [hr1_t0, hFP]; rfl
          set reg2 := Function.update reg1 rT1 (i + 1)
          have hstep2 := emitStoreLane_sound (W' := W') (maxMem := maxMem) (maxTape := maxTape)
            (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5)
            hcStore (reg := reg2) (mem := mem) (tape := tape)
            (B := B + 16 * rest.length) (Post := Post)
            (by simp [reg2]; simp only [List.length_cons] at hretMem; omega) hmaxW
            (fun reg3 hr3_oth => by
              set mem1 := Function.update mem (6 * (i + 1) + 5) v
              have hvals_rest : ∀ s' ∈ rest, mem1 (6 * (fp + s') + 0) =
                  mem (6 * (fp + s') + 0) := fun s' _ =>
                Function.update_of_ne (by omega) _ _
              have hrec := ih (i + 1) (pc := pc + 16) (fp := fp)
                (reg := reg3) (mem := mem1) (tape := tape) (B := B) (Post := Post)
                hcRest
                (by rw [hr3_oth rFP (by decide) (by decide)]
                    simp only [reg2, Function.update_of_ne (by decide : rFP ≠ rT1)]
                    rw [hr1_oth rFP (by decide) (by decide) (by decide), hFP])
                hfpMem (by simp only [List.length_cons] at hretMem; omega)
                (fun s' hs' => hsrcs s' (List.mem_cons_of_mem _ hs'))
                (fun s' hs' => by
                  rw [hvals_rest s' hs']; exact hvals s' (List.mem_cons_of_mem _ hs'))
                (fun reg' mem' hreg' hsave' hoth' => by
                  have hpc_eq : pc + 16 + 16 * rest.length =
                      pc + 16 * (s :: rest).length := by simp; omega
                  rw [hpc_eq]
                  refine hcont reg' mem'
                    (fun r h0 h1 h4 h5 => by
                      rw [hreg' r h0 h1 h4 h5, hr3_oth r h4 h5]
                      simp [reg2, h1, hr1_oth r h0 h4 h5])
                    (fun j hj => by
                      cases j with
                      | zero =>
                          rw [hoth' (6 * (i + 0 + 1) + 5) (fun j' _ => by omega)]
                          simp [mem1, v]
                      | succ j' =>
                          have h := hsave' j' (Nat.lt_of_succ_lt_succ hj)
                          have heq : i + 1 + j' + 1 = i + (j' + 1) + 1 := by omega
                          rw [heq] at h
                          rw [h, hvals_rest _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))]
                          rfl)
                    (fun a ha => by
                      rw [hoth' a (fun j' hj' => by
                        have h := ha (j' + 1) (by simp; omega)
                        have heq : i + (j' + 1) + 1 = i + 1 + j' + 1 := by omega
                        rwa [← heq])]
                      have ha0 : a ≠ 6 * (i + 1) + 5 := by simpa using ha 0 (by simp)
                      exact Function.update_of_ne ha0 _ _))
              rcases hrec with ⟨stf, k, hrun, hk, hpost⟩
              have hmem_eq : Function.update mem (6 * reg2 rT1 + 5) (reg2 rT0) = mem1 := by
                simp [reg2, hr1_t0', mem1]
              rw [hmem_eq]
              exact ⟨stf, k, hrun, hk, hpost⟩)
          rcases hstep2 with ⟨stf, k, hrun, hk, hpost⟩
          refine ⟨stf, k + 1, ?_, by omega, hpost⟩
          refine nstep_const hcConst (by simp only [List.length_cons] at hretMem; omega) hrun)
      rcases hstep1 with ⟨stf, k, hrun, hk, hpost⟩
      refine ⟨stf, k, hrun, ?_, hpost⟩
      simp only [List.length_cons]; omega

theorem emitRecvRetsAux_sound {prog : NatProg} {W' maxMem maxTape F : ℕ}
    (hmaxW : maxMem ≤ W') (hConst : natProgMaxConst prog < W') :
    ∀ (dsts : List ℕ) (donePC p i : ℕ) {fp : ℕ}
      {reg : NReg → ℕ} {mem tape : ℕ → ℕ} {fr : Array ℕ} {retVals : List ℕ}
      {B : ℕ} {Post : NatState → Prop},
      NatCodeAt prog p (emitRecvRetsAux donePC p i dsts) →
      donePC = p + 18 * dsts.length →
      reg rFP = fp →
      reg rT2 = i + retVals.length →
      6 * (fp + F) ≤ maxMem →
      6 * (i + retVals.length) + 5 < maxMem →
      fr.size = F →
      (∀ d ∈ dsts, d < F) →
      (∀ j (hj : j < retVals.length), mem (6 * (i + j + 1) + 5) = retVals[j]) →
      (∀ v ∈ retVals, v < W') →
      (∀ x < F, mem (6 * (fp + x) + 0) = fr.getD x 0) →
      (∀ (reg' : NReg → ℕ) (mem' : ℕ → ℕ),
        (∀ r : NReg, r ≠ rT0 → r ≠ rT1 → r ≠ rT4 → r ≠ rT5 → reg' r = reg r) →
        (∀ x < F, mem' (6 * (fp + x) + 0) = (arraySetMany fr dsts retVals).getD x 0) →
        (∀ a, (∀ x < F, a ≠ 6 * (fp + x) + 0) → mem' a = mem a) →
        ∃ stf k,
          NatRun prog W' maxMem maxTape ⟨donePC, reg', mem', tape⟩ stf k ∧
          k ≤ B ∧ Post stf) →
      ∃ stf k,
        NatRun prog W' maxMem maxTape ⟨p, reg, mem, tape⟩ stf k ∧
        k ≤ B + 18 * dsts.length ∧ Post stf := by
  intro dsts
  induction dsts with
  | nil =>
      intro donePC p i fp reg mem tape fr retVals B Post _ hdone _ _ _ _ _ _ _ _ hfr hcont
      subst hdone
      simpa using hcont reg mem (fun _ _ _ _ _ => rfl) hfr (fun _ _ => rfl)
  | cons dst rest ih =>
      intro donePC p i fp reg mem tape fr retVals B Post
        hcode hdone hFP hT2 hfpMem hretMem hsz hdsts hretVals hretW hfr hcont
      have hdst_lt : dst < F := hdsts dst List.mem_cons_self
      have hdst_sz : dst < fr.size := by omega
      have hc0 : prog[p]? = some (.const rT1 i) := hcode.head
      have hc1 : prog[p + 1]? = some (.branchEq rT1 rT2 donePC (p + 2)) := hcode.tail.head
      have hc2 : prog[p + 2]? = some (.const rT1 (i + 1)) := hcode.tail.tail.head
      have hcLoad : NatCodeAt prog (p + 3) (emitLoadLane rT0 rT1 5) := by
        simpa [Nat.add_assoc] using hcode.append_left.append_left.append_right
      have hcStore : NatCodeAt prog (p + 10) (emitStoreLocal rT0 dst) := by
        simpa [emitLoadLane_length, Nat.add_assoc] using hcode.append_left.append_right
      have hcRest : NatCodeAt prog (p + 18) (emitRecvRetsAux donePC (p + 18) (i + 1) rest) := by
        simpa [emitLoadLane_length, emitStoreLocal_length, Nat.add_assoc] using hcode.append_right
      have hi_lt : i < W' := NatCodeAt.const_lt hc0 hConst
      cases retVals with
      | nil =>
          set reg1 := Function.update reg rT1 i
          obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont reg1 mem
            (fun r _ h1 _ _ => Function.update_of_ne h1 _ _) hfr (fun _ _ => rfl)
          refine ⟨stf, k + 2, ?_, by simp; omega, hpost⟩
          refine nstep_const hc0 hi_lt ?_
          exact nstep_branchTrue hc1 (by simp [hT2]) hrun
      | cons v restV =>
          set reg1 := Function.update reg rT1 i
          set reg2 := Function.update reg1 rT1 (i + 1)
          have hne : reg1 rT1 ≠ reg1 rT2 := by
            simp [reg1, hT2]
          have hv_mem : mem (6 * (i + 1) + 5) = v := by
            have h0 := hretVals 0 (by simp)
            simpa only [Nat.add_zero, List.getElem_cons_zero] using h0
          have hv_W : v < W' := hretW v List.mem_cons_self
          have hstep1 := emitLoadLane_sound (W' := W') (maxMem := maxMem) (maxTape := maxTape)
            (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5)
            hcLoad (reg := reg2) (mem := mem) (tape := tape)
            (B := B + 18 * rest.length + 8) (Post := Post)
            (by simp [reg2]; simp only [List.length_cons] at hretMem; omega) hmaxW
            (by simp [reg2, hv_mem, hv_W])
            (fun reg3 hr3_t0 hr3_oth => by
              have hr3_t0' : reg3 rT0 = v := by
                simpa only [reg2, Function.update_self, hv_mem] using hr3_t0
              have hr3_fp : reg3 rFP = fp := by
                rw [hr3_oth rFP (by decide) (by decide) (by decide)]
                simp only [reg2, reg1, Function.update_of_ne (by decide : rFP ≠ rT1)]
                exact hFP
              have hstep2 := emitStoreLocal_sound (W' := W') (maxMem := maxMem) (maxTape := maxTape)
                (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5)
                hcStore (reg := reg3) (mem := mem) (tape := tape)
                (B := B + 18 * rest.length) (Post := Post)
                (by rw [hr3_fp]; omega) hmaxW
                (fun reg4 hr4_oth => by
                  set mem1 := Function.update mem (6 * (fp + dst) + 0) v
                  set fr1 := fr.set dst v hdst_sz
                  have hrec := ih donePC (p + 18) (i + 1) (fp := fp)
                    (reg := reg4) (mem := mem1) (tape := tape) (fr := fr1) (retVals := restV)
                    (B := B) (Post := Post) hcRest
                    (by simp only [List.length_cons] at hdone; omega)
                    (by rw [hr4_oth rFP (by decide) (by decide), hr3_fp])
                    (by rw [hr4_oth rT2 (by decide) (by decide),
                          hr3_oth rT2 (by decide) (by decide) (by decide)]
                        simp only [reg2, reg1, Function.update_of_ne (by decide : rT2 ≠ rT1),
                          List.length_cons] at hT2 ⊢
                        omega)
                    hfpMem (by simp only [List.length_cons] at hretMem; omega)
                    (by simp [fr1, hsz])
                    (fun d hd => hdsts d (List.mem_cons_of_mem _ hd))
                    (fun j hj => by
                      dsimp only [mem1]
                      rw [Function.update_of_ne (by omega)]
                      have h := hretVals (j + 1) (by simp; omega)
                      have heq : i + (j + 1) + 1 = i + 1 + j + 1 := by omega
                      simpa [heq] using h)
                    (fun u hu => hretW u (List.mem_cons_of_mem _ hu))
                    (fun x hx => by
                      by_cases hxd : x = dst
                      · subst hxd; simp [mem1, fr1]
                      · dsimp only [mem1, fr1]
                        rw [Function.update_of_ne (by omega), hfr x hx,
                          array_getD_set_ne_zero _ _ _ hxd])
                    (fun reg' mem' hreg' hfr' hoth' => by
                      refine hcont reg' mem'
                        (fun r h0 h1 h4 h5 => by
                          rw [hreg' r h0 h1 h4 h5, hr4_oth r h4 h5, hr3_oth r h0 h4 h5]
                          simp [reg2, reg1, h1])
                        (fun x hx => by
                          simpa [arraySetMany, hdst_sz, fr1] using hfr' x hx)
                        (fun a ha => by
                          rw [hoth' a ha]
                          exact Function.update_of_ne (ha dst hdst_lt) _ _))
                  rcases hrec with ⟨stf, k, hrun, hk, hpost⟩
                  have hmem_eq : Function.update mem (6 * (reg3 rFP + dst)) (reg3 rT0) = mem1 := by
                    rw [hr3_fp, hr3_t0']; rfl
                  rw [hmem_eq]
                  exact ⟨stf, k, hrun, hk, hpost⟩)
              exact hstep2)
          rcases hstep1 with ⟨stf, k, hrun, hk, hpost⟩
          refine ⟨stf, k + 3, ?_, by simp; omega, hpost⟩
          refine nstep_const hc0 hi_lt ?_
          refine nstep_branchFalse hc1 hne ?_
          refine nstep_const hc2 (NatCodeAt.const_lt hc2 hConst) hrun

theorem retDispatch_sound {bp : BlockProg} {W' maxMem maxTape : ℕ}
    (hConst : natProgMaxConst (compileNat bp) < W') :
    ∀ (rt : List ℕ) (site rs target : ℕ)
      {reg : NReg → ℕ} {mem tape : ℕ → ℕ}
      {B : ℕ} {Post : NatState → Prop},
      NatCodeAt (compileNat bp) (retDispatchPC bp + 2 * site)
        (emitRetDispatchAux bp (retDispatchPC bp) site rt) →
      rt[rs]? = some target →
      reg rRetSite = site + rs →
      (∀ reg' : NReg → ℕ,
        (∀ r : NReg, r ≠ rT0 → reg' r = reg r) →
        ∃ stf k,
          NatRun (compileNat bp) W' maxMem maxTape ⟨blockPC bp target, reg', mem, tape⟩ stf k ∧
          k ≤ B ∧ Post stf) →
      ∃ stf k,
        NatRun (compileNat bp) W' maxMem maxTape
          ⟨retDispatchPC bp + 2 * site, reg, mem, tape⟩ stf k ∧
        k ≤ B + 2 * (rs + 1) ∧ Post stf := by
  intro rt
  induction rt with
  | nil => intro _ _ _ _ _ _ _ _ _ hget; simp at hget
  | cons t rest ih =>
      intro site rs target reg mem tape B Post hcode hget hRS hcont
      have h0 : (compileNat bp)[retDispatchPC bp + 2 * site]? = some (.const rT0 site) :=
        hcode.head
      have h1 : (compileNat bp)[retDispatchPC bp + 2 * site + 1]? =
          some (.branchEq rRetSite rT0 (blockPC bp t) (retDispatchPC bp + 2 * site + 2)) :=
        hcode.tail.head
      have hsiteW : site < W' := NatCodeAt.const_lt h0 hConst
      cases rs with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          set reg1 := Function.update reg rT0 site
          obtain ⟨stf, k, hrun, hk, hpost⟩ := hcont reg1 (fun r hr => Function.update_of_ne hr _ _)
          refine ⟨stf, k + 2, ?_, by omega, hpost⟩
          refine nstep_const h0 hsiteW ?_
          exact nstep_branchTrue h1 (by simp [hRS]) hrun
      | succ rs' =>
          simp only [List.getElem?_cons_succ] at hget
          set reg1 := Function.update reg rT0 site
          have hrest : NatCodeAt (compileNat bp) (retDispatchPC bp + 2 * (site + 1))
              (emitRetDispatchAux bp (retDispatchPC bp) (site + 1) rest) := by
            have h := hcode.tail.tail
            have hpc : retDispatchPC bp + 2 * site + 1 + 1 =
                retDispatchPC bp + 2 * (site + 1) := by omega
            rwa [hpc] at h
          have hrec := ih (site + 1) rs' target (reg := reg1) (mem := mem) (tape := tape)
            (B := B) (Post := Post) hrest hget
            (by simp only [reg1, Function.update_of_ne (by decide : rRetSite ≠ rT0)]; omega)
            (fun reg' hreg' => hcont reg' (fun r hr => by
              rw [hreg' r hr]; exact Function.update_of_ne hr _ _))
          rcases hrec with ⟨stf, k, hrun, hk, hpost⟩
          refine ⟨stf, k + 2, ?_, by omega, hpost⟩
          refine nstep_const h0 hsiteW ?_
          refine nstep_branchFalse h1
            (by simp only [Function.update_of_ne (by decide : rRetSite ≠ rT0),
                  Function.update_self]; omega) ?_
          have hpc : retDispatchPC bp + 2 * site + 2 = retDispatchPC bp + 2 * (site + 1) := by
            omega
          rwa [hpc]

theorem haltEpilogueLoop_sound {bp : BlockProg} {W' maxMem maxTape : ℕ}
    (hmaxW : maxMem ≤ W') (htapeW : maxTape ≤ W')
    (outS : List ℕ) (base : ℕ) (hBase3 : 3 ≤ base)
    (hOutMem : 6 * outS.length + 3 ≤ maxMem)
    (hOutTape : base + 3 * outS.length < maxTape)
    (hOutW : ∀ v ∈ outS, v < W') :
    ∀ (rem : ℕ) {j : ℕ} {reg : NReg → ℕ} {mem tape : ℕ → ℕ},
      (_hj_rem : j + rem = outS.length) →
      reg rOne = 1 →
      reg rZero = 0 →
      reg rOutCnt = outS.length →
      reg rT0 = j →
      reg rInPtr = base + 3 * j →
      (∀ idx (hidx : idx < outS.length), mem (6 * idx + 3) = outS[idx]) →
      ∃ stf k,
        NatRun (compileNat bp) W' maxMem maxTape ⟨haltEpiloguePC bp + 1, reg, mem, tape⟩ stf k ∧
        k ≤ 16 * rem + 2 ∧
        (∀ i < base + 3 * j, stf.tape i = tape i) ∧
        (∀ idx (hidx : idx < rem),
          stf.tape (base + 3 * (j + idx)) = 1 ∧
          stf.tape (base + 3 * (j + idx) + 1) = outS[j + idx]'(by omega) ∧
          stf.tape (base + 3 * (j + idx) + 2) = 0) ∧
        (∀ i, base + 3 * (j + rem) ≤ i → stf.tape i = tape i) := by
  have hep := compileNat_codeAt_haltEpilogue bp
  set ep := haltEpiloguePC bp
  have hbr : (compileNat bp)[ep + 1]? = some (.branchEq rT0 rOutCnt (ep + 17) (ep + 2)) :=
    hep.tail.head
  have hload : NatCodeAt (compileNat bp) (ep + 2) (emitLoadLane rT1 rT0 3) := by
    simpa [Nat.add_assoc] using hep.append_left.append_right
  have htail := hep.append_right
  have hs0 : (compileNat bp)[ep + 9]? = some (.storeTape rInPtr rOne) := by
    simpa [emitLoadLane_length, Nat.add_assoc] using htail.head
  have ha0 : (compileNat bp)[ep + 10]? = some (.bin .add rInPtr rInPtr rOne) := by
    simpa [emitLoadLane_length, Nat.add_assoc] using htail.tail.head
  have hs1 : (compileNat bp)[ep + 11]? = some (.storeTape rInPtr rT1) := by
    simpa [emitLoadLane_length, Nat.add_assoc] using htail.tail.tail.head
  have ha1 : (compileNat bp)[ep + 12]? = some (.bin .add rInPtr rInPtr rOne) := by
    simpa [emitLoadLane_length, Nat.add_assoc] using htail.tail.tail.tail.head
  have hs2 : (compileNat bp)[ep + 13]? = some (.storeTape rInPtr rZero) := by
    simpa [emitLoadLane_length, Nat.add_assoc] using htail.tail.tail.tail.tail.head
  have ha2 : (compileNat bp)[ep + 14]? = some (.bin .add rInPtr rInPtr rOne) := by
    simpa [emitLoadLane_length, Nat.add_assoc] using htail.tail.tail.tail.tail.tail.head
  have haj : (compileNat bp)[ep + 15]? = some (.bin .add rT0 rT0 rOne) := by
    simpa [emitLoadLane_length, Nat.add_assoc] using htail.tail.tail.tail.tail.tail.tail.head
  have hjmp : (compileNat bp)[ep + 16]? = some (.jump (ep + 1)) := by
    simpa [emitLoadLane_length, Nat.add_assoc] using htail.tail.tail.tail.tail.tail.tail.tail.head
  have hhalt : (compileNat bp)[ep + 17]? = some .halt := by
    simpa [emitLoadLane_length, Nat.add_assoc] using
      htail.tail.tail.tail.tail.tail.tail.tail.tail.head
  intro rem
  induction rem with
  | zero =>
      intro j reg mem tape hj _ _ hOut hT0 _ _
      refine ⟨⟨ep + 17, reg, mem, tape⟩, 2,
        nstep_branchTrue hbr (by omega) (NatRun.halt _ hhalt),
        by omega, fun _ _ => rfl, fun idx hidx => by omega, fun _ _ => rfl⟩
  | succ rem' ih =>
      intro j reg mem tape hj hOne hZero hOut hT0 hInPtr hmem
      have hj_lt : j < outS.length := by omega
      have hne : reg rT0 ≠ reg rOutCnt := by omega
      set v := outS[j]
      have hv_mem : mem (6 * j + 3) = v := hmem j hj_lt
      have hv_W : v < W' := hOutW v (List.getElem_mem hj_lt)
      have hstep := emitLoadLane_sound (by decide : rT1 ≠ rT4) (by decide : rT1 ≠ rT5)
        hload (reg := reg) (mem := mem) (tape := tape)
        (B := 16 * rem' + 10)
        (Post := fun stf =>
          (∀ i < base + 3 * j, stf.tape i = tape i) ∧
          (∀ idx (hidx : idx < rem' + 1),
            stf.tape (base + 3 * (j + idx)) = 1 ∧
            stf.tape (base + 3 * (j + idx) + 1) = outS[j + idx]'(by omega) ∧
            stf.tape (base + 3 * (j + idx) + 2) = 0) ∧
          (∀ i, base + 3 * (j + (rem' + 1)) ≤ i → stf.tape i = tape i))
        (by rw [hT0]; omega) hmaxW (by rw [hT0, hv_mem]; exact hv_W)
        (fun reg1 hr1_t1 hr1_oth => by
          have hr1_one : reg1 rOne = 1 := by
            rw [hr1_oth rOne (by decide) (by decide) (by decide)]; exact hOne
          have hr1_zero : reg1 rZero = 0 := by
            rw [hr1_oth rZero (by decide) (by decide) (by decide)]; exact hZero
          have hr1_out : reg1 rOutCnt = outS.length := by
            rw [hr1_oth rOutCnt (by decide) (by decide) (by decide)]; exact hOut
          have hr1_t0 : reg1 rT0 = j := by
            rw [hr1_oth rT0 (by decide) (by decide) (by decide)]; exact hT0
          have hr1_in : reg1 rInPtr = base + 3 * j := by
            rw [hr1_oth rInPtr (by decide) (by decide) (by decide)]; exact hInPtr
          have hr1_t1' : reg1 rT1 = v := by rw [hr1_t1, hT0, hv_mem]
          set p0 := base + 3 * j
          set tape1 := Function.update tape p0 1
          set reg2 := Function.update reg1 rInPtr (p0 + 1)
          set tape2 := Function.update tape1 (p0 + 1) v
          set reg3 := Function.update reg2 rInPtr (p0 + 2)
          set tape3 := Function.update tape2 (p0 + 2) 0
          set reg4 := Function.update reg3 rInPtr (p0 + 3)
          set reg5 := Function.update reg4 rT0 (j + 1)
          obtain ⟨stf, k, hrun, hk, hpre, hpost, htail'⟩ := ih (j := j + 1) (reg := reg5)
            (mem := mem) (tape := tape3) (by omega)
            (by simp [reg5, reg4, reg3, reg2, hr1_one])
            (by simp [reg5, reg4, reg3, reg2, hr1_zero])
            (by simp [reg5, reg4, reg3, reg2, hr1_out])
            (by simp [reg5])
            (by simp [reg5, reg4, p0]; omega)
            hmem
          refine ⟨stf, k + 8, ?_, by omega, ?_, ?_, ?_⟩
          · have hpc9 : ep + 2 + 7 = ep + 9 := by omega
            rw [hpc9]
            refine nstep_storeTape (maxTape := maxTape) (reg := reg1) hs0
              (by rw [hr1_in]; omega) (by rw [hr1_in]; omega) ?_
            rw [hr1_in, hr1_one]
            refine nstep_bin ha0 (v := p0 + 1)
              (by simp [NatBinOp.eval, hr1_in, hr1_one, p0]; omega) ?_
            have hr2_in : reg2 rInPtr = p0 + 1 := by simp [reg2]
            have hr2_t1 : reg2 rT1 = v := by simp [reg2, hr1_t1']
            refine nstep_storeTape (maxTape := maxTape) (reg := reg2) hs1
              (by rw [hr2_in]; omega) (by rw [hr2_in]; omega) ?_
            rw [hr2_in, hr2_t1]
            refine nstep_bin ha1 (v := p0 + 2)
              (by simp [NatBinOp.eval, reg2, hr1_one, p0]; omega) ?_
            have hr3_in : reg3 rInPtr = p0 + 2 := by simp [reg3]
            have hr3_zero : reg3 rZero = 0 := by simp [reg3, reg2, hr1_zero]
            refine nstep_storeTape (maxTape := maxTape) (reg := reg3) hs2
              (by rw [hr3_in]; omega) (by rw [hr3_in]; omega) ?_
            rw [hr3_in, hr3_zero]
            refine nstep_bin ha2 (v := p0 + 3)
              (by simp [NatBinOp.eval, reg3, reg2, hr1_one, p0]; omega) ?_
            refine nstep_bin haj (v := j + 1)
              (by simp [NatBinOp.eval, reg3, reg2, hr1_t0, hr1_one]; omega) ?_
            exact nstep_jump hjmp hrun
          · intro i hi
            rw [hpre i (by omega)]
            simp [tape3, tape2, tape1, p0, show i ≠ base + 3 * j + 2 by omega,
              show i ≠ base + 3 * j + 1 by omega, show i ≠ base + 3 * j by omega]
          · intro idx hidx
            cases idx with
            | zero =>
                have hp0 : base + 3 * (j + 0) = p0 := by omega
                rw [hp0]
                refine ⟨?_, ?_, ?_⟩
                · rw [hpre p0 (by omega)]
                  simp [tape3, tape2, tape1, p0]
                · rw [hpre (p0 + 1) (by omega)]
                  simp [tape3, tape2, p0, v]
                · rw [hpre (p0 + 2) (by omega)]
                  simp [tape3, p0]
            | succ idx' =>
                have h := hpost idx' (by omega)
                have heq : j + 1 + idx' = j + (idx' + 1) := by omega
                simpa [heq] using h
          · intro i hi
            rw [htail' i (by omega)]
            simp [tape3, tape2, tape1, p0, show i ≠ base + 3 * j + 2 by omega,
              show i ≠ base + 3 * j + 1 by omega, show i ≠ base + 3 * j by omega])
      rcases hstep with ⟨stf, k, hrun, hk, hpre, hpost, htail'⟩
      refine ⟨stf, k + 1, nstep_branchFalse hbr hne hrun, by omega, hpre, hpost, htail'⟩

end Formalgo.Lib.IR.Arena
