import Formalgo.Lib.IR.Pass2.Contract

/-!
# Call, return and result transfer

LLM-generated; not checked by a human.
-/

namespace Formalgo.Lib.IR.Arena

variable {bp : BlockProg} {W W' maxMem maxTape : ℕ}
    {inS : List ℕ} {initTape : ℕ → ℕ}
    {mF mH mO mM : ℕ}

private theorem callFrame_invariant {st : BlockState} {ns : NatState} {k : ℕ}
    {newFr : Array ℕ} {retSite calleePC : ℕ} {reg : NReg → ℕ} {mem : ℕ → ℕ}
    (hSim : SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM (k + 1) st ns)
    (hrs : retSite < bp.retTable.length)
    (hsize : newFr.size = bp.initFrame)
    (hval : ∀ x < bp.initFrame, newFr.getD x 0 < W)
    (hfp : reg rFP = st.frames.length * (bp.initFrame + 2))
    (hsp : reg rSP = reg rFP + bp.initFrame)
    (hreg : ∀ r : NReg, r ≠ rFP → r ≠ rSP → r ≠ rT0 → r ≠ rT1 →
      r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → r ≠ rT5 → reg r = ns.reg r)
    (hpreserved : ∀ a, a < 6 * ((st.frames.length - 1) * (bp.initFrame + 2) + bp.initFrame) →
      mem a = ns.mem a)
    (hlinkFP : mem (6 * ((st.frames.length - 1) * (bp.initFrame + 2) + bp.initFrame) + 0) =
      (st.frames.length - 1) * (bp.initFrame + 2))
    (hlinkRS : mem (6 * (((st.frames.length - 1) * (bp.initFrame + 2) + bp.initFrame) + 1) + 0) =
      retSite)
    (hnon0 : ∀ a, a % 6 ≠ 0 → mem a = ns.mem a)
    (hnew : ∀ x < bp.initFrame,
      mem (6 * (st.frames.length * (bp.initFrame + 2) + x) + 0) = newFr.getD x 0) :
    SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k
      { st with pc := calleePC, frames := (newFr, some retSite) :: st.frames }
      ⟨blockPC bp calleePC, reg, mem, ns.tape⟩ := by
  let d := st.frames.length
  let F := bp.initFrame
  have hd : 1 ≤ d := List.length_pos_of_ne_nil hSim.hFramesNonEmpty
  have hmul : d * (F + 2) = (d - 1) * (F + 2) + (F + 2) := by
    have heq : d = (d - 1) + 1 := by omega
    conv_lhs => rw [heq]
    exact Nat.succ_mul _ _
  refine
    { hpc := rfl
      hOne := (hreg rOne (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hSim.hOne
      hZero := (hreg rZero (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hSim.hZero
      hFramesNonEmpty := List.cons_ne_nil _ _
      hFramesShape := ?_
      hFP := by simpa only [List.length_cons, Nat.add_sub_cancel] using hfp
      hSP := hsp
      hLane0Locals := ?_
      hLane0Links := ?_
      hNextBlk := (hreg rNextBlk (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hSim.hNextBlk
      hHP := (hreg rHP (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hSim.hHP
      hLane1 := fun b hb => (hnon0 _ (by omega)).trans (hSim.hLane1 b hb)
      hLane2 := fun b hb => ⟨(hnon0 _ (by omega)).trans (hSim.hLane2 b hb).1,
        fun i hi => (hnon0 _ (by omega)).trans ((hSim.hLane2 b hb).2 i hi)⟩
      hOutCnt := (hreg rOutCnt (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hSim.hOutCnt
      hOutLt := hSim.hOutLt
      hLane3 := fun j hj => (hnon0 _ (by omega)).trans (hSim.hLane3 j hj)
      hMarkSP := (hreg rMarkSP (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hSim.hMarkSP
      hMarksMono := hSim.hMarksMono
      hMarksLe := hSim.hMarksLe
      hLane4 := fun idx hidx => ⟨(hnon0 _ (by omega)).trans (hSim.hLane4 idx hidx).1,
        (hnon0 _ (by omega)).trans (hSim.hLane4 idx hidx).2⟩
      hRetLen := hSim.hRetLen
      hRetLt := hSim.hRetLt
      hLane5Len := (hnon0 _ (by decide)).trans hSim.hLane5Len
      hLane5Vals := fun i hi => (hnon0 _ (by omega)).trans (hSim.hLane5Vals i hi)
      hInLen := hSim.hInLen
      hInDrop := hSim.hInDrop
      hInPtr := (hreg rInPtr (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hSim.hInPtr
      hTape := hSim.hTape
      hBudgetFrames := by
        dsimp only
        simp only [List.length_cons]
        have := hSim.hBudgetFrames
        omega
      hBudgetHeap := by dsimp only; have := hSim.hBudgetHeap; omega
      hBudgetOut := by dsimp only; have := hSim.hBudgetOut; omega
      hBudgetMarks := by dsimp only; have := hSim.hBudgetMarks; omega }
  · intro j hj
    dsimp only at hj ⊢
    have hj' : j < d + 1 := hj
    by_cases htop : j = d
    · subst j
      simpa only [d, reverse_top_eq] using
        (show newFr.size = F ∧ (∀ x < F, newFr.getD x 0 < W) ∧
          (d = 0 → (some retSite : Option ℕ) = none) ∧
          (0 < d → ∃ rs, some retSite = some rs ∧ rs < bp.retTable.length) from
          ⟨hsize, hval, by omega, fun _ => ⟨retSite, rfl, hrs⟩⟩)
    · have hjlt : j < st.frames.length := by change j < d; omega
      simpa only [reverse_lt_eq _ _ hjlt] using hSim.hFramesShape j hjlt
  · intro j hj
    dsimp only at hj ⊢
    intro x hx
    have hj' : j < d + 1 := hj
    by_cases htop : j = d
    · subst j
      simpa only [d, reverse_top_eq] using hnew x hx
    · have hjlt : j < d := by omega
      have hlt : j * (F + 2) + x < (d - 1) * (F + 2) + F := by
        change x < F at hx
        have hle : j * (F + 2) ≤ (d - 1) * (F + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      rw [hpreserved _ (by change 6 * (j * (F + 2) + x) + 0 <
        6 * ((d - 1) * (F + 2) + F); omega)]
      simpa only [reverse_lt_eq _ _ hjlt] using hSim.hLane0Locals j hjlt x hx
  · intro j hj hjpos
    dsimp only at hj ⊢
    have hj' : j < d + 1 := hj
    by_cases htop : j = d
    · subst j
      have heqFP : d * (F + 2) - 2 = (d - 1) * (F + 2) + F := by omega
      have heqRS : d * (F + 2) - 1 = (d - 1) * (F + 2) + F + 1 := by omega
      simp only [show bp.initFrame = F from rfl]
      rw [heqFP]
      refine ⟨hlinkFP, ?_⟩
      intro rs hrs'
      simp only [d, reverse_top_eq, Option.some.injEq] at hrs'
      subst rs
      rw [heqRS]
      exact hlinkRS
    · have hjlt : j < d := by omega
      have hle : j * (F + 2) ≤ (d - 1) * (F + 2) := Nat.mul_le_mul_right _ (by omega)
      have hge : 2 ≤ j * (F + 2) := by
        have := Nat.mul_le_mul_right (F + 2) hjpos
        omega
      have hkeep (i : ℕ) (hi : i = 1 ∨ i = 2) :
          mem (6 * (j * (F + 2) - i) + 0) =
            ns.mem (6 * (j * (F + 2) - i) + 0) :=
        hpreserved _ (by change 6 * (j * (F + 2) - i) + 0 <
          6 * ((d - 1) * (F + 2) + F); omega)
      rw [hkeep 2 (Or.inr rfl), hkeep 1 (Or.inl rfl)]
      simpa only [reverse_lt_eq _ _ hjlt] using hSim.hLane0Links j hjlt hjpos

theorem sim_callFrame (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    {argSrcs : List ℕ} {argDsts : List ℕ}
    {calleeFrame retSite calleePC : ℕ}
    {st stf : BlockState} {k : ℕ}
    (hget : bp.code[st.pc]? = some (.callFrame argSrcs argDsts calleeFrame retSite calleePC))
    (ih : Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      { (({ st with
            frames := (Array.replicate calleeFrame 0, some retSite) :: st.frames }).setLocals
            argDsts (argSrcs.map st.getLocal)) with pc := calleePC }
        stf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM st stf (k + 1) := by
  unfold Simulates at *
  have hwfF := lim.hwfF
  have hWW' := lim.hWW'
  have hmaxW := lim.hmaxW
  have hConst := lim.hConst
  have hMF := lim.hMF
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .callFrame argSrcs argDsts calleeFrame retSite calleePC :=
    (List.getElem?_eq_some_iff.mp hget).2
  have hwf : calleeFrame = bp.initFrame ∧
      (∀ s ∈ argSrcs, s < bp.initFrame) ∧ (∀ d ∈ argDsts, d < bp.initFrame) := by
    have h := hwfF bp.code[st.pc] (List.getElem_mem hlt); rw [hins] at h; exact h
  have hwfT := lim.hwfT
  have hW1 := lim.hW1
  have hwfTar : retSite < bp.retTable.length ∧ calleePC < bp.code.length := by
    have h := hwfT bp.code[st.pc] (List.getElem_mem hlt); rw [hins] at h; exact h
  have harity : min argSrcs.length argDsts.length ≤ maxCallRetArity bp := by
    have h := arity_le_maxCallRetArity (List.getElem_mem hlt)
    simpa [hins, instrArity] using h
  rcases hwf with ⟨hcalF, hsrcs, hdsts⟩
  subst hcalF
  obtain ⟨fr, _, _, _, _, hfr_lt, hfr_mem, hfr_get⟩ := sim_top_frame hSim
  set F := bp.initFrame
  set d := st.frames.length
  have hd_pos : 1 ≤ d := List.length_pos_of_ne_nil hSim.hFramesNonEmpty
  have hd_le : d + 1 ≤ mF := by have := hSim.hBudgetFrames; omega
  set oldFP := (d - 1) * (F + 2)
  set oldSP := oldFP + F
  set newFP := d * (F + 2)
  have hnewFP_eq : oldSP + 2 = newFP := by
    have hmul : d * (F + 2) = (d - 1) * (F + 2) + (F + 2) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this]
      exact Nat.succ_mul _ _
    omega
  have hnewSP_bound : 6 * (newFP + F) ≤ maxMem := by
    have h1 : (d + 1) * (F + 2) ≤ mF * (F + 2) := Nat.mul_le_mul_right _ hd_le
    have h2 : (d + 1) * (F + 2) = d * (F + 2) + (F + 2) := Nat.succ_mul _ _
    omega
  have hc : NatCodeAt (compileNat bp) ns.pc
      (emitStoreLane rSP rFP 0 ++
       ([.bin .add rT0 rSP rOne, .const rT1 retSite] ++
       (emitStoreLane rT0 rT1 0 ++
       ([.bin .add rT0 rT0 rOne, .copy rT1 rZero, .const rT2 F, .copy rT3 rT0] ++
       (([.branchEq rT1 rT2 (ns.pc + 31) (ns.pc + 21)] ++
         emitStoreLane rT3 rZero 0 ++
         [.bin .add rT3 rT3 rOne, .bin .add rT1 rT1 rOne, .jump (ns.pc + 20)]) ++
       (emitCopyArgs (List.zip argSrcs argDsts) ++
        [.copy rFP rT0, .copy rSP rT3, .jump (blockPC bp calleePC)])))))) := by
    rw [hSim.hpc]
    simpa only [hins, lowerInstr, List.append_assoc, List.cons_append, List.nil_append] using
      compileNat_codeAt_instr bp hlt
  have hcSaveFP := hc.append_left
  have hcAfterFP := hc.append_right
  have hcAddSP1 := hcAfterFP.append_left.head
  have hcConstRS := hcAfterFP.append_left.tail.head
  have hcBeforeRS := hcAfterFP.append_right
  have hcSaveRS : NatCodeAt (compileNat bp) (ns.pc + 9) (emitStoreLane rT0 rT1 0) := by
    simpa [emitStoreLane_length, Nat.add_assoc] using hcBeforeRS.append_left
  have hcAfterRS := hcBeforeRS.append_right
  have hcSetup := hcAfterRS.append_left
  have hcAddSP2 : (compileNat bp)[ns.pc + 16]? = some (.bin .add rT0 rT0 rOne) := by
    simpa [emitStoreLane_length, Nat.add_assoc] using hcSetup.head
  have hcClrI : (compileNat bp)[ns.pc + 17]? = some (.copy rT1 rZero) := by
    simpa [emitStoreLane_length, Nat.add_assoc] using hcSetup.tail.head
  have hcConstF : (compileNat bp)[ns.pc + 18]? = some (.const rT2 F) := by
    simpa [emitStoreLane_length, Nat.add_assoc] using hcSetup.tail.tail.head
  have hcCopyP : (compileNat bp)[ns.pc + 19]? = some (.copy rT3 rT0) := by
    simpa [emitStoreLane_length, Nat.add_assoc] using hcSetup.tail.tail.tail.head
  have hcBeforeLoop := hcAfterRS.append_right
  have hcZeroLoop : NatCodeAt (compileNat bp) (ns.pc + 20)
      ([.branchEq rT1 rT2 (ns.pc + 31) (ns.pc + 21)] ++
       emitStoreLane rT3 rZero 0 ++
       [.bin .add rT3 rT3 rOne, .bin .add rT1 rT1 rOne, .jump (ns.pc + 20)]) := by
    simpa [emitStoreLane_length, Nat.add_assoc] using hcBeforeLoop.append_left
  have hcAfterLoop := hcBeforeLoop.append_right
  have hcCopyArgs : NatCodeAt (compileNat bp) (ns.pc + 31)
      (emitCopyArgs (List.zip argSrcs argDsts)) := by
    simpa [emitStoreLane_length, Nat.add_assoc] using hcAfterLoop.append_left
  have hcEnd := hcAfterLoop.append_right
  have hcSetFP : (compileNat bp)[ns.pc + 31 + 17 * min argSrcs.length argDsts.length]? =
      some (.copy rFP rT0) := by
    simpa [emitStoreLane_length, emitCopyArgs_length, List.length_zip, Nat.add_assoc] using
      hcEnd.head
  have hcSetSP : (compileNat bp)[ns.pc + 31 + 17 * min argSrcs.length argDsts.length + 1]? =
      some (.copy rSP rT3) := by
    simpa [emitStoreLane_length, emitCopyArgs_length, List.length_zip, Nat.add_assoc] using
      hcEnd.tail.head
  have hcJmpCal : (compileNat bp)[ns.pc + 31 + 17 * min argSrcs.length argDsts.length + 2]? =
      some (.jump (blockPC bp calleePC)) := by
    simpa [emitStoreLane_length, emitCopyArgs_length, List.length_zip, Nat.add_assoc] using
      hcEnd.tail.tail.head
  have hfp : ns.reg rFP = oldFP := hSim.hFP
  have hsp : ns.reg rSP = oldSP := hSim.hSP.trans (congrArg (· + F) hfp)
  have holdSP_W : oldSP + 1 < W' := by omega
  have hRS_W : retSite < W' := NatCodeAt.const_lt hcConstRS hConst
  have hF_W : F < W' := NatCodeAt.const_lt hcConstF hConst
  have hstep := emitStoreLane_sound (by decide : rFP ≠ rT4) (by decide : rFP ≠ rT5) hcSaveFP
    (maxTape := maxTape) (reg := ns.reg) (mem := ns.mem) (tape := ns.tape)
    (B := S * k + 16 * st.outStream.length + 4 + 11 * F +
      17 * min argSrcs.length argDsts.length + 17)
    (Post := FinalTapeOK inS initTape stf)
    (by rw [hsp]; omega) hmaxW
    (fun reg1 hr1_oth => by
      set mem1 := Function.update ns.mem (6 * oldSP + 0) oldFP
      have hmem1_eq : Function.update ns.mem (6 * ns.reg rSP + 0) (ns.reg rFP) = mem1 := by
        rw [hsp, hfp]
      rw [hmem1_eq]
      have hr1_sp : reg1 rSP = oldSP := by
        rw [hr1_oth rSP (by decide) (by decide), hsp]
      have hr1_one : reg1 rOne = 1 := by
        rw [hr1_oth rOne (by decide) (by decide)]; exact hSim.hOne
      set reg2 := Function.update reg1 rT0 (oldSP + 1)
      set reg3 := Function.update reg2 rT1 retSite
      have hstep2 := emitStoreLane_sound (by decide : rT1 ≠ rT4) (by decide : rT1 ≠ rT5)
        hcSaveRS (maxTape := maxTape) (reg := reg3) (mem := mem1) (tape := ns.tape)
        (B := S * k + 16 * st.outStream.length + 4 + 11 * F +
          17 * min argSrcs.length argDsts.length + 8)
        (Post := FinalTapeOK inS initTape stf)
        (by simp [reg3, reg2]; omega) hmaxW
        (fun reg4 hr4_oth => by
          set mem2 := Function.update mem1 (6 * (oldSP + 1) + 0) retSite
          have hmem2_eq : Function.update mem1 (6 * reg3 rT0 + 0) (reg3 rT1) = mem2 := by
            simp [reg3, reg2, mem2]
          rw [hmem2_eq]
          have hr4_t0 : reg4 rT0 = oldSP + 1 := by
            rw [hr4_oth rT0 (by decide) (by decide)]; simp [reg3, reg2]
          have hr4_one : reg4 rOne = 1 := by
            rw [hr4_oth rOne (by decide) (by decide)]; simp [reg3, reg2, hr1_one]
          have hr4_zero : reg4 rZero = 0 := by
            rw [hr4_oth rZero (by decide) (by decide)]
            simp [reg3, reg2, hr1_oth rZero (by decide) (by decide), hSim.hZero]
          set reg5 := Function.update reg4 rT0 newFP
          set reg6 := Function.update reg5 rT1 0
          set reg7 := Function.update reg6 rT2 F
          set reg8 := Function.update reg7 rT3 newFP
          have hloop := zeroFrameLoop_sound (maxTape := maxTape) hcZeroLoop hmaxW hF_W F
            (ptr := newFP) (reg := reg8) (mem := mem2) (tape := ns.tape)
            (B := S * k + 16 * st.outStream.length + 4 +
              17 * min argSrcs.length argDsts.length + 3)
            (Post := FinalTapeOK inS initTape stf)
            (by simp [reg8, reg7, reg6, reg5, hr4_one])
            (by simp [reg8, reg7, reg6, reg5, hr4_zero])
            (by simp [reg8, reg7]) (by simp [reg8, reg7, reg6]) (by simp [reg8])
            (by omega)
            (fun reg9 mem3 hr9_t3 hr9_oth hclr hoth3 => by
              have hr9_fp : reg9 rFP = oldFP := by
                rw [hr9_oth rFP (by decide) (by decide) (by decide) (by decide)]
                simp only [reg8, reg7, reg6, reg5, Function.update_of_ne (by decide : rFP ≠ rT3),
                  Function.update_of_ne (by decide : rFP ≠ rT2),
                  Function.update_of_ne (by decide : rFP ≠ rT1),
                  Function.update_of_ne (by decide : rFP ≠ rT0)]
                rw [hr4_oth rFP (by decide) (by decide)]
                simp only [reg3, reg2, Function.update_of_ne (by decide : rFP ≠ rT1),
                  Function.update_of_ne (by decide : rFP ≠ rT0)]
                rw [hr1_oth rFP (by decide) (by decide), hfp]
              have hr9_t0 : reg9 rT0 = newFP := by
                rw [hr9_oth rT0 (by decide) (by decide) (by decide) (by decide)]
                simp [reg8, reg7, reg6, reg5]
              have hold_vals : ∀ s ∈ argSrcs, mem3 (6 * (oldFP + s) + 0) = st.getLocal s := by
                intro s hs
                have hsF : s < F := hsrcs s hs
                rw [hoth3 _ (fun i _ => by omega)]
                dsimp only [mem2, mem1]
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                rw [hfr_get s hsF]
                simpa only [hfp] using hfr_mem s hsF
              have hcopy := emitCopyArgs_sound (maxTape := maxTape) (F := F) hmaxW argSrcs argDsts
                (pc := ns.pc + 31) (oldFP := oldFP) (newFP := newFP)
                (reg := reg9) (mem := mem3) (tape := ns.tape)
                (calFr := Array.replicate F 0)
                (B := S * k + 16 * st.outStream.length + 4 + 3)
                (Post := FinalTapeOK inS initTape stf)
                hcCopyArgs hr9_fp hr9_t0 (by omega) hnewSP_bound Array.size_replicate
                hsrcs hdsts
                (fun s hs => by
                  rw [hold_vals s hs, hfr_get s (hsrcs s hs)]
                  exact lt_of_lt_of_le (hfr_lt s (hsrcs s hs)) hWW')
                (fun x hx => by rw [hclr x hx, array_getD_replicate_zero])
                (fun reg10 mem4 hr10_oth hcal4 hoth4 => by
                  have hr10_t0 : reg10 rT0 = newFP := by
                    rw [hr10_oth rT0 (by decide) (by decide) (by decide) (by decide), hr9_t0]
                  have hr10_t3 : reg10 rT3 = newFP + F := by
                    rw [hr10_oth rT3 (by decide) (by decide) (by decide) (by decide), hr9_t3]
                  set reg11 := Function.update reg10 rFP newFP
                  set reg12 := Function.update reg11 rSP (newFP + F)
                  have hr12_state (r : NReg) (hfp : r ≠ rFP) (hsp : r ≠ rSP)
                      (h0 : r ≠ rT0) (h1 : r ≠ rT1) (h2 : r ≠ rT2) (h3 : r ≠ rT3)
                      (h4 : r ≠ rT4) (h5 : r ≠ rT5) : reg12 r = ns.reg r := by
                    simp only [reg12, reg11, Function.update_of_ne hsp,
                      Function.update_of_ne hfp]
                    rw [hr10_oth r h1 h2 h4 h5, hr9_oth r h1 h3 h4 h5]
                    simp only [reg8, reg7, reg6, reg5, Function.update_of_ne h3,
                      Function.update_of_ne h2, Function.update_of_ne h1,
                      Function.update_of_ne h0]
                    rw [hr4_oth r h4 h5]
                    simp only [reg3, reg2, Function.update_of_ne h1, Function.update_of_ne h0]
                    exact hr1_oth r h4 h5
                  have hargMap : argSrcs.map (fun s => mem3 (6 * (oldFP + s) + 0)) =
                      argSrcs.map st.getLocal :=
                    List.map_congr_left hold_vals
                  set newFr := arraySetMany (Array.replicate F 0) argDsts
                    (argSrcs.map st.getLocal)
                  have hargLt : ∀ v ∈ argSrcs.map st.getLocal, v < W := by
                    intro v hv
                    rcases List.mem_map.mp hv with ⟨s, hs, rfl⟩
                    rw [hfr_get s (hsrcs s hs)]
                    exact hfr_lt s (hsrcs s hs)
                  have hmem4_non0 : ∀ a, a % 6 ≠ 0 → mem4 a = ns.mem a := by
                    intro a ha
                    rw [hoth4 a (fun x _ => by omega), hoth3 a (fun i _ => by omega)]
                    dsimp only [mem2, mem1]
                    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                  have hpreserved : ∀ a, a < 6 * oldSP → mem4 a = ns.mem a := by
                    intro a ha
                    rw [hoth4 a (fun i _ => by omega), hoth3 a (fun i _ => by omega)]
                    dsimp only [mem2, mem1]
                    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                  have hsavedFP : mem4 (6 * oldSP + 0) = oldFP := by
                    rw [hoth4 _ (fun i _ => by omega), hoth3 _ (fun i _ => by omega)]
                    dsimp only [mem2, mem1]
                    rw [Function.update_of_ne (by omega), Function.update_self]
                  have hsavedRS : mem4 (6 * (oldSP + 1) + 0) = retSite := by
                    rw [hoth4 _ (fun i _ => by omega), hoth3 _ (fun i _ => by omega)]
                    exact Function.update_self _ _ _
                  have hnewLt : ∀ x < F, newFr.getD x 0 < W := by
                    intro x hx
                    exact arraySetMany_lt (Array.replicate F 0) argDsts (argSrcs.map st.getLocal)
                      (fun y _ => by rw [array_getD_replicate_zero]; omega) hargLt x (by simp [hx])
                  have hSim' := callFrame_invariant hSim hwfTar.1
                    (newFr := newFr) (calleePC := calleePC) (reg := reg12) (mem := mem4)
                    (by simp [newFr, arraySetMany_size, F]) hnewLt
                    (by simp [reg12, reg11, newFP, d, F])
                    (by simp [reg12, reg11, newFP, d, F])
                    hr12_state hpreserved hsavedFP hsavedRS hmem4_non0
                    (fun x hx => by simpa only [newFr, hargMap] using hcal4 x hx)
                  simp only [setLocals_eq_arraySetMany] at ih
                  obtain ⟨nf, kn, hrun, hkn, hok⟩ := ih hSim'
                  refine ⟨nf, kn + 3, ?_, by omega, hok⟩
                  refine nstep_copy hcSetFP ?_
                  rw [hr10_t0]
                  refine nstep_copy hcSetSP ?_
                  have hr11_t3 : reg11 rT3 = newFP + F := by simp [reg11, hr10_t3]
                  change NatRun _ _ _ _ ⟨_, Function.update reg11 rSP (reg11 rT3), _, _⟩ _ _
                  rw [hr11_t3]
                  exact nstep_jump hcJmpCal hrun)
              obtain ⟨nf, kn, hrun, hkn, hok⟩ := hcopy
              exact ⟨nf, kn, hrun, by omega, hok⟩)
          rcases hloop with ⟨nf, kn, hrun, hkn, hok⟩
          refine ⟨nf, kn + 4, ?_, by omega, hok⟩
          have hpc16 : ns.pc + 9 + 7 = ns.pc + 16 := by omega
          rw [hpc16]
          refine nstep_bin hcAddSP2 (v := newFP)
            (by simp [NatBinOp.eval, hr4_t0, hr4_one]; omega) ?_
          refine nstep_copy hcClrI ?_
          have hr5_zero : reg5 rZero = 0 := by simp [reg5, hr4_zero]
          change NatRun _ _ _ _ ⟨_, Function.update reg5 rT1 (reg5 rZero), _, _⟩ _ _
          rw [hr5_zero]
          refine nstep_const hcConstF hF_W ?_
          refine nstep_copy hcCopyP ?_
          have hr7_t0 : reg7 rT0 = newFP := by simp [reg7, reg6, reg5]
          change NatRun _ _ _ _ ⟨_, Function.update reg7 rT3 (reg7 rT0), _, _⟩ _ _
          rw [hr7_t0]
          exact hrun)
      rcases hstep2 with ⟨nf, kn, hrun, hkn, hok⟩
      refine ⟨nf, kn + 2, ?_, by omega, hok⟩
      refine nstep_bin hcAddSP1 (v := oldSP + 1)
        (by
          rw [hr1_sp, hr1_one]
          simp only [NatBinOp.eval, if_pos holdSP_W]) ?_
      refine nstep_const hcConstRS hRS_W hrun)
  rcases hstep with ⟨nf, kn, hrun, hkn, hok⟩
  refine ⟨nf, kn, hrun, ?_, hok⟩
  have hmul : S * (k + 1) = S * k + S := Nat.mul_succ S k
  omega

private theorem instructionAt_congr {prog : NatProg} {p q : ℕ} {ins : NatInstr}
    (h : prog[p]? = some ins) (hpq : p = q) : prog[q]? = some ins :=
  hpq ▸ h

private theorem codeAt_congr {prog : NatProg} {p q : ℕ} {code : List NatInstr}
    (h : NatCodeAt prog p code) (hpq : p = q) : NatCodeAt prog q code :=
  hpq ▸ h

private theorem returnSite_lt {rs : ℕ} (hrs : rs < bp.retTable.length)
    (hConst : natProgMaxConst (compileNat bp) < W') : rs < W' := by
  have haux : ∀ (rt : List ℕ) (site i : ℕ),
      i < rt.length →
      (emitRetDispatchAux bp (retDispatchPC bp) site rt)[2 * i]? =
        some (.const rT0 (site + i)) := by
    intro rt
    induction rt with
    | nil => intro _ _ h; cases h
    | cons target rest ih =>
      intro site i hi
      cases i with
      | zero => simp [emitRetDispatchAux]
      | succ i =>
        have hrec := ih (site + 1) i (Nat.lt_of_succ_lt_succ hi)
        have heq : 2 * (i + 1) = 2 + 2 * i := by omega
        have heq' : site + (i + 1) = site + 1 + i := by omega
        simp only [emitRetDispatchAux, heq, heq']
        rw [List.getElem?_append_right (by simp)]
        simpa using hrec
  have hidx : 2 * rs < (emitRetDispatch bp).length := by
    simp only [emitRetDispatch, emitRetDispatchAux_length]
    omega
  have h := haux bp.retTable 0 rs hrs
  change (emitRetDispatch bp)[2 * rs]? = some (.const rT0 (0 + rs)) at h
  rw [List.getElem?_eq_getElem hidx, Nat.zero_add] at h
  have hc := compileNat_codeAt_retDispatch bp (2 * rs) hidx
  exact NatCodeAt.const_lt (hc.trans h) hConst

theorem sim_retFrame (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    {retSrcs : List ℕ} {fr : Array ℕ} {rs : ℕ}
    {rest : List (Array ℕ × Option ℕ)} {target : ℕ}
    {st stf : BlockState} {k : ℕ}
    (hget : bp.code[st.pc]? = some (.retFrame retSrcs))
    (hframes : st.frames = (fr, some rs) :: rest)
    (hrt : bp.retTable[rs]? = some target)
    (hretW : (∀ v ∈ retSrcs.map (fun x => fr.getD x 0), v < W))
    (ih : Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      { st with pc := target, frames := rest, retVals := retSrcs.map (fun x => fr.getD x 0) }
        stf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM st stf (k + 1) := by
  unfold Simulates at *
  have hwfF := lim.hwfF
  have hWW' := lim.hWW'
  have hmaxW := lim.hmaxW
  have hConst := lim.hConst
  have hMF := lim.hMF
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .retFrame retSrcs := (List.getElem?_eq_some_iff.mp hget).2
  have hMR := lim.hMR
  have hsrcs : ∀ s ∈ retSrcs, s < bp.initFrame := by
    have h := hwfF bp.code[st.pc] (List.getElem_mem hlt); rw [hins] at h; exact h
  have harity : retSrcs.length ≤ maxCallRetArity bp := by
    have h := arity_le_maxCallRetArity (List.getElem_mem hlt)
    simpa [hins, instrArity] using h
  set F := bp.initFrame
  have hrest_pos : 0 < rest.length := by
    by_contra h0
    have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hsh0 := hSim.hFramesShape 0 (by simp [hframes])
    simp [hframes, hnil] at hsh0
  have hrest_ne : rest ≠ [] := List.ne_nil_of_length_pos hrest_pos
  have hrs_lt : rs < bp.retTable.length := (List.getElem?_eq_some_iff.mp hrt).1
  have hfp_eq : ns.reg rFP = rest.length * (F + 2) := by
    rw [hSim.hFP]; simp [hframes, F]
  have hfp_ge : 2 ≤ rest.length * (F + 2) := by
    have := Nat.mul_le_mul_right (F + 2) hrest_pos; omega
  have hlinks := hSim.hLane0Links rest.length (by simp [hframes]) hrest_pos
  simp only [hframes, reverse_top_eq] at hlinks
  have hlink_fp : ns.mem (6 * (rest.length * (F + 2) - 2) + 0) =
      (rest.length - 1) * (F + 2) := hlinks.1
  have hlink_rs : ns.mem (6 * (rest.length * (F + 2) - 1) + 0) = rs := hlinks.2 rs rfl
  have hfr_top := sim_top_frame hSim
  rcases hfr_top with ⟨fr', rs', rest', hf', _, hfr_lt, hfr_mem, _⟩
  rw [hframes] at hf'; injection hf' with hhd htl; injection hhd with hfr_eq _; subst hfr_eq
  have hfp_bound : 6 * (ns.reg rFP + F) ≤ maxMem := by
    have hle : st.frames.length ≤ mF := by have := hSim.hBudgetFrames; omega
    have hlen : st.frames.length = rest.length + 1 := by simp [hframes]
    have h1 : (rest.length + 1) * (F + 2) ≤ mF * (F + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (rest.length + 1) * (F + 2) = rest.length * (F + 2) + (F + 2) :=
      Nat.succ_mul _ _
    rw [hfp_eq]; omega
  have hc := compileNat_codeAt_instr bp hlt
  rw [hins] at hc
  have hc0 := hc.append_left
  have hc1 := hc0.append_left
  have hc2 := hc1.append_left
  have hc3 := hc2.append_left
  have hc4 := hc3.append_left
  have hc5 := hc4.append_left
  have hcConstLen : (compileNat bp)[ns.pc]? = some (.const rT0 retSrcs.length) := by
    rw [hSim.hpc]; exact hc5.append_left.singleton
  have hcStLen : NatCodeAt (compileNat bp) (ns.pc + 1) (emitStoreLane rZero rT0 5) := by
    rw [hSim.hpc]; exact hc5.append_right
  have hcSave : NatCodeAt (compileNat bp) (ns.pc + 8) (emitSaveRets 0 retSrcs) := by
    rw [hSim.hpc]
    simpa [emitStoreLane_length, Nat.add_assoc] using hc4.append_right
  set pAfter := ns.pc + 8 + 16 * retSrcs.length
  have hcSub1 : (compileNat bp)[pAfter]? = some (.bin .sub rT0 rFP rOne) := by
    simp only [pAfter, hSim.hpc]
    have h := hc3.append_right.singleton
    simp only [List.length_append, List.length_cons, List.length_nil, emitStoreLane_length,
      emitSaveRets_length] at h
    exact instructionAt_congr h (by omega)
  have hcLdRS : NatCodeAt (compileNat bp) (pAfter + 1) (emitLoadLane rRetSite rT0 0) := by
    simp only [pAfter, hSim.hpc]
    have h := hc2.append_right
    simp only [List.length_append, List.length_cons, List.length_nil, emitStoreLane_length,
      emitSaveRets_length] at h
    exact codeAt_congr h (by omega)
  have hcSub2 : (compileNat bp)[pAfter + 8]? = some (.bin .sub rT0 rT0 rOne) := by
    simp only [pAfter, hSim.hpc]
    have h := hc1.append_right.singleton
    simp only [List.length_append, List.length_cons, List.length_nil, emitStoreLane_length,
      emitSaveRets_length, emitLoadLane_length] at h
    exact instructionAt_congr h (by omega)
  have hcLdFP : NatCodeAt (compileNat bp) (pAfter + 9) (emitLoadLane rFP rT0 0) := by
    simp only [pAfter, hSim.hpc]
    have h := hc0.append_right
    simp only [List.length_append, List.length_cons, List.length_nil, emitStoreLane_length,
      emitSaveRets_length, emitLoadLane_length] at h
    exact codeAt_congr h (by omega)
  have hcEnd := hc.append_right
  have hcConstF : (compileNat bp)[pAfter + 16]? = some (.const rT1 F) := by
    simp only [pAfter, hSim.hpc]
    have h := hcEnd.head
    simp only [List.length_append, List.length_cons, List.length_nil, emitStoreLane_length,
      emitSaveRets_length, emitLoadLane_length] at h
    exact instructionAt_congr h (by omega)
  have hcAddSP : (compileNat bp)[pAfter + 17]? = some (.bin .add rSP rFP rT1) := by
    simp only [pAfter, hSim.hpc]
    have h := hcEnd.tail.head
    simp only [List.length_append, List.length_cons, List.length_nil, emitStoreLane_length,
      emitSaveRets_length, emitLoadLane_length] at h
    exact instructionAt_congr h (by omega)
  have hcJmpDisp : (compileNat bp)[pAfter + 18]? = some (.jump (retDispatchPC bp)) := by
    simp only [pAfter, hSim.hpc]
    have h := hcEnd.tail.tail.head
    simp only [List.length_append, List.length_cons, List.length_nil, emitStoreLane_length,
      emitSaveRets_length, emitLoadLane_length] at h
    exact instructionAt_congr h (by omega)
  have hlenW : retSrcs.length < W' := NatCodeAt.const_lt hcConstLen hConst
  have hFW : F < W' := NatCodeAt.const_lt hcConstF hConst
  set reg1 := Function.update ns.reg rT0 retSrcs.length
  have hstep := emitStoreLane_sound (by decide : rT0 ≠ rT4) (by decide : rT0 ≠ rT5) hcStLen
    (maxTape := maxTape) (reg := reg1) (mem := ns.mem) (tape := ns.tape)
    (B := S * k + 16 * st.outStream.length + 4 + 16 * retSrcs.length +
      2 * bp.retTable.length + 19)
    (Post := FinalTapeOK inS initTape stf)
    (by simp [reg1, hSim.hZero]; omega) hmaxW
    (fun reg2 hr2_oth => by
      set mem1 := Function.update ns.mem (6 * 0 + 5) retSrcs.length
      have hmem1_eq : Function.update ns.mem (6 * reg1 rZero + 5) (reg1 rT0) = mem1 := by
        simp [mem1, reg1, hSim.hZero]
      rw [hmem1_eq]
      have hr2_fp : reg2 rFP = ns.reg rFP := by
        rw [hr2_oth rFP (by decide) (by decide)]; simp [reg1]
      have hsave := emitSaveRets_sound (maxTape := maxTape) (F := F) hmaxW retSrcs 0
        (pc := ns.pc + 8) (fp := ns.reg rFP) (reg := reg2) (mem := mem1) (tape := ns.tape)
        (B := S * k + 16 * st.outStream.length + 4 + 2 * bp.retTable.length + 19)
        (Post := FinalTapeOK inS initTape stf)
        hcSave hr2_fp hfp_bound (by omega) hsrcs
        (fun s hs => by
          dsimp only [mem1]
          rw [Function.update_of_ne (by omega), hfr_mem s (hsrcs s hs)]
          exact lt_of_lt_of_le (hfr_lt s (hsrcs s hs)) hWW')
        (fun reg3 mem2 hr3_oth hsaved hoth2 => by
          have hr3_fp : reg3 rFP = rest.length * (F + 2) := by
            rw [hr3_oth rFP (by decide) (by decide) (by decide) (by decide), hr2_fp, hfp_eq]
          have hr3_one : reg3 rOne = 1 := by
            rw [hr3_oth rOne (by decide) (by decide) (by decide) (by decide),
              hr2_oth rOne (by decide) (by decide)]; simp [reg1, hSim.hOne]
          set reg4 := Function.update reg3 rT0 (rest.length * (F + 2) - 1)
          have hmem2_l0 : ∀ a, a % 6 = 0 → mem2 a = ns.mem a := by
            intro a ha
            rw [hoth2 a (fun j _ => by omega)]
            dsimp only [mem1]
            rw [Function.update_of_ne (by omega)]
          have hmemRS : mem2 (6 * reg4 rT0 + 0) = rs := by
            simp only [reg4, Function.update_self]
            rw [hmem2_l0 _ (by omega), hlink_rs]
          have hld1 := emitLoadLane_sound (maxTape := maxTape) (by decide : rRetSite ≠ rT4)
            (by decide : rRetSite ≠ rT5) hcLdRS (reg := reg4) (mem := mem2) (tape := ns.tape)
            (B := S * k + 16 * st.outStream.length + 4 + 2 * bp.retTable.length + 11)
            (Post := FinalTapeOK inS initTape stf)
            (by simp [reg4]; omega) hmaxW
            (by rw [hmemRS]; exact returnSite_lt hrs_lt hConst)
            (fun reg5 hr5_rs hr5_oth => by
              have hr5_rs' : reg5 rRetSite = rs := by
                exact hr5_rs.trans hmemRS
              have hr5_t0 : reg5 rT0 = rest.length * (F + 2) - 1 := by
                rw [hr5_oth rT0 (by decide) (by decide) (by decide)]; simp [reg4]
              have hr5_one : reg5 rOne = 1 := by
                rw [hr5_oth rOne (by decide) (by decide) (by decide)]; simp [reg4, hr3_one]
              set reg6 := Function.update reg5 rT0 (rest.length * (F + 2) - 2)
              have hmemFP : mem2 (6 * reg6 rT0 + 0) = (rest.length - 1) * (F + 2) := by
                simp only [reg6, Function.update_self]
                rw [hmem2_l0 _ (by omega), hlink_fp]
              have hld2 := emitLoadLane_sound (maxTape := maxTape) (by decide : rFP ≠ rT4)
                (by decide : rFP ≠ rT5) hcLdFP (reg := reg6) (mem := mem2) (tape := ns.tape)
                (B := S * k + 16 * st.outStream.length + 4 + 2 * bp.retTable.length + 3)
                (Post := FinalTapeOK inS initTape stf)
                (by simp [reg6]; omega) hmaxW
                (by rw [hmemFP]
                    have hle : (rest.length - 1) * (F + 2) ≤ rest.length * (F + 2) :=
                      Nat.mul_le_mul_right _ (by omega)
                    omega)
                (fun reg7 hr7_fp hr7_oth => by
                  have hr7_fp' : reg7 rFP = (rest.length - 1) * (F + 2) := by
                    exact hr7_fp.trans hmemFP
                  have hr7_rs : reg7 rRetSite = rs := by
                    rw [hr7_oth rRetSite (by decide) (by decide) (by decide)]
                    simp [reg6, hr5_rs']
                  set reg8 := Function.update reg7 rT1 F
                  set reg9 := Function.update reg8 rSP ((rest.length - 1) * (F + 2) + F)
                  have hdisp := retDispatch_sound (maxTape := maxTape) hConst bp.retTable 0 rs
                    target (reg := reg9) (mem := mem2) (tape := ns.tape)
                    (B := S * k + 16 * st.outStream.length + 4)
                    (Post := FinalTapeOK inS initTape stf)
                    (by simpa only [emitRetDispatch, Nat.mul_zero, Nat.add_zero] using
                      compileNat_codeAt_retDispatch bp) hrt
                    (by simp [reg9, reg8, hr7_rs])
                    (fun reg10 hr10_oth => by
                      have hr10_state (r : NReg) (hfp : r ≠ rFP) (hsp : r ≠ rSP)
                          (hrs : r ≠ rRetSite) (h0 : r ≠ rT0) (h1 : r ≠ rT1)
                          (h4 : r ≠ rT4) (h5 : r ≠ rT5) : reg10 r = ns.reg r := by
                        rw [hr10_oth r h0]
                        simp only [reg9, reg8, Function.update_of_ne hsp,
                          Function.update_of_ne h1]
                        rw [hr7_oth r hfp h4 h5]
                        simp only [reg6, Function.update_of_ne h0]
                        rw [hr5_oth r hrs h4 h5]
                        simp only [reg4, Function.update_of_ne h0]
                        rw [hr3_oth r h0 h1 h4 h5, hr2_oth r h4 h5]
                        simp only [reg1, Function.update_of_ne h0]
                      have hmem2_non5 : ∀ a, a % 6 ≠ 5 → mem2 a = ns.mem a := by
                        intro a ha
                        rw [hoth2 a (fun j _ => by omega)]
                        dsimp only [mem1]
                        rw [Function.update_of_ne (by omega)]
                      have hSim' : SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k
                          { st with
                            pc := target
                            frames := rest
                            retVals := retSrcs.map (fun x => fr.getD x 0) }
                          ⟨blockPC bp target, reg10, mem2, ns.tape⟩ :=
                        { hpc := rfl
                          hOne := by
                            dsimp only
                            rw [hr10_state rOne (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (by decide)]; exact hSim.hOne
                          hZero := by
                            dsimp only
                            rw [hr10_state rZero (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (by decide)]; exact hSim.hZero
                          hFramesNonEmpty := hrest_ne
                          hFramesShape := fun j hj => by
                            dsimp only
                            change j < rest.length at hj
                            have h := hSim.hFramesShape j (by simp [hframes]; omega)
                            simpa only [hframes, reverse_lt_eq _ _ hj] using h
                          hFP := by
                            dsimp only
                            rw [hr10_oth rFP (by decide)]
                            simp only [reg9, reg8, Function.update_of_ne (by decide : rFP ≠ rSP),
                              Function.update_of_ne (by decide : rFP ≠ rT1), hr7_fp', F]
                          hSP := by
                            dsimp only
                            rw [hr10_oth rSP (by decide), hr10_oth rFP (by decide)]
                            simp only [reg9, reg8, Function.update_of_ne (by decide : rFP ≠ rSP),
                              Function.update_of_ne (by decide : rFP ≠ rT1), Function.update_self,
                              hr7_fp', F]
                          hLane0Locals := fun j hj x hx => by
                            dsimp only
                            rw [hmem2_non5 _ (by omega)]
                            change j < rest.length at hj
                            have h := hSim.hLane0Locals j (by simp [hframes]; omega) x hx
                            simpa only [hframes, reverse_lt_eq _ _ hj] using h
                          hLane0Links := fun j hj hjpos => by
                            dsimp only
                            rw [hmem2_non5 _ (by omega), hmem2_non5 _ (by omega)]
                            change j < rest.length at hj
                            have h := hSim.hLane0Links j (by simp [hframes]; omega) hjpos
                            simpa only [hframes, reverse_lt_eq _ _ hj] using h
                          hNextBlk := by
                            dsimp only
                            rw [hr10_state rNextBlk (by decide) (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide)]
                            exact hSim.hNextBlk
                          hHP := by
                            dsimp only
                            rw [hr10_state rHP (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (by decide)]; exact hSim.hHP
                          hLane1 := fun b hb => by
                            dsimp only
                            rw [hmem2_non5 _ (by omega)]; exact hSim.hLane1 b hb
                          hLane2 := fun b hb => by
                            dsimp only
                            refine ⟨?_, fun i hi => ?_⟩
                            · rw [hmem2_non5 _ (by omega)]; exact (hSim.hLane2 b hb).1
                            · rw [hmem2_non5 _ (by omega)]; exact (hSim.hLane2 b hb).2 i hi
                          hOutCnt := by
                            dsimp only
                            rw [hr10_state rOutCnt (by decide) (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide)]
                            exact hSim.hOutCnt
                          hOutLt := hSim.hOutLt
                          hLane3 := fun j hj => by
                            dsimp only
                            rw [hmem2_non5 _ (by omega)]; exact hSim.hLane3 j hj
                          hMarkSP := by
                            dsimp only
                            rw [hr10_state rMarkSP (by decide) (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide)]
                            exact hSim.hMarkSP
                          hMarksMono := hSim.hMarksMono
                          hMarksLe := hSim.hMarksLe
                          hLane4 := fun idx hidx => by
                            dsimp only
                            rw [hmem2_non5 _ (by omega), hmem2_non5 _ (by omega)]
                            exact hSim.hLane4 idx hidx
                          hRetLen := by simp [harity]
                          hRetLt := hretW
                          hLane5Len := by
                            dsimp only
                            rw [hoth2 (6 * 0 + 5) (fun j _ => by omega)]
                            simp [mem1]
                          hLane5Vals := fun i hi => by
                            dsimp only
                            simp only [List.length_map] at hi
                            have hs := hsaved i hi
                            simp only [Nat.zero_add] at hs
                            rw [hs]
                            dsimp only [mem1]
                            rw [Function.update_of_ne (by omega),
                              hfr_mem _ (hsrcs _ (List.getElem_mem hi))]
                            simp
                          hInLen := hSim.hInLen
                          hInDrop := hSim.hInDrop
                          hInPtr := by
                            dsimp only
                            rw [hr10_state rInPtr (by decide) (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide)]; exact hSim.hInPtr
                          hTape := hSim.hTape
                          hBudgetFrames := by
                            dsimp only
                            have := hSim.hBudgetFrames; simp only [hframes, List.length_cons] at *
                            omega
                          hBudgetHeap := by dsimp only; have := hSim.hBudgetHeap; omega
                          hBudgetOut := by dsimp only; have := hSim.hBudgetOut; omega
                          hBudgetMarks := by dsimp only; have := hSim.hBudgetMarks; omega }
                      exact ih hSim')
                  rcases hdisp with ⟨nf, kn, hrun, hkn, hok⟩
                  refine ⟨nf, kn + 3, ?_, by omega, hok⟩
                  have hpc16 : pAfter + 9 + 7 = pAfter + 16 := by omega
                  rw [hpc16]
                  refine nstep_const hcConstF hFW ?_
                  refine nstep_bin hcAddSP (v := (rest.length - 1) * (F + 2) + F)
                    (by
                      change NatBinOp.add.eval W' (reg8 rFP) (reg8 rT1) = _
                      have hle : (rest.length - 1) * (F + 2) ≤ rest.length * (F + 2) :=
                        Nat.mul_le_mul_right _ (by omega)
                      have hval : (rest.length - 1) * (F + 2) + F < W' := by
                        rw [hfp_eq] at hfp_bound
                        omega
                      simp only [NatBinOp.eval, reg8,
                        Function.update_of_ne (by decide : rFP ≠ rT1), Function.update_self,
                        hr7_fp', if_pos hval]) ?_
                  exact nstep_jump hcJmpDisp hrun)
              rcases hld2 with ⟨nf, kn, hrun, hkn, hok⟩
              refine ⟨nf, kn + 1, ?_, by omega, hok⟩
              have hpc8 : pAfter + 1 + 7 = pAfter + 8 := by omega
              rw [hpc8]
              refine nstep_bin hcSub2 (v := rest.length * (F + 2) - 2)
                (by simp only [NatBinOp.eval, hr5_t0, hr5_one]
                    split_ifs with hsub
                    · congr 1
                    · omega) ?_
              exact hrun)
          rcases hld1 with ⟨nf, kn, hrun, hkn, hok⟩
          refine ⟨nf, kn + 1, ?_, by omega, hok⟩
          refine nstep_bin hcSub1 (v := rest.length * (F + 2) - 1)
            (by simp only [NatBinOp.eval, hr3_fp, hr3_one]
                split_ifs with hsub
                · rfl
                · omega) ?_
          exact hrun)
      obtain ⟨nf, kn, hrun, hkn, hok⟩ := hsave
      exact ⟨nf, kn, hrun, by omega, hok⟩)
  rcases hstep with ⟨nf, kn, hrun, hkn, hok⟩
  refine ⟨nf, kn + 1, nstep_const hcConstLen hlenW hrun, ?_, hok⟩
  have hmul : S * (k + 1) = S * k + S := Nat.mul_succ S k
  omega

private theorem recvRets_invariant {st : BlockState} {ns : NatState} {k : ℕ}
    {fr : Array ℕ} {rs : Option ℕ} {rest : List (Array ℕ × Option ℕ)}
    {dsts : List ℕ} {pc : ℕ} {reg : NReg → ℕ} {mem : ℕ → ℕ}
    (hSim : SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM (k + 1) st ns)
    (hf : st.frames = (fr, rs) :: rest)
    (hsize : fr.size = bp.initFrame)
    (hval : ∀ x < bp.initFrame, fr.getD x 0 < W)
    (hpc : pc = blockPC bp (st.pc + 1))
    (hreg : ∀ r : NReg, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT4 → r ≠ rT5 →
      reg r = ns.reg r)
    (hkeep : ∀ a, a ≠ 6 * 0 + 5 →
      (∀ x < bp.initFrame, a ≠ 6 * (ns.reg rFP + x) + 0) → mem a = ns.mem a)
    (hnew : ∀ x < bp.initFrame, mem (6 * (ns.reg rFP + x) + 0) =
      (arraySetMany fr dsts st.retVals).getD x 0)
    (hlen : mem (6 * 0 + 5) = 0) :
    SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k
      { st with
        pc := st.pc + 1
        retVals := []
        frames := (arraySetMany fr dsts st.retVals, rs) :: rest }
      ⟨pc, reg, mem, ns.tape⟩ := by
  let F := bp.initFrame
  have hcount : st.frames.length = rest.length + 1 := by rw [hf]; rfl
  have hfp : ns.reg rFP = rest.length * (F + 2) := by
    rw [hSim.hFP, hcount, Nat.add_sub_cancel]
  have hother : ∀ a, a % 6 ≠ 0 → a % 6 ≠ 5 → mem a = ns.mem a :=
    fun a h0 h5 => hkeep a (by omega) (fun x _ => by omega)
  refine
    { hpc := hpc
      hOne := (hreg rOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hSim.hOne
      hZero := (hreg rZero (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hSim.hZero
      hFramesNonEmpty := List.cons_ne_nil _ _
      hFramesShape := ?_
      hFP := (hreg rFP (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfp
      hSP := by
        dsimp only
        rw [hreg rSP (by decide) (by decide) (by decide) (by decide) (by decide),
          hreg rFP (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hSim.hSP
      hLane0Locals := ?_
      hLane0Links := ?_
      hNextBlk := (hreg rNextBlk (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hSim.hNextBlk
      hHP := (hreg rHP (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSim.hHP
      hLane1 := fun b hb => (hother _ (by omega) (by omega)).trans (hSim.hLane1 b hb)
      hLane2 := fun b hb => ⟨(hother _ (by omega) (by omega)).trans (hSim.hLane2 b hb).1,
        fun i hi => (hother _ (by omega) (by omega)).trans ((hSim.hLane2 b hb).2 i hi)⟩
      hOutCnt := (hreg rOutCnt (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hSim.hOutCnt
      hOutLt := hSim.hOutLt
      hLane3 := fun j hj => (hother _ (by omega) (by omega)).trans (hSim.hLane3 j hj)
      hMarkSP := (hreg rMarkSP (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hSim.hMarkSP
      hMarksMono := hSim.hMarksMono
      hMarksLe := hSim.hMarksLe
      hLane4 := fun idx hidx => ⟨(hother _ (by omega) (by omega)).trans (hSim.hLane4 idx hidx).1,
        (hother _ (by omega) (by omega)).trans (hSim.hLane4 idx hidx).2⟩
      hRetLen := Nat.zero_le _
      hRetLt := by simp
      hLane5Len := hlen
      hLane5Vals := fun i hi => Nat.not_lt_zero i hi |>.elim
      hInLen := hSim.hInLen
      hInDrop := hSim.hInDrop
      hInPtr := (hreg rInPtr (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hSim.hInPtr
      hTape := hSim.hTape
      hBudgetFrames := by
        dsimp only
        simp only [List.length_cons]
        have := hSim.hBudgetFrames
        omega
      hBudgetHeap := by dsimp only; have := hSim.hBudgetHeap; omega
      hBudgetOut := by dsimp only; have := hSim.hBudgetOut; omega
      hBudgetMarks := by dsimp only; have := hSim.hBudgetMarks; omega }
  · intro j hj
    dsimp only at hj ⊢
    have hj' : j < rest.length + 1 := hj
    have hsh := hSim.hFramesShape j (by omega)
    by_cases htop : j = rest.length
    · subst j
      simp only [hf, reverse_top_eq] at hsh ⊢
      refine ⟨by rw [arraySetMany_size, hsize], ?_, hsh.2.2.1, hsh.2.2.2⟩
      intro x hx
      exact arraySetMany_lt fr dsts st.retVals (fun y hy => hval y (hsize ▸ hy))
        hSim.hRetLt x (hsize.symm ▸ hx)
    · have hjlt : j < rest.length := by omega
      simpa only [hf, reverse_lt_eq _ _ hjlt] using hsh
  · intro j hj
    dsimp only at hj ⊢
    intro x hx
    have hj' : j < rest.length + 1 := hj
    by_cases htop : j = rest.length
    · subst j
      simpa only [hfp, reverse_top_eq] using hnew x hx
    · have hjlt : j < rest.length := by omega
      have hloc := hSim.hLane0Locals j (by omega) x hx
      rw [hkeep _ (by omega) (fun y _ => by
        rw [hfp]
        change x < F at hx
        have hle : (j + 1) * (F + 2) ≤ rest.length * (F + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at hle
        change 6 * (j * (F + 2) + x) + 0 ≠ 6 * (rest.length * (F + 2) + y) + 0
        omega)]
      simpa only [hf, reverse_lt_eq _ _ hjlt] using hloc
  · intro j hj hjpos
    dsimp only at hj ⊢
    have hj' : j < rest.length + 1 := hj
    have hle : j * (F + 2) ≤ rest.length * (F + 2) := Nat.mul_le_mul_right _ (by omega)
    have hge : 2 ≤ j * (F + 2) := by
      have := Nat.mul_le_mul_right (F + 2) hjpos
      omega
    have hkeepLink (i : ℕ) (hi : i = 1 ∨ i = 2) :
        mem (6 * (j * (F + 2) - i) + 0) = ns.mem (6 * (j * (F + 2) - i) + 0) :=
      hkeep _ (by omega) (fun y _ => by rw [hfp]; omega)
    rw [hkeepLink 2 (Or.inr rfl), hkeepLink 1 (Or.inl rfl)]
    have hlk := hSim.hLane0Links j (by omega) hjpos
    by_cases htop : j = rest.length
    · subst j
      simpa only [hf, reverse_top_eq] using hlk
    · have hjlt : j < rest.length := by omega
      simpa only [hf, reverse_lt_eq _ _ hjlt] using hlk

theorem sim_recvRets (lim : Limits bp W W' maxMem maxTape inS initTape mF mH mO mM)
    {dsts : List ℕ}
    {st stf : BlockState} {k : ℕ}
    (hget : bp.code[st.pc]? = some (.recvRets dsts))
    (ih : Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM
      { (st.setLocals dsts st.retVals) with pc := st.pc + 1, retVals := [] }
        stf k) :
    Simulates bp W W' maxMem maxTape inS initTape mF mH mO mM st stf (k + 1) := by
  unfold Simulates at *
  have hwfF := lim.hwfF
  have hWW' := lim.hWW'
  have hmaxW := lim.hmaxW
  have hConst := lim.hConst
  have hMF := lim.hMF
  set S := compileNatStepFactor bp
  have hS_def : S = 50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length := rfl
  intro ns hSim
  have hlt : st.pc < bp.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : bp.code[st.pc] = .recvRets dsts := (List.getElem?_eq_some_iff.mp hget).2
  have hMR := lim.hMR
  have hretLen := hSim.hRetLen
  have hdsts : ∀ d ∈ dsts, d < bp.initFrame := by
    have h := hwfF bp.code[st.pc] (List.getElem_mem hlt); rw [hins] at h; exact h
  have harity : dsts.length ≤ maxCallRetArity bp := by
    have h := arity_le_maxCallRetArity (List.getElem_mem hlt)
    simpa [hins, instrArity] using h
  obtain ⟨fr, rs, rest, hf, hfr_sz, hfr_lt, hfr_mem, _⟩ := sim_top_frame hSim
  set F := bp.initFrame
  have hlen_fr : st.frames.length = rest.length + 1 := by simp [hf]
  have hfp_eq : ns.reg rFP = rest.length * (F + 2) := by rw [hSim.hFP, hlen_fr]; simp [F]
  have hfp_bound : 6 * (ns.reg rFP + F) ≤ maxMem := by
    have hle : st.frames.length ≤ mF := by have := hSim.hBudgetFrames; omega
    have h1 : (rest.length + 1) * (F + 2) ≤ mF * (F + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (rest.length + 1) * (F + 2) = rest.length * (F + 2) + (F + 2) :=
      Nat.succ_mul _ _
    rw [hfp_eq]; omega
  have hc := compileNat_codeAt_instr bp hlt
  rw [hins] at hc
  set donePC := ns.pc + 7 + 18 * dsts.length
  have hcLdLen : NatCodeAt (compileNat bp) ns.pc (emitLoadLane rT2 rZero 5) := by
    rw [hSim.hpc]; exact hc.append_left.append_left
  have hcRecv : NatCodeAt (compileNat bp) (ns.pc + 7)
      (emitRecvRetsAux donePC (ns.pc + 7) 0 dsts) := by
    rw [hSim.hpc]
    simpa [donePC, hSim.hpc, emitLoadLane_length] using hc.append_left.append_right
  have hcClr : NatCodeAt (compileNat bp) donePC (emitStoreLane rZero rZero 5) := by
    simp only [donePC, hSim.hpc]
    simpa [emitLoadLane_length, emitRecvRetsAux_length, Nat.add_assoc] using
      hc.append_right
  have hstep := emitLoadLane_sound (by decide : rT2 ≠ rT4) (by decide : rT2 ≠ rT5) hcLdLen
    (maxTape := maxTape) (reg := ns.reg) (mem := ns.mem) (tape := ns.tape)
    (B := S * k + 16 * st.outStream.length + 4 + 18 * dsts.length + 7)
    (Post := FinalTapeOK inS initTape stf)
    (by rw [hSim.hZero]; omega) hmaxW
    (by rw [hSim.hZero, hSim.hLane5Len]; omega)
    (fun reg1 hr1_t2 hr1_oth => by
      have hr1_t2' : reg1 rT2 = st.retVals.length := by
        rw [hr1_t2, hSim.hZero, hSim.hLane5Len]
      have hr1_fp : reg1 rFP = ns.reg rFP := hr1_oth rFP (by decide) (by decide) (by decide)
      have hrecv := emitRecvRetsAux_sound (maxTape := maxTape) (F := F)
        hmaxW hConst dsts donePC (ns.pc + 7) 0
        (fp := ns.reg rFP) (reg := reg1) (mem := ns.mem) (tape := ns.tape)
        (fr := fr) (retVals := st.retVals)
        (B := S * k + 16 * st.outStream.length + 4 + 7)
        (Post := FinalTapeOK inS initTape stf)
        hcRecv rfl hr1_fp (by simp [hr1_t2']) hfp_bound (by omega) hfr_sz hdsts
        (fun j hj => by simpa using hSim.hLane5Vals j hj)
        (fun v hv => lt_of_lt_of_le (hSim.hRetLt v hv) hWW')
        hfr_mem
        (fun reg2 mem1 hr2_oth hfr1 hoth1 => by
          have hr2_zero : reg2 rZero = 0 := by
            rw [hr2_oth rZero (by decide) (by decide) (by decide) (by decide),
              hr1_oth rZero (by decide) (by decide) (by decide)]; exact hSim.hZero
          exact emitStoreLane_sound (by decide : rZero ≠ rT4) (by decide : rZero ≠ rT5) hcClr
            (reg := reg2) (mem := mem1) (tape := ns.tape)
            (B := S * k + 16 * st.outStream.length + 4)
            (Post := FinalTapeOK inS initTape stf)
            (by rw [hr2_zero]; omega) hmaxW
            (fun reg3 hr3_oth => by
              set mem2 := Function.update mem1 (6 * 0 + 5) 0
              have hmem2_eq : Function.update mem1 (6 * reg2 rZero + 5) (reg2 rZero) = mem2 := by
                rw [hr2_zero]
              rw [hmem2_eq]
              have hr3_state (r : NReg) (h0 : r ≠ rT0) (h1 : r ≠ rT1) (h2 : r ≠ rT2)
                  (h4 : r ≠ rT4) (h5 : r ≠ rT5) : reg3 r = ns.reg r := by
                rw [hr3_oth r h4 h5, hr2_oth r h0 h1 h4 h5, hr1_oth r h2 h4 h5]
              have hsetL : st.setLocals dsts st.retVals =
                  { st with frames := (arraySetMany fr dsts st.retVals, rs) :: rest } := by
                cases st
                simp only at hf
                subst hf
                exact setLocals_eq_arraySetMany dsts _
              have hpc' : donePC + 7 = blockPC bp (st.pc + 1) := by
                rw [blockPC_succ bp hlt, hins]
                simp only [donePC, hSim.hpc, lowerInstrLen]
                omega
              have hkeep : ∀ a, a ≠ 6 * 0 + 5 →
                  (∀ x < F, a ≠ 6 * (ns.reg rFP + x) + 0) → mem2 a = ns.mem a := by
                intro a h5 ha
                dsimp only [mem2]
                rw [Function.update_of_ne h5, hoth1 a ha]
              have hSim' := recvRets_invariant hSim hf hfr_sz hfr_lt hpc'
                (dsts := dsts) (reg := reg3) (mem := mem2) hr3_state hkeep
                (fun x hx => by
                  dsimp only [mem2]
                  rw [Function.update_of_ne (by omega)]
                  exact hfr1 x hx)
                (by simp [mem2])
              simp only [hsetL] at ih
              exact ih hSim'))
      obtain ⟨nf, kn, hrun, hkn, hok⟩ := hrecv
      exact ⟨nf, kn, hrun, by omega, hok⟩)
  rcases hstep with ⟨nf, kn, hrun, hkn, hok⟩
  refine ⟨nf, kn, hrun, ?_, hok⟩
  have hmul : S * (k + 1) = S * k + S := Nat.mul_succ S k
  omega

end Formalgo.Lib.IR.Arena
