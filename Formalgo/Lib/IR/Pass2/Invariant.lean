import Formalgo.Lib.IR.Pass2.Macros

/-!
# Pass 2 simulation invariant

LLM-generated; not checked by a human.
-/

namespace Formalgo.Lib.IR.Arena

/-- Simulation invariant connecting a `BlockState` and a `NatState` during Pass 2 execution. -/
structure SimRel (bp : BlockProg) (W W' maxMem maxTape : ℕ)
    (inS : List ℕ) (initTape : ℕ → ℕ)
    (maxFrames maxHeapWords maxOut maxMarks : ℕ)
    (k : ℕ) (bs : BlockState) (ns : NatState) : Prop where
  hpc : ns.pc = blockPC bp bs.pc
  hOne : ns.reg rOne = 1
  hZero : ns.reg rZero = 0
  hFramesNonEmpty : bs.frames ≠ []
  hFramesShape :
    ∀ j (hj : j < bs.frames.length),
      let entry := bs.frames.reverse[j]'(by simp [hj])
      entry.1.size = bp.initFrame ∧
      (∀ x < bp.initFrame, entry.1.getD x 0 < W) ∧
      (j = 0 → entry.2 = none) ∧
      (0 < j → ∃ rs, entry.2 = some rs ∧ rs < bp.retTable.length)
  hFP : ns.reg rFP = (bs.frames.length - 1) * (bp.initFrame + 2)
  hSP : ns.reg rSP = ns.reg rFP + bp.initFrame
  hLane0Locals :
    ∀ j (hj : j < bs.frames.length),
      let entry := bs.frames.reverse[j]'(by simp [hj])
      ∀ x < bp.initFrame,
        ns.mem (6 * (j * (bp.initFrame + 2) + x) + 0) = entry.1.getD x 0
  hLane0Links :
    ∀ j (hj : j < bs.frames.length), 0 < j →
      let entry := bs.frames.reverse[j]'(by simp [hj])
      ns.mem (6 * (j * (bp.initFrame + 2) - 2) + 0) = (j - 1) * (bp.initFrame + 2) ∧
      ∀ rs, entry.2 = some rs → ns.mem (6 * (j * (bp.initFrame + 2) - 1) + 0) = rs
  hNextBlk : ns.reg rNextBlk = bs.heap.length
  hHP : ns.reg rHP = heapWords bs.heap
  hLane1 :
    ∀ b < bs.heap.length, ns.mem (6 * b + 1) = heapWords (bs.heap.take b)
  hLane2 :
    ∀ b (hb : b < bs.heap.length),
      let off := heapWords (bs.heap.take b)
      let arr := bs.heap[b]
      ns.mem (6 * off + 2) = arr.size ∧
      ∀ i (hi : i < arr.size), ns.mem (6 * (off + 1 + i) + 2) = arr[i]
  hOutCnt : ns.reg rOutCnt = bs.outStream.length
  hOutLt : ∀ v ∈ bs.outStream, v < W
  hLane3 :
    ∀ j (hj : j < bs.outStream.length), ns.mem (6 * j + 3) = bs.outStream[j]
  hMarkSP : ns.reg rMarkSP = 2 * bs.marks.length
  hMarksMono : bs.marks.Pairwise (· ≥ ·)
  hMarksLe : ∀ m ∈ bs.marks, m ≤ bs.heap.length
  hLane4 :
    ∀ idx (hidx : idx < bs.marks.length),
      let m := bs.marks.reverse[idx]'(by simp [hidx])
      ns.mem (6 * (2 * idx) + 4) = m ∧
      ns.mem (6 * (2 * idx + 1) + 4) = heapWords (bs.heap.take m)
  hRetLen : bs.retVals.length ≤ maxCallRetArity bp
  hRetLt : ∀ v ∈ bs.retVals, v < W
  hLane5Len : ns.mem (6 * 0 + 5) = bs.retVals.length
  hLane5Vals :
    ∀ i (hi : i < bs.retVals.length), ns.mem (6 * (i + 1) + 5) = bs.retVals[i]
  hInLen : bs.inStream.length ≤ inS.length
  hInDrop : bs.inStream = inS.drop (inS.length - bs.inStream.length)
  hInPtr : ns.reg rInPtr = 3 + 3 * (inS.length - bs.inStream.length)
  hTape : ∀ i, ns.tape i = if i < maxTape then initTape i else 0
  hBudgetFrames : bs.frames.length + k ≤ maxFrames
  hBudgetHeap : heapWords bs.heap + k ≤ maxHeapWords
  hBudgetOut : bs.outStream.length + k ≤ maxOut
  hBudgetMarks : bs.marks.length + k ≤ maxMarks

theorem reverse_top_eq {α : Type*} (x : α) (rest : List α) :
    ((x :: rest).reverse)[rest.length]'(by simp) = x := by
  simp

theorem reverse_lt_eq {α : Type*} (x : α) (rest : List α) {j : ℕ} (hj : j < rest.length) :
    ((x :: rest).reverse)[j]'(by simp; omega) = rest.reverse[j]'(by simp [hj]) := by
  simp only [List.reverse_cons]
  exact List.getElem_append_left (by simp [hj])

theorem sim_top_frame {bp W W' maxMem maxTape inS initTape mF mH mO mM k bs ns}
    (hSim : SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k bs ns) :
    ∃ fr rs rest,
      bs.frames = (fr, rs) :: rest ∧
      fr.size = bp.initFrame ∧
      (∀ x < bp.initFrame, fr.getD x 0 < W) ∧
      (∀ x < bp.initFrame, ns.mem (6 * (ns.reg rFP + x) + 0) = fr.getD x 0) ∧
      (∀ x < bp.initFrame, bs.getLocal x = fr.getD x 0) := by
  cases hf : bs.frames with
  | nil => exact absurd hf hSim.hFramesNonEmpty
  | cons hd rest =>
      rcases hd with ⟨fr, rs⟩
      have hlen : bs.frames.length = rest.length + 1 := by simp [hf]
      have htop : bs.frames.reverse[rest.length]'(by simp [hf]) = (fr, rs) := by
        simp [hf]
      have hshape := hSim.hFramesShape rest.length (by omega)
      have hloc := hSim.hLane0Locals rest.length (by omega)
      rw [htop] at hshape hloc
      refine ⟨fr, rs, rest, rfl, hshape.1, hshape.2.1, ?_, ?_⟩
      · intro x hx
        have hfp : ns.reg rFP = rest.length * (bp.initFrame + 2) := by
          rw [hSim.hFP, hlen]; simp
        rw [hfp]
        exact hloc x hx
      · intro x _
        simp [BlockState.getLocal, hf]

theorem sim_update_top_local {bp W W' maxMem maxTape inS initTape mF mH mO mM k
    bs ns fr rs rest dst v reg' pc'}
    (hSim : SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM (k + 1) bs ns)
    (hf : bs.frames = (fr, rs) :: rest)
    (hfr_sz : fr.size = bp.initFrame)
    (hdst : dst < bp.initFrame)
    (hv : v < W)
    (hreg_state : ∀ r : NReg, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → r ≠ rT5 →
      reg' r = ns.reg r)
    (hpc' : pc' = blockPC bp (bs.pc + 1)) :
    SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k
      { bs.setLocal dst v with pc := bs.pc + 1 }
      ⟨pc', reg', Function.update ns.mem (6 * (ns.reg rFP + dst)) v, ns.tape⟩ := by
  have hdst_sz : dst < fr.size := by omega
  have hset : bs.setLocal dst v = { bs with frames := (fr.set dst v hdst_sz, rs) :: rest } := by
    simp [BlockState.setLocal, hf, hdst_sz]
  rw [hset]
  have hlen : bs.frames.length = rest.length + 1 := by simp [hf]
  have hfp : ns.reg rFP = rest.length * (bp.initFrame + 2) := by rw [hSim.hFP, hlen]; simp
  refine
    { hpc := hpc'
      hOne := by
        dsimp only
        rw [hreg_state rOne (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)]; exact hSim.hOne
      hZero := by
        dsimp only
        rw [hreg_state rZero (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)]; exact hSim.hZero
      hFramesNonEmpty := by simp
      hFramesShape := by
        intro j hj
        simp only [List.length_cons] at hj
        by_cases htop : j = rest.length
        · subst htop
          have hsh := hSim.hFramesShape rest.length (by omega)
          simp only [hf, reverse_top_eq] at hsh ⊢
          refine ⟨by simp [hfr_sz], ?_, hsh.2.2.1, hsh.2.2.2⟩
          intro x hx
          by_cases hxd : x = dst
          · subst hxd; rw [array_getD_set_self_zero]; exact hv
          · rw [array_getD_set_ne_zero _ _ _ hxd]; exact hsh.2.1 x hx
        · have hj' : j < rest.length := by omega
          have hsh := hSim.hFramesShape j (by omega)
          dsimp only at hsh ⊢
          simpa only [hf, reverse_lt_eq _ _ hj'] using hsh
      hFP := by
        dsimp only
        rw [hreg_state rFP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hfp]
        simp
      hSP := by
        dsimp only
        rw [hreg_state rSP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hreg_state rFP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hSim.hSP
      hLane0Locals := by
        intro j hj
        dsimp only at hj ⊢
        intro x hx
        simp only [List.length_cons] at hj
        by_cases htop : j = rest.length
        · subst htop
          rw [reverse_top_eq]
          by_cases hxd : x = dst
          · subst hxd
            rw [hfp]
            simp only [Nat.add_zero, Function.update_self, array_getD_set_self_zero]
          · rw [Function.update_of_ne (by rw [hfp]; omega), array_getD_set_ne_zero _ _ _ hxd]
            have hloc := hSim.hLane0Locals rest.length (by omega) x hx
            simpa only [hf, reverse_top_eq] using hloc
        · have hj' : j < rest.length := by omega
          have hne : 6 * (j * (bp.initFrame + 2) + x) + 0 ≠ 6 * (ns.reg rFP + dst) := by
            rw [hfp]
            have hle : j * (bp.initFrame + 2) + x < rest.length * (bp.initFrame + 2) := by
              have h1 : (j + 1) * (bp.initFrame + 2) ≤ rest.length * (bp.initFrame + 2) :=
                Nat.mul_le_mul_right _ (by omega)
              have h2 :
                  (j + 1) * (bp.initFrame + 2) = j * (bp.initFrame + 2) + (bp.initFrame + 2) :=
                Nat.succ_mul _ _
              omega
            omega
          rw [Function.update_of_ne hne, reverse_lt_eq _ _ hj']
          have hloc := hSim.hLane0Locals j (by omega) x hx
          simpa only [hf, reverse_lt_eq _ _ hj'] using hloc
      hLane0Links := by
        intro j hj hjpos
        dsimp only at hj ⊢
        simp only [List.length_cons] at hj
        have hne1 : 6 * (j * (bp.initFrame + 2) - 2) + 0 ≠ 6 * (ns.reg rFP + dst) := by
          rw [hfp]
          have hle : j * (bp.initFrame + 2) ≤ rest.length * (bp.initFrame + 2) :=
            Nat.mul_le_mul_right _ (by omega)
          have hge : 2 ≤ j * (bp.initFrame + 2) := by
            have := Nat.mul_le_mul_right (bp.initFrame + 2) hjpos; omega
          omega
        have hne2 : 6 * (j * (bp.initFrame + 2) - 1) + 0 ≠ 6 * (ns.reg rFP + dst) := by
          rw [hfp]
          have hle : j * (bp.initFrame + 2) ≤ rest.length * (bp.initFrame + 2) :=
            Nat.mul_le_mul_right _ (by omega)
          have hge : 1 ≤ j * (bp.initFrame + 2) := by
            have := Nat.mul_le_mul_right (bp.initFrame + 2) hjpos; omega
          omega
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        have hlk := hSim.hLane0Links j (by omega) hjpos
        dsimp only at hlk
        by_cases htop : j = rest.length
        · subst htop
          simpa only [hf, reverse_top_eq] using hlk
        · have hj' : j < rest.length := by omega
          simpa only [hf, reverse_lt_eq _ _ hj'] using hlk
      hNextBlk := by
        dsimp only
        rw [hreg_state rNextBlk (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)]; exact hSim.hNextBlk
      hHP := by
        dsimp only
        rw [hreg_state rHP (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)]; exact hSim.hHP
      hLane1 := fun b hb => by
        dsimp only at hb ⊢
        rw [Function.update_of_ne (by omega)]; exact hSim.hLane1 b hb
      hLane2 := fun b hb => by
        dsimp only at hb ⊢
        refine ⟨?_, fun i hi => ?_⟩
        · rw [Function.update_of_ne (by omega)]; exact (hSim.hLane2 b hb).1
        · rw [Function.update_of_ne (by omega)]; exact (hSim.hLane2 b hb).2 i hi
      hOutCnt := by
        dsimp only
        rw [hreg_state rOutCnt (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)]; exact hSim.hOutCnt
      hOutLt := hSim.hOutLt
      hLane3 := fun j hj => by
        dsimp only at hj ⊢
        rw [Function.update_of_ne (by omega)]; exact hSim.hLane3 j hj
      hMarkSP := by
        dsimp only
        rw [hreg_state rMarkSP (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)]; exact hSim.hMarkSP
      hMarksMono := hSim.hMarksMono
      hMarksLe := hSim.hMarksLe
      hLane4 := fun idx hidx => by
        dsimp only at hidx ⊢
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hSim.hLane4 idx hidx
      hRetLen := hSim.hRetLen
      hRetLt := hSim.hRetLt
      hLane5Len := by dsimp only; rw [Function.update_of_ne (by omega)]; exact hSim.hLane5Len
      hLane5Vals := fun i hi => by
        dsimp only at hi ⊢
        rw [Function.update_of_ne (by omega)]; exact hSim.hLane5Vals i hi
      hInLen := hSim.hInLen
      hInDrop := hSim.hInDrop
      hInPtr := by
        dsimp only
        rw [hreg_state rInPtr (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)]; exact hSim.hInPtr
      hTape := hSim.hTape
      hBudgetFrames := by
        dsimp only; have := hSim.hBudgetFrames; simp only [hf, List.length_cons] at *; omega
      hBudgetHeap := by dsimp only; have := hSim.hBudgetHeap; omega
      hBudgetOut := by dsimp only; have := hSim.hBudgetOut; omega
      hBudgetMarks := by dsimp only; have := hSim.hBudgetMarks; omega }

theorem sim_mem_fp_bound {bp W W' maxMem maxTape inS initTape mF mH mO mM k bs ns}
    (hSim : SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k bs ns)
    (hMF : 6 * (mF * (bp.initFrame + 2)) ≤ maxMem)
    (hslot : slot < bp.initFrame) :
    6 * (ns.reg rFP + slot) < maxMem := by
  have hne := hSim.hFramesNonEmpty
  have hpos : 1 ≤ bs.frames.length := List.length_pos_of_ne_nil hne
  have hle : bs.frames.length ≤ mF := by have := hSim.hBudgetFrames; omega
  have h1 : ns.reg rFP + slot < bs.frames.length * (bp.initFrame + 2) := by
    rw [hSim.hFP]
    have hmul : bs.frames.length * (bp.initFrame + 2) =
        (bs.frames.length - 1) * (bp.initFrame + 2) + (bp.initFrame + 2) := by
      have : bs.frames.length = (bs.frames.length - 1) + 1 := by omega
      conv_lhs => rw [this]
      exact Nat.succ_mul _ _
    omega
  have h2 : bs.frames.length * (bp.initFrame + 2) ≤ mF * (bp.initFrame + 2) :=
    Nat.mul_le_mul_right _ hle
  omega

theorem block_ranges_disjoint (h : FullHeap) {b₁ b₂ : ℕ}
    (h12 : b₁ < b₂) (hb₂ : b₂ < h.length) :
    heapWords (h.take b₁) + h[b₁].size + 1 ≤ heapWords (h.take b₂) := by
  have hb₁ : b₁ < h.length := lt_trans h12 hb₂
  have htake1 : h.take (b₁ + 1) = h.take b₁ ++ [h[b₁]] := List.take_succ_eq_append_getElem hb₁
  have htake2 : (h.take b₂).take (b₁ + 1) = h.take (b₁ + 1) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hle := heapWords_take_le (h.take b₂) (b₁ + 1)
  rw [htake2, htake1, heapWords_append_singleton] at hle
  omega

/-- Final tape correctness postcondition shared across `blockRun_sim`. -/
def FinalTapeOK (inS : List ℕ) (initTape : ℕ → ℕ) (bf : BlockState)
    (stf : NatState) : Prop :=
  bf.inStream.length ≤ inS.length ∧
  (∀ i < 3 + 3 * (inS.length - bf.inStream.length), stf.tape i = initTape i) ∧
  (∀ j (hj : j < bf.outStream.length),
    let base := 3 + 3 * (inS.length - bf.inStream.length)
    stf.tape (base + 3 * j) = 1 ∧
    stf.tape (base + 3 * j + 1) = bf.outStream[j] ∧
    stf.tape (base + 3 * j + 2) = 0) ∧
  (∀ i, 3 + 3 * (inS.length - bf.inStream.length) + 3 * bf.outStream.length ≤ i →
    stf.tape i = initTape i ∨ stf.tape i = 0)

theorem sim_change_pc {bp W W' maxMem maxTape inS initTape mF mH mO mM k
    bs ns reg' target}
    (hSim : SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM (k + 1) bs ns)
    (hreg : ∀ r : NReg, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → r ≠ rT5 →
      reg' r = ns.reg r) :
    SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k
      { bs with pc := target } ⟨blockPC bp target, reg', ns.mem, ns.tape⟩ :=
  { hpc := rfl
    hOne := by
      dsimp only
      rw [hreg rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hSim.hOne
    hZero := by
      dsimp only
      rw [hreg rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hSim.hZero
    hFramesNonEmpty := hSim.hFramesNonEmpty
    hFramesShape := hSim.hFramesShape
    hFP := by
      dsimp only
      rw [hreg rFP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hSim.hFP
    hSP := by
      dsimp only
      rw [hreg rSP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hreg rFP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hSim.hSP
    hLane0Locals := hSim.hLane0Locals
    hLane0Links := hSim.hLane0Links
    hNextBlk := by
      dsimp only
      rw [hreg rNextBlk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hSim.hNextBlk
    hHP := by
      dsimp only
      rw [hreg rHP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hSim.hHP
    hLane1 := hSim.hLane1
    hLane2 := hSim.hLane2
    hOutCnt := by
      dsimp only
      rw [hreg rOutCnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hSim.hOutCnt
    hOutLt := hSim.hOutLt
    hLane3 := hSim.hLane3
    hMarkSP := by
      dsimp only
      rw [hreg rMarkSP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hSim.hMarkSP
    hMarksMono := hSim.hMarksMono
    hMarksLe := hSim.hMarksLe
    hLane4 := hSim.hLane4
    hRetLen := hSim.hRetLen
    hRetLt := hSim.hRetLt
    hLane5Len := hSim.hLane5Len
    hLane5Vals := hSim.hLane5Vals
    hInLen := hSim.hInLen
    hInDrop := hSim.hInDrop
    hInPtr := by
      dsimp only
      rw [hreg rInPtr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hSim.hInPtr
    hTape := hSim.hTape
    hBudgetFrames := by dsimp only; have := hSim.hBudgetFrames; omega
    hBudgetHeap := by dsimp only; have := hSim.hBudgetHeap; omega
    hBudgetOut := by dsimp only; have := hSim.hBudgetOut; omega
    hBudgetMarks := by dsimp only; have := hSim.hBudgetMarks; omega }

end Formalgo.Lib.IR.Arena
