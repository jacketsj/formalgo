import Formalgo.Lib.IR.Pass2.Invariant

/-!
# Pass 2 heap updates

LLM-generated; not checked by a human.
-/

namespace Formalgo.Lib.IR.Arena

/-- Changing the heap representation preserves the rest of the simulation invariant when
the marked prefixes, non-heap registers, and non-heap lanes are preserved. -/
theorem sim_replace_heap {bp W W' maxMem maxTape inS initTape mF mH mO mM k k' bs ns}
    (hSim : SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k' bs ns)
    {heap : FullHeap} {reg : NReg → ℕ} {mem : ℕ → ℕ}
    (hk : k ≤ k')
    (hreg : ∀ r : NReg, r ≠ rNextBlk → r ≠ rHP → r ≠ rT0 → r ≠ rT1 → r ≠ rT2 →
      r ≠ rT3 → r ≠ rT4 → r ≠ rT5 → reg r = ns.reg r)
    (hmem : ∀ a, a % 6 ≠ 1 → a % 6 ≠ 2 → mem a = ns.mem a)
    (hblk : reg rNextBlk = heap.length)
    (hhp : reg rHP = heapWords heap)
    (hdir : ∀ b < heap.length, mem (6 * b + 1) = heapWords (heap.take b))
    (hdata : ∀ b (hb : b < heap.length),
      let off := heapWords (heap.take b)
      let a := heap[b]
      mem (6 * off + 2) = a.size ∧
        ∀ i (hi : i < a.size), mem (6 * (off + 1 + i) + 2) = a[i])
    (hmarks : ∀ m ∈ bs.marks, m ≤ heap.length ∧
      heapWords (heap.take m) = heapWords (bs.heap.take m))
    (hheap : heapWords heap + k ≤ mH) :
    SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k
      { bs with heap } ⟨ns.pc, reg, mem, ns.tape⟩ := by
  have hOne := hreg rOne (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hZero := hreg rZero (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hFP := hreg rFP (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hSP := hreg rSP (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hOutCnt := hreg rOutCnt (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hMarkSP := hreg rMarkSP (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hInPtr := hreg rInPtr (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact
    { hpc := hSim.hpc
      hOne := hOne.trans hSim.hOne
      hZero := hZero.trans hSim.hZero
      hFramesNonEmpty := hSim.hFramesNonEmpty
      hFramesShape := hSim.hFramesShape
      hFP := hFP.trans hSim.hFP
      hSP := by dsimp only; rw [hFP, hSP]; exact hSim.hSP
      hLane0Locals := fun j hj x hx => by
        dsimp only
        rw [hmem _ (by omega) (by omega)]
        exact hSim.hLane0Locals j hj x hx
      hLane0Links := fun j hj hpos => by
        dsimp only
        refine ⟨?_, ?_⟩
        · rw [hmem _ (by omega) (by omega)]
          exact (hSim.hLane0Links j hj hpos).1
        · intro rs hrs
          rw [hmem _ (by omega) (by omega)]
          exact (hSim.hLane0Links j hj hpos).2 rs hrs
      hNextBlk := hblk
      hHP := hhp
      hLane1 := hdir
      hLane2 := hdata
      hOutCnt := hOutCnt.trans hSim.hOutCnt
      hOutLt := hSim.hOutLt
      hLane3 := fun j hj => by
        dsimp only
        rw [hmem _ (by omega) (by omega)]
        exact hSim.hLane3 j hj
      hMarkSP := hMarkSP.trans hSim.hMarkSP
      hMarksMono := hSim.hMarksMono
      hMarksLe := fun m hm => (hmarks m hm).1
      hLane4 := fun idx hidx => by
        dsimp only
        have hr : idx < bs.marks.reverse.length := by simpa using hidx
        have hm := hmarks _ (List.mem_reverse.mp (List.getElem_mem hr))
        rw [hmem _ (by omega) (by omega), hmem _ (by omega) (by omega), hm.2]
        exact hSim.hLane4 idx hidx
      hRetLen := hSim.hRetLen
      hRetLt := hSim.hRetLt
      hLane5Len := by
        dsimp only
        rw [hmem _ (by omega) (by omega)]
        exact hSim.hLane5Len
      hLane5Vals := fun i hi => by
        dsimp only
        rw [hmem _ (by omega) (by omega)]
        exact hSim.hLane5Vals i hi
      hInLen := hSim.hInLen
      hInDrop := hSim.hInDrop
      hInPtr := hInPtr.trans hSim.hInPtr
      hTape := hSim.hTape
      hBudgetFrames := Nat.le_trans (Nat.add_le_add_left hk _) hSim.hBudgetFrames
      hBudgetHeap := hheap
      hBudgetOut := Nat.le_trans (Nat.add_le_add_left hk _) hSim.hBudgetOut
      hBudgetMarks := Nat.le_trans (Nat.add_le_add_left hk _) hSim.hBudgetMarks }

/-- Append one initialized block while preserving the old directory and block data. -/
theorem sim_append_heap {bp W W' maxMem maxTape inS initTape mF mH mO mM k k' bs ns}
    (hSim : SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k' bs ns)
    {len init : ℕ} {reg : NReg → ℕ} {mem : ℕ → ℕ}
    (hk : k ≤ k')
    (hreg : ∀ r : NReg, r ≠ rNextBlk → r ≠ rHP → r ≠ rT0 → r ≠ rT1 → r ≠ rT2 →
      r ≠ rT3 → r ≠ rT4 → r ≠ rT5 → reg r = ns.reg r)
    (hblk : reg rNextBlk = bs.heap.length + 1)
    (hhp : reg rHP = heapWords bs.heap + 1 + len)
    (hdir : mem (6 * bs.heap.length + 1) = heapWords bs.heap)
    (hhead : mem (6 * heapWords bs.heap + 2) = len)
    (hfill : ∀ i < len, mem (6 * (heapWords bs.heap + 1 + i) + 2) = init)
    (hmem : ∀ a, a ≠ 6 * bs.heap.length + 1 →
      (∀ i ≤ len, a ≠ 6 * (heapWords bs.heap + i) + 2) → mem a = ns.mem a)
    (hheap : heapWords bs.heap + len + 1 + k ≤ mH) :
    SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k
      { bs with heap := bs.heap ++ [Array.replicate len init] }
      ⟨ns.pc, reg, mem, ns.tape⟩ := by
  refine sim_replace_heap hSim hk hreg (fun a h1 h2 => hmem a (by omega) (fun i _ => by omega))
    (by simpa using hblk) (by rw [heapWords_append_singleton, Array.size_replicate, hhp]; omega)
    ?_ ?_ ?_ (by rw [heapWords_append_singleton, Array.size_replicate]; omega)
  · intro b hb
    simp only [List.length_append, List.length_singleton] at hb
    by_cases hbe : b = bs.heap.length
    · subst b
      simpa using hdir
    · have hblt : b < bs.heap.length := by omega
      rw [hmem _ (by omega) (fun i _ => by omega),
        List.take_append_of_le_length (Nat.le_of_lt hblt)]
      exact hSim.hLane1 b hblt
  · intro b hb
    dsimp only
    have hle : b ≤ bs.heap.length := by
      simp only [List.length_append, List.length_singleton] at hb
      omega
    rw [List.take_append_of_le_length hle]
    rcases Nat.eq_or_lt_of_le hle with rfl | hblt
    · have hget : (bs.heap ++ [Array.replicate len init])[bs.heap.length] =
          Array.replicate len init := by simp
      simp only [List.take_length, hget, Array.size_replicate]
      refine ⟨hhead, ?_⟩
      intro i hi
      rw [Array.getElem_replicate]
      exact hfill i hi
    · rw [List.getElem_append_left hblt]
      have hbound := heapWords_take_succ_le bs.heap hblt
      refine ⟨?_, ?_⟩
      · rw [hmem _ (by omega) (fun i _ => by omega)]
        exact (hSim.hLane2 b hblt).1
      · intro i hi
        rw [hmem _ (by omega) (fun j _ => by omega)]
        exact (hSim.hLane2 b hblt).2 i hi
  · intro m hm
    have hle := hSim.hMarksLe m hm
    exact ⟨by simp; omega, congrArg heapWords (List.take_append_of_le_length hle)⟩

/-- A heap store updates one data cell while preserving sizes and block offsets. -/
theorem sim_store_heap {bp W W' maxMem maxTape inS initTape mF mH mO mM k bs ns}
    (hSim : SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k bs ns)
    {b idx v : ℕ} {a : Array ℕ} {reg : NReg → ℕ}
    (hb : b < bs.heap.length) (ha : bs.heap[b] = a) (hi : idx < a.size)
    (hreg : ∀ r : NReg, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 →
      r ≠ rT4 → r ≠ rT5 → reg r = ns.reg r) :
    SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k
      { bs with heap := bs.heap.set b (a.set idx v hi) }
      ⟨ns.pc, reg,
        Function.update ns.mem (6 * (heapWords (bs.heap.take b) + 1 + idx) + 2) v, ns.tape⟩ := by
  have hsz : (a.set idx v hi).size = bs.heap[b].size := by simp [ha]
  have hhw := heapWords_set_same_size bs.heap b _ hb hsz
  have htake := heapWords_take_set bs.heap _ hb hsz
  refine sim_replace_heap hSim (Nat.le_refl k) (fun r _ _ => hreg r)
    (fun addr _ h2 => Function.update_of_ne (by omega) _ _) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hreg rNextBlk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      List.length_set]
    exact hSim.hNextBlk
  · rw [hreg rHP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hhw]
    exact hSim.hHP
  · intro b' hb'
    rw [Function.update_of_ne (by omega), htake b']
    exact hSim.hLane1 b' (by simpa using hb')
  · intro b' hb'
    dsimp only
    rw [htake b']
    have hb'' : b' < bs.heap.length := by simpa using hb'
    by_cases heq : b' = b
    · subst b'
      simp only [List.getElem_set_self]
      refine ⟨?_, ?_⟩
      · rw [Function.update_of_ne (by omega), hsz]
        exact (hSim.hLane2 b hb).1
      · intro i hi'
        have hi'' : i < a.size := by simpa using hi'
        by_cases hii : i = idx
        · subst i
          simp
        · rw [Function.update_of_ne (by omega), Array.getElem_set_ne hi hi'' (Ne.symm hii)]
          simpa [ha] using (hSim.hLane2 b hb).2 i (hsz ▸ hi')
    · rw [List.getElem_set_ne (Ne.symm heq)]
      have hdisj : heapWords (bs.heap.take b') + bs.heap[b'].size + 1 ≤
          heapWords (bs.heap.take b) ∨
          heapWords (bs.heap.take b) + a.size + 1 ≤ heapWords (bs.heap.take b') := by
        rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
        · exact Or.inl (block_ranges_disjoint bs.heap hlt hb)
        · exact Or.inr (by simpa [ha] using block_ranges_disjoint bs.heap hgt hb'')
      refine ⟨?_, ?_⟩
      · rw [Function.update_of_ne (by omega)]
        exact (hSim.hLane2 b' hb'').1
      · intro i hi'
        rw [Function.update_of_ne (by omega)]
        exact (hSim.hLane2 b' hb'').2 i hi'
  · intro m hm
    exact ⟨by simpa using hSim.hMarksLe m hm, htake m⟩
  · rw [hhw]
    exact hSim.hBudgetHeap

end Formalgo.Lib.IR.Arena
