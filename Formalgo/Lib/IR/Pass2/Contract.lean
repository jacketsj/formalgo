import Formalgo.Lib.IR.Pass2.Invariant

/-!
# Shared statement for simulation of a block run

LLM-generated; not checked by a human.
-/

namespace Formalgo.Lib.IR.Arena

/-- Static bounds and input layout, fixed throughout the simulation. -/
structure Limits (bp : BlockProg) (W W' maxMem maxTape : ℕ)
    (inS : List ℕ) (initTape : ℕ → ℕ) (mF mH mO mM : ℕ) : Prop where
  hF : 1 ≤ bp.initFrame
  hwfF : ∀ ins ∈ bp.code, ins.wfFrame bp.initFrame
  hwfT : ∀ ins ∈ bp.code, ins.wfTargets bp.code.length bp.retTable.length
  hW1 : 1 ≤ W
  hWW' : W ≤ W'
  hmaxW : maxMem ≤ W'
  htapeW : maxTape ≤ W'
  hConst : natProgMaxConst (compileNat bp) < W'
  hMF : 6 * (mF * (bp.initFrame + 2)) ≤ maxMem
  hMH : 6 * mH + 3 ≤ maxMem
  hMO : 6 * mO + 4 ≤ maxMem
  hMM : 6 * (2 * mM) + 5 ≤ maxMem
  hMR : 6 * (maxCallRetArity bp + 1) + 6 ≤ maxMem
  hTapeBound : 3 + 3 * inS.length + 3 * mO + 4 ≤ maxTape
  hInitTape : ∀ i (hi : i < inS.length),
      initTape (3 + 3 * i) = 1 ∧ initTape (3 + 3 * i + 1) = inS[i] ∧
      initTape (3 + 3 * i + 2) = 0

/-- A simulation of the remaining run reserves 16 steps per buffered output word. -/
abbrev Simulates (bp : BlockProg) (W W' maxMem maxTape : ℕ)
    (inS : List ℕ) (initTape : ℕ → ℕ) (mF mH mO mM : ℕ)
    (bs bf : BlockState) (k : ℕ) : Prop :=
    ∀ {ns : NatState},
      SimRel bp W W' maxMem maxTape inS initTape mF mH mO mM k bs ns →
      ∃ stf k',
        NatRun (compileNat bp) W' maxMem maxTape ns stf k' ∧
        k' ≤ compileNatStepFactor bp * k + 16 * bs.outStream.length + 4 ∧
        FinalTapeOK inS initTape bf stf

@[simp] theorem outStream_setLocal (st : BlockState) (dst v : ℕ) :
    (st.setLocal dst v).outStream = st.outStream := by
  unfold BlockState.setLocal
  split
  · split <;> rfl
  · rfl

@[simp] theorem outStream_setLocals (st : BlockState) (dsts vs : List ℕ) :
    (st.setLocals dsts vs).outStream = st.outStream := by
  induction dsts generalizing st vs with
  | nil => rfl
  | cons d ds ih => cases vs <;> simp [BlockState.setLocals, ih]

end Formalgo.Lib.IR.Arena
