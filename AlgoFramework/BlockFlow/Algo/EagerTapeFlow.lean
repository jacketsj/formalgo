import BlockFlow.Algo.EagerScalarFlow
import BlockFlow.Algo.TapeFlow

/-!
# Explicit tape replay of the eager scalar driver

Replay the eager measured graph-channel implementation with the
supplied finite bit seed. The deterministic scalar method is equal
to the original tape method, including rejected or exhausted tapes.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Independent BlockFlow.Spec BlockFlow.Impl.Services BlockFlow.Gen

variable (P : Input)

/-- Deterministic scalar method with explicit supplied tape and
eager hierarchy internals. -/
def eagerTapeM {V : Type} [Inhabited V] (a hCost k : ℕ) (g : Check.Graph)
    (xs : List (Fin 2)) : Method (OpRet V) Return.Output :=
  replay (eagerScalarM a hCost k g) xs

-- Sketch: Replay is a deterministic function of the method and tape.
theorem eagerTapeM_eq {V : Type} [Inhabited V] (a hCost k : ℕ) (g : Check.Graph)
    (xs : List (Fin 2)) :
    eagerTapeM (V := V) a hCost k g xs = tapeM a hCost k g xs := by
  unfold eagerTapeM tapeM
  rw [eagerScalarM_eq]

/-- Answer of the eager deterministic replay under exact arithmetic. -/
noncomputable def eagerTapeAnswer (a hCost k : ℕ) (xs : List (Fin 2)) :=
  Return.result P (evalExact (eagerTapeM a hCost k (Check.graph P) xs))

-- Sketch: The exact scalar interpretations of the two equal
-- replay methods return the same answer.
theorem eagerTapeAnswer_eq (a hCost k : ℕ) (xs : List (Fin 2)) :
    P.eagerTapeAnswer a hCost k xs = P.tapeAnswer a hCost k xs := by
  unfold eagerTapeAnswer tapeAnswer
  rw [eagerTapeM_eq]

-- Sketch: Transfer the original uniform scalar fee, exact verifier
-- soundness, and rational probability bound along the equal replay.
theorem eager_tape_flow (a hCost : ℕ) :
    ∃ k C d : ℕ, ∀ P : Input,
      let n := C * (P.m + 1) * P.inputBits ^ d
      (∀ {V : Type} [Inhabited V] (xs : List (Fin 2)),
        (eagerTapeM (V := V) a hCost k (Check.graph P) xs).Within (opFee hCost) n) ∧
      (∀ xs o, P.eagerTapeAnswer a hCost k xs = some o → P.MaxFlowSolved o) ∧
      (Law.uniform (Fin 2)).probability n (fun xs => P.eagerTapeAnswer a hCost k xs = none) ≤
        1 / ((P.m : ℚ) + 1) ^ a := by
  simpa only [eagerTapeM_eq, eagerTapeAnswer_eq] using tape_flow a hCost

end BlockFlow.MaxFlow.Input
