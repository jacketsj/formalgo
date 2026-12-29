import BlockFlow.Algo.FullMeasuredScalarFlow
import BlockFlow.Algo.TapeFlow
import BlockFlow.Impl.Services.ReplayMeasured

/-!
# Fully measured deterministic scalar maximum flow with explicit seed

The scalar interpreter consumes the supplied bit list only along the
actual adaptive path. The underlying measured driver includes all
recorded hierarchy and numerical structural work, while replay
adds its consumed-bit and scalar-continuation visits. Scalar
soundness and the finite rational failure probability follow from
the exact equality with the original deterministic tape evaluator.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Independent BlockFlow.Spec BlockFlow.Gen BlockFlow.Impl.Services

variable (P : Input)

/-- Actual fully measured deterministic scalar method on a fixed
tape, retaining replay and underlying structural work. -/
def fullMeasuredTapeM {V : Type} [Inhabited V] (a hCost k : ℕ) (g : Check.Graph)
    (xs : List (Fin 2)) : Method (OpRet V) (Charged Return.Output) :=
  replayMeasured (fullMeasuredScalarM a hCost k g) xs

/-- The same fully measured implementation with its final meter
erased at the public return. -/
def fullTapeM {V : Type} [Inhabited V] (a hCost k : ℕ) (g : Check.Graph)
    (xs : List (Fin 2)) : Method (OpRet V) Return.Output :=
  Charged.value <$> fullMeasuredTapeM a hCost k g xs

-- Sketch: Erase replay's charge and the underlying measured method.
-- This is the original deterministic tape evaluator.
theorem fullTapeM_eq {V : Type} [Inhabited V] (a hCost k : ℕ) (g : Check.Graph)
    (xs : List (Fin 2)) : fullTapeM (V := V) a hCost k g xs = tapeM a hCost k g xs := by
  unfold fullTapeM fullMeasuredTapeM tapeM
  rw [replayMeasured_value]
  change replay (fullScalarM a hCost k g) xs = _
  rw [fullScalarM_eq]

/-- Exact answer to a tape under the fully measured implementation. -/
noncomputable def fullTapeAnswer (a hCost k : ℕ) (xs : List (Fin 2)) :=
  Return.result P (evalExact (fullTapeM a hCost k (Check.graph P) xs))

-- Sketch: Equal scalar replay methods give identical exact answers.
theorem fullTapeAnswer_eq (a hCost k : ℕ) (xs : List (Fin 2)) :
    P.fullTapeAnswer a hCost k xs = P.tapeAnswer a hCost k xs := by
  unfold fullTapeAnswer tapeAnswer
  rw [fullTapeM_eq]

-- Sketch: The combined graph and scalar/bit monomial from the full
-- scalar method bounds both the original meter and original request
-- count. Replay pays four structural units per visited request,
-- so enlarge the common coefficient by five. Apply the original
-- finite-tape probability theorem at the enlarged seed length.
theorem full_tape_flow (a hCost : ℕ) (hc : 1 ≤ hCost) :
    ∃ k C d : ℕ, ∀ P : Input,
      let n := C * (P.m + 1) * P.inputBits ^ d
      (∀ {V : Type} [Inhabited V] (xs : List (Fin 2)),
        (fullMeasuredTapeM (V := V) a hCost k (Check.graph P) xs).Within (opFee hCost) n) ∧
      (∀ {V : Type} [Inhabited V] (xs : List (Fin 2)),
        (fullMeasuredTapeM (V := V) a hCost k (Check.graph P) xs).Ensures fun out =>
          out.cost ≤ n) ∧
      (∀ xs o, P.fullTapeAnswer a hCost k xs = some o → P.MaxFlowSolved o) ∧
      (Law.uniform (Fin 2)).probability n
        (fun xs => P.fullTapeAnswer a hCost k xs = none) ≤ 1 / ((P.m : ℚ) + 1) ^ a := by
  obtain ⟨k, C, d, h⟩ := full_scalar_flow a hCost hc
  refine ⟨k, 5 * C, d, ?_⟩
  intro P
  let B := C * (P.m + 1) * P.inputBits ^ d
  have hB : B ≤ 5 * C * (P.m + 1) * P.inputBits ^ d := by
    rw [show 5 * C * (P.m + 1) * P.inputBits ^ d = 5 * B by unfold B; ring]
    omega
  have hC : B + 4 * B ≤ 5 * C * (P.m + 1) * P.inputBits ^ d := by
    change B + 4 * B ≤ 5 * C * (P.m + 1) * P.inputBits ^ d
    rw [show 5 * C * (P.m + 1) * P.inputBits ^ d = 5 * B by unfold B; ring]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V inst xs
    exact (replayMeasured_within (fullMeasuredScalarM a hCost k (Check.graph P)) xs
      hCost B (h P).2.1).mono hB
  · intro V inst xs
    exact (replayMeasured_work (fullMeasuredScalarM a hCost k (Check.graph P)) xs
      hCost hc B B (h P).2.1 (h P).2.2.1).weaken fun _ hw => hw.trans hC
  · intro xs o ho
    rw [fullTapeAnswer_eq] at ho
    exact P.tapeAnswer_sound a hCost k xs ho
  · have hs : (scalarM (V := ℝ) a hCost k (Check.graph P)).Within (fee hCost) B := by
      rw [← fullScalarM_eq]
      exact (Method.within_map_iff _ _ _ _).mpr (h P).2.1
    have ha := (h P).2.2.2
    rw [fullScalarLaw_eq] at ha
    simp only [fullTapeAnswer_eq]
    exact P.tape_failure (hs.mono hB) ha

end BlockFlow.MaxFlow.Input
