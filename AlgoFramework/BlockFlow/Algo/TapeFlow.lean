import BlockFlow.Algo.ScalarFlow
import BlockFlow.Impl.Services.ReplayLaw

/-!
# Exact integral maximum flow with an explicit finite seed

The represented method takes graph words and a list of bits.
All remaining questions are scalar operations. A fixed public
length suffices for every path. The probability statement counts
unsuccessful tapes using the framework's rational product law.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

open BlockFlow.Impl.Sampling

open Engine.Independent BlockFlow.Impl.Services
open scoped ENNReal

/-- Deterministic method after the tape has been provided. -/
def tapeM {V : Type} [Inhabited V] (a hCost k : ℕ) (g : Check.Graph) (xs : List (Fin 2)) :
    Method (OpRet V) Return.Output :=
  replay (scalarM a hCost k g) xs

/-- Answer to one fixed tape under exact scalar operations. -/
noncomputable def tapeAnswer (a hCost k : ℕ) (xs : List (Fin 2)) :=
  Return.result P (evalExact (tapeM a hCost k (Check.graph P) xs))

-- Sketch: Even a malformed tape takes a branch of the checked driver.
theorem tapeM_sound {V : Type} [Inhabited V] (a hCost k : ℕ) (xs : List (Fin 2)) :
    (tapeM (V := V) a hCost k (Check.graph P) xs).Ensures fun y =>
      ∀ o, Return.result P y = some o → P.MaxFlowSolved o :=
  replay_ensures (P.scalarM_sound a hCost k) xs

-- Sketch: The exact interpreter satisfies the pathwise contract.
theorem tapeAnswer_sound (a hCost k : ℕ) (xs : List (Fin 2)) {o : P.MaxFlowResult}
    (h : P.tapeAnswer a hCost k xs = some o) : P.MaxFlowSolved o :=
  evalExact_of_link ((P.tapeM_sound a hCost k xs).link Spec.exact) o h

-- Sketch: Transport the success predicate through the tape replay
-- identity. A missing answer always belongs to the failure event.
theorem tape_failure {a hCost k n : ℕ}
    (hw : (scalarM (V := ℝ) a hCost k (Check.graph P)).Within (Services.fee hCost) n)
    (hs : Almost (P.scalarLaw a hCost k) (fun y => ∃ o, y = some o ∧ P.MaxFlowSolved o)
      (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a))) :
    (Law.uniform (Fin 2)).probability n (fun xs => P.tapeAnswer a hCost k xs = none) ≤
      1 / ((P.m : ℚ) + 1) ^ a := by
  have h := hs.monoOn (Q := fun y => y ≠ none) (by
    rintro y _ ⟨o, rfl, _⟩
    exact Option.some_ne_none _)
  rw [scalarLaw, ← replay_law hw, PMF.map_comp, Almost, PMF.toOuterMeasure_map_apply] at h
  change (randomTape n).toOuterMeasure {xs | ¬ P.tapeAnswer a hCost k xs ≠ none} ≤ _ at h
  simp only [not_not, randomTape, tapePMF_event] at h
  have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact h'

-- Sketch: Choose the tape length using the common all-path bound.
-- Scalar replay cannot increase that bound, and the rational
-- probability of rejection agrees with the corresponding PMF event.
theorem tape_flow (a hCost : ℕ) :
    ∃ k C d : ℕ, ∀ P : Input,
      let n := C * (P.m + 1) * P.inputBits ^ d
      (∀ {V : Type} [Inhabited V] (xs : List (Fin 2)),
        (tapeM (V := V) a hCost k (Check.graph P) xs).Within (opFee hCost) n) ∧
      (∀ xs o, P.tapeAnswer a hCost k xs = some o → P.MaxFlowSolved o) ∧
      (Law.uniform (Fin 2)).probability n (fun xs => P.tapeAnswer a hCost k xs = none) ≤
        1 / ((P.m : ℚ) + 1) ^ a := by
  obtain ⟨k, C, d, h⟩ := scalar_flow a hCost
  refine ⟨k, C, d, ?_⟩
  intro P
  exact ⟨fun xs => replay_within (h P).2.1 xs,
    fun xs _ => P.tapeAnswer_sound a hCost k xs, P.tape_failure (h P).2.1 (h P).2.2⟩

end BlockFlow.MaxFlow.Input
