import BlockFlow.Gen.BinaryReplay
import BlockFlow.Algo.InstalledFlow

/-!
# Deterministic maximum flow from an explicit finite bit list

The executable function's only data are the exponent, graph and
list of bits once the finite provider is fixed. Any all-path
bit bound suffices for the exact rational failure theorem.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Independent BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Finite.Outer
open scoped ENNReal

variable (P : Input) (provider : ProviderFamily)

/-- Replay is total even if the list is too short. -/
def finiteTape (a : ℕ) (g : Check.Graph) (xs : List (Fin 2)) : FiniteMeter Return.Output :=
  BinaryReplay.play (finiteFlowM provider a g) xs

/-- Interpret the verified output in the original graph's coordinates. -/
noncomputable def finiteTapeAnswer (a : ℕ) (xs : List (Fin 2)) :=
  Return.result P (finiteTape provider a (Check.graph P) xs).value

-- Sketch: Even a padded digit is a legitimate response.
theorem finiteTape_sound (a : ℕ) (xs : List (Fin 2)) {o : P.MaxFlowResult}
    (h : P.finiteTapeAnswer provider a xs = some o) : P.MaxFlowSolved o :=
  BinaryReplay.sound (P.finiteFlowM_sound provider a) xs o h

-- Sketch: A sufficiently long tape has the exact adaptive law.
-- Pull the failure event back along replay, then use equality of
-- finite rational probabilities and the PMF event probabilities.
theorem finiteTape_failure (hp : provider.Reliable) {a n : ℕ}
    (hw : (finiteFlowM provider a (Check.graph P)).Within (fun _ => 1) n) :
    (Law.uniform (Fin 2)).probability n
        (fun xs => P.finiteTapeAnswer provider a xs = none) ≤
      1 / ((P.m : ℚ) + 1) ^ a := by
  have h := (P.finiteFlowLaw_almost provider hp a).monoOn (Q := fun y => y ≠ none) (by
    rintro y _ ⟨o, rfl, _⟩
    exact Option.some_ne_none _)
  unfold finiteFlowLaw digitProvide at h
  rw [← BinaryReplay.law hw, PMF.map_comp, Almost,
    PMF.toOuterMeasure_map_apply] at h
  change (tapePMF (Law.uniform (Fin 2)) n).toOuterMeasure
    {xs | ¬ P.finiteTapeAnswer provider a xs ≠ none} ≤ _ at h
  simp only [not_not, tapePMF_event] at h
  have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact h'

-- Sketch: A binary tree has some finite height. This existential
-- bound is used solely for correctness, without a growth estimate.
theorem finite_tape_flow (a : ℕ) (P : Input) :
    (∀ xs o, P.finiteTapeAnswer installedProvider a xs = some o → P.MaxFlowSolved o) ∧
    ∃ n, ∀ k ≥ n, (Law.uniform (Fin 2)).probability k
        (fun xs => P.finiteTapeAnswer installedProvider a xs = none) ≤
      1 / ((P.m : ℚ) + 1) ^ a := by
  obtain ⟨n, hw⟩ := BinaryReplay.bounded (finiteFlowM installedProvider a (Check.graph P))
  exact ⟨fun xs _ h => P.finiteTape_sound _ a xs h,
    n, fun _ hk => P.finiteTape_failure _ installed_reliable (hw.mono hk)⟩

end BlockFlow.MaxFlow.Input
