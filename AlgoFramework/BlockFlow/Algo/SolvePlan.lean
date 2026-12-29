import BlockFlow.Algo.Solve
import BlockFlow.Gen.FiniteLawPMF

/-!
# L4: a retry tape for a fixed choice of solver parameters

Paper §5.2. A trial uses K pairs of uniform dyadic draws. The number
of trials is fixed before the first draw. This module transfers failure
bounds on the rational law to the probability interface used by the
adaptive driver, preserving the same solver and residual check.
-/

namespace BlockFlow.Algo

open Engine Engine.Independent BlockFlow.Rbcd BlockFlow.Impl BlockFlow.Spec BlockFlow.Gen

/-- Numerical parameters and loop limits of a solver call. -/
structure SolvePlan where
  η : ℝ
  B' : ℝ
  Bcut : ℝ
  bits : ℕ
  nUp : ℕ
  nDown : ℕ
  nBis : ℕ
  K : ℕ

namespace SolvePlan

variable (p : SolvePlan)

/-- Size of the draw alphabet in each component. -/
abbrev D : ℕ := 2 ^ p.bits

/-- The complete tape for one trial. -/
abbrev Trial := Fin p.K → Fin p.D × Fin p.D

/-- Independent trials for a solver call with t retries. -/
noncomputable def tape (t : ℕ) : PMF (List p.Trial) :=
  tapePMF (Law.uniform p.Trial) t

/-- The result computed by the implemented solver under the real interpretation. -/
noncomputable def result (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (gs : List p.Trial) : Option (Iter S) :=
  solveVal S d p.η p.B' p.Bcut p.D p.nUp p.nDown p.nBis p.K gs

-- Sketch: Convert the event exactly, then apply the deterministic
-- acceptance test on every tape in the complement.
theorem almost_of_failure (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (t : ℕ)
    (hf : (Law.uniform p.Trial).probability t
      (fun gs => p.result S d gs = none) ≤ (1 / 4 : ℚ) ^ t) :
    Almost (p.tape t) (fun gs => ∃ z, p.result S d gs = some z ∧ Passes S p.η z)
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
  have ha : Almost (p.tape t) (fun gs => p.result S d gs ≠ none)
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
    apply tapePMF_almost
    simp only [ne_eq, not_not]
    simpa using (Rat.cast_le (K := ℝ)).mpr hf
  refine ha.monoOn ?_
  intro gs _ h
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp h
  exact ⟨z, hz, solveVal_passes S d _ _ _ _ _ _ _ _ gs z hz⟩

end SolvePlan
end BlockFlow.Algo
