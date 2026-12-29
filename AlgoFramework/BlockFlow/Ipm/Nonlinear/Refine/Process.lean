import BlockFlow.Ipm.Nonlinear.Refine.Response
import BlockFlow.Algo.SolvePlan

/-!
# Block refinement trial and independent retries

Paper §5.2. The stopped block process consumes each pair of uniform
draws, then checks the full nonlinear saddle residual. Its only
numerical callback is the local block response.
-/

namespace BlockFlow.Ipm.Nonlinear.Refine

open Engine Engine.Independent Engine.Stochastic BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Algo BlockFlow.Gen

/-- A complete trial consists of K pairs of samples from the alphabet D. -/
abbrev Trial (D K : ℕ) := Fin K → Fin D × Fin D

noncomputable def runOf (S : SaddleSystem) (resp : Response S)
    (B' Bcut : ℝ) (D K : ℕ) (g : Trial D K) : Iter S :=
  (S.genProcess (S.sel2 B' D) resp Bcut).run (List.ofFn g) (0, 0)

noncomputable def attempt (S : SaddleSystem) (resp : Response S)
    (η B' Bcut : ℝ) (D K : ℕ) (g : Trial D K) : Option (Iter S) := by
  classical
  exact if Passes S η (runOf S resp B' Bcut D K g)
    then some (runOf S resp B' Bcut D K g) else none

noncomputable def result (S : SaddleSystem) (resp : Response S)
    (η B' Bcut : ℝ) (D K : ℕ) (gs : List (Trial D K)) : Option (Iter S) :=
  (Process.retry (attempt S resp η B' Bcut D K)).run gs none

noncomputable def tape (D K t : ℕ) [NeZero D] : PMF (List (Trial D K)) :=
  tapePMF (Law.uniform (Trial D K)) t

-- Sketch: Only a successful check produces a result, which retries retain.
theorem result_passes (S : SaddleSystem) (resp : Response S) (η B' Bcut : ℝ)
    (D K : ℕ) (gs : List (Trial D K)) (z : Iter S)
    (h : result S resp η B' Bcut D K gs = some z) : Passes S η z := by
  unfold result at h
  refine Process.retry_support (attempt S resp η B' Bcut D K) (Passes S η) ?_ gs h
  intro g b hg
  unfold attempt at hg
  split_ifs at hg with hp
  · cases hg
    exact hp

-- Sketch: Independent retries multiply the failure masses, and a successful
-- result passes the residual test by the deterministic theorem.
theorem almost_of_failure (S : SaddleSystem) (resp : Response S)
    (η B' Bcut : ℝ) (D K t : ℕ) [NeZero D]
    (hf : (Law.uniform (Trial D K)).event
      (fun g => attempt S resp η B' Bcut D K g = none) ≤ (1 / 4 : ℚ)) :
    Almost (tape D K t) (fun gs => ∃ z, result S resp η B' Bcut D K gs = some z ∧ Passes S η z)
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
  have hprob : (Law.uniform (Trial D K)).probability t
      (fun gs => result S resp η B' Bcut D K gs = none) ≤ (1 / 4 : ℚ) ^ t := by
    unfold result
    rw [Process.retry_none]
    apply pow_le_pow_left₀ _ hf
    classical
    unfold Independent.Law.event
    apply Finset.sum_nonneg
    intro g _
    apply mul_nonneg
    · exact (Independent.Law.uniform _).nonneg g
    · unfold Independent.Law.indicator
      split_ifs <;> norm_num
  have ha : Almost (tape D K t) (fun gs => result S resp η B' Bcut D K gs ≠ none)
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
    apply tapePMF_almost
    simp only [ne_eq, not_not]
    simpa using (Rat.cast_le (K := ℝ)).mpr hprob
  refine ha.monoOn ?_
  intro gs _ h
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp h
  exact ⟨z, hz, result_passes S resp η B' Bcut D K gs z hz⟩

end BlockFlow.Ipm.Nonlinear.Refine
