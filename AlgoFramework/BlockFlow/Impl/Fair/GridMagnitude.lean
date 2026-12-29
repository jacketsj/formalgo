import BlockFlow.Impl.Fair.GridWidth
import BlockFlow.Impl.Fair.RationalProvider

/-!
# Magnitude and common denominator of the fair reply

An admissible game request has a correct real fair pair. Rational
coupling transfers the edge capacities and the denominator proof
bounds the same returned vector for every edge simultaneously.
-/

namespace BlockFlow.Impl.Fair.Grid

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E : ℕ}

open BlockFlow.Impl.CMGGame BlockFlow.Approx Engine.Library

variable {G : Digraph n m} {c : Fin m → ℝ} {C : CMGContext G c}

-- Sketch: Rational transfer agrees with the actual successful
-- answer. Apply the capacity condition of its fair-pair certificate.
theorem magnitude {f : FairCall ℚ n m} {g : FairCall ℝ n m}
    (hg : g.Correct C) (hf : FairCall.RatRep f g)
    (R A : Finset (Fin n)) (ha : A ⊆ C.active R)
    {v : Fin (m + (n + (n + n))) → ℚ}
    (hv : IndexedRep ScalarRep v (referenceCaps C R A)) :
    ∃ z, evalRat (f v) = some (some z) ∧ ∀ e, |z.f e| ≤ v e := by
  obtain ⟨out, ho, hs⟩ := hg R A ha
  obtain ⟨r, hr, h⟩ := hf v _ hv
  rw [ho] at h
  cases r with
  | none => exact False.elim h
  | some z =>
    change FairData.RatRep z out at h
    refine ⟨z, hr, fun e => ?_⟩
    have hc : |out.f e| ≤ referenceCaps C R A e := hs.fair.2.2.1 e
    have he : (z.f e : ℝ) = out.f e := h.flow e
    rw [← he, ← hv e] at hc
    exact_mod_cast hc

end BlockFlow.Impl.Fair.Grid
