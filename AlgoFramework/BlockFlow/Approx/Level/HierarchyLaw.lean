import BlockFlow.Approx.Level.Prefix
import Engine.DynamicsSampling

/-!
# L10: conditional sampling of hierarchy prefixes

LRW §5.1. Each call may inspect the complete lower hierarchy.
Its success bound needs to hold only when those levels are valid.
Start at the singleton partition and add L − 1 partitions.
-/

namespace BlockFlow.Approx.Level

open Engine
open scoped ENNReal

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
variable (draw : Prefix n → PMF (Fin n → ℕ))

/-- Law of the next prefix. -/
noncomputable def grow (s : Prefix n) : PMF (Prefix n) := (draw s).map s.push

/-- The sampler may depend on all the earlier levels, as in a fair
cut implementation using the previous hierarchy. -/
def StepGuarantee (G : Digraph n m) (c : Fin m → ℝ) (α β : ℝ) (L : ℕ) (δ : ℝ≥0∞) : Prop :=
  ∀ s, Prefix.Valid G c α β s → s.length < L →
    Almost (draw s) (fun Q => Success G c s.top Q α β) δ

/-- The output law on sequences of level labels. Only indices
strictly below L are used by the cut family. -/
noncomputable def hierarchyLaw (L : ℕ) : PMF (ℕ → Fin n → ℕ) :=
  (Dynamics.sampleSteps (grow draw) (L - 1) (Prefix.start n)).map Prefix.labels

variable {draw} {α β : ℝ} {L : ℕ} {δ : ℝ≥0∞}

-- Sketch: In a valid state with a slot left, a successful level
-- appends a valid partition and consumes that slot.
theorem StepGuarantee.sampling (h : StepGuarantee draw G c α β L δ) :
    (hierarchy G c α β L).Sampling (grow draw)
      (fun k s => Prefix.Valid G c α β s ∧ s.length + k = L) δ where
  next := by
    rintro k s ⟨hv, hl⟩
    have hlt : s.length < L := by omega
    apply Almost.map
    refine (h s hv hlt).monoOn ?_
    intro Q _ hQ
    refine ⟨⟨hlt, Q, hQ, rfl⟩, hv.push hQ, ?_⟩
    simp only [Prefix.push]
    omega

-- Sketch: Sample exactly the missing levels, starting from the
-- singleton partition. Use partial correctness at the final prefix.
theorem hierarchyLaw_almost (h : StepGuarantee draw G c α β L δ)
    (ha : 1 ≤ α) (hb : 1 ≤ β) (hL : 0 < L) :
    Almost (hierarchyLaw draw L) (fun P => Hyp G c P L α β) (↑(L - 1) * δ) := by
  have hs : Prefix.Valid G c α β (Prefix.start n) := Prefix.valid_start ha hb
  have hl : (Prefix.start n).length + (L - 1) = L := by
    simp only [Prefix.start]
    omega
  have hresult := h.sampling.result (L - 1) (Prefix.start n) ⟨hs, hl⟩ Prefix.labels
    (fun t ht => ⟨by simpa using ht.2, rfl⟩) (hierarchy_correct G c α β L)
  exact hresult.monoOn (fun _ _ hp => hp hs)

end BlockFlow.Approx.Level
