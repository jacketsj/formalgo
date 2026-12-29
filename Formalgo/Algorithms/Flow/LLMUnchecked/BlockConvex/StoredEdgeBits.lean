import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.StoredBits
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.EdgeCosts

set_option linter.all false

/-! # Weighted and separable objectives from a single fair tape

The actual stored numerical trial and hierarchy replay consumes
one tape. Every successful replay retains its certified flow.
The objective reductions transfer this certificate to weighted,
linear and quadratic costs on the original network. -/
namespace Formalgo.Algorithms.BlockConvexFlow
open BlockFlow BlockFlow.Applications BlockFlow.Ipm.Driver

namespace StoredTape

variable {n m J K r : ℕ} {N : Network n m} {P : Partition m J K}
    {ε δ : ℝ} (x : Request N ε δ) (W : Weights P r) {p : ℕ}

/-- A certificate-level cost reduction can be applied to every
successful tape, including tapes outside the fair distribution. -/
theorem powersGuarantee (hp : 1≤p) (a : ℕ)
    (cost : (Fin m→ℝ)→ℝ)
    (compare : ∀ {f : Fin m→ℝ} {price : Fin n→ℝ},
      (W.problem N p).Certified ε δ f price →
      ∀ g, N.Feasible g → cost f ≤ (1+ε)*cost g+δ) :
    let h := validPowers x W hp
    let run := run h a (oracle h a)
    let b := bitBudget h a
    (fairBits b).toOuterMeasure {bits | (run bits).1=none}≤
      ENNReal.ofReal (1/max 2 (m:ℝ)^a) ∧
    ∀ bits, (run bits).2≤b ∧ ∀ o, (run bits).1=some o →
      N.Interior o.flow ∧
      ∀ g, N.Feasible g → cost o.flow≤(1+ε)*cost g+δ := by
  let h := validPowers x W hp
  let f := run h a (oracle h a)
  have H := transfer h a (oracle h a)
  have law := StoredTape.law h a (oracle h a)
  dsimp only
  refine ⟨?_,fun bits=>⟨(H.2 bits).1,?_⟩⟩
  · change (fairBits (bitBudget h a)).toOuterMeasure {bits | (f bits).1=none}≤_
    have hl := law.failure
    unfold flows at hl
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply] at hl
    have he : (fun bits => Option.map ExitResult.flow (f bits).1) ⁻¹' {none} =
        {bits | (f bits).1=none} := by
      ext bits
      simp [Set.mem_preimage]
    rw [← he]
    exact hl
  · intro o ho
    have hc := (H.2 bits).2 o ho
    exact ⟨hc.1,compare hc⟩

end StoredTape

section Powers
variable {n m J K r : ℕ} {N : Network n m} {P : Partition m J K}
    {ε δ : ℝ} (x : Request N ε δ) (W : Weights P r) {p : ℕ}

/-- Weighted powers with overlapping rows within each block. -/
theorem storedWeightedPowersWithBits (hp : 1≤p) (a : ℕ) :
    let h := validPowers x W hp
    let run := StoredTape.run h a (StoredTape.oracle h a)
    let b := bitBudget h a
    (fairBits b).toOuterMeasure {bits | (run bits).1=none}≤
      ENNReal.ofReal (1/max 2 (m:ℝ)^a) ∧
    ∀ bits, (run bits).2≤b ∧ ∀ o, (run bits).1=some o →
      N.Interior o.flow ∧ ∀ g, N.Feasible g →
        W.energy N p o.flow≤(1+ε)*W.energy N p g+δ :=
  StoredTape.powersGuarantee x W hp a (W.energy N p)
    (fun hc=>(W.compare N hp x.relative.1.le hc).2)

variable (w : Fin m→ℝ) (hw : ∀ e, 0≤w e)

/-- Nonnegative linear edge costs, on the original unshifted flows. -/
theorem storedLinearCostWithBits (a : ℕ) :
    let h := validPowers x (diagonal w hw) (p:=1) le_rfl
    let run := StoredTape.run h a (StoredTape.oracle h a)
    let b := bitBudget h a
    (fairBits b).toOuterMeasure {bits | (run bits).1=none}≤
      ENNReal.ofReal (1/max 2 (m:ℝ)^a) ∧
    ∀ bits, (run bits).2≤b ∧ ∀ o, (run bits).1=some o →
      N.Interior o.flow ∧ ∀ g, N.Feasible g →
        (∑ e, w e*o.flow e)≤(1+ε)*(∑ e, w e*g e)+δ :=
  StoredTape.powersGuarantee x (diagonal w hw) (p:=1) le_rfl a _
    (fun hc=>(linear_cost N w hw x.relative.1.le hc).2)

/-- Squared weighted flows above the original edge lower bounds. -/
theorem storedQuadraticCostWithBits (a : ℕ) :
    let h := validPowers x (diagonal w hw) (p:=2) (by decide)
    let run := StoredTape.run h a (StoredTape.oracle h a)
    let b := bitBudget h a
    (fairBits b).toOuterMeasure {bits | (run bits).1=none}≤
      ENNReal.ofReal (1/max 2 (m:ℝ)^a) ∧
    ∀ bits, (run bits).2≤b ∧ ∀ o, (run bits).1=some o →
      N.Interior o.flow ∧ ∀ g, N.Feasible g →
        (∑ e, (w e*(o.flow e-N.lower e))^2)≤
          (1+ε)*(∑ e, (w e*(g e-N.lower e))^2)+δ :=
  StoredTape.powersGuarantee x (diagonal w hw) (p:=2) (by decide) a _
    (fun hc=>(quadratic_cost N w hw x.relative.1.le hc).2)

end Powers
end Formalgo.Algorithms.BlockConvexFlow
