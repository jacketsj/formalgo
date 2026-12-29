import BlockFlow.Block.Center

/-! # Block-convex flow and price certificates

The objective is the sum of convex costs of weighted group loads.
The supplied interior flow need only meet the bounds and demands.
The results here are mathematical existence and duality theorems.
They make no claim about a program, evaluation oracle or running time.
-/
namespace BlockFlow

open Ipm.Certificate

variable {I : BlockInstance} {L : ℝ} {f₀ : Fin I.m → ℝ}

/-- Equations (1) and (3). A feasible flow and vertex prices certify
the requested approximation, even when OPT is zero. -/
theorem blockFlowCertificate (hc : I.SmoothCosts L) (h₀ : I.StrictlyFeasible f₀)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hδ : 0 < δ) :
    ∃ f p, I.StrictlyFeasible f ∧
      I.objective f ≤ (1 + ε) * I.lowerBound f p + δ ∧
      I.lowerBound f p ≤ dual I p ∧ dual I p ≤ I.OPT ∧
      I.objective f ≤ (1 + ε) * I.OPT + δ := by
  -- Sketch: Read the price certificate at the capped stage and use weak duality.
  obtain ⟨f,p,h⟩ := BlockInstance.exists_certified hc h₀ hε hε' hδ
  exact ⟨f,p,h.1,h.2,BlockInstance.lowerBound_le_dual hc h.1 p,
    dual_le_OPT I p ⟨_,h₀.feasible⟩,(h.sound hc hε).2.2⟩

/-- The supremum of the vertex-price dual equals the optimum.
No assumption of attainment by any price vector is needed. -/
theorem blockFlowStrongDuality (hc : I.SmoothCosts L) (h₀ : I.StrictlyFeasible f₀) :
    (⨆ p, dual I p) = I.OPT := by
  -- Sketch: Any strict upper bound below OPT is contradicted by a certificate
  -- with zero relative error and half the remaining additive gap.
  have hu := fun p => dual_le_OPT I p ⟨_, h₀.feasible⟩
  refine le_antisymm (ciSup_le hu) ?_
  by_contra! h
  let d := (I.OPT - ⨆ p, dual I p) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr h)
  obtain ⟨f,p,hf,hgap,hlo,_⟩ :=
    blockFlowCertificate hc h₀ (le_refl 0) zero_le_one hd
  have hb : BddAbove (Set.range (dual I)) := ⟨I.OPT, by rintro _ ⟨q,rfl⟩; exact hu q⟩
  have hp := le_ciSup hb p
  unfold d at hgap
  linarith only [hgap,hlo,hp,I.OPT_le hf.feasible,h]

end BlockFlow
