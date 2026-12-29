import BlockFlow.Block.Components.Balance
import BlockFlow.Ipm.Nonlinear.Problem
import BlockFlow.Block.Certificate

/-! # Connected subproblem and certificate recovery

The supplied start fixes the new hub demand. Groups, costs, and
the scale for the failure probability stay the same.
-/
namespace BlockFlow.BlockInstance

open Ipm Ipm.Driver

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}

/-- The joined instance under an explicit numbering `num` of `I.G.Hub` (D78). -/
noncomputable def joinWith (I : BlockInstance) (f₀ : Fin I.m → ℝ)
    {k : ℕ} (num : I.G.Hub ≃ Fin k) : BlockInstance :=
  { I with n := k, G := I.G.joinedWith num, demand := (I.G.joinedWith num).inflow f₀ }

noncomputable def join (I : BlockInstance) (f₀ : Fin I.m → ℝ) : BlockInstance :=
  I.joinWith f₀ I.G.number

/-- The connected subproblem under an explicit numbering `num` of `I.G.Hub` (D78). -/
noncomputable def joinProblemWith {k : ℕ} (num : I.G.Hub ≃ Fin k)
    (hf : I.StrictlyFeasible f₀) (hc : I.SmoothCosts L)
    (hm : 1 ≤ I.m) (he : 0 < ε ∧ ε ≤ 1) (hd : 0 < δ) :
    Nonlinear.Problem (I.joinWith f₀ num) where
  f0 := f₀
  L := L
  ε := ε
  δ := δ
  R := max 2 (I.R f₀ L ε δ)
  feasible := ⟨hf.1, fun _ => rfl⟩
  curvature := hc.total
  connected := I.G.joinedWith_connected num hm
  edges := by change 1 ≤ (I.m : ℝ); exact_mod_cast hm
  eps_pos := he.1
  eps_le := he.2
  delta_pos := hd
  size := by
    have h : ((I.joinWith f₀ num).n : ℝ) ≤ I.n := by exact_mod_cast I.G.joinedWith_size num hm
    refine (add_le_add_left h (I.m : ℝ)).trans ?_
    unfold R
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_max_left _ _)) (le_max_right _ _)
  data := by
    have b := dataBounds_of_R (I := I) f₀ L ε δ
    exact ⟨b.two_le, b.edges_le, b.curvature_le, b.inv_eps_le, b.inv_delta_le, b.cost_le,
      b.cap_le, b.coeff_le, b.inv_coeff_le, b.inv_flow_le, b.inv_slack_le⟩

noncomputable def joinProblem (hf : I.StrictlyFeasible f₀) (hc : I.SmoothCosts L)
    (hm : 1 ≤ I.m) (he : 0 < ε ∧ ε ≤ 1) (hd : 0 < δ) :
    Nonlinear.Problem (I.join f₀) :=
  joinProblemWith I.G.number hf hc hm he hd

/-- Restore an exit result from `joinWith` to the original graph (D78). -/
noncomputable def restoreWith (I : BlockInstance) (f₀ : Fin I.m → ℝ)
    {k : ℕ} (num : I.G.Hub ≃ Fin k) (o : ExitResult (I.joinWith f₀ num)) :
    ExitResult I := ⟨o.flow, o.price ∘ I.G.collapseWith num⟩

noncomputable def restore (I : BlockInstance) (f₀ : Fin I.m → ℝ) (o : ExitResult (I.join f₀)) :
    ExitResult I := I.restoreWith f₀ I.G.number o

-- Sketch: The pulled-back prices give exactly the same edge differences.
-- Recover feasibility by comparing component inflows with the start.
theorem restoreWith_certified (hf : I.StrictlyFeasible f₀)
    {k : ℕ} (num : I.G.Hub ≃ Fin k) {o : ExitResult (I.joinWith f₀ num)}
    (ho : (I.joinWith f₀ num).Certified ε δ o.flow o.price) :
    I.Certified ε δ (I.restoreWith f₀ num o).flow (I.restoreWith f₀ num o).price :=
  ⟨⟨ho.1.1, fun v => (I.G.recover_balance_with num (f := o.flow) (g := f₀) ho.1.2 v).trans (hf.2 v)⟩,
   ho.2⟩

theorem restore_certified (hf : I.StrictlyFeasible f₀) {o : ExitResult (I.join f₀)}
    (ho : (I.join f₀).Certified ε δ o.flow o.price) :
    I.Certified ε δ (I.restore f₀ o).flow (I.restore f₀ o).price :=
  restoreWith_certified hf I.G.number ho

theorem empty_certified (hf : I.StrictlyFeasible f₀) (hm : ¬ 1 ≤ I.m)
    (he : 0 < ε) (hd : 0 < δ) : I.Certified ε δ f₀ 0 := by
  haveI : IsEmpty (Fin I.m) := ⟨fun i => by have := i.isLt; omega⟩
  refine ⟨hf, ?_⟩
  have hn := I.objective_nonneg (fun e => (hf.1 e).1.le)
  simp [lowerBound, Certificate.certificateValue]
  nlinarith

end BlockFlow.BlockInstance
