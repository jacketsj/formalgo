import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.TapeCount

set_option linter.all false

/-! # Run the installed reference solver at the client's data scale

An application may need to amplify for a circuit description or a
sequence of calls. Choose the scale before computing the reservation.
Only pointwise bounds on the starting data are required. -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Ipm.Driver Ipm.Nonlinear Tape.Installed

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ R : ℝ}
    (h : Valid I f₀ L ε δ) (hm : 1 ≤ I.m)
    (size : (I.n + I.m : ℝ) ≤ R) (data : DataBounds I f₀ L ε δ R)

/-- Keep the joined graph and the original objective. The caller can
bound each edge directly, even when their scale sum exceeds R. -/
noncomputable def Valid.problemAtScale : Problem (I.join f₀) :=
  { h.problem hm with
    R := R
    size := by
      have le : ((I.join f₀).n : ℝ) ≤ I.n := by exact_mod_cast I.G.joined_size hm
      exact (add_le_add_left le (I.m : ℝ)).trans size
    data := ⟨data.two_le, data.edges_le, data.curvature_le, data.inv_eps_le,
      data.inv_delta_le, data.cost_le, data.cap_le, data.coeff_le, data.inv_coeff_le,
      data.inv_flow_le, data.inv_slack_le⟩ }

/-- Restoring original vertex prices preserves every successful certificate.
The counted failure bound uses the new schedule and its own tape budget. -/
theorem Valid.countedAtScale (a N : ℕ)
    (funded : installedBudget a (h.problemAtScale hm size data) ≤ N) :
    let d := h.problemAtScale hm size data
    let result := fun xs : List Bool =>
      (installedTape a d (xs.map Bool.toNat) 0).1.map (I.restore f₀)
    (tapeFraction N (fun xs => result xs = none) : ℝ) ≤ 1 / R ^ a ∧
      ∀ xs o, result xs = some o → I.Certified ε δ o.flow o.price := by
  let d := h.problemAtScale hm size data
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) data.two_le
  constructor
  · apply tapeFraction_le (by positivity)
    have law := installedTape_boolAlmost a d N funded
    rw [show Tape.boolWord = Bool.toNat from funext Tape.boolWord_eq] at law
    simp only [fairBits, Engine.Almost, Option.map_eq_none_iff, ne_eq, not_not] at law ⊢
    exact law
  · intro xs o ho
    obtain ⟨out,hout,rfl⟩ := Option.map_eq_some_iff.mp ho
    exact BlockInstance.restore_certified h.start (installedTape_certified a d _ _ hout)

end Formalgo.Algorithms.BlockConvexFlow
