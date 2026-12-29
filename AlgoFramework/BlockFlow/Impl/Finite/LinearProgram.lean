import BlockFlow.Impl.Finite.ScalarProgram
import BlockFlow.Impl.Settings.CallWork
import BlockFlow.Ipm.Driver.LinearProblem

/-!
# Finite solver for a prepared linear IPM call

Use the exact data already represented by a prepared call. The
only extra scale conditions are the existing overlap and parameter
size bounds. The solver works with any valid parameter choice in
this envelope, including the rational reduced-instance choice.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle
open BlockFlow.Gen.Curvature BlockFlow.Ipm.PriceRep BlockFlow.Rbcd BlockFlow.Rbcd.Budget
open BlockFlow.Impl BlockFlow.Algo

variable {I : BlockInstance} (d : LinearProblem I)
variable {s : IpmState I} {hτ : 0 ≤ s.st.tau}
variable (c : LinearCallInput s d.w d.L d.ε hτ)

noncomputable def linearProgram (k : ℕ) : AttemptSpec c.saddle (2 ^ c.plan.bits) :=
  scalarProgram (scalarData_num (trimState s c.lam).X s.y s.st d.w c.cuts c.hyp hτ)
    c.data d.R (refinementU I c.cuts.length c.params (2 * c.overlap + 1))
    I.m (2 * c.overlap + 1) k c.params

-- Sketch: Trim preserves the active invariant needed for the
-- starting budget. Reindex the sparse row and solution statements
-- onto exactly the coordinates supplied to the numerical kernel.
theorem linearProgram_funded {phase : Phase} {r k : ℕ}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase r s)
    (sz : (I.n + I.m : ℝ) ≤ d.R)
    (ho : (c.overlap : ℝ) ≤ dyadicScale d.R ^ k)
    (hp : ParameterSizes c.params (dyadicScale d.R) k) :
    ∃ rs vs ε ζ, (linearProgram d c k).Funded rs vs ε ζ := by
  let t := trimState s c.lam
  let a : ScalarData c.saddle := scalarData_num t.X s.y s.st d.w c.cuts c.hyp hτ
  have ht := active_trim_invariant d.curvature d.edges hs c.trim_ok
  obtain ⟨rs, vs, hsol, hu⟩ := linear_initial_budget d.curvature d.connected d.edges
    d.eps_pos d.eps_le d.w d.linear ht c.cuts c.quality_nonneg c.sparse c.params
    c.params_valid c.hyp
  have hrow := system_rowSupport s.y s.st c.hyp hτ c.sparse.overlap
  have hrowE : c.saddle.RowSupport (2 * c.overlap + 1) := hrow.reindexE
    ((Fintype.equivFin I.Coord).symm.trans (numC I))
    ((Fintype.equivFin (Fin c.cuts.length ⊕ Fin I.J)).symm.trans (numP I c.cuts.length))
    ((Fintype.equivFin (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)).symm.trans (numB I))
  have hb := scalarData_num_bounds t.X s.y s.st d.w c.cuts c.hyp hτ
  have hU := refinementU_power d.data.two_le sz ho c.cuts c.sparse.overlap
    c.sparse.nonempty c.params (by linarith [hp.ell_lower]) hp.ell_upper
  have hmass : ((2 * c.overlap + 1 : ℕ) : ℝ) ≤ dyadicScale d.R ^ (k + 2) := by
    push_cast
    exact sparse_rowMass_power (d.data.two_le.trans (le_dyadicScale d.R)) ho
  exact ⟨rs, vs, scalarProgram_funded a c.data_rep hsol hu hrowE (by omega) hb
    d.data.two_le (Nat.cast_nonneg _) (d.data.edges_le.trans (le_dyadicScale d.R))
    hU hmass hp rfl rfl⟩

end BlockFlow.Impl.Finite
