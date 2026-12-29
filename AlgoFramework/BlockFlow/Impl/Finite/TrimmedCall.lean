import BlockFlow.Impl.Finite.LinearProgram
import BlockFlow.Impl.Settings.ReducedWork

/-!
# Finite saddle calls from an already trimmed state

An actual finite trim has a represented point and the same
`TrimmedInv` as an exact trim. The subsequent saddle call needs
only that point, prices, stage, inflated accuracy target, sparse
cut guarantee and represented data. Separate this prepared call
from the method used to produce its trimmed point.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle
open BlockFlow.Gen.Curvature BlockFlow.Ipm.PriceRep BlockFlow.Impl BlockFlow.Rbcd
open BlockFlow.Algo

variable {I : BlockInstance}

/-- The actual post-trim input and its exact saddle data contract. -/
structure TrimmedCallInput (t : IpmState I) (w : Fin I.J → ℝ) (L ε : ℝ)
    (hτ : 0 ≤ t.st.tau) where
  cuts : List (Finset (Fin (I.n + I.m)))
  quality : ℝ
  quality_nonneg : 0 ≤ quality
  overlap : ℕ
  sparse : CutCoords.SparseGuarantee (splitGraph I.G)
    (splitWeights I t.X) cuts quality overlap
  params : RefineParameters
  params_valid : params.Valid I.m t.Γ L ε quality (refineDimension I cuts.length)
  hyp : Hyp I t.X cuts (fun _ => w) params.h params.alpha params.mu
  data : SysData ℝ (I.m + (I.m + I.J)) (cuts.length + I.J) (I.m + (I.m + I.K))
  data_rep : data.Rep (sysE I t.X t.y t.st w cuts hyp hτ)

namespace TrimmedCallInput

variable {t : IpmState I} {w : Fin I.J → ℝ} {L ε : ℝ} {hτ : 0 ≤ t.st.tau}

/-- The actual numbered saddle system after the trim. -/
noncomputable def saddle (c : TrimmedCallInput t w L ε hτ) : SaddleSystem :=
  sysE I t.X t.y t.st w c.cuts c.hyp hτ

/-- The same scalar solve plan at the post-trim input. -/
noncomputable def plan (c : TrimmedCallInput t w L ε hτ) : SolvePlan :=
  linearPlan t w c.cuts c.params c.overlap c.hyp hτ

/-- Recover the trimmed-call view of an original prepared call. -/
def ofLinearCall {s : IpmState I} {hτ : 0 ≤ s.st.tau}
    (c : LinearCallInput s w L ε hτ) :
    TrimmedCallInput (trimState s c.lam) w L ε hτ :=
  ⟨c.cuts,c.quality,c.quality_nonneg,c.overlap,c.sparse,c.params,c.params_valid,c.hyp,
    c.data,c.data_rep⟩

end TrimmedCallInput

/-- Prepare the data for any trimmed point satisfying the invariant,
using any valid rational parameter choice. -/
noncomputable def prepareTrimmed {t : IpmState I} {L ε : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hm : 1 ≤ (I.m : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : Fin I.J → ℝ)
    (hlin : ∀ z, costGrad I.totalCost z = w) (hb : Function.Bijective I.block)
    (ht : TrimmedInv (costGrad I.totalCost) ε t)
    (cuts : List (Finset (Fin (I.n + I.m)))) {q : ℝ} (hq : 0 ≤ q) {overlap : ℕ}
    (hcuts : CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I t.X) cuts q overlap)
    (p : RefineParameters) (hp : p.Valid I.m t.Γ L ε q (refineDimension I cuts.length)) :
    TrimmedCallInput t w L ε ht.stage.tau_pos.le := by
  have hm0 : 0 < (I.m : ℝ) := by linarith
  have hyp' := refinement_hyp hcurv hm0 hε0 hε1 hq ht cuts p hp
  have hg : costGrad I.totalCost = fun _ => w := funext hlin
  have hyp : Hyp I t.X cuts (fun _ => w) p.h p.alpha p.mu := by rwa [hg] at hyp'
  let hxex := (ipmIn_exists_iff t.X t.y t.st w cuts p.alpha p.h p.mu).mpr hb
  let x := Classical.choose hxex
  let hx := Classical.choose_spec hxex
  exact ⟨cuts,q,hq,overlap,hcuts,p,hp,hyp,(buildVal x).1,
    hx.buildVal_rep hyp ht.stage.tau_pos.le⟩

variable (d : LinearProblem I) {t : IpmState I} {hτ : 0 ≤ t.st.tau}
variable (c : TrimmedCallInput t d.w d.L d.ε hτ)

/-- The same finite scalar program at the actual post-trim data,
independent of how its point was trimmed. -/
noncomputable def trimmedProgram (k : ℕ) : AttemptSpec c.saddle (2 ^ c.plan.bits) :=
  scalarProgram (scalarData_num t.X t.y t.st d.w c.cuts c.hyp hτ)
    c.data d.R (refinementU I c.cuts.length c.params (2*c.overlap+1))
    I.m (2*c.overlap+1) k c.params

/-- At an exact trim the generalized program is the original
finite solver. Both programs use the same represented data. -/
-- Sketch: The post-trim view simply copies the prepared fields.
theorem trimmedProgram_ofLinearCall {s : IpmState I} {hτ : 0 ≤ s.st.tau}
    (c : LinearCallInput s d.w d.L d.ε hτ) (k : ℕ) :
    trimmedProgram d (TrimmedCallInput.ofLinearCall c) k = linearProgram d c k := rfl

/-- The exact solution, initial budget and sparse scalar bounds
needed to fund the program follow directly from the actual
trimmed invariant. -/
-- Sketch: Use the existing initial budget on the numbered saddle,
-- the represented support bound, and the parameter-size contract.
theorem trimmedProgram_funded {k : ℕ}
    (ht : TrimmedInv (costGrad I.totalCost) d.ε t)
    (sz : (I.n + I.m : ℝ) ≤ d.R)
    (ho : (c.overlap : ℝ) ≤ dyadicScale d.R ^ k)
    (hp : ParameterSizes c.params (dyadicScale d.R) k) :
    ∃ rs vs ε ζ, (trimmedProgram d c k).Funded rs vs ε ζ := by
  let a : ScalarData c.saddle := scalarData_num t.X t.y t.st d.w c.cuts c.hyp hτ
  obtain ⟨rs,vs,hsol,hu⟩ := linear_initial_budget d.curvature d.connected d.edges
    d.eps_pos d.eps_le d.w d.linear ht c.cuts c.quality_nonneg c.sparse c.params
    c.params_valid c.hyp
  have hrow := system_rowSupport t.y t.st c.hyp hτ c.sparse.overlap
  have hrowE : c.saddle.RowSupport (2*c.overlap+1) := hrow.reindexE
    ((Fintype.equivFin I.Coord).symm.trans (numC I))
    ((Fintype.equivFin (Fin c.cuts.length ⊕ Fin I.J)).symm.trans (numP I c.cuts.length))
    ((Fintype.equivFin (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)).symm.trans (numB I))
  have hb := scalarData_num_bounds t.X t.y t.st d.w c.cuts c.hyp hτ
  have hU := refinementU_power d.data.two_le sz ho c.cuts c.sparse.overlap
    c.sparse.nonempty c.params (by linarith [hp.ell_lower]) hp.ell_upper
  have hmass : ((2*c.overlap+1 : ℕ) : ℝ) ≤ dyadicScale d.R ^ (k+2) := by
    push_cast
    exact sparse_rowMass_power (d.data.two_le.trans (le_dyadicScale d.R)) ho
  exact ⟨rs,vs,scalarProgram_funded a c.data_rep hsol hu hrowE (by omega) hb
    d.data.two_le (Nat.cast_nonneg _) (d.data.edges_le.trans (le_dyadicScale d.R))
    hU hmass hp rfl rfl⟩

end BlockFlow.Impl.Finite
