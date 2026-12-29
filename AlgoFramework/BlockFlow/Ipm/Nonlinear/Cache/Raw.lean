import BlockFlow.Ipm.Nonlinear.Cache.Law
import BlockFlow.Ipm.Nonlinear.Raw.Price

/-!
# Specialize the cached numerical loop to a guarded raw job

Numeric settings and exponents are precisely those of the raw
capped trial. Static sparse data and a block F provider are the
only remaining inputs. Exhausted local solves use the original
primal vector, so the equality holds on every represented guarded
job, even if the sampled cuts lack their quality certificate.
-/
namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockSolver Rbcd.Budget
open BlockSolver.Arithmetic Driver Loop Raw BlockFlow.Gen Engine.Stochastic Engine.Independent

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Job d a)

local notation "S" => saddle d a j.ok j.cuts
local notation "U" => config d a j.ok j.cuts

/-- The numerical program associated with the supplied represented
static data and exact block oracle. The fields are model settings;
physical preparation may supply them via a separate scalar plan. -/
noncomputable def jobProgram (data : Data ℝ (S).N (S).p (S).q)
    (cols : Fin (S).p → ColumnTree ℝ (S).q)
    (FCall : ∀ i, BlockCall S i ℝ) : Program S ℝ where
  data := data
  cols := cols
  axis := axisIndex S
  FCall := FCall
  rate := rate (U).initial ((2 * cutOverlap d.R + 1 : ℝ) * width I)
  cutoff := cutoff (U).initial
  radius := Refine.responseBound (U).initial
  tolerance := Refine.rootError (U).initial (width I) (U).b
  eta := (params d j.state (cutQuality d.R a) j.cuts).eta
  bits := (U).precision (width I) S

-- Sketch: The chosen refinement parameters have ell ≥ 100; this
-- makes the initial budget and the top-level sampling rate positive.
theorem jobRate_pos : 0 < rate (U).initial ((2 * cutOverlap d.R + 1 : ℝ) * width I) := by
  have hm : 1 ≤ (I.m : ℝ) := by exact_mod_cast d.edges
  have hv : (params d j.state (cutQuality d.R a) j.cuts).Valid I.m (point d j.state).Γ
      d.L d.ε (cutQuality d.R a) (refineDimension I j.cuts.length) :=
    Parameters.rounded_refine_parameters_valid (zero_lt_one.trans_le hm) j.ok.budget
      d.curvature.1 d.eps_pos (qualityCert d a)
      (by unfold refineDimension; positivity)
  have hell : 0 ≤ (params d j.state (cutQuality d.R a) j.cuts).ell := by linarith [hv.ell_lo]
  have hU : 1 ≤ (U).initial := refinementU_ge_one I hm j.cuts.length hell (by positivity)
  unfold rate
  positivity

-- Sketch: The actual rounded local service has exactly the reference
-- response, including exhaustion. Its F provider can be any one
-- with the same exact fiber output, by local callback congruence.
theorem jobProgram_rep {data : Data ℝ (S).N (S).p (S).q}
    {cols : Fin (S).p → ColumnTree ℝ (S).q} {FCall : ∀ i, BlockCall S i ℝ}
    (hd : data.Rep S) (hc : ∀ i, (cols i).Rep S i) (hF : ∀ i, FSpec S i (FCall i)) :
    (jobProgram j data cols FCall).Rep
      (Raw.response d j.ok (qualityCert d a) j.cuts (cutOverlap d.R) (width I)) := by
  refine ⟨hd, hc, hF, jobRate_pos j, ?_⟩
  intro st r v h i
  let R := Refine.responseBound (U).initial
  let ω := Refine.rootError (U).initial (width I) (U).b
  have he := OracleWork.implementation_response_congr (FCall i)
    (Oracle.referenceBlockMap (safe d j.ok (qualityCert d a) j.cuts) j.ok.scale i)
    (hF i) (Oracle.referenceBlockMap_spec (safe d j.ok (qualityCert d a) j.cuts) j.ok.scale i)
    r v R ω (U).radius (U).lip
  have hr := responseM_reference_rep hd h (FCall i) (hF i) R ω (U).radius (U).lip
  rw [he] at hr
  exact hr

/-- The interpreted output of supplied retry tables, mapped back to
an IPM state through the ordinary nonlinear refinement update. -/
noncomputable def jobResult (p : Program S ℝ) (gs : List (Refine.Trial (U).b.D (U).b.K)) :
    Option (IpmState I) :=
  (evalExact (p.retryM (blocks d a j) gs)).map fun z =>
    refineResultNum (point d j.state) j.cuts (params d j.state (cutQuality d.R a) j.cuts) z.1 z.2

-- Sketch: Exact cached retry replay, followed by the existing
-- decoded state update. The PMF is the raw trial law on this job.
theorem jobResult_law {data : Data ℝ (S).N (S).p (S).q}
    {cols : Fin (S).p → ColumnTree ℝ (S).q} {FCall : ∀ i, BlockCall S i ℝ}
    (hd : data.Rep S) (hc : ∀ i, (cols i).Rep S i) (hF : ∀ i, FSpec S i (FCall i)) (t : ℕ) :
    (tapePMF (Law.uniform (Refine.Trial (U).b.D (U).b.K)) (2*t)).map
      (jobResult j (jobProgram j data cols FCall)) =
      Raw.trial d j.ok (qualityCert d a) j.cuts (cutOverlap d.R) (width I) t := by
  let p := jobProgram j data cols FCall
  have hp := jobProgram_rep j hd hc hF
  have hl := p.retryM_law hp (U).b.D (U).b.K t (2 / (width I : ℝ))
  let f := fun z : Pair S ℝ => refineResultNum (point d j.state) j.cuts
    (params d j.state (cutQuality d.R a) j.cuts) z.1 z.2
  change (tapePMF (Law.uniform (Refine.Trial (U).b.D (U).b.K)) (2*t)).map
    (fun gs => (evalExact (p.retryM (Cap.limit (U).b.K (2 / (width I : ℝ))) gs)).map f) = _
  calc
    _ = ((tapePMF (Law.uniform (Refine.Trial (U).b.D (U).b.K)) (2*t)).map
        (fun gs => evalExact (p.retryM (Cap.limit (U).b.K (2 / (width I : ℝ))) gs))).map
          (Option.map f) := by rw [PMF.map_comp]; rfl
    _ = _ := by
      rw [hl, PMF.map_comp]
      have he : Option.map f ∘ Option.map (Subtype.val : {z : Pair S ℝ // Algo.Passes S p.eta z} → Pair S ℝ) =
          Option.map (fun z => f z.val) := by
        funext x
        cases x <;> rfl
      rw [he]
      rfl

end BlockFlow.Ipm.Nonlinear.Cache
