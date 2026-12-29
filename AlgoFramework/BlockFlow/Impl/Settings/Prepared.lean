import BlockFlow.Impl.Settings.ParameterSize
import BlockFlow.Ipm.Driver.RefineWork

/-!
# Prepare a saddle call using represented numerical parameters

The existing refinement correctness contract permits any parameters
satisfying A3c. Use that contract to construct the same exact builder
input for a supplied rational choice; no square-root choice is needed.
-/

namespace BlockFlow.Impl.Settings

open Engine BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle
open BlockFlow.Gen.Curvature BlockFlow.Ipm.PriceRep BlockFlow.Impl BlockFlow.Rbcd

variable {I : BlockInstance}

/-- Prepare the existing proof-carrying numerical call using
a valid supplied parameter record. -/
noncomputable def prepareWith {a : Schedule I} {L ε : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hm : 1 ≤ (I.m : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : Fin I.J → ℝ)
    (hlin : ∀ z, costGrad I.totalCost z = w) (hb : Function.Bijective I.block)
    {phase : Phase} {n : ℕ} {s : IpmState I}
    (hs : ActiveInv a (costGrad I.totalCost) ε phase n s)
    {lam : Fin I.J → ℝ} (hlam : TrimOK s lam)
    (cuts : List (Finset (Fin (I.n + I.m)))) {q : ℝ} (hq : 0 ≤ q) {overlap : ℕ}
    (hcuts : Gen.CutCoords.SparseGuarantee (splitGraph I.G)
      (splitWeights I (trimState s lam).X) cuts q overlap)
    (p : RefineParameters)
    (hp : p.Valid I.m (trimState s lam).Γ L ε q (refineDimension I cuts.length)) :
    LinearCallInput s w L ε hs.ipm.1.tau_pos.le := by
  let t := trimState s lam
  have ht := active_trim_invariant hcurv hm hs hlam
  have hm0 : 0 < (I.m : ℝ) := by linarith
  have hyp' := refinement_hyp hcurv hm0 hε0 hε1 hq ht cuts p hp
  have hg : costGrad I.totalCost = fun _ => w := funext hlin
  have hyp : Hyp I t.X cuts (fun _ => w) p.h p.alpha p.mu := by rwa [hg] at hyp'
  let hxex := (ipmIn_exists_iff t.X s.y s.st w cuts p.alpha p.h p.mu).mpr hb
  let x := Classical.choose hxex
  have hx := Classical.choose_spec hxex
  exact ⟨lam, hlam, cuts, q, hq, overlap, hcuts, p, hp, hyp, (buildVal x).1,
    hx.buildVal_rep hyp hs.ipm.1.tau_pos.le⟩

end BlockFlow.Impl.Settings
