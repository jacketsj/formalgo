import BlockFlow.Ipm.Driver.InitialBudget
import BlockFlow.Impl.BuildSpec

/-!
# L5: initial budget on the explicit linear saddle numbering

Paper §4 and §5.2. The initial budget concerns sums of both
residuals' data, the Lyapunov potential, and the solution norm.
Reindexing preserves all of these quantities. Thus the budget
proved on the natural coordinate types applies to sysE, the
system represented by the L3a builder and used by A2.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep
open BlockFlow.Gen.Curvature BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Impl Finset

variable {I : BlockInstance}

/-- Reindexing preserves an exact solution and its initial solver budget. -/
-- Sketch: Transfer the residual equations and domain; each norm and
-- potential is a sum over an equivalently numbered finite type.
theorem initial_reindexE {S : SaddleSystem} {N' p' q' : ℕ}
    (eN : Fin S.N ≃ Fin N') (ep : Fin S.p ≃ Fin p') (eq : Fin S.q ≃ Fin q')
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} {U : ℝ}
    (hsol : S.IsSolution rs vs) (hinit : Initial S rs vs U) :
    let T := S.reindexE eN ep eq
    let r' : Fin N' → ℝ := fun c => rs (eN.symm c)
    let v' : Fin p' → ℝ := fun j => vs (ep.symm j)
    T.IsSolution r' v' ∧ Initial T r' v' U := by
  let T := S.reindexE eN ep eq
  let r' : Fin N' → ℝ := fun c => rs (eN.symm c)
  let v' : Fin p' → ℝ := fun j => vs (ep.symm j)
  have hr : (fun d => r' (eN d)) = rs := by funext d; simp [r']
  have hv : (fun k => v' (ep k)) = vs := by funext k; simp [v']
  have ho : T.IsSolution r' v' := by
    refine ⟨(SaddleSystem.reindexE_dom eN ep eq r').mpr (hr.symm ▸ hsol.1), ?_, ?_⟩
    · intro j
      change (S.reindexE eN ep eq).priceResidual r' v' j = 0
      rw [SaddleSystem.reindexE_priceResidual, hr, hv]
      exact hsol.2.1 _
    · intro c
      change (S.reindexE eN ep eq).primalResidual r' v' c = 0
      rw [SaddleSystem.reindexE_primalResidual, hr, hv]
      exact hsol.2.2 _
  refine ⟨ho, hinit.one_le, ?_, ?_, ?_, ?_, ?_⟩
  · have hN : S.N = N' := by simpa using Fintype.card_congr eN
    have hp : S.p = p' := by simpa using Fintype.card_congr ep
    change (N' : ℝ) + p' ≤ U
    rw [← hN, ← hp]
    exact hinit.dim
  · change (∑ c, |r' c|) + ∑ j, |v' j| ≤ U
    rw [eN.symm.sum_comp (fun c => |rs c|), ep.symm.sum_comp (fun j => |vs j|)]
    exact hinit.norm
  · rw [lyap_initial]
    change (∑ c : Fin N', Phi1 (rs (eN.symm c))) +
      (∑ j : Fin p', Phi1 (vs (ep.symm j))) ≤ U
    rw [eN.symm.sum_comp (fun c => Phi1 (rs c)), ep.symm.sum_comp (fun j => Phi1 (vs j))]
    simpa [lyap_initial, Phi] using hinit.lyap
  · change (∑ j : Fin p', |S.g (ep.symm j)|) ≤ U
    rw [ep.symm.sum_comp (fun j => |S.g j|)]
    exact hinit.price
  · change (∑ c : Fin N', |S.F 0 (eN.symm c)|) ≤ U
    rw [eN.symm.sum_comp (fun c => |S.F 0 c|)]
    exact hinit.primal

-- Sketch: Substitution of equal gradients makes the two system types identical.
private theorem initial_grad_congr {s : IpmState I} {cuts : List (Finset (Fin (I.n + I.m)))}
    {gC gC' : (Fin I.J → ℝ) → Fin I.J → ℝ} (hg : gC = gC')
    {h α mu : ℝ} (hyp : Hyp I s.X cuts gC h α mu) (hyp' : Hyp I s.X cuts gC' h α mu)
    (hτ : 0 ≤ s.st.tau) (U : ℝ) :
    (let S := system s.X s.y s.st gC cuts hyp hτ
      ∃ rs vs, S.IsSolution rs vs ∧ Initial S rs vs U) ↔
    (let S := system s.X s.y s.st gC' cuts hyp' hτ
      ∃ rs vs, S.IsSolution rs vs ∧ Initial S rs vs U) := by
  subst gC'
  rfl

-- Elaborating the explicitly numbered dependent coordinate types requires a larger budget.
set_option maxHeartbeats 1000000 in
/-- The exact solution and the near-linear initial budget hold on
sysE, the actual numbered saddle system of the linear provider. -/
-- Sketch: Obtain sparse_initial_budget, identify the gradient with
-- the constant gradient and reindex the solution and its bounds.
theorem linear_initial_budget {L ε q : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    {s : IpmState I} (hs : TrimmedInv (costGrad I.totalCost) ε s)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q) {overlap : ℕ}
    (hcuts : Gen.CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I s.X) cuts q overlap)
    (p : RefineParameters) (hp : p.Valid I.m s.Γ L ε q (refineDimension I cuts.length))
    (hyp : Hyp I s.X cuts (fun _ => w) p.h p.alpha p.mu) :
    let S := sysE I s.X s.y s.st w cuts hyp hs.stage.tau_pos.le
    ∃ (rs : Fin S.N → ℝ) (vs : Fin S.p → ℝ),
      S.IsSolution rs vs ∧ Initial S rs vs (refinementU I cuts.length p (2 * overlap + 1)) := by
  let U := refinementU I cuts.length p (2 * overlap + 1)
  have hg : costGrad I.totalCost = fun _ => w := funext hlin
  have hyp' : Hyp I s.X cuts (costGrad I.totalCost) p.h p.alpha p.mu := by rw [hg]; exact hyp
  have hi := sparse_initial_budget hcurv hG hm hε0 hε1 hs cuts hq hcuts p hp hyp'
  obtain ⟨rs, vs, hsol, hinitial⟩ :=
    (initial_grad_congr (s := s) hg hyp' hyp hs.stage.tau_pos.le U).mp hi
  let eN := (Fintype.equivFin I.Coord).symm.trans (numC I)
  let ep := (Fintype.equivFin (Fin cuts.length ⊕ Fin I.J)).symm.trans (numP I cuts.length)
  let eq := (Fintype.equivFin (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)).symm.trans (numB I)
  let S0 := system s.X s.y s.st (fun _ => w) cuts hyp hs.stage.tau_pos.le
  have hh := initial_reindexE (S := S0) eN ep eq (rs := rs) (vs := vs) (U := U) hsol hinitial
  refine ⟨fun c => rs (eN.symm c), fun j => vs (ep.symm j), ?_⟩
  change (S0.reindexE eN ep eq).IsSolution (fun c => rs (eN.symm c)) (fun j => vs (ep.symm j)) ∧
    Initial (S0.reindexE eN ep eq) (fun c => rs (eN.symm c)) (fun j => vs (ep.symm j)) U
  exact hh

end BlockFlow.Ipm.Driver
