import BlockFlow.Ipm.Numbering
import BlockFlow.Ipm.SaddleSupport
import BlockFlow.Ipm.SaddleExistence
import BlockFlow.Ipm.CenterMoves
import BlockFlow.Ipm.Driver.LinearInitial
import BlockFlow.Ipm.Driver.RefineAccepted
import BlockFlow.Ipm.Driver.InitialBudget

/-!
# Facts about the saddle system in any numbering (PLAN D78)

`Saddle.systemWith` is a renaming of `Saddle.system` (`systemWith_eq_reindexE`), so every
fact about `system` transfers. Only bijectivity of the numberings is used.
-/

namespace BlockFlow.Rbcd.SaddleSystem

open Finset

variable {S : SaddleSystem} {N' p' q' : ℕ} (eN : Fin S.N ≃ Fin N') (ep : Fin S.p ≃ Fin p')
  (eq : Fin S.q ≃ Fin q')

theorem reindexE_blockDim (i : Fin q') :
    (S.reindexE eN ep eq).blockDim i = S.blockDim (eq.symm i) := by
  change (univ.filter fun c : Fin N' => eq (S.blk (eN.symm c)) = i).card =
    (univ.filter fun d : Fin S.N => S.blk d = eq.symm i).card
  refine card_equiv eN.symm fun c => ?_
  simp [Equiv.eq_symm_apply]

theorem reindexE_mBlock (i : Fin q') (j : Fin p') :
    (S.reindexE eN ep eq).mBlock i j = S.mBlock (eq.symm i) (ep.symm j) := by
  change ∑ c ∈ univ.filter (fun c : Fin N' => eq (S.blk (eN.symm c)) = i),
      |S.M (eN.symm c) (ep.symm j)| =
    ∑ d ∈ univ.filter (fun d : Fin S.N => S.blk d = eq.symm i), |S.M d (ep.symm j)|
  refine sum_equiv eN.symm (fun c => ?_) fun _ _ => rfl
  simp [Equiv.eq_symm_apply]

theorem reindexE_potential {φ : (Fin S.N → ℝ) → ℝ} (h : S.Potential φ) :
    (S.reindexE eN ep eq).Potential (fun r => φ (fun d => r (eN d))) := by
  let L : (Fin N' → ℝ) →L[ℝ] (Fin S.N → ℝ) :=
    ContinuousLinearMap.pi fun d => ContinuousLinearMap.proj (eN d)
  have hdom (r : Fin N' → ℝ) : (S.reindexE eN ep eq).Dom r ↔ S.Dom (L r) :=
    reindexE_dom eN ep eq r
  have hsum (b : Fin S.N → ℝ) (r : Fin N' → ℝ) :
      ∑ c : Fin N', b (eN.symm c) * r c = ∑ d, b d * r (eN d) :=
    (Fintype.sum_equiv eN _ _ fun d => by simp).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ConvexOn ℝ {r : Fin N' → ℝ | (S.reindexE eN ep eq).Dom r} _
    have hset : {r : Fin N' → ℝ | (S.reindexE eN ep eq).Dom r} =
        L.toLinearMap ⁻¹' {r | S.Dom r} := Set.ext hdom
    rw [hset]
    exact h.convex.comp_linearMap L.toLinearMap
  · intro r hr
    have hg := (h.grad (L r) ((hdom r).mp hr)).comp r L.hasFDerivAt
    refine hg.congr_fderiv ?_
    ext v
    have := hsum (fun d => S.F (L r) d) v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact this.symm
  · obtain ⟨a, b, hb⟩ := h.affine_lb
    refine ⟨a, fun c => b (eN.symm c), fun r hr => ?_⟩
    exact le_of_eq_of_le (congrArg (a + ·) (hsum b r)) (hb (L r) ((hdom r).mp hr))
  · obtain ⟨a, b, hb⟩ := h.barrier
    refine ⟨a, fun c => b (eN.symm c), fun M => ?_⟩
    obtain ⟨ε, hε, hM⟩ := hb M
    refine ⟨ε, hε, fun r hr ⟨c, hc⟩ => ?_⟩
    refine le_of_eq_of_le (congrArg (M + a + ·) (hsum b r))
      (hM (L r) ((hdom r).mp hr) ⟨eN.symm c, ?_⟩)
    change r (eN (eN.symm c)) < S.lo (eN.symm c) + ε
    rw [eN.apply_symm_apply]
    exact hc

/-- Renaming back recovers the system. -/
theorem reindexE_symm : (S.reindexE eN ep eq).reindexE eN.symm ep.symm eq.symm = S := by
  unfold reindexE
  cases S
  congr 1 <;> funext <;> simp

/-- Carry a solution and its budget along an equality of systems of the same dimensions. -/
theorem initial_of_eq {A B : SaddleSystem} (h : A = B) (hN : A.N = B.N) (hp : A.p = B.p)
    {r : Fin B.N → ℝ} {v : Fin B.p → ℝ} {U : ℝ}
    (x : A.IsSolution (fun c => r (Fin.cast hN c)) (fun j => v (Fin.cast hp j)) ∧
      BlockFlow.Rbcd.Budget.Initial A (fun c => r (Fin.cast hN c)) (fun j => v (Fin.cast hp j)) U) :
    B.IsSolution r v ∧ BlockFlow.Rbcd.Budget.Initial B r v U := by
  subst h
  exact x

theorem potential_of_eq {A B : SaddleSystem} (h : A = B) (hN : A.N = B.N)
    {φ : (Fin B.N → ℝ) → ℝ} (x : A.Potential (fun r => φ (fun c => r (Fin.cast hN.symm c)))) :
    B.Potential φ := by
  subst h
  exact x

theorem passes_of_eq {A B : SaddleSystem} (h : A = B) (hN : A.N = B.N) (hp : A.p = B.p) {η : ℝ}
    {r : Fin B.N → ℝ} {v : Fin B.p → ℝ}
    (x : BlockFlow.Algo.Passes A η (fun c => r (Fin.cast hN c), fun j => v (Fin.cast hp j))) :
    BlockFlow.Algo.Passes B η (r, v) := by
  subst h
  exact x

end BlockFlow.Rbcd.SaddleSystem

namespace BlockFlow.Ipm.Saddle

open BlockFlow BlockFlow.Rbcd BlockFlow.Ipm.PriceRep BlockFlow.Gen.Curvature Finset
open BlockFlow.Gen.CutCoords

variable {I : BlockInstance}

/-- The renaming from the arbitrary numbering to a given one. -/
noncomputable abbrev perm {α : Type*} [Fintype α] (e : α ≃ Fin (Fintype.card α)) :
    Fin (Fintype.card α) ≃ Fin (Fintype.card α) :=
  (Fintype.equivFin α).symm.trans e

@[simp] theorem perm_equivFin {α : Type*} [Fintype α] (e : α ≃ Fin (Fintype.card α)) (a : α) :
    perm e (Fintype.equivFin α a) = e a := by
  simp [perm]

variable {X : I.Coord → ℝ} {y : I.Row → ℝ} {st : I.Stage}
  {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))}
  {eC : CoordNum I} {eP : CutNum I 𝒞.length} {eB : BlockNum I}
  {h α mu : ℝ} {hyp : Hyp I X 𝒞 gC h α mu} {hτ : 0 ≤ st.tau}

/-- The arbitrary numbering is a renaming of any given one. -/
theorem system_eq_reindexE_systemWith (eC : CoordNum I) (eP : CutNum I 𝒞.length)
    (eB : BlockNum I) :
    system X y st gC 𝒞 hyp hτ = (systemWith X y st gC 𝒞 eC eP eB hyp hτ).reindexE
      (perm eC).symm (perm eP).symm (perm eB).symm := by
  unfold system systemWith SaddleSystem.reindexE
  congr 1
  · funext c
    simp [perm]
  · funext c k
    simp [perm]
  · funext k
    simp [perm]
  · funext r c
    simp [perm]

/-- A solution in any numbering, with its initial budget, renamed to the arbitrary one. -/
theorem initial_of_systemWith {U : ℝ}
    {r : Fin (Fintype.card I.Coord) → ℝ}
    {v : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) → ℝ}
    (hsol : (systemWith X y st gC 𝒞 eC eP eB hyp hτ).IsSolution r v)
    (hu : BlockFlow.Rbcd.Budget.Initial (systemWith X y st gC 𝒞 eC eP eB hyp hτ) r v U) :
    (system X y st gC 𝒞 hyp hτ).IsSolution (fun d => r (perm eC d))
        (fun j => v (perm eP j)) ∧
      BlockFlow.Rbcd.Budget.Initial (system X y st gC 𝒞 hyp hτ) (fun d => r (perm eC d))
        (fun j => v (perm eP j)) U := by
  have h := BlockFlow.Ipm.Driver.initial_reindexE (perm eC).symm (perm eP).symm
    (perm eB).symm hsol hu
  exact SaddleSystem.initial_of_eq (system_eq_reindexE_systemWith eC eP eB).symm rfl rfl h

theorem systemWith_F (r : Fin (Fintype.card I.Coord) → ℝ) (c : Fin (Fintype.card I.Coord)) :
    (systemWith X y st gC 𝒞 eC eP eB hyp hτ).F r c =
      (system X y st gC 𝒞 hyp hτ).F (fun d => r (perm eC d)) ((perm eC).symm c) := by
  simp [system, systemWith, perm]

theorem system_rowSupport_with {L : ℕ} (hc : Overlap 𝒞 L) :
    (systemWith X y st gC 𝒞 eC eP eB hyp hτ).RowSupport (2 * L + 1) := by
  rw [systemWith_eq_reindexE]
  exact (system_rowSupport y st hyp hτ hc).reindexE _ _ _

theorem system_potential_with (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) (eC : CoordNum I) (eP : CutNum I 𝒞.length)
    (eB : BlockNum I) {h α mu L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hyp : Hyp I X 𝒞 (costGrad I.totalCost) h α mu) (hτ : 0 ≤ st.tau)
    (hc : ∀ i, 0 ≤ st.c i) :
    (systemWith X y st (costGrad I.totalCost) 𝒞 eC eP eB hyp hτ).Potential
      (fun r => phiOf X y st h α (fun d => r (perm eC d))) := by
  refine SaddleSystem.potential_of_eq
    (systemWith_eq_reindexE X y st (costGrad I.totalCost) 𝒞 eC eP eB hyp hτ).symm rfl ?_
  exact SaddleSystem.reindexE_potential (perm eC) (perm eP) (perm eB)
    (system_potential X y st 𝒞 hcurv hyp hτ hc)

/-- Residual acceptance in any numbering is acceptance of the renamed iterate. -/
theorem passes_systemWith {η : ℝ}
    {r : Fin (Fintype.card I.Coord) → ℝ}
    {v : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) → ℝ}
    (hp : BlockFlow.Algo.Passes (systemWith X y st gC 𝒞 eC eP eB hyp hτ) η (r, v)) :
    BlockFlow.Algo.Passes (system X y st gC 𝒞 hyp hτ) η
      (fun d => r (perm eC d), fun j => v (perm eP j)) := by
  replace hp : BlockFlow.Algo.Passes ((system X y st gC 𝒞 hyp hτ).reindexE (perm eC)
      (perm eP) (perm eB)) η (r, v) :=
    SaddleSystem.passes_of_eq
      (systemWith_eq_reindexE X y st gC 𝒞 eC eP eB hyp hτ) rfl rfl hp
  refine ⟨fun j => ?_, fun c => ?_, (SaddleSystem.reindexE_dom _ _ _ r).mp hp.2.2⟩
  · have := hp.1 (perm eP j)
    erw [SaddleSystem.reindexE_priceResidual] at this
    erw [Equiv.symm_apply_apply] at this
    exact this
  · have := hp.2.1 (perm eC c)
    erw [SaddleSystem.reindexE_primalResidual] at this
    erw [Equiv.symm_apply_apply] at this
    exact this

theorem pairing_eq_J_with {Xs : I.Coord → ℝ}
    (r r₀ : Fin (Fintype.card I.Coord) → ℝ)
    (hr : ∀ c, -1 / h < r c) (hr₀ : ∀ c, -1 / h < r₀ c)
    (hmoved : moved I X h (fun d => r₀ (eC d)) = Xs) :
    ∑ c, ((systemWith X y st gC 𝒞 eC eP eB hyp hτ).F r c -
        (systemWith X y st gC 𝒞 eC eP eB hyp hτ).F r₀ c) * (r c - r₀ c) =
      I.Jmeas gC st Xs (moved I X h (fun d => r (eC d))) / (α * h ^ 2) := by
  have hp := pairing_eq_J X y st 𝒞 gC hyp hτ (Xs := Xs) (fun d => r (perm eC d))
    (fun d => r₀ (perm eC d)) (fun _ => hr _) (fun _ => hr₀ _) (by simpa using hmoved)
  simp only [perm_equivFin] at hp
  rw [← hp]
  symm
  refine Fintype.sum_equiv (perm eC) _ _ fun d => ?_
  change _ = ((systemWith X y st gC 𝒞 eC eP eB hyp hτ).F r (perm eC d) -
    (systemWith X y st gC 𝒞 eC eP eB hyp hτ).F r₀ (perm eC d)) *
      (r (perm eC d) - r₀ (perm eC d))
  rw [systemWith_F, systemWith_F, Equiv.symm_apply_apply]
  rfl

end BlockFlow.Ipm.Saddle

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep BlockFlow.Gen.Curvature
open BlockFlow.Algo BlockFlow.Rbcd BlockFlow.Rbcd.Budget

variable {I : BlockInstance}

/-- `refineResult` for an iterate indexed by any numbering. -/
noncomputable def refineResultWith (eC : CoordNum I) (s : IpmState I)
    (cuts : List (Finset (Fin (I.n + I.m)))) (eP : CutNum I cuts.length)
    (p : RefineParameters) (r : Fin (Fintype.card I.Coord) → ℝ)
    (v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ) : IpmState I :=
  ⟨moved I s.X p.h (fun i => r (eC i)),
    movedPrices I s.X cuts s.y p.alpha p.h (fun k => v (eP k)),
    s.st, s.Γ / 10⟩

/-- The update on the computable numbering of `Saddle.coordNum` and `Saddle.cutNum`. -/
noncomputable abbrev refineResultNum (s : IpmState I)
    (cuts : List (Finset (Fin (I.n + I.m)))) (p : RefineParameters)
    (r : Fin (Fintype.card I.Coord) → ℝ)
    (v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ) : IpmState I :=
  refineResultWith (coordNum I) s cuts (cutNum I cuts.length) p r v

theorem refineResultWith_eq (eC : CoordNum I) (s : IpmState I)
    (cuts : List (Finset (Fin (I.n + I.m)))) (eP : CutNum I cuts.length)
    (p : RefineParameters) (r : Fin (Fintype.card I.Coord) → ℝ)
    (v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ) :
    refineResultWith eC s cuts eP p r v =
      refineResult s cuts p (fun d => r (perm eC d)) (fun j => v (perm eP j)) := by
  simp only [refineResultWith, refineResult, perm_equivFin]

theorem refine_accepted_with {L ε q : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {s : IpmState I} (hs : TrimmedInv (costGrad I.totalCost) ε s)
    (hGs : ∀ Xs, Center.IsCenter I s.st Xs → I.Gval s.st Xs ≤ 20 * I.m / ε)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q)
    (hcover : ∀ u, ({u} : Finset (Fin (I.n + I.m))) ∈ cuts)
    (hcuts : Gen.CutCoords.CongestionGuarantee (splitGraph I.G) (splitWeights I s.X) cuts q)
    (p : RefineParameters) (hp : p.Valid I.m s.Γ L ε q (refineDimension I cuts.length))
    (hyp : Hyp I s.X cuts (costGrad I.totalCost) p.h p.alpha p.mu)
    {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}
    (r : Fin (Fintype.card I.Coord) → ℝ) (v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ)
    (hpass : BlockFlow.Algo.Passes (systemWith s.X s.y s.st (costGrad I.totalCost) cuts eC eP eB hyp
      hs.stage.tau_pos.le) p.eta (r, v)) :
    IpmInv I (costGrad I.totalCost) ε (refineResultWith eC s cuts eP p r v) ∧
      I.Gval (refineResultWith eC s cuts eP p r v).st
        (refineResultWith eC s cuts eP p r v).X ≤ 40 * I.m / ε := by
  rw [refineResultWith_eq]
  exact refine_accepted hcurv hG hm hε0 hε1 hs hGs cuts hq hcover hcuts p hp hyp _ _
    (passes_systemWith hpass)

theorem active_refine_accepted_with {a : Schedule I} {X0 : I.Coord → ℝ} {L ε δ ξ q : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (facts : StageFacts a (costGrad I.totalCost) X0 ε δ ξ)
    {phase : Phase} {n : ℕ} {s : IpmState I}
    (hs : ActiveInv a (costGrad I.totalCost) ε phase n s)
    {lam : Fin I.J → ℝ} (hlam : TrimOK s lam)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q)
    (hcover : ∀ u, ({u} : Finset (Fin (I.n + I.m))) ∈ cuts)
    (hcuts : Gen.CutCoords.CongestionGuarantee (splitGraph I.G)
      (splitWeights I (trimState s lam).X) cuts q)
    (p : RefineParameters)
    (hp : p.Valid I.m (trimState s lam).Γ L ε q (refineDimension I cuts.length))
    (hyp : Hyp I (trimState s lam).X cuts (costGrad I.totalCost) p.h p.alpha p.mu)
    {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}
    (r : Fin (Fintype.card I.Coord) → ℝ) (v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ)
    (hpass : BlockFlow.Algo.Passes (systemWith (trimState s lam).X s.y s.st (costGrad I.totalCost)
      cuts eC eP eB hyp hs.ipm.1.tau_pos.le) p.eta (r, v)) :
    RefineOK (costGrad I.totalCost) ε s
      (refineResultWith eC (trimState s lam) cuts eP p r v) := by
  rw [refineResultWith_eq]
  exact active_refine_accepted hcurv hG hm hε0 hε1 facts hs hlam cuts hq hcover hcuts p hp hyp
    _ _ (passes_systemWith hpass)

theorem sparse_initial_budget_with {L ε q : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {s : IpmState I} (hs : TrimmedInv (costGrad I.totalCost) ε s)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q) {overlap : ℕ}
    (hcuts : Gen.CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I s.X) cuts q overlap)
    (p : RefineParameters) (hp : p.Valid I.m s.Γ L ε q (refineDimension I cuts.length))
    (hyp : Hyp I s.X cuts (costGrad I.totalCost) p.h p.alpha p.mu)
    (eC : CoordNum I) (eP : CutNum I cuts.length) (eB : BlockNum I) :
    let S := systemWith s.X s.y s.st (costGrad I.totalCost) cuts eC eP eB hyp
      hs.stage.tau_pos.le
    ∃ (rs : Fin S.N → ℝ) (vs : Fin S.p → ℝ),
      S.IsSolution rs vs ∧ Initial S rs vs (refinementU I cuts.length p (2 * overlap + 1)) := by
  intro S
  obtain ⟨rs, vs, hsol, hu⟩ :=
    sparse_initial_budget hcurv hG hm hε0 hε1 hs cuts hq hcuts p hp hyp
  change ∃ (rs : Fin (systemWith s.X s.y s.st (costGrad I.totalCost) cuts eC eP eB hyp
    hs.stage.tau_pos.le).N → ℝ) (vs : _), _
  dsimp only [S]
  rw [systemWith_eq_reindexE]
  exact ⟨_, _, initial_reindexE _ _ _ hsol hu⟩

end BlockFlow.Ipm.Driver
