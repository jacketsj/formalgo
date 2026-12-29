import BlockFlow.Impl.Finite.RefineMargin
import BlockFlow.Impl.Finite.ReducedTrimmed
import BlockFlow.Ipm.StepGlue

/-!
# Accepted finite iterate at the actual trimmed point

Transfer the numbered residual test to the original coordinate
system. The strengthened accepted-refinement estimate applies
directly to the actual trimmed state, without asserting that its
finite point is the exact unrounded trim of an earlier state.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow.Ipm BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle
open BlockFlow.Ipm.PriceRep BlockFlow.Gen.Curvature BlockFlow.Gen
open BlockFlow.Algo BlockFlow.Rbcd BlockFlow.Impl BlockFlow.Spec

variable {I : BlockInstance} {t : IpmState I} {w : Fin I.J → ℝ} {L ε : ℝ}
variable {hτ : 0 ≤ t.st.tau} (c : TrimmedCallInput t w L ε hτ)

/-- Exact unrounded postsolve state at this actual trimmed point. -/
noncomputable def trimmedResult (z : Iter c.saddle) : IpmState I :=
  ⟨moved I t.X c.params.h (fun i => z.1 (numC I i)),
    movedPrices I t.X c.cuts t.y c.params.alpha c.params.h
      (fun k => z.2 (numP I c.cuts.length k)), t.st, t.Γ/10⟩

/-- Equality of gradients preserves the original system's algebraic
acceptance predicate under the corresponding hypothesis transport. -/
-- Sketch: Substitute the two equal gradients and proof irrelevance.
theorem passes_gradient {gC gC' : (Fin I.J → ℝ) → Fin I.J → ℝ}
    (hg : gC = gC') {h α mu η : ℝ} {cuts : List (Finset (Fin (I.n+I.m)))}
    (hyp : Hyp I t.X cuts gC h α mu) (hyp' : Hyp I t.X cuts gC' h α mu)
    (r : Fin (Fintype.card I.Coord) → ℝ)
    (v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ) :
    Passes (system t.X t.y t.st gC cuts hyp hτ) η (r,v) ↔
      Passes (system t.X t.y t.st gC' cuts hyp' hτ) η (r,v) := by
  subst gC'
  rfl

/-- A passing numbered iterate satisfies the stronger postsolve
margin at the actual trimmed point. -/
-- Sketch: Reindex residuals and moved values, substitute the
-- constant gradient, and invoke accepted refinement with margins.
theorem trimmed_accepted_margin (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m:ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hlin : ∀ z, costGrad I.totalCost z = w)
    (ht : TrimmedInv (costGrad I.totalCost) ε t)
    (hGs : ∀ Xs, Center.IsCenter I t.st Xs → I.Gval t.st Xs ≤ 20*I.m/ε)
    (z : Iter c.saddle) (hpass : Passes c.saddle c.params.eta z) :
    RefineMargin (costGrad I.totalCost) ε (trimmedResult c z) := by
  let r : Fin (Fintype.card I.Coord) → ℝ :=
    fun d => z.1 (numC I ((Fintype.equivFin I.Coord).symm d))
  let v : Fin (Fintype.card (Fin c.cuts.length ⊕ Fin I.J)) → ℝ :=
    fun j => z.2 (numP I c.cuts.length ((Fintype.equivFin _).symm j))
  have he := passes_transfer t.X t.y t.st w c.cuts c.hyp hτ c.params.eta z hpass
  change (∀ j, |(system t.X t.y t.st (fun _ => w) c.cuts c.hyp hτ).priceResidual r v j| ≤
      c.params.eta) ∧
    (∀ i, |(system t.X t.y t.st (fun _ => w) c.cuts c.hyp hτ).primalResidual r v i| ≤
      c.params.eta) ∧ (∀ i, -1/c.params.h < r i) ∧
    moved I t.X c.params.h (fun i => r (Fintype.equivFin I.Coord i)) =
      moved I t.X c.params.h (fun i => z.1 (numC I i)) ∧
    movedPrices I t.X c.cuts t.y c.params.alpha c.params.h
      (fun k => v (Fintype.equivFin _ k)) =
      movedPrices I t.X c.cuts t.y c.params.alpha c.params.h
        (fun k => z.2 (numP I c.cuts.length k)) at he
  have hg : costGrad I.totalCost = fun _ => w := funext hlin
  have hyp' : Hyp I t.X c.cuts (costGrad I.totalCost) c.params.h c.params.alpha c.params.mu := by
    rw [hg]; exact c.hyp
  have hp : Passes (system t.X t.y t.st (costGrad I.totalCost) c.cuts hyp' hτ)
      c.params.eta (r,v) :=
    (passes_gradient (t := t) hg hyp' c.hyp r v).mpr ⟨he.1,he.2.1,he.2.2.1⟩
  have h := refine_accepted_margin hcurv hG hm hε0 hε1 ht hGs c.cuts c.quality_nonneg
    c.sparse.cover c.sparse.quality c.params c.params_valid hyp' r v hp
  have eq : refineResult t c.cuts c.params r v = trimmedResult c z := by
    unfold refineResult trimmedResult
    rw [he.2.2.2.1,he.2.2.2.2]
  rwa [eq] at h

end BlockFlow.Impl.Finite
