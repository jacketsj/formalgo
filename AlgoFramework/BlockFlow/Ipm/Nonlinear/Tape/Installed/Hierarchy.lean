import BlockFlow.Ipm.Nonlinear.Tape.Installed.Source
import BlockFlow.Impl.Hierarchy.RoundedWork
import BlockFlow.Impl.Hierarchy.RoundedBuilder
import BlockFlow.Impl.Services.Hierarchy

/-! # Local sign queries of the installed rounded hierarchy

The represented hierarchy requests signs only for its compact
local graph. Eliminate the real scalar service exactly and
lower each local sign table to fair-bit requests. Its existing
all-path arithmetic-plus-sign estimate bounds the resulting
binary method without a quadratic global sign allocation.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape.Installed

open Engine Engine.Library BlockFlow.Gen BinaryReplay Driver PriceRep Raw
open BlockFlow.Approx BlockFlow.Approx.Level BlockFlow.Impl BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Services BlockFlow.Spec

/-- Shared reduction from the hierarchy's scalar/sign channel to
binary queries. Scalar elimination is exact real evaluation. -/
noncomputable def bitReduction : Method.Reduction (Level.Ret ℝ) Ret
  | .scalar q => pure (evalOp q)
  | .signs n t => signTape bitDraw n t

theorem lower_law {A : Type} (p : Method (Level.Ret ℝ) A) :
    (p.link bitReduction).interpret fair = p.interpret Level.provide := by
  rw [Method.interpret_link]
  congr 1
  funext q
  cases q with
  | scalar q => rfl
  | signs n t =>
    have hb : bitDraw.interpret fair = PMF.uniformOfFintype (Fin 2) :=
      Method.interpret_ask (R := Ret) () _
    exact signTape_law bitDraw fair hb n t

theorem lower_within {A : Type} {p : Method (Level.Ret ℝ) A} {b : ℕ}
    (h : p.Within (Level.queryFee 1) b) :
    (p.link bitReduction).Within (fun _ => 1) b := by
  apply h.link
  intro q
  cases q with
  | scalar q => exact Method.within_pure _ _
  | signs n t =>
    have hb : bitDraw.Within (fun _ => 1) 1 := Method.within_ask _ _
    exact signTape_within bitDraw hb n t

def familyCuts {n : ℕ} : Option (Sampling.Family n) → List (Finset (Fin n))
  | none => []
  | some f => f.rows.toList.map List.toFinset

theorem familyCuts_eq {n : ℕ} {cs : List (Finset (Fin n))}
    {xs : Vector (List (Fin n)) cs.length} (h : Layout.Rows cs xs) :
    familyCuts (some ⟨cs.length,xs⟩) = cs := by
  apply List.ext_getElem
  · simp [familyCuts]
  · intro j hj hj'
    let i : Fin cs.length := ⟨j,hj'⟩
    simp only [familyCuts,List.getElem_map,Vector.getElem_toList]
    exact (h i).1

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

noncomputable def installedHierarchyBudget : ℕ :=
  hierarchyPolynomial (cutSize d.R) (a+1) * (1 + (I.n+I.m) + 2*(I.m+I.m))

noncomputable def installedDraw (X : I.Coord → ℝ) : Method Ret (Cuts I) :=
  familyCuts <$> ((roundedBuilderReal (splitGraph I.G) (dyadicScale d.R ^ 25 • splitWeights I X)
    (cutSize d.R) (a+1)).link bitReduction)

theorem installedDraw_within (X : I.Coord → ℝ) (hX : InRange I d.R X) :
    (installedDraw d a X).Within (fun _ => 1) (installedHierarchyBudget d a) := by
  let e := hX.envelope d.data.two_le d.size
  have h := roundedBuilderM_within (V := ℝ) (fun D z => pure (gridFloorReal D z))
    (splitGraph I.G) (dyadicScale d.R ^ 25 • splitWeights I X) (cutSize d.R) (a+1) 1
    (fun _ _ => Method.within_pure _ _) e.vertices e.edges
  exact (lower_within h).map _

theorem installedDraw_reliable (X : I.Coord → ℝ) (hX : InRange I d.R X) :
    Almost ((installedDraw d a X).interpret fair)
      (fun cs => CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I X) cs
        (cutQuality d.R a) (cutOverlap d.R)) (cutRisk d.R a) := by
  let e := hX.envelope d.data.two_le d.size
  unfold installedDraw
  rw [Method.interpret_pmf_map, lower_law]
  apply Almost.map
  have h := roundedBuilderReal_reliable (splitGraph I.G)
    (dyadicScale d.R ^ 25 • splitWeights I X) (cutSize d.R) (a+1)
    e.base e.vertices e.edges e.lower e.upper
  refine h.monoOn ?_
  rintro y _ ⟨cuts,xs,rfl,hr,hc⟩
  rw [familyCuts_eq hr]
  exact unscale e.scale_pos hc

noncomputable def source : CutSource d a where
  draw X _ := installedDraw d a X
  budget := installedHierarchyBudget d a
  work := installedDraw_within d a
  reliable := installedDraw_reliable d a

/-- The hierarchy's coefficient is polynomial in the logarithm
of its size envelope, with fixed failure exponent. -/
theorem hierarchyPolynomial_polylog : Polylog (fun B => hierarchyPolynomial B (a+1)) := by
  exact graphCoefficient_polylog a

end BlockFlow.Ipm.Nonlinear.Tape.Installed
