import BlockFlow.Ipm.Nonlinear.Sparse.Frame

/-! # Apply a returned nonlinear displacement with the sparse IPM updater -/
namespace BlockFlow.Ipm.Nonlinear.Sparse

open Engine Impl Driver Loop Spec Gen.Curvature Raw Saddle

variable {I : BlockInstance}

-- Sketch: Both cut and load columns are unchanged when the cost
-- blocks are split. This identity is independent of the displacement.
theorem prices_eq (X : I.Coord → ℝ) (cuts : Cuts I) (y : I.Row → ℝ) (α h : ℝ)
    (v : Fin cuts.length ⊕ Fin I.J → ℝ) :
    movedPrices (singles I) X cuts y α h v = movedPrices I X cuts y α h v := by
  funext r
  unfold movedPrices
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rcases r with x|x|x <;> cases j <;> rfl

theorem numC_cancel (u : I.Coord) :
    (coordNumber I).symm (numC (singles I) u) = Fintype.equivFin I.Coord u :=
  (coordNumber I).symm_apply_eq.mpr (by
    unfold coordNumber
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl)

theorem numP_cancel {l : ℕ} (u : Fin l ⊕ Fin I.J) :
    (priceNumber I l).symm (numP (singles I) l u) = Fintype.equivFin _ u :=
  (priceNumber I l).symm_apply_eq.mpr (by
    unfold priceNumber
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl)

theorem numC_cancel_with (eC : CoordNum I) (u : I.Coord) :
    (coordNumberWith eC).symm (numC (singles I) u) = eC u :=
  (coordNumberWith eC).symm_apply_eq.mpr (by
    unfold coordNumberWith
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl)

theorem numP_cancel_with {l : ℕ} (eP : CutNum I l) (u : Fin l ⊕ Fin I.J) :
    (priceNumberWith eP).symm (numP (singles I) l u) = eP u :=
  (priceNumberWith eP).symm_apply_eq.mpr (by
    unfold priceNumberWith
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl)

variable {d : Problem I} {a : ℕ} (j : Raw.Job d a)

noncomputable def applyM (x : IpmIn ℝ I.n I.m I.J j.cuts.length I.J)
    (r : Fin (systemFor j).N → ℝ) (v : Fin (systemFor j).p → ℝ) :=
  newPointM x (r ∘ (coordNumberWith (coordNum I)).symm)
    (v ∘ (priceNumberWith (cutNum I j.cuts.length)).symm)

-- Sketch: Reuse the two matrix scans with the same frame.
-- Converting coordinates back through the inverse numbering leaves
-- exactly the requested displacement and price coefficients.
theorem apply_eq {rows : CutRows j} (hr : Layout.Rows j.cuts rows)
    (w : Fin I.J → ℝ) (r : Fin (systemFor j).N → ℝ) (v : Fin (systemFor j).p → ℝ) :
    let t := refineResultNum (atPoint j) j.cuts (parameter j) r v
    evalExact (applyM j (frame j rows w) r v) = Layout.point I t.X t.y := by
  have he := evalExact_of_link (newPointM_spec (singles I) (atPoint j).X j.state.y
    (stage j.state.st) w j.cuts j.ok.range.pos _ (frame_rep j hr w)
    (r ∘ (coordNumberWith (coordNum I)).symm)
    (v ∘ (priceNumberWith (cutNum I j.cuts.length)).symm))
  simp only [Function.comp_apply, numC_cancel_with,
    prices_eq] at he
  have hev : (fun k => v ((priceNumberWith (cutNum I j.cuts.length)).symm
        ((numP (singles I) j.cuts.length) k))) =
      (fun k => v (cutNum I j.cuts.length k)) :=
    funext fun k => congrArg v (numP_cancel_with (I := I) _ k)
  exact he.trans (congrArg (fun z => Layout.point I
    (moved I (atPoint j).X (parameter j).h (fun i => r (coordNum I i)))
    (movedPrices I (atPoint j).X j.cuts j.state.y (parameter j).alpha (parameter j).h z)) hev)

theorem apply_within {rows : CutRows j} (hr : Layout.Rows j.cuts rows)
    (w : Fin I.J → ℝ) (r : Fin (systemFor j).N → ℝ) (v : Fin (systemFor j).p → ℝ)
    (hCost : ℕ) :
    (applyM j (frame j rows w) r v).Within (opFee hCost)
      (frameCost (singles I) (cutOverlap d.R)) :=
  (frame_within (frame_rep j hr w) j.fits.sparse hCost).2 _ _

end BlockFlow.Ipm.Nonlinear.Sparse
