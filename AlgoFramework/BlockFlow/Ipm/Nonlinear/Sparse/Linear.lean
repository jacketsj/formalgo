import BlockFlow.Ipm.Nonlinear.Sparse.Pull
import BlockFlow.Impl.BuildWitness
import BlockFlow.Ipm.Nonlinear.Trim

/-! # Using the singleton builder for an arbitrary block instance

The auxiliary problem keeps all coordinates, coefficients and bounds.
Give each load its own block and hold the cost gradient fixed at the
current point. This suffices for building M, g and the initial
magnitudes. Subsequent responses still use the nonlinear cost.
-/
namespace BlockFlow.Ipm.Nonlinear.Sparse

open Impl Saddle Rbcd

abbrev singles := groupView

variable {I : BlockInstance} {X : I.Coord → ℝ} {cuts : List (Finset (Fin (I.n + I.m)))}
    {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {h α mu : ℝ}

def stage (st : I.Stage) : (singles I).Stage := ⟨st.tau, st.c⟩

theorem singleHyp (hyp : Hyp I X cuts gC h α mu) :
    Hyp (singles I) X cuts (fun _ => gC (I.loadOf X)) h α mu :=
  ⟨hyp.pos, hyp.trimmed, hyp.h_pos, hyp.α_pos, hyp.mu_pos, hyp.mu_le,
   by intro z z' _ _ j _; rfl, by intro z z' _ _; simp⟩

noncomputable def coordNumber (I : BlockInstance) :=
  (Fintype.equivFin I.Coord).symm.trans (numC I)

noncomputable def priceNumber (I : BlockInstance) (l : ℕ) :=
  (Fintype.equivFin (Fin l ⊕ Fin I.J)).symm.trans (numP I l)

/-- `coordNumber` for any numbering of the saddle coordinates. -/
noncomputable def coordNumberWith (eC : CoordNum I) := eC.symm.trans (numC I)

/-- `priceNumber` for any numbering of the price columns. -/
noncomputable def priceNumberWith {l : ℕ} (eP : CutNum I l) := eP.symm.trans (numP I l)

variable (y : I.Row → ℝ) (st : I.Stage) (hyp : Hyp I X cuts gC h α mu) (ht : 0 ≤ st.tau)

noncomputable def linearSystem :=
  sysE (singles I) X y (stage st) (gC (I.loadOf X)) cuts (singleHyp hyp) ht

-- Sketch: The two systems use the same incidence and scale data.
-- At zero displacement the moved point is the original point.
theorem linear_agreement_with (eC : CoordNum I) (eP : CutNum I cuts.length) (eB : BlockNum I) :
    Agreement (systemWith X y st gC cuts eC eP eB hyp ht) (linearSystem y st hyp ht)
      (coordNumberWith eC) (priceNumberWith eP) := by
  let A := systemWith X y st gC cuts eC eP eB hyp ht
  let B := system (I := singles I) X y (stage st)
    (fun _ => gC (I.loadOf X)) cuts (singleHyp hyp) ht
  let e := coordNumberWith eC
  let f := priceNumberWith eP
  have h1 (c) : (Fintype.equivFin (singles I).Coord).symm ((coordNumber I).symm (e c)) =
      eC.symm c := by
    unfold coordNumber e coordNumberWith
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    exact Equiv.symm_apply_apply _ _
  have h2 (j) : (Fintype.equivFin (Fin cuts.length ⊕ Fin (singles I).J)).symm
      ((priceNumber I cuts.length).symm (f j)) = eP.symm j := by
    unfold priceNumber f priceNumberWith
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    exact Equiv.symm_apply_apply _ _
  constructor
  · intro c j
    change X ((Fintype.equivFin (singles I).Coord).symm ((coordNumber I).symm (e c))) *
        (singles I).AT (colQ (singles I) X cuts
          ((Fintype.equivFin (Fin cuts.length ⊕ Fin (singles I).J)).symm
            ((priceNumber I cuts.length).symm (f j))))
          ((Fintype.equivFin (singles I).Coord).symm ((coordNumber I).symm (e c))) =
      X (eC.symm c) * I.AT (colQ I X cuts (eP.symm j)) (eC.symm c)
    rw [h1, h2]
    have he (u : I.Coord) (t : Fin cuts.length ⊕ Fin I.J) :
        X u * (singles I).AT (colQ (singles I) X cuts t) u = X u * I.AT (colQ I X cuts t) u := by
      rcases u with x|x|x <;> cases t <;> rfl
    exact he (eC.symm c) (eP.symm j)
  · intro j
    change (∑ r, colQ (singles I) X cuts
          ((Fintype.equivFin (Fin cuts.length ⊕ Fin (singles I).J)).symm
            ((priceNumber I cuts.length).symm (f j))) r *
          ((singles I).A X r - (singles I).rhs r)) / h =
      (∑ r, colQ I X cuts (eP.symm j) r * (I.A X r - I.rhs r)) / h
    rw [h2]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    have he (t : Fin cuts.length ⊕ Fin I.J) :
        colQ (singles I) X cuts t r * ((singles I).A X r - (singles I).rhs r) =
          colQ I X cuts t r * (I.A X r - I.rhs r) := by
      rcases r with x|x|x <;> cases t <;> rfl
    exact he (eP.symm j)
  · intro c
    change B.F 0 ((coordNumber I).symm (e c)) = A.F 0 c
    have hB : B.F 0 ((coordNumber I).symm (e c)) =
        (let i := (Fintype.equivFin (singles I).Coord).symm ((coordNumber I).symm (e c));
          X i / (α * h) * ((singles I).gradPsi (fun _ => gC (I.loadOf X)) (stage st)
            (moved (singles I) X h 0) i - (singles I).AT y i)) := rfl
    rw [hB]
    dsimp only
    rw [h1]
    have hx : moved I X h 0 = X := by funext i; simp [moved]
    have hx' : moved (singles I) X h 0 = X := hx
    let i := eC.symm c
    change X i / (α * h) * ((singles I).gradPsi (fun _ => gC (I.loadOf X))
        (stage st) (moved (singles I) X h 0) i - (singles I).AT y i) =
      X i / (α * h) * (I.gradPsi gC st (moved I X h 0) i - I.AT y i)
    rw [hx, hx']
    rcases i with x|x|x <;> rfl
  · intro c
    rfl
  · rfl

/-- `linear_agreement_with` in the arbitrary numbering. -/
theorem linear_agreement :
    Agreement (system X y st gC cuts hyp ht) (linearSystem y st hyp ht)
      (coordNumber I) (priceNumber I cuts.length) :=
  linear_agreement_with y st hyp ht (Fintype.equivFin _) (Fintype.equivFin _)
    (Fintype.equivFin _)

end BlockFlow.Ipm.Nonlinear.Sparse
