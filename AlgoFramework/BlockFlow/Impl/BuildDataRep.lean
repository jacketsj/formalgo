import BlockFlow.Impl.BuildRep.Coord
import BlockFlow.Impl.BuildRep.Rows
import BlockFlow.Impl.BuildRep.Cols
import BlockFlow.Impl.BuildRep.Scalars
import BlockFlow.Impl.BuildRep.Coefs

/-!
# Correctness of `buildDataM` (assembly, task L3r)

Frozen (manager-written).
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Ipm.Saddle

-- Sketch: `Method.Ensures.weaken (link_exact_eval _)`; rewrite the output to `buildVal x`; the
-- `Rep` conjunction is assembled from `buildRep_coord/rows/cols/scalars` (unfold `SysData.Rep`,
-- `sysE`) and the coefficients from `buildRep_coefs`.
/-- **Correctness at `ℝ`.** -/
theorem buildDataM_rep (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu) :
    let S := system X y st (fun _ => w) 𝒞 hyp hτ
    let eN := (Fintype.equivFin I.Coord).symm.trans (numC I)
    let ep := (Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J)).symm.trans (numP I 𝒞.length)
    let eq := (Fintype.equivFin (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)).symm.trans (numB I)
    ((buildDataM x).link exact).Ensures (fun out =>
      out.1.Rep (S.reindexE eN ep eq) ∧
        ∀ c, out.2.1 c = coefA X α h ((numC I).symm c) ∧
          out.2.2.1 c = coefB y st w ((numC I).symm c) ∧
          out.2.2.2 c = coefK X ((numC I).symm c)) := by
  refine (link_exact_eval (buildDataM x)).weaken ?_
  intro out hout
  have hout' : out = buildVal x := hout
  rw [hout']
  change (buildVal x).1.Rep (sysE I X y st w 𝒞 hyp hτ) ∧
    ∀ c, (buildVal x).2.1 c = coefA X α h ((numC I).symm c) ∧
      (buildVal x).2.2.1 c = coefB y st w ((numC I).symm c) ∧
      (buildVal x).2.2.2 c = coefK X ((numC I).symm c)
  have hc := buildRep_coord I X y st w 𝒞 hyp hτ x hx
  have hr := buildRep_rows I X y st w 𝒞 hyp hτ x hx
  have hcol := buildRep_cols I X y st w 𝒞 hyp hτ x hx
  have hsc := buildRep_scalars I X y st w 𝒞 hyp hτ x hx
  have hco := buildRep_coefs I X y st w 𝒞 hyp hτ x hx
  exact ⟨⟨hc.1, hc.2, hr.1, hr.2.1, hr.2.2,
    hcol.1, hcol.2.1, hcol.2.2.1, hsc.1, hsc.2.1, hsc.2.2.1, hsc.2.2.2,
    hcol.2.2.2⟩, hco⟩

end BlockFlow.Impl
