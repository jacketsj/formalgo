import BlockFlow.Impl.BuildRat.Measured
import BlockFlow.Impl.BuildRat.OffsetWidth
import BlockFlow.Impl.BuildRat.LocalWidth
import BlockFlow.Impl.BuildWitness
import BlockFlow.Impl.BuildRep.Coefs
import BlockFlow.Impl.Finite.Serialization.PayloadWidthFromRep

/-! Width of the actual measured rational sparse builder output,
transferred through the exact representation theorem. The column
and offset estimates use common denominators; the local barrier
coefficients use bounded fixed-size arithmetic. -/

namespace BlockFlow.Impl.BuildRat

open Engine BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Ipm.Saddle
open BlockFlow.Impl.Finite.Serialization.PayloadWords

variable {I : BlockInstance}
variable (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
variable (weight : Fin I.J → ℝ) (cuts : List (Finset (Fin (I.n + I.m))))
variable {h α mu : ℝ} (hyp : Hyp I X cuts (fun _ => weight) h α mu) (hτ : 0 ≤ st.tau)

theorem system_matrix (c : Fin (I.m + (I.m + I.J))) (j : Fin (cuts.length + I.J)) :
    (sysE I X y st weight cuts hyp hτ).M c j =
      X ((numC I).symm c) * I.AT (colQ I X cuts ((numP I cuts.length).symm j)) ((numC I).symm c) := by
  let eN : Fin (Fintype.card I.Coord) ≃ Fin (I.m + (I.m + I.J)) :=
    (Fintype.equivFin I.Coord).symm.trans (numC I)
  let eP : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) ≃ Fin (cuts.length + I.J) :=
    (Fintype.equivFin (Fin cuts.length ⊕ Fin I.J)).symm.trans (numP I cuts.length)
  change X ((Fintype.equivFin I.Coord).symm (eN.symm c)) *
    I.AT (colQ I X cuts ((Fintype.equivFin (Fin cuts.length ⊕ Fin I.J)).symm (eP.symm j)))
      ((Fintype.equivFin I.Coord).symm (eN.symm c)) = _
  simp [eN, eP]

theorem system_offset (j : Fin (cuts.length + I.J)) :
    (sysE I X y st weight cuts hyp hτ).g j =
      (∑ r, colQ I X cuts ((numP I cuts.length).symm j) r * (I.A X r - I.rhs r)) / h := by
  let eP : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) ≃ Fin (cuts.length + I.J) :=
    (Fintype.equivFin (Fin cuts.length ⊕ Fin I.J)).symm.trans (numP I cuts.length)
  change (∑ r, colQ I X cuts
    ((Fintype.equivFin (Fin cuts.length ⊕ Fin I.J)).symm (eP.symm j)) r *
      (I.A X r - I.rhs r)) / h = _
  simp [eP]

include hyp hτ in

/-- The finite representation uses width no more than 128(W+1)
once the input primal grid, demand grid, scalar fields and actual
sparse capacity are bounded by W. This applies to the returned
rational records, including all intermediate prefix masses. -/
theorem payloadWidth_of_build
    (x : IpmIn ℚ I.n I.m I.J cuts.length I.K) (hx : x.real.Rep I X y st weight cuts α h mu)
    {P D W n : Nat} (B : ResidualInput X P D W)
    (C : CoefficientInput X y st weight α h W)
    (hn : n ≤ 2 ^ W) (hN : I.m + (I.m + I.J) ≤ 2 ^ W)
    (hp : cuts.length + I.J ≤ 2 ^ W) (hq : I.m + (I.m + I.K) ≤ 2 ^ W)
    (hcap : Build.capacity x ≤ 2 ^ W)
    {z} (he : build x = some z) :
    PackWidth z.value.1 z.value.2 n (128 * (W + 1)) := by
  obtain ⟨v, hv, hd, hf, _, hsize⟩ := build_spec x
  have hev : v = z := Option.some.inj (hv.symm.trans he)
  subst v
  let S := sysE I X y st weight cuts hyp hτ
  have hrep : z.value.1.real.Rep S := by
    rw [hd]
    exact hx.buildVal_rep hyp hτ
  have hb : ∀ j : Fin S.p, ∃ E : Nat, 0 < E ∧ E ≤ 2^(4 * W + 2) ∧
      ∀ c, RealDenom E (S.M c j) := by
    intro j
    obtain ⟨E, hE, hEw, hv⟩ := matrix_den B.toColumnInput cuts ((numP I cuts.length).symm j)
    refine ⟨E, hE, hEw, fun c => ?_⟩
    change RealDenom E ((sysE I X y st weight cuts hyp hτ).M c j)
    rw [system_matrix]
    exact hv ((numC I).symm c)
  have hw : 2 ^ W ≤ (2^(128 * (W + 1)) : Nat) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hs := hsize.trans hcap
  refine ⟨hn.trans hw, hN.trans hw, hp.trans hw, hq.trans hw,
    (columnCells_le_records _ hrep).trans (hs.trans hw),
    (rowCells_le_records _ hrep).trans (hs.trans hw), ?_, ?_, ?_, ?_⟩
  · intro c i
    exact (rowWidth _ hrep hb c i).mono (by omega)
  · intro j i
    have hq' : S.q ≤ 2^(4 * W + 2) := hq.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact (prefixWidth _ hrep hb hq' j i).mono (by omega)
  · intro j
    have heq : (z.value.1.g j : ℝ) = S.g j := hrep.2.2.2.2.2.2.2.2.1 j
    have hg := offset_width B C.step cuts ((numP I cuts.length).symm j)
    rw [← system_offset X y st weight cuts hyp hτ] at hg
    rw [← heq] at hg
    exact hg.onRat.mono (by omega)
  · intro c
    have hcoef := buildRep_coefs I X y st weight cuts hyp hτ x.real hx
    rw [← hf] at hcoef
    have hs := hcoef c
    simp only [BlockFlow.Impl.realCoefs] at hs
    obtain ⟨ha, hb, hk⟩ := local_coefficients_width C ((numC I).symm c)
    rw [← hs.1] at ha
    rw [← hs.2.1] at hb
    rw [← hs.2.2] at hk
    exact ⟨ha.onRat, hb.onRat, hk.onRat⟩

end BlockFlow.Impl.BuildRat
