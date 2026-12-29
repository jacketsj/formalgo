import BlockFlow.Approx.CMGRobustAverage
import BlockFlow.Approx.CMGRobustInvariant
import BlockFlow.Approx.CMGSparseState

/-!
# Scalar round on a rounded projection

The cut selector uses only scalar coordinates. A diagonal witness
matrix has exactly those coordinates under the supplied signs.
Its scalar reply is a valid cut and matching certificate, and the
true analysis matrix is updated with the very same matching.
-/

namespace BlockFlow.Approx

open Finset BlockFlow.Gen.Shortcut

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} {C : CMGContext G c}

/-- A specification witness for arbitrary scalar coordinates. This
matrix is never materialized. It is only used in the proof of the
scalar reply's round contract. -/
noncomputable def scalarWitness (d q : Fin n → ℝ) (σ : Fin n → Bool) : Fin n → Fin n → ℝ :=
  fun u v => if v = u then d u * q u * sgn (σ u) else 0

-- Sketch: Only the diagonal term remains in the projection sum.
-- The positive degree cancels and the sign squared equals one.
theorem scalarWitness_proj (d q : Fin n → ℝ) (σ : Fin n → Bool) (hd : ∀ v, 0 < d v) :
    fmProj d (scalarWitness d q σ) σ = q := by
  funext u
  unfold fmProj proj scalarWitness
  rw [show (∑ v, (if v = u then d u * q u * sgn (σ u) else 0) / d u * sgn (σ v)) =
      ∑ v, if v = u then d u * q u * sgn (σ u) / d u * sgn (σ u) else 0 by
    apply sum_congr rfl
    intro v _
    split_ifs with h <;> simp [h]]
  rw [Finset.sum_ite_eq']
  simp only [mem_univ, if_true]
  field_simp [(hd u).ne']
  cases h : σ u <;> simp [sgn, h]

/-- Lift the existing scalar-reply contract to its witness matrix. -/
noncomputable def CMGScalarReply.roundedRound {R : Finset (Fin n)} {cut : RSTCut (Fin n)}
    (r : CMGScalarReply C R cut) (σ : Fin n → Bool) (q : Fin n → ℝ)
    (hRA : R ⊆ C.A) (hbal : ¬ C.balanced R)
    (hcut : cut = rstScalarCut (C.active R) C.padded q) :
    CMGRound C R (scalarWitness C.padded q σ) σ :=
  r.toRound _ σ q hRA hbal (scalarWitness_proj _ _ _ (fun v => zero_lt_one.trans_le (C.padded_ge_one v))).symm hcut

-- Sketch: The scalar reply determines its matrix and removed set
-- independently of the analysis witness matrix.
theorem CMGSparseState.advance_rounded_logical (s : CMGSparseState C) {cut : RSTCut (Fin n)}
    (r : CMGScalarReply C s.removed cut) (σ : Fin n → Bool) (q : Fin n → ℝ)
    (hbal : ¬ C.balanced s.removed) (hcut : cut = rstScalarCut (C.active s.removed) C.padded q) :
    (s.advance r).logical =
      s.logical.advanceOther (r.roundedRound σ q s.removed_sub hbal hcut) := by
  have hz := (scalarWitness_proj C.padded q σ (fun v => zero_lt_one.trans_le (C.padded_ge_one v))).symm
  have hR := r.toRound_removed _ σ q s.removed_sub hbal hz hcut
  have hM := r.toRound_matrix _ σ q s.removed_sub hbal hz hcut
  unfold CMGSparseState.logical CMGState.advanceOther
  simp only [CMGSparseState.advance, CMGSparseState.records, List.map_append, List.map_cons, List.map_nil,
    CMGSparseState.historyMatrix_append_one, CMGState.mk.injEq]
  exact ⟨trivial, congrArg (s.removed ∪ ·) hR.symm,
    congrArg (fmUpdate C.padded s.logical.F) hM.symm⟩

-- Sketch: Recover the scalar partition properties by projecting the
-- witness matrix and identifying its weighted scalar mean.
theorem CMGRound.rounded_split {R : Finset (Fin n)} {σ : Fin n → Bool} {q : Fin n → ℝ}
    (r : CMGRound C R (scalarWitness C.padded q σ) σ) :
    RSTSplitSpec (C.active R) C.padded q (rstMean (C.active R) C.padded q)
      r.split.left r.split.right r.split.η := by
  have hd := fun v => zero_lt_one.trans_le (C.padded_ge_one v)
  have hproj := scalarWitness_proj C.padded q σ hd
  have hmean := fmMean_proj C.padded hd (scalarWitness C.padded q σ) (C.active R) σ
  rw [hproj] at hmean
  refine ⟨r.split.left_sub, r.split.right_sub, r.split.disjoint, ?_, r.split.half, ?_, ?_⟩
  · simpa only [hproj] using r.split.separated
  · simpa only [hproj, hmean, rstMean, rstMass] using r.split.deviation
  · simpa only [hproj, hmean, rstMean, rstMass, rstEnergy] using r.split.energy

-- Sketch: The round has every matching hypothesis of the robust
-- drift inequality. The scalar left and right sets are disjoint;
-- support forces every surviving left edge into the right set.
theorem CMGRound.robust_good_drop {R : Finset (Fin n)} {σ : Fin n → Bool} {q : Fin n → ℝ}
    (r : CMGRound C R (scalarWitness C.padded q σ) σ) (F : Fin n → Fin n → ℝ)
    (hne : (C.active R).Nonempty) {ρ lam : ℝ} (hρ : 0 ≤ ρ) (hlam : 1 ≤ lam)
    (hnear : ∀ v, |q v - fmProj C.padded F σ v| ≤ ρ)
    (hg : GoodProjection C.padded F (C.active R) lam σ) :
    rstEnergy (C.active R) C.padded (fun u => fmProj C.padded F σ u -
      proj (fmMean C.padded F (C.active R)) σ) / (69120 * lam) ≤
      fmPot C.padded F (C.active R) - fmPot C.padded (fmUpdate C.padded F r.matching.M)
        (C.active (R ∪ r.removed)) + 4 * ρ ^ 2 * rstMass (C.active R) C.padded := by
  refine cmg_robust_good_drop C.padded C.padded_ge_one F r.matching.M (C.active R) _ _ _ σ q
    r.split.η ρ lam hne hρ hlam hnear ?_ r.matching.nonneg r.matching.symmetric
    (fun u v h => r.matching.surviving r.split.right_sub h) r.matching.degree_le
    r.surviving_left_degree ?_ r.rounded_split hg.1 hg.2
  · rw [C.active_union]
    exact sdiff_subset
  · intro u hu v hv
    rcases r.matching.support u v hv with ⟨_, hv⟩ | ⟨huR, _⟩
    · exact (mem_sdiff.mp hv).1
    · exact (disjoint_left.mp r.split.disjoint (mem_inter.mp hu).1 (mem_sdiff.mp huR).1).elim

end BlockFlow.Approx
