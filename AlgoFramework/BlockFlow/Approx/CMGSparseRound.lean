import BlockFlow.Approx.CMGSparseProvider
import BlockFlow.Approx.CMGSparseSplit

/-!
# Scalar round provider and its dense reference policy

Prepare the degree table once for a game. A round consumes an
already-evaluated scalar projection, chooses its RST cut, calls
the fair-pair oracle for the explicit right set, and invokes the
indexed endpoint matching procedure. All dense matrices and the
separator are used only to relate that scalar service to the
mathematical round policy.
-/

namespace BlockFlow.Approx

open BlockFlow.Gen.Shortcut Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Prepared weight table and total mass of one game. -/
structure CMGPrepared (C : CMGContext G c) where
  weight : Fin n → ℝ
  total : ℝ
  weight_eq : weight = C.weight
  total_eq : total = C.volume C.A

namespace CMGPrepared

/-- Prepare the weights by the edge accumulation and one total-mass sum. -/
noncomputable def make (C : CMGContext G c) : CMGPrepared C :=
  let d := weightScan G c C.Ptop C.A
  let hd : d = C.weight := weightScan_eq G c C.Ptop C.A
  ⟨d, rstMass C.A d, hd, by rw [hd]; rfl⟩

variable {C : CMGContext G c} (p : CMGPrepared C)

/-- Padded weights for scalar projection algebra. -/
noncomputable def padded : Fin n → ℝ := fun v => max 1 (p.weight v)

-- Sketch: Padding the prepared weights equals padding the reference weights.
theorem padded_eq : p.padded = C.padded := by unfold padded CMGContext.padded; rw [p.weight_eq]

/-- Active-set test using the actual prepared weights. -/
noncomputable def active (R : Finset (Fin n)) : Finset (Fin n) :=
  (C.A \ R).filter fun v => 0 < p.weight v

-- Sketch: The prepared weights agree with the reference active-set predicate.
theorem active_eq (R : Finset (Fin n)) : p.active R = C.active R := by
  unfold active CMGContext.active
  rw [p.weight_eq]

/-- Balance test using the prepared total and current removed-set sum. -/
def balanced (R : Finset (Fin n)) : Prop := p.total / (6 * C.T) ≤ rstMass R p.weight

-- Sketch: Substitute the prepared total and weights into the ratio.
theorem balanced_eq (R : Finset (Fin n)) : p.balanced R ↔ C.balanced R := by
  unfold balanced CMGContext.balanced
  rw [p.total_eq, p.weight_eq]
  rfl

/-- Scalar cut used by the fair-pair query. -/
noncomputable def cut (R : Finset (Fin n)) (z : Fin n → ℝ) : RSTCut (Fin n) :=
  rstScalarCut (p.active R) p.padded z

-- Sketch: Both prepared vector and active set agree with the reference data.
theorem cut_eq (R : Finset (Fin n)) (z : Fin n → ℝ) :
    p.cut R z = rstScalarCut (C.active R) C.padded z := by
  unfold cut
  rw [p.active_eq, p.padded_eq]

-- Sketch: Unbalanced removal leaves a nonempty active set. Apply the scalar
-- partition theorem and transport the right-subset property.
theorem cut_right_sub (R : Finset (Fin n)) (z : Fin n → ℝ)
    (hRA : R ⊆ C.A) (hbal : ¬ C.balanced R) : (p.cut R z).right ⊆ C.active R := by
  rw [p.cut_eq]
  obtain ⟨_, h⟩ := rstScalarCut_correct (C.active R) C.padded z
    (fun v _ => zero_lt_one.trans_le (C.padded_ge_one v)) (C.active_nonempty hRA hbal)
  exact h.right_sub

end CMGPrepared

/-- Reply to the scalar round: the actual fair answer, sparse data, and its
mathematical matching certificate. -/
structure CMGScalarReply (C : CMGContext G c) (R : Finset (Fin n)) (cut : RSTCut (Fin n)) where
  fair : CMGFairReply C R cut.right
  data : CMGIndexedResult n
  valid : CMGIndexedSpec C R cut.right (trimB C.A fair.S) data

/-- An executed scalar round. The indexed matching computation succeeds by
its correctness theorem, allowing extraction of its actual optional result. -/
noncomputable def cmgScalarReply (C : CMGContext G c) (p : CMGPrepared C)
    (oracle : CMGFairOracle C) (R : Finset (Fin n)) (z : Fin n → ℝ)
    (hRA : R ⊆ C.A) (hbal : ¬ C.balanced R) : CMGScalarReply C R (p.cut R z) :=
  let fair := oracle R (p.cut R z).right (p.cut_right_sub R z hRA hbal)
  let action := cmgIndexedRecords G C.A (p.active R) (p.cut R z).right
    C.φ fair.S fair.f p.weight
  let hs : ∃ out, action = some out ∧
      CMGIndexedSpec C R (p.cut R z).right (trimB C.A fair.S) out := by
    simpa only [action, p.active_eq] using
      cmgIndexedRecords_correct C R (p.cut R z).right p.weight p.weight_eq fair
  let success : action.isSome = true := by obtain ⟨out, he, _⟩ := hs; simp [he]
  let out := action.get success
  ⟨fair, out, by
    obtain ⟨res, he, hspec⟩ := hs
    rw [show out = res from Option.get_of_eq_some success he]
    exact hspec⟩

namespace CMGScalarReply

variable {C : CMGContext G c} {R : Finset (Fin n)} {cut : RSTCut (Fin n)}

/-- Mathematical round associated to an executed scalar reply. -/
noncomputable def toRound (r : CMGScalarReply C R cut) (F : Fin n → Fin n → ℝ)
    (σ : Fin n → Bool) (z : Fin n → ℝ) (hRA : R ⊆ C.A) (hbal : ¬ C.balanced R)
    (hz : z = fmProj C.padded F σ) (hcut : cut = rstScalarCut (C.active R) C.padded z) :
    CMGRound C R F σ := by
  subst cut
  let split := cmgSplitFromScalar C.padded F (C.active R) σ z
    (fun v => zero_lt_one.trans_le (C.padded_ge_one v)) (C.active_nonempty hRA hbal) hz
  let cert := r.valid.matching.choose
  exact ⟨split, r.fair, cert.matching⟩

-- Sketch: The mathematical round uses exactly the executed matching's
-- symmetrized record list, since the selected certificate witnesses that list.
theorem toRound_matrix (r : CMGScalarReply C R cut) (F : Fin n → Fin n → ℝ)
    (σ : Fin n → Bool) (z : Fin n → ℝ) (hRA : R ⊆ C.A) (hbal : ¬ C.balanced R)
    (hz : z = fmProj C.padded F σ) (hcut : cut = rstScalarCut (C.active R) C.padded z) :
    (r.toRound F σ z hRA hbal hz hcut).matching.M = symMass r.data.records := by
  subst cut
  change r.valid.matching.choose.matching.M = _
  rw [r.valid.matching.choose.matrix_eq, r.valid.matching.choose_spec.1]

-- Sketch: The reference round passes through the fair answer, hence its
-- removed set is the same restriction of that cut.
theorem toRound_removed (r : CMGScalarReply C R cut) (F : Fin n → Fin n → ℝ)
    (σ : Fin n → Bool) (z : Fin n → ℝ) (hRA : R ⊆ C.A) (hbal : ¬ C.balanced R)
    (hz : z = fmProj C.padded F σ) (hcut : cut = rstScalarCut (C.active R) C.padded z) :
    (r.toRound F σ z hRA hbal hz hcut).removed = trimB C.A r.fair.S := by
  subst cut
  rfl

end CMGScalarReply

/-- The reference policy consumes dense matrices only to specify the scalar
input. Its fair reply and sparse matching are exactly the evaluated provider. -/
noncomputable def cmgIndexedPolicy (C : CMGContext G c) (p : CMGPrepared C)
    (oracle : CMGFairOracle C) : CMGRoundPolicy C :=
  fun R F σ hRA hbal =>
    let z := fmProj C.padded F σ
    let r := cmgScalarReply C p oracle R z hRA hbal
    r.toRound F σ z hRA hbal rfl (p.cut_eq R z)

end BlockFlow.Approx
