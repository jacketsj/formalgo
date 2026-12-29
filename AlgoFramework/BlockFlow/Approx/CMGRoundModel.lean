import BlockFlow.Approx.CMGMatchFlow
import BlockFlow.Approx.CMGSplit
import BlockFlow.Approx.CMGUnionCert

/-!
# Cut-matching round model and its fair-cut service boundary

LRW App. A.2–A.3. A round chooses an admissible projection partition, obtains a
fair pair with the paper's capacities, and constructs the admissible matching
from its flow. The model records only the contracts used by the analysis.
Any policy that meets these contracts may be used to drive the process.
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- The L8 reply to a cut-matching fair-cut query, with the round parameters fixed. -/
structure CMGFairReply (C : CMGContext G c) (R Ar : Finset (Fin n)) where
  S : Finset (Fin (n + 3))
  f : Fin (m + (n + (n + n))) → ℝ
  setting : RoundSetting G c C.Ptop C.A (C.active R) Ar C.ε C.φ S f

/-- L9 consumes a fair pair for any valid choice of right set. -/
abbrev CMGFairOracle (C : CMGContext G c) :=
  ∀ (R Ar : Finset (Fin n)), Ar ⊆ C.active R → CMGFairReply C R Ar

/-- Data and contracts of a single round with the given flow matrix and sign vector. -/
structure CMGRound (C : CMGContext G c) (R : Finset (Fin n))
    (F : Fin n → Fin n → ℝ) (σ : Fin n → Bool) where
  split : CMGSplit C.padded F (C.active R) σ
  fair : CMGFairReply C R split.right
  matching : CMGMatching C R split.right (trimB C.A fair.S)

/-- A round policy may make arbitrary admissible choices, after seeing the next sign vector. -/
abbrev CMGRoundPolicy (C : CMGContext G c) :=
  ∀ (R : Finset (Fin n)) (F : Fin n → Fin n → ℝ) (σ : Fin n → Bool),
    R ⊆ C.A → ¬ C.balanced R → CMGRound C R F σ

-- Sketch: An unbalanced state has positive-weight active vertices. Choose a valid projection
-- partition using RST, ask the fair-cut oracle, and choose a matching using `round_flow` and
-- path decomposition (`cmg_matching_exists`). This is a mathematical provider, independent
-- of the implementation of the oracle or partition/matching routines.
noncomputable def CMGRoundPolicy.ofFairOracle (C : CMGContext G c) (oracle : CMGFairOracle C) :
    CMGRoundPolicy C := by
  intro R F σ hRA hbal
  let split := Classical.choice (cmg_split_exists C.padded
    (fun v => lt_of_lt_of_le zero_lt_one (C.padded_ge_one v)) F (C.active R)
    (C.active_nonempty hRA hbal) σ)
  let fair := oracle R split.right split.right_sub
  let matching := Classical.choice (cmg_matching_exists C R split.right fair.setting)
  exact ⟨split, fair, matching⟩

namespace CMGRound

variable {C : CMGContext G c} {R : Finset (Fin n)} {F : Fin n → Fin n → ℝ}
    {σ : Fin n → Bool} (r : CMGRound C R F σ)

/-- The complete set removed by this fair cut, retaining zero-weight vertices. -/
def removed : Finset (Fin n) := trimB C.A r.fair.S

-- Sketch: The removed set is a filter of A.
theorem removed_subset : r.removed ⊆ C.A := Finset.filter_subset _ _

-- Sketch: The padded and actual weights agree on the selected right set and active set.
-- Apply `round_cut`; `active_mass` restores the zero-weight vertices to the newly removed set.
theorem cut_bounds :
    G.boundary (indCap G c C.A) r.removed ≤
        C.φ * C.volume (r.removed \ R) + C.φ / (6 * (C.T : ℝ) ^ 2) * C.volume C.A ∧
      C.volume (r.removed \ R) ≤ 0.6 * C.volume C.A := by
  have hvol : ∀ U ⊆ C.active R, cutDemand C.padded U = C.volume U := by
    intro U hU
    unfold cutDemand CMGContext.volume
    exact Finset.sum_congr rfl (fun v hv => C.padded_eq (hU hv))
  have hhalf := r.split.half
  rw [hvol _ (Finset.Subset.refl _), hvol _ r.split.right_sub] at hhalf
  have hcut := round_cut G c r.fair.setting hhalf
  change G.boundary (indCap G c C.A) r.removed ≤
      C.φ * C.volume (r.removed ∩ C.active R) + 3 * C.ε * C.φ * C.volume C.A ∧
      C.volume (r.removed ∩ C.active R) ≤ 0.6 * C.volume C.A at hcut
  have heq : r.removed ∩ (C.A \ R) = r.removed \ R := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, r.removed_subset h.1, h.2⟩⟩
  have hmass := C.active_mass R r.removed
  rw [hvol _ Finset.inter_subset_right, heq] at hmass
  rwa [hmass, C.ε_cut] at hcut

-- Sketch: The raw fair reply supplies the certificate via `round_cert`.
theorem boundary_cert : CMGBoundaryCert G c C.A r.removed C.weight (26 * C.φ) 2 :=
  cmg_boundaryCert_round G c r.fair.setting

-- Sketch: Every left vertex still active after the cut lies outside the right set and
-- survives the current removal. The exact source-degree property of the matching applies.
theorem surviving_left_degree (u : Fin n) (hu : u ∈ r.split.left ∩ C.active (R ∪ r.removed)) :
    ∑ v, r.matching.M u v = C.padded u / 24 := by
  have huL := (Finset.mem_inter.mp hu).1
  have huA := (Finset.mem_inter.mp hu).2
  rw [C.active_union, Finset.mem_sdiff] at huA
  have hunot : u ∉ r.split.right := fun huR =>
    (Finset.disjoint_left.mp r.split.disjoint huL huR)
  exact r.matching.source_degree u (Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨huA.1, hunot⟩, huA.2⟩)

-- Sketch: Since the left set is disjoint from the right set, any nonzero entry incident
-- to a surviving left vertex has a right endpoint. The RST separator lies between the
-- projections. The squared difference across the pair is at least the squared distance
-- of the left endpoint to the separator. Sum such nonnegative terms, then enlarge the sum
-- over left endpoints to the full pair matrix (`matching_sep`'s argument).
theorem separated_energy :
    ∑ u ∈ r.split.left ∩ C.active (R ∪ r.removed),
      (∑ v, r.matching.M u v) * (fmProj C.padded F σ u - r.split.η) ^ 2 ≤
    ∑ u, ∑ v, r.matching.M u v * (fmProj C.padded F σ u - fmProj C.padded F σ v) ^ 2 := by
  let p := fmProj C.padded F σ
  have hrow : ∀ u ∈ r.split.left ∩ C.active (R ∪ r.removed),
      (∑ v, r.matching.M u v) * (p u - r.split.η) ^ 2 ≤
        ∑ v, r.matching.M u v * (p u - p v) ^ 2 := by
    intro u hu
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro v _
    by_cases hzero : r.matching.M u v = 0
    · simp [hzero]
    · have huL := (Finset.mem_inter.mp hu).1
      have hvR : v ∈ r.split.right := by
        rcases r.matching.support u v hzero with ⟨_, hv⟩ | ⟨huR, _⟩
        · exact (Finset.mem_sdiff.mp hv).1
        · exact (Finset.disjoint_left.mp r.split.disjoint huL (Finset.mem_sdiff.mp huR).1).elim
      have hbetween : (p u ≤ r.split.η ∧ r.split.η ≤ p v) ∨
          (p v ≤ r.split.η ∧ r.split.η ≤ p u) := by
        rcases r.split.separated with h | h
        · exact Or.inl (h u huL v hvR)
        · exact Or.inr (h u huL v hvR)
      apply mul_le_mul_of_nonneg_left _ (r.matching.nonneg u v)
      rcases hbetween with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),
          sq_nonneg (p v - r.split.η)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),
          sq_nonneg (r.split.η - p v)]
  apply (Finset.sum_le_sum hrow).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun u _ _ => Finset.sum_nonneg (fun v _ => mul_nonneg (r.matching.nonneg u v) (sq_nonneg _)))

end CMGRound

-- Sketch: All hypotheses of `round_drop` are supplied by the round choice, the support and
-- degree lemmas of `CMGMatching`, and the RST separation and weighted energies. In particular,
-- the fair-cut-driven choices may vary arbitrarily with the sign vector.
theorem cmg_round_expected_drop (C : CMGContext G c) (R : Finset (Fin n))
    (F : Fin n → Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (htail : ((n : ℝ) ^ 2 + n) * (2 * Real.exp (-lam / 2)) ≤ 1 / (2 * n))
    (choices : ∀ σ : Fin n → Bool, CMGRound C R F σ) :
    fmPot C.padded F (C.active R) / (138240 * lam) ≤
      avgSign (fun σ => fmPot C.padded F (C.active R) -
        fmPot C.padded (fmUpdate C.padded F (choices σ).matching.M)
          (C.active (R ∪ (choices σ).removed))) := by
  apply round_drop C.padded C.padded_ge_one F (C.active R) hlam htail
    (fun σ => (choices σ).matching.M) (fun σ => C.active (R ∪ (choices σ).removed))
    (fun σ => (choices σ).split.left) (fun σ => (choices σ).split.η)
  · intro σ
    rw [C.active_union]
    exact Finset.sdiff_subset
  · exact fun σ => (choices σ).split.left_sub
  · exact fun σ => (choices σ).matching.nonneg
  · exact fun σ => (choices σ).matching.symmetric
  · exact fun σ u v h =>
      (choices σ).matching.surviving (choices σ).split.right_sub h
  · exact fun σ => (choices σ).matching.degree_le
  · exact fun σ => (choices σ).surviving_left_degree
  · exact fun σ => (choices σ).separated_energy
  · exact fun σ => (choices σ).split.deviation
  · exact fun σ => (choices σ).split.energy

end BlockFlow.Approx
