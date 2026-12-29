import BlockFlow.Approx.CMGRoundModel
import BlockFlow.Approx.CMGMatrix

/-!
# The cut-matching loop invariant

LRW App. A, in particular Lemma `set-R` and the flow-matrix routing claim.
At every completed round the newly removed weight is charged once to the
removed union. The matching update preserves row masses, nonnegativity and
routing with additive congestion. D19's certificate is accumulated by
`cmg_boundaryCert_union`. No random assumption is needed for these facts.
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Mathematical state, including the flow matrix used only in the analysis. -/
structure CMGState (C : CMGContext G c) where
  count : ℕ
  removed : Finset (Fin n)
  F : Fin n → Fin n → ℝ
  removed_sub : removed ⊆ C.A

namespace CMGState

variable {C : CMGContext G c}

/-- The diagonal matrix routes without any flows, and no vertices are removed. -/
noncomputable def initial (C : CMGContext G c) : CMGState C :=
  ⟨0, ∅, fmDiagonal C.padded, Finset.empty_subset _⟩

/-- Update the matching and removed sets after one complete round. -/
noncomputable def advance (s : CMGState C) {σ : Fin n → Bool}
    (r : CMGRound C s.removed s.F σ) : CMGState C :=
  ⟨s.count + 1, s.removed ∪ r.removed, fmUpdate C.padded s.F r.matching.M,
    Finset.union_subset s.removed_sub r.removed_subset⟩

/-- Deterministic facts at every round, with the charge depending on the number of
completed rounds. The same invariant applies to the analysis process before its
balance test fires, even if the round budget is larger. -/
structure Inv (s : CMGState C) : Prop where
  volume_le : C.volume s.removed ≤ 2 / 3 * C.volume C.A
  sparse : G.boundary (indCap G c C.A) s.removed ≤
    C.φ * C.volume s.removed + (s.count : ℝ) * (C.φ / (6 * (C.T : ℝ) ^ 2)) * C.volume C.A
  nonneg : ∀ u v, 0 ≤ s.F u v
  rowsum : ∀ u, ∑ v, s.F u v = C.padded u
  routed : PairRoutable G (indCap G c C.A) s.F (s.count / C.φ)
  cert : CMGBoundaryCert G c C.A s.removed C.weight (26 * C.φ * s.count) (2 * s.count)

-- Sketch: The diagonal matrix is nonnegative, has the correct row masses and is routed with
-- zero congestion. All removed-set quantities and the boundary certificate are zero.
theorem inv_initial (C : CMGContext G c) : (initial C).Inv := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change C.volume ∅ ≤ 2 / 3 * C.volume C.A
    simp only [CMGContext.volume, cutDemand, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (C.volume_nonneg C.A)
  · simp [initial, cmg_boundary_empty, CMGContext.volume, cutDemand]
  · exact fmDiagonal_nonneg C.padded (fun v => (zero_le_one.trans (C.padded_ge_one v)))
  · exact fmDiagonal_rowsum C.padded
  · simpa [initial] using fmDiagonal_routable G (indCap G c C.A) C.padded
  · simpa [initial] using cmg_boundaryCert_empty G c C.A C.weight

-- Sketch: The new vertices of S are the ones outside the previous union R. Use the
-- disjoint union of R and S ∖ R.
theorem volume_union (C : CMGContext G c) (R S : Finset (Fin n)) :
    C.volume (R ∪ S) = C.volume R + C.volume (S \ R) := by
  unfold CMGContext.volume cutDemand
  have heq : R ∪ S = R ∪ (S \ R) := by ext v; simp
  rw [heq, Finset.sum_union]
  exact Finset.disjoint_left.mpr (fun v hvR hvS => (Finset.mem_sdiff.mp hvS).2 hvR)

-- Sketch: Since the previous state was unbalanced, the old removed weight was less than
-- d(A)/(6T). The round cut bound charges at most 0.6 d(A) more, and T≥3 suffices for 2/3.
private theorem volume_step (s : CMGState C) (hbal : ¬ C.balanced s.removed)
    {σ : Fin n → Bool} (r : CMGRound C s.removed s.F σ) :
    C.volume (s.advance r).removed ≤ 2 / 3 * C.volume C.A := by
  have ht : (3 : ℝ) ≤ C.T := by exact_mod_cast C.rounds_ge
  have hprev : C.volume s.removed < C.volume C.A / (6 * C.T) := lt_of_not_ge hbal
  have hfrac : C.volume C.A / (6 * C.T) ≤ C.volume C.A / 18 := by
    apply div_le_div_of_nonneg_left (C.volume_nonneg C.A) (by norm_num)
    linarith
  change C.volume (s.removed ∪ r.removed) ≤ 2 / 3 * C.volume C.A
  rw [volume_union]
  linarith [r.cut_bounds.2, C.volume_nonneg C.A]

-- Sketch: The per-round cut inequality and subadditivity of boundaries add one charge on
-- the newly removed weight and one ε-budget term. The former combines with the old volume
-- charge by `volume_union`.
private theorem sparse_step (s : CMGState C) (hs : s.Inv) {σ : Fin n → Bool}
    (r : CMGRound C s.removed s.F σ) :
    G.boundary (indCap G c C.A) (s.advance r).removed ≤
      C.φ * C.volume (s.advance r).removed +
        ((s.advance r).count : ℝ) * (C.φ / (6 * (C.T : ℝ) ^ 2)) * C.volume C.A := by
  let cap := indCap G c C.A
  have hc : ∀ e, 0 ≤ cap e := cmg_indCap_nonneg G c (fun e => (C.cap_pos e).le) C.A
  change G.boundary cap (s.removed ∪ r.removed) ≤
    C.φ * C.volume (s.removed ∪ r.removed) +
      ((s.count + 1 : ℕ) : ℝ) * (C.φ / (6 * (C.T : ℝ) ^ 2)) * C.volume C.A
  calc
    _ ≤ G.boundary cap s.removed + G.boundary cap r.removed :=
      cmg_boundary_union_le G cap hc s.removed r.removed
    _ ≤ (C.φ * C.volume s.removed + (s.count : ℝ) *
          (C.φ / (6 * (C.T : ℝ) ^ 2)) * C.volume C.A) +
        (C.φ * C.volume (r.removed \ s.removed) +
          C.φ / (6 * (C.T : ℝ) ^ 2) * C.volume C.A) := add_le_add hs.sparse r.cut_bounds.1
    _ = _ := by rw [volume_union]; push_cast; ring

-- Sketch: `fmUpdate_routable_nonneg` adds only 1/(6φ) congestion for the new matching.
-- This is bounded by 1/φ, so the round-count envelope increases by one.
private theorem routed_step (s : CMGState C) (hs : s.Inv) {σ : Fin n → Bool}
    (r : CMGRound C s.removed s.F σ) :
    PairRoutable G (indCap G c C.A) (s.advance r).F ((s.advance r).count / C.φ) := by
  let cap := indCap G c C.A
  have hc : ∀ e, 0 ≤ cap e := cmg_indCap_nonneg G c (fun e => (C.cap_pos e).le) C.A
  have hκ₁ : 0 ≤ (s.count : ℝ) / C.φ := div_nonneg (Nat.cast_nonneg _) C.phi_pos.le
  have hκ₂ : 0 ≤ 1 / (6 * C.φ) := div_nonneg (by norm_num)
    (mul_nonneg (by norm_num) C.phi_pos.le)
  obtain ⟨f, hfdiv, hfbound⟩ := fmUpdate_routable_nonneg G cap hc C.padded
    (fun v => zero_lt_one.trans_le (C.padded_ge_one v)) s.F hs.nonneg hs.rowsum
    hκ₁ hκ₂ hs.routed r.matching.M r.matching.nonneg r.matching.symmetric
    r.matching.degree_le r.matching.routed
  refine ⟨f, hfdiv, fun e => (hfbound e).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (hc e)
  change (s.count : ℝ) / C.φ + 1 / (6 * C.φ) ≤ ((s.count + 1 : ℕ) : ℝ) / C.φ
  push_cast
  rw [add_div]
  have hstep : (1 : ℝ) / (6 * C.φ) ≤ 1 / C.φ :=
    div_le_div_of_nonneg_left (by norm_num) C.phi_pos (by linarith [C.phi_pos])
  linarith

-- Sketch: Combine the two boundary certificates by adding flows and pruning overlap.
-- The single-round certificate costs 26φ in sink rate and 2 in congestion.
private theorem cert_step (s : CMGState C) (hs : s.Inv) {σ : Fin n → Bool}
    (r : CMGRound C s.removed s.F σ) :
    CMGBoundaryCert G c C.A (s.advance r).removed C.weight
      (26 * C.φ * (s.advance r).count) (2 * (s.advance r).count) := by
  have hcert := cmg_boundaryCert_union G c (fun e => (C.cap_pos e).le) C.A s.removed r.removed
    C.weight (by positivity : 0 ≤ 2 * (s.count : ℝ)) (by norm_num) hs.cert r.boundary_cert
  change CMGBoundaryCert G c C.A (s.removed ∪ r.removed) C.weight
    (26 * C.φ * ((s.count + 1 : ℕ) : ℝ)) (2 * ((s.count + 1 : ℕ) : ℝ))
  convert hcert using 1 <;> push_cast <;> ring

-- Sketch: Preserve each component using the cut and matrix-update lemmas and the certificate
-- union theorem. This step is legal for any sign vector whose round contracts hold.
theorem inv_advance (s : CMGState C) (hs : s.Inv) (hbal : ¬ C.balanced s.removed)
    {σ : Fin n → Bool} (r : CMGRound C s.removed s.F σ) : (s.advance r).Inv :=
  ⟨volume_step s hbal r, sparse_step s hs r,
    fmUpdate_nonneg C.padded (fun v => zero_lt_one.trans_le (C.padded_ge_one v))
      s.F r.matching.M hs.nonneg r.matching.nonneg r.matching.degree_le,
    fmUpdate_rowsum C.padded (fun v => zero_lt_one.trans_le (C.padded_ge_one v))
      s.F hs.rowsum r.matching.M,
    routed_step s hs r, cert_step s hs r⟩

end CMGState
end BlockFlow.Approx
