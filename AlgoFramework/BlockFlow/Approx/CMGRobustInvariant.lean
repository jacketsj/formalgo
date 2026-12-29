import BlockFlow.Approx.CMGInvariant

/-!
# Deterministic invariant for approximate scalar cut selection

LRW App. A: the deterministic cut guarantees and D19 certificate
are independent of projection accuracy. An admissible scalar split
may come from another matrix. Commit its matching to the true
analysis matrix, retaining each established invariant component.
-/

namespace BlockFlow.Approx.CMGState

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} {C : CMGContext G c}

/-- Commit a round whose split was certified for a different matrix. -/
noncomputable def advanceOther (s : CMGState C) {F' : Fin n → Fin n → ℝ}
    {σ : Fin n → Bool} (r : CMGRound C s.removed F' σ) : CMGState C :=
  ⟨s.count + 1, s.removed ∪ r.removed, fmUpdate C.padded s.F r.matching.M,
    Finset.union_subset s.removed_sub r.removed_subset⟩

-- Sketch: Since the previous state was unbalanced, the old removed weight was less than
-- d(A)/(6T). The round cut bound charges at most 0.6 d(A) more, and T≥3 suffices for 2/3.
private theorem rounded_volume_step (s : CMGState C) (hbal : ¬ C.balanced s.removed)
    {F' : Fin n → Fin n → ℝ} {σ : Fin n → Bool} (r : CMGRound C s.removed F' σ) :
    C.volume (s.advanceOther r).removed ≤ 2 / 3 * C.volume C.A := by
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
private theorem rounded_sparse_step (s : CMGState C) (hs : s.Inv) {F' : Fin n → Fin n → ℝ} {σ : Fin n → Bool}
    (r : CMGRound C s.removed F' σ) :
    G.boundary (indCap G c C.A) (s.advanceOther r).removed ≤
      C.φ * C.volume (s.advanceOther r).removed +
        ((s.advanceOther r).count : ℝ) * (C.φ / (6 * (C.T : ℝ) ^ 2)) * C.volume C.A := by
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
private theorem rounded_routed_step (s : CMGState C) (hs : s.Inv) {F' : Fin n → Fin n → ℝ} {σ : Fin n → Bool}
    (r : CMGRound C s.removed F' σ) :
    PairRoutable G (indCap G c C.A) (s.advanceOther r).F ((s.advanceOther r).count / C.φ) := by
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
private theorem rounded_cert_step (s : CMGState C) (hs : s.Inv) {F' : Fin n → Fin n → ℝ} {σ : Fin n → Bool}
    (r : CMGRound C s.removed F' σ) :
    CMGBoundaryCert G c C.A (s.advanceOther r).removed C.weight
      (26 * C.φ * (s.advanceOther r).count) (2 * (s.advanceOther r).count) := by
  have hcert := cmg_boundaryCert_union G c (fun e => (C.cap_pos e).le) C.A s.removed r.removed
    C.weight (by positivity : 0 ≤ 2 * (s.count : ℝ)) (by norm_num) hs.cert r.boundary_cert
  change CMGBoundaryCert G c C.A (s.removed ∪ r.removed) C.weight
    (26 * C.φ * ((s.count + 1 : ℕ) : ℝ)) (2 * ((s.count + 1 : ℕ) : ℝ))
  convert hcert using 1 <;> push_cast <;> ring

-- Sketch: Preserve each component using the cut and matrix-update lemmas and the certificate
-- union theorem. This step is legal for any sign vector whose round contracts hold.
theorem inv_advanceOther (s : CMGState C) (hs : s.Inv) (hbal : ¬ C.balanced s.removed)
    {F' : Fin n → Fin n → ℝ} {σ : Fin n → Bool} (r : CMGRound C s.removed F' σ) : (s.advanceOther r).Inv :=
  ⟨rounded_volume_step s hbal r, rounded_sparse_step s hs r,
    fmUpdate_nonneg C.padded (fun v => zero_lt_one.trans_le (C.padded_ge_one v))
      s.F r.matching.M hs.nonneg r.matching.nonneg r.matching.degree_le,
    fmUpdate_rowsum C.padded (fun v => zero_lt_one.trans_le (C.padded_ge_one v))
      s.F hs.rowsum r.matching.M,
    rounded_routed_step s hs r, rounded_cert_step s hs r⟩


end BlockFlow.Approx.CMGState
