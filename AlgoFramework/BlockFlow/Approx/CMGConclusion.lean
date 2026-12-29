import BlockFlow.Approx.CMGInvariant
import BlockFlow.Approx.CMGEnvelope

/-!
# The cut-matching contract returned to the hierarchy

LRW Thm 5.11 and App. A's final assembly, with the D19 boundary certificate.
All returned cuts satisfy the sparse-cut and upper-volume bounds and carry
boundary routing certificates. Success is the balanced alternative or mixing
of the remaining actual degree weighting in G[A]. The small-potential
alternative implies this by `fm_mixes_small_potential`.
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- The unconditional output contract of the T-round cut-matching model. -/
structure CMGDeterministic (C : CMGContext G c) (R : Finset (Fin n)) : Prop where
  subset : R ⊆ C.A
  sparse : G.boundary (indCap G c C.A) R ≤ C.φ * C.volume R + C.φ / (6 * C.T) * C.volume C.A
  volume_le : C.volume R ≤ 2 / 3 * C.volume C.A
  cert : CMGBoundaryCert G c C.A R C.weight (26 * C.φ * C.T) (2 * C.T)

/-- The high-probability part of the output contract. -/
def CMGSuccess (C : CMGContext G c) (R : Finset (Fin n)) : Prop :=
  C.balanced R ∨ Mixes G (indCap G c C.A)
    (fun v => if v ∈ C.A \ R then C.weight v else 0) (2 * C.T / C.φ)

/-- Complete cut-matching output (deterministic guarantees and the successful alternative). -/
def CMGResult (C : CMGContext G c) (R : Finset (Fin n)) : Prop :=
  CMGDeterministic C R ∧ CMGSuccess C R

-- Sketch: At most T per-round sparsity charges and at most T rounds of boundary
-- certificates give the final budgets. The bounds follow by monotonicity in the count.
theorem CMGState.Inv.conclusion {C : CMGContext G c} {s : CMGState C}
    (hs : s.Inv) (ht : s.count ≤ C.T) : CMGDeterministic C s.removed := by
  have ht' : (s.count : ℝ) ≤ C.T := by exact_mod_cast ht
  have hT : (3 : ℝ) ≤ C.T := by exact_mod_cast C.rounds_ge
  have hTp : (0 : ℝ) < C.T := by linarith
  refine ⟨s.removed_sub, ?_, hs.volume_le, ?_⟩
  · refine hs.sparse.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (C.volume_nonneg _)) _)
    calc
      (s.count : ℝ) * (C.φ / (6 * (C.T : ℝ) ^ 2)) ≤
          (C.T : ℝ) * (C.φ / (6 * (C.T : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right ht' (div_nonneg C.phi_pos.le (by positivity))
      _ = C.φ / (6 * (C.T : ℝ)) := by field_simp [hTp.ne']
  · intro Z hZ
    obtain ⟨snk, hsnk, f, hfdiv, hfbound⟩ := hs.cert Z hZ
    refine ⟨snk, fun v => ⟨(hsnk v).1, ?_⟩, f, hfdiv, ?_⟩
    · exact (hsnk v).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht' (mul_nonneg (by norm_num) C.phi_pos.le)) (C.weight_nonneg v))
    · intro e
      exact (hfbound e).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht' (by norm_num))
        (cmg_indCap_nonneg G c (fun e => (C.cap_pos e).le) C.A e))

-- Sketch: A small potential permits a common distribution routing at congestion twice
-- that of the current flow matrix. The active padded weighting is exactly the remaining
-- original degree weighting. Increase the congestion bound from the actual count to T.
theorem CMGState.Inv.success_of_potential {C : CMGContext G c} {s : CMGState C}
    (hs : s.Inv) (ht : s.count ≤ C.T) {ζ : ℝ}
    (hψ : fmPot C.padded s.F (C.active s.removed) ≤ ζ)
    (hsmall : (n : ℝ) * Real.sqrt ζ ≤ 1 / 2) : CMGSuccess C s.removed := by
  apply Or.inr
  have hm := fm_mixes_small_potential G (indCap G c C.A) C.padded C.padded_ge_one s.F
    (C.active s.removed) hs.nonneg hs.rowsum hs.routed hψ hsmall
  rw [C.restrict_active] at hm
  intro b hb hb'
  obtain ⟨f, hfdiv, hfbound⟩ := hm b hb hb'
  refine ⟨f, hfdiv, fun e => (hfbound e).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (cmg_indCap_nonneg G c (fun e => (C.cap_pos e).le) C.A e)
  rw [mul_div_assoc]
  have ht' : (s.count : ℝ) ≤ C.T := by exact_mod_cast ht
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht' C.phi_pos.le) (by norm_num)

end BlockFlow.Approx
