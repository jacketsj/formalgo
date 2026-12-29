import BlockFlow.Approx.Level.AuxWeights

/-!
# Numerical bounds on the auxiliary graph capacities

LRW App. A and D22. Zero-capacity edges are legal. All positive capacities
are at least γ, and each auxiliary edge is at most W+2mW. This covers
both the round instance with active source/sink sets and the repair
instance with boundary sources.
-/

namespace BlockFlow.Approx.Level.Params

open Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} (p : Params G c)

-- Sketch: For each of the four kinds of auxiliary edge the capacity is zero
-- or one of the displayed weights. A proposition holding for those weights
-- thus holds for every edge in the auxiliary indexing.
private theorem auxCap_property (A : Finset (Fin n)) (sw tw : Fin n → ℝ) (Q : ℝ → Prop)
    (hz : Q 0) (ho : ∀ e, Q (c e)) (hx : ∀ v, Q (p.γ * dW G c p.top A v))
    (hs : ∀ v, Q (sw v)) (ht : ∀ v, Q (tw v)) : ∀ e, Q (auxCap G c p.top A p.γ sw tw e) := by
  classical
  intro e
  refine Fin.addCases (motive := fun e => Q (auxCap G c p.top A p.γ sw tw e)) ?_ ?_ e
  · intro e
    simp only [auxCap, Fin.addCases_left]
    split_ifs
    · exact ho e
    · exact hz
  · intro r
    refine Fin.addCases (motive := fun r => Q (auxCap G c p.top A p.γ sw tw (Fin.natAdd m r))) ?_ ?_ r
    · intro v
      change Q (auxCap G c p.top A p.γ sw tw (x4e_xEdge n m v))
      rw [x4e_auxCap_xEdge]
      split_ifs with hv
      · simpa [dW, hv] using hx v
      · exact hz
    · intro r₂
      refine Fin.addCases (motive := fun r₂ => Q (auxCap G c p.top A p.γ sw tw
        (Fin.natAdd m (Fin.natAdd n r₂)))) ?_ ?_ r₂
      · intro v
        change Q (auxCap G c p.top A p.γ sw tw (x4e_sEdge n m v))
        rw [x4e_auxCap_sEdge]
        split_ifs
        · exact hs v
        · exact hz
      · intro v
        change Q (auxCap G c p.top A p.γ sw tw (x4e_tEdge n m v))
        rw [x4e_auxCap_tEdge]
        split_ifs
        · exact ht v
        · exact hz

-- Sketch: Apply the established nonnegativity lemma with the round weights.
theorem roundCap_nonneg (A Ap Ar : Finset (Fin n)) : ∀ e, 0 ≤ p.roundCap A Ap Ar e :=
  x4e_auxCap_nonneg G c p.pos p.top A p.γ_pos.le (p.roundSource_nonneg A Ap Ar) (p.roundSink_nonneg A Ar)

-- Sketch: Apply nonnegativity of the repair sources, sinks, and hub scale.
theorem repairCap_nonneg (A R : Finset (Fin n)) : ∀ e, 0 ≤ p.repairCap A R e :=
  x4e_auxCap_nonneg G c p.pos p.top A p.γ_pos.le
    (Repair.source_nonneg G c p.pos p.top A R p.ε_pos.le p.φ_pos.le)
    (Repair.sink_nonneg G c p.pos p.top A R p.φ_pos.le)

-- Sketch: Positive original capacities are at least one ≥ γ, and a positive hub
-- capacity uses a degree of at least one. Use the assumed terminal gaps as well.
theorem auxCap_gap (A : Finset (Fin n)) (sw tw : Fin n → ℝ)
    (hs : ∀ v, 0 < sw v → p.γ ≤ sw v) (ht : ∀ v, 0 < tw v → p.γ ≤ tw v) :
    ∀ e, 0 < auxCap G c p.top A p.γ sw tw e → p.γ ≤ auxCap G c p.top A p.γ sw tw e := by
  apply auxCap_property p A sw tw (fun x => 0 < x → p.γ ≤ x)
  · intro h; linarith
  · intro e _; exact p.γ_le_one.trans (p.lower e)
  · intro v hv
    have hd := p.weight_gap A v (pos_of_mul_pos_right hv p.γ_pos.le)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hd p.γ_pos.le
  · exact hs
  · exact ht

-- Sketch: Specialize the generic capacity gap to the round source and sink gaps.
theorem roundCap_gap (A Ap Ar : Finset (Fin n)) :
    ∀ e, 0 < p.roundCap A Ap Ar e → p.γ ≤ p.roundCap A Ap Ar e :=
  p.auxCap_gap A _ _ (p.roundSource_gap A Ap Ar) (p.roundSink_gap A Ar)

-- Sketch: Specialize the same gap to the repair source and sink gaps.
theorem repairCap_gap (A R : Finset (Fin n)) :
    ∀ e, 0 < p.repairCap A R e → p.γ ≤ p.repairCap A R e :=
  p.auxCap_gap A _ _ (p.repairSource_gap A R) (p.repairSink_gap A R)

-- Sketch: Both coefficients of the source are at most one, and degree is ≤mW.
theorem roundSource_le (A Ap Ar : Finset (Fin n)) (v : Fin n) :
    p.roundSource A Ap Ar v ≤ 2 * (m : ℝ) * p.W := by
  have hφ : p.φ ≤ 1 := p.φ_le_loss.trans (p.loss_le.trans (by norm_num))
  have hε : p.ε ≤ 1 := p.ε_le.trans (by norm_num)
  have hd : 0 ≤ dW G c p.top A v := (p.game A).weight_nonneg v
  have h₁ := mul_le_mul_of_nonneg_right hφ hd
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_one₀ hε p.φ_pos.le hφ) hd
  have hD := p.weight_le A v
  unfold roundSource
  split_ifs <;> nlinarith

-- Sketch: The sink coefficient 12φ is at most one by the level's φ bound.
theorem roundSink_le (A Ar : Finset (Fin n)) (v : Fin n) :
    p.roundSink A Ar v ≤ 2 * (m : ℝ) * p.W := by
  have hφ : p.φ ≤ 1 / 36 := p.φ_le_loss.trans p.loss_le
  have hd : 0 ≤ dW G c p.top A v := (p.game A).weight_nonneg v
  have h₁ := mul_le_mul_of_nonneg_right (show 12 * p.φ ≤ 1 by linarith) hd
  have hD := p.weight_le A v
  have hM := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) p.W_nonneg
  unfold roundSink
  split_ifs <;> nlinarith

-- Sketch: The outer source and the additional degree allowance are both ≤mW.
theorem repairSource_le (A R : Finset (Fin n)) (v : Fin n) :
    Repair.source G c p.top A R p.ε p.φ v ≤ 2 * (m : ℝ) * p.W := by
  have hφ : p.φ ≤ 1 := p.φ_le_loss.trans (p.loss_le.trans (by norm_num))
  have hε : p.ε ≤ 1 := p.ε_le.trans (by norm_num)
  have hd : 0 ≤ dW G c p.top A v := (p.game A).weight_nonneg v
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_one₀ hε p.φ_pos.le hφ) hd
  unfold Repair.source
  nlinarith [p.outer_le A R v, p.weight_le A v]

-- Sketch: The repair sink has the round sink formula on A\R.
theorem repairSink_le (A R : Finset (Fin n)) (v : Fin n) :
    Repair.sink G c p.top A R p.φ v ≤ 2 * (m : ℝ) * p.W := p.roundSink_le A (A \ R) v

/-- Per-edge bound on auxiliary capacities; the sum over all indexed edges gives
an upper bound on total capacity even when outside-parent capacities are zero. -/
noncomputable def auxEdgeBound : ℝ := p.W + 2 * (m : ℝ) * p.W

/-- Total capacity bound for either auxiliary instance. -/
noncomputable def auxTotalBound : ℝ := ((m : ℝ) + 3 * n) * p.auxEdgeBound

-- Sketch: Original edges are ≤W, hub edges are ≤mW, and terminal weights are
-- at most 2mW by the hypotheses. All are dominated by W+2mW.
theorem auxCap_le (A : Finset (Fin n)) (sw tw : Fin n → ℝ)
    (hs : ∀ v, sw v ≤ 2 * (m : ℝ) * p.W) (ht : ∀ v, tw v ≤ 2 * (m : ℝ) * p.W) :
    ∀ e, auxCap G c p.top A p.γ sw tw e ≤ p.auxEdgeBound := by
  have hM := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) p.W_nonneg
  apply auxCap_property p A sw tw (fun x => x ≤ p.auxEdgeBound)
  · unfold auxEdgeBound; linarith [p.W_nonneg]
  · intro e; unfold auxEdgeBound; linarith [p.upper e]
  · intro v
    have hd : 0 ≤ dW G c p.top A v := (p.game A).weight_nonneg v
    have h := mul_le_mul_of_nonneg_right p.γ_le_one hd
    unfold auxEdgeBound
    linarith [p.weight_le A v, p.W_nonneg]
  · intro v; unfold auxEdgeBound; linarith [hs v, p.W_nonneg]
  · intro v; unfold auxEdgeBound; linarith [ht v, p.W_nonneg]

-- Sketch: Sum the per-edge bound over all m+3n auxiliary indices.
theorem auxCap_total_le (A : Finset (Fin n)) (sw tw : Fin n → ℝ)
    (hs : ∀ v, sw v ≤ 2 * (m : ℝ) * p.W) (ht : ∀ v, tw v ≤ 2 * (m : ℝ) * p.W) :
    ∑ e, auxCap G c p.top A p.γ sw tw e ≤ p.auxTotalBound := by
  calc
    _ ≤ ∑ _ : Fin (m + (n + (n + n))), p.auxEdgeBound := sum_le_sum
      (fun e _ => p.auxCap_le A sw tw hs ht e)
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, auxTotalBound]
      push_cast
      ring

-- Sketch: Specialize the total bound to the round weights.
theorem roundCap_total_le (A Ap Ar : Finset (Fin n)) : ∑ e, p.roundCap A Ap Ar e ≤ p.auxTotalBound :=
  p.auxCap_total_le A _ _ (p.roundSource_le A Ap Ar) (p.roundSink_le A Ar)

-- Sketch: Specialize the total bound to the repair weights.
theorem repairCap_total_le (A R : Finset (Fin n)) : ∑ e, p.repairCap A R e ≤ p.auxTotalBound :=
  p.auxCap_total_le A _ _ (p.repairSource_le A R) (p.repairSink_le A R)

end BlockFlow.Approx.Level.Params
