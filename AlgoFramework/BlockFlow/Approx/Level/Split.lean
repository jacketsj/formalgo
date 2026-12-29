import BlockFlow.Approx.Level.Child
import BlockFlow.Approx.Repair.Size
import BlockFlow.Approx.Repair.Flow
import BlockFlow.Approx.Repair.Mix

/-!
# L10: certifying a single clustering decision

LRW §5.4 with D19 and D22. Recurse on both sides of a balanced
cut. Otherwise repair the boundary before finishing the right side.
The two cases give the same local routing bound for newly cut edges.
-/

namespace BlockFlow.Approx.Level

open BlockFlow.Gen.CutCoords BlockFlow.Approx.Repair Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- U is the recursive side. The other side is either recursive or
one completed cell. -/
structure Split (n : ℕ) where
  U : Finset (Fin n)
  recurRight : Bool

/-- Progress, mixing, and routing required by level recursion. -/
structure Split.Valid (p : Params G c) (A : Finset (Fin n)) (s : Split n) : Prop where
  subset : s.U ⊆ A
  left : (p.game s.U).volume s.U ≤ (1 - p.loss) * (p.game A).volume A
  right : s.recurRight = true →
    (p.game (A \ s.U)).volume (A \ s.U) ≤ (1 - p.loss) * (p.game A).volume A
  finished : s.recurRight = false →
    Mixes G (indCap G c A) (dW G c p.top (A \ s.U)) p.mixCost
  routing : ∃ t : Fin n → ℝ, (∀ v, 0 ≤ t v ∧ t v ≤ p.η * dW G c p.top A v) ∧
    Routable G (indCap G c A) (fun v => t v - splitDegree G c A s.U v) p.K

variable {p : Params G c} {A R : Finset (Fin n)}

-- Sketch: The removed set is at most two thirds of the parent, which
-- leaves room to lose twice the required fraction.
private theorem small_left {u : ℝ} (h : u ≤ 2 / 3 * (p.game A).volume A) :
    u ≤ (1 - 2 * p.loss) * (p.game A).volume A :=
  h.trans (mul_le_mul_of_nonneg_right (by linarith [p.loss_le]) ((p.game A).volume_nonneg _))

-- Sketch: Balance controls the right side. The sparsity estimate costs
-- at most φ times the parent mass, including the additive term.
theorem balanced_valid (h : CMGDeterministic (p.game A) R) (hb : (p.game A).balanced R) :
    Split.Valid p A ⟨R, true⟩ := by
  let C := p.game A
  have hδ : G.boundary (indCap G c A) R ≤ p.φ * C.volume A := by
    refine h.sparse.trans ?_
    change p.φ * C.volume R + p.φ / (6 * p.T) * C.volume A ≤ _
    have he : p.φ / (6 * p.T) ≤ p.φ / 3 := by
      apply div_le_div_of_nonneg_left p.φ_pos.le (by norm_num)
      linarith [p.rounds_real]
    have hv : C.volume R ≤ 2 / 3 * C.volume A := h.volume_le
    linarith [mul_le_mul_of_nonneg_left hv p.φ_pos.le,
      mul_le_mul_of_nonneg_right he (C.volume_nonneg A)]
  have hr : C.volume (A \ R) ≤ (1 - 2 * p.loss) * C.volume A := by
    have hsum : C.volume (A \ R) + C.volume R = C.volume A :=
      sum_sdiff h.subset
    change C.volume A / (6 * p.T) ≤ C.volume R at hb
    have he : C.volume A / (6 * p.T) = 2 * p.loss * C.volume A := by
      unfold Params.loss
      ring
    linarith
  exact ⟨h.subset, child_decrease p h.subset (.inl rfl) hδ (small_left h.volume_le),
    fun _ => child_decrease p h.subset (.inr rfl) hδ hr, by simp,
    cmg_split_routing G c (fun e => (p.pos e).le) p.T h.cert⟩

-- Sketch: Use the surviving-sink routing for the mixing extension.
-- For charging both endpoints of the new edges, weaken the repaired
-- congestion 5 and sink bound 48φd to the common level bounds.
theorem repaired_valid (h : CMGResult (p.game A) R) (hb : ¬ (p.game A).balanced R)
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (hf : Setting G c p.top A R (p.game A).ε p.φ S f) :
    Split.Valid p A ⟨R ∪ trimB A S, false⟩ := by
  let U := R ∪ trimB A S
  let C := p.game A
  have hU : U ⊆ A := union_subset h.1.subset (filter_subset _ _)
  have hs := repair_size h.1 hb hf
  have hsU : C.volume U ≤ 2 / 3 * C.volume A := by
    refine hs.1.trans ?_
    change C.volume A / (4 * p.T) ≤ _
    have hpos := C.volume_nonneg A
    have := p.rounds_real
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hδ : G.boundary (indCap G c A) U ≤ p.φ * C.volume A := by
    refine hs.2.trans ?_
    change 4 * p.φ * C.volume A / (3 * p.T) ≤ _
    have := p.rounds_real
    rw [div_le_iff₀ (by positivity)]
    rw [mul_assoc, mul_comm (p.φ * C.volume A)]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg p.φ_pos.le (C.volume_nonneg A))
  have hflo := repair_flow G c hf
  have hc := fun e => (p.pos e).le
  refine ⟨hU, child_decrease p hU (.inl rfl) hδ (small_left hsU), by simp, ?_, ?_⟩
  · intro _ b hz hbd
    apply repair_mixes G c p.pos (subset_union_left (s₂ := trimB A S)) p.φ_pos.le
      hflo (h.2.resolve_left hb) b hz
    intro v
    have he := child_weight_le G c hc p.top hU (.inr rfl) v
    refine (hbd v).trans (he.trans ?_)
    change _ ≤ if v ∈ A \ U then dW G c p.top A v + capTo G (indCap G c A) U v else 0
    by_cases hv : v ∈ A \ U
    · rw [if_pos hv, if_pos hv]
      have houter := outer_eq_splitDegree G c A U v
      rw [outer, if_pos hv, if_neg (mem_sdiff.mp hv).2] at houter
      rw [houter]
    · rw [if_neg hv, if_neg hv]
  · obtain ⟨t, ht, g, hdiv, hcap⟩ := repair_split_routing G c hc hflo
    refine ⟨t, fun v => ⟨(ht v).1, (ht v).2.trans ?_⟩, g, hdiv, fun e => (hcap e).trans ?_⟩
    · have hw : 0 ≤ dW G c p.top A v := C.weight_nonneg v
      have he : 48 * p.φ ≤ p.η := by
        unfold Params.η
        nlinarith [p.φ_pos, p.rounds_real]
      split
      · exact mul_le_mul_of_nonneg_right he hw
      · exact mul_nonneg p.η_pos.le hw
    · exact mul_le_mul_of_nonneg_right (by unfold Params.K; linarith [p.rounds_real])
        (cmg_indCap_nonneg G c hc A e)

end BlockFlow.Approx.Level
