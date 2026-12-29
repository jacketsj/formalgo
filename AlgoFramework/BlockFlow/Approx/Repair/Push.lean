import BlockFlow.Approx.FlowMatrix

/-!
# Transporting signed boundary demand to bounded sinks

LRW App. B's mixing-extension argument, used in D22. A routing of a
nonnegative source weighting s into a sink weighting t also transports
any signed vector b with |b| ≤ s into a signed residual z with |z| ≤ t,
preserving total demand and congestion. Use a source-sink pair decomposition
once and scale each pair flow by the fraction of its source demand.
-/

namespace BlockFlow.Approx.Repair

open BlockFlow Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

-- Sketch: The edge and vertex-indexed sums in the definition of inflow commute.
private theorem inflow_sum (f : Fin n → Fin m → ℝ) (v : Fin n) :
    G.inflow (fun e => ∑ u, f u e) v = ∑ u, G.inflow (f u) v := by
  unfold Digraph.inflow
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hh : G.head e = v <;> by_cases ht : G.tail e = v <;>
    simp [hh, ht, Finset.sum_neg_distrib]

-- Sketch: Decompose s→t into pair masses M and pair routings. For each source u,
-- use the factor a(u)=b(u)/s(u), whose magnitude is at most one and for which
-- a(u)s(u)=b(u), including s(u)=0. The residual z(v)=Σ_u a(u)M(u,v) is bounded
-- by t(v) and has the same total as b by the row sums. The sum of all pair
-- routings scaled by −a(u) has divergence b−z and congestion at most κ.
theorem signed_push (hc : ∀ e, 0 ≤ c e) {s t : Fin n → ℝ} (hs : ∀ v, 0 ≤ s v)
    (ht : ∀ v, 0 ≤ t v) {κ : ℝ} (hκ : 0 ≤ κ)
    (hr : Routable G c (fun v => t v - s v) κ) (b : Fin n → ℝ)
    (hb : ∀ v, |b v| ≤ s v) :
    ∃ z : Fin n → ℝ, (∀ v, |z v| ≤ t v) ∧ (∑ v, z v) = ∑ v, b v ∧
      Routable G c (fun v => b v - z v) κ := by
  obtain ⟨M, hM0, hrM, hcM, f, hfdiv, hfedge⟩ := pair_decomp_nonneg G c hc hs ht hκ hr
  let a : Fin n → ℝ := fun u => b u / s u
  have ha : ∀ u, |a u| ≤ 1 := by
    intro u
    by_cases hzero : s u = 0
    · simp [a, hzero]
    · have hpos : 0 < s u := lt_of_le_of_ne (hs u) (Ne.symm hzero)
      unfold a
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      exact hb u
  have has : ∀ u, a u * s u = b u := by
    intro u
    by_cases hz : s u = 0
    · have hbz : b u = 0 := by simpa [hz] using hb u
      simp [hz, hbz]
    · unfold a
      field_simp
  let z : Fin n → ℝ := fun v => ∑ u, a u * M u v
  refine ⟨z, ?_, ?_, ?_⟩
  · intro v
    calc
      |z v| ≤ ∑ u, |a u * M u v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u, M u v := by
        apply Finset.sum_le_sum
        intro u _
        rw [abs_mul, abs_of_nonneg (hM0 u v)]
        simpa using mul_le_mul_of_nonneg_right (ha u) (hM0 u v)
      _ = t v := hcM v
  · unfold z
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hrM, has]
  · let g : Fin m → ℝ := fun e => ∑ u, ∑ v, -a u * f u v e
    refine ⟨g, ?_, ?_⟩
    · intro w
      have hsum : G.inflow g w = ∑ u, ∑ v, (-a u * M u v) * pairDemand u v w := by
        unfold g
        rw [inflow_sum]
        apply Finset.sum_congr rfl
        intro u _
        rw [inflow_sum]
        apply Finset.sum_congr rfl
        intro v _
        change G.inflow ((-a u) • f u v) w = _
        rw [G.inflow_smul, hfdiv, ← mul_assoc]
      rw [hsum]
      unfold pairDemand
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hsum1 : (∑ u, ∑ v, -a u * M u v * (if w = v then 1 else 0)) = -z w := by
        simp [z]
      have hsum2 : (∑ u, ∑ v, -a u * M u v * (if w = u then 1 else 0)) = -b w := by
        have hterm : ∀ u, (∑ v, -a u * M u v * (if w = u then 1 else 0)) =
            -b u * (if w = u then 1 else 0) := by
          intro u
          rw [← Finset.sum_mul, ← Finset.mul_sum, hrM, neg_mul, has]
        simp_rw [hterm]
        simp
      rw [hsum1, hsum2]
      ring
    · intro e
      calc
        |g e| ≤ ∑ u, ∑ v, |-a u * f u v e| := by
          unfold g
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ u, ∑ v, |f u v e| := by
          apply Finset.sum_le_sum
          intro u _
          apply Finset.sum_le_sum
          intro v _
          rw [abs_mul, abs_neg]
          simpa using mul_le_mul_of_nonneg_right (ha u) (abs_nonneg (f u v e))
        _ ≤ κ * c e := hfedge e

end BlockFlow.Approx.Repair
