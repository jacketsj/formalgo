import BlockFlow.Approx.Repair.FairRestrict
import BlockFlow.Approx.CMGCert.Subflow

/-!
# Boundary routing to surviving sinks (D22)

LRW App. B's final fair cut, repaired by D22. The retained original flow
on A ∖ B may pass through R ∖ B. Its terminal capacities and fairness
provide enough source supply for the boundary of R ∪ B and bound the
sinks on surviving vertices. Source and sink amounts can coexist at a
vertex, so the decomposition is made with both amounts explicitly
rather than assuming all boundary supply is net outflow. Prune down
to exactly the outer boundary degree using `x4h_subflow`.
-/

namespace BlockFlow.Approx.Repair

open BlockFlow Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

-- Sketch: Outside B a surviving outer vertex of R ∪ B counts the edges into the union,
-- which is at most the sum of the two incident boundaries. If it belongs to R, its
-- outer degree into the union is zero, and both upper-bound terms are nonnegative.
private theorem outer_union_le (hc : ∀ e, 0 ≤ c e) (A R B : Finset (Fin n))
    {v : Fin n} (hv : v ∈ A \ B) :
    outer G c A (R ∪ B) v ≤ outer G c A R v + capTo G (indCap G c A) B v := by
  let cap := indCap G c A
  have hc' : ∀ e, 0 ≤ cap e := cmg_indCap_nonneg G c hc A
  have hvA := (Finset.mem_sdiff.mp hv).1
  have hvB := (Finset.mem_sdiff.mp hv).2
  by_cases hvR : v ∈ R
  · have hU : v ∉ A \ (R ∪ B) := by simp [hvR]
    have hR : v ∉ A \ R := by simp [hvR]
    unfold outer
    rw [if_neg hU, if_neg hR, zero_add]
    exact cmg_capTo_nonneg G cap hc' B v
  · have hR : v ∈ A \ R := Finset.mem_sdiff.mpr ⟨hvA, hvR⟩
    have hU : v ∈ A \ (R ∪ B) := by simp [hvA, hvR, hvB]
    simp only [outer, hR, hU, if_true]
    exact cmg_capTo_union_le G cap hc' R B v

-- Sketch: Use the fair-restriction inflow bound and multiply by two. Because α≤2,
-- both the s-edge and deleted-cut-boundary contributions pay at least their full
-- capacity after scaling. The εφd term pays the x-edge capacity γd, and the sum of
-- the two original boundary source terms dominates the desired union boundary.
private theorem repair_inflow_supply {P : Fin n → ℕ} {A R : Finset (Fin n)} {ε φ : ℝ}
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : Setting G c P A R ε φ S f) {v : Fin n} (hv : v ∈ A \ trimB A S) :
    2 * G.inflow (restrictOrig G (trimB A S) f) v + outer G c A (R ∪ trimB A S) v ≤
      2 * sink G c P A R φ v := by
  let B := trimB A S
  let d := dW G c P A
  let sw := source G c P A R ε φ
  let tw := sink G c P A R φ
  let α := 1 + ε
  let γ := ε * φ / 2
  have hαpos : 0 < α := by unfold α; linarith [h.hε0]
  have hαle : α ≤ 2 := by unfold α; linarith [h.hε1]
  have hhalf : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * (x / α) := by
    intro x hx
    rw [← mul_div_assoc, le_div_iff₀ hαpos]
    nlinarith [mul_le_mul_of_nonneg_left hαle hx]
  have hsw0 : 0 ≤ sw v := source_nonneg G c h.hc P A R h.hε0.le h.hφ.le v
  have hb0 : 0 ≤ capTo G (indCap G c A) B v :=
    cmg_capTo_nonneg G _ (cmg_indCap_nonneg G c (fun e => (h.hc e).le) A) B v
  have hbg := restrictOrig_inflow_le G c h.fair hv
  have houter := outer_union_le G c (fun e => (h.hc e).le) A R B hv
  change G.inflow (restrictOrig G B f) v ≤ γ * d v + tw v - sw v / α -
    capTo G (indCap G c A) B v / α at hbg
  have hsw := hhalf (sw v) hsw0
  have hb := hhalf _ hb0
  have hsw_eq : sw v = outer G c A R v + 2 * (γ * d v) := by
    unfold sw source γ d
    ring
  change 2 * G.inflow (restrictOrig G B f) v + outer G c A (R ∪ B) v ≤ 2 * tw v
  linarith only [hbg, hsw, hb, houter, hsw_eq]

-- Sketch: Use the retained fair-pair flow scaled by two. Write p for the desired
-- boundary source amount, and b for the scaled flow divergence. The source/sink
-- decomposition s₀=max(p,−b), t₀=max(b+p,0) has t₀−s₀=b and s₀≥p.
-- `repair_inflow_supply` gives t₀≤24φd on surviving vertices and zero elsewhere.
-- Prune the larger source vector s₀ to p by `x4h_subflow`, keeping sink bounds.
theorem repair_flow {P : Fin n → ℕ} {A R : Finset (Fin n)} {ε φ : ℝ}
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : Setting G c P A R ε φ S f) : Routing G c P A (R ∪ trimB A S) φ := by
  classical
  let B := trimB A S
  let U := R ∪ B
  let g := restrictOrig G B f
  let b : Fin n → ℝ := fun v => 2 * G.inflow g v
  let p := outer G c A U
  let s₀ : Fin n → ℝ := fun v => max (p v) (-b v)
  let t₀ : Fin n → ℝ := fun v => max (b v + p v) 0
  have hp0 : ∀ v, 0 ≤ p v := outer_nonneg G c (fun e => (h.hc e).le) A U
  have hs₀ : ∀ v, 0 ≤ s₀ v := fun v => (hp0 v).trans (le_max_left _ _)
  have ht₀ : ∀ v, 0 ≤ t₀ v := fun v => le_max_right _ _
  have heq : ∀ v, t₀ v - s₀ v = b v := by
    intro v
    unfold t₀ s₀
    rcases le_total (p v) (-b v) with hh | hh
    · rw [max_eq_right hh, max_eq_right (by linarith : b v + p v ≤ 0)]
      ring
    · rw [max_eq_left hh, max_eq_left (by linarith : 0 ≤ b v + p v)]
      ring
  have hroute : Routable G (indCap G c A) (fun v => t₀ v - s₀ v) 2 := by
    refine ⟨(2 : ℝ) • g, ?_, ?_⟩
    · intro v
      rw [G.inflow_smul]
      exact (heq v).symm
    · intro e
      change |2 * g e| ≤ 2 * indCap G c A e
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (restrictOrig_cap G c h.fair B e) (by norm_num)
  have ht_bound : ∀ v, t₀ v ≤ if v ∈ A \ U then 24 * φ * dW G c P A v else 0 := by
    intro v
    by_cases hv : v ∈ A \ B
    · have hup := repair_inflow_supply G c h hv
      change b v + p v ≤ 2 * sink G c P A R φ v at hup
      have htw0 : 0 ≤ sink G c P A R φ v := sink_nonneg G c h.hc P A R h.hφ.le v
      have htb : t₀ v ≤ 2 * sink G c P A R φ v :=
        max_le hup (mul_nonneg (by norm_num) htw0)
      apply htb.trans
      have hvA := (Finset.mem_sdiff.mp hv).1
      have hvB := (Finset.mem_sdiff.mp hv).2
      by_cases hvR : v ∈ R
      · have hvAR : v ∉ A \ R := by simp [hvR]
        have hvU : v ∉ A \ U := by simp [U, hvR]
        simp [sink, hvAR, hvU]
      · have hvAR : v ∈ A \ R := Finset.mem_sdiff.mpr ⟨hvA, hvR⟩
        have hvU : v ∈ A \ U := by simp [U, hvA, hvR, hvB]
        simp only [sink, if_pos hvAR, if_pos hvU]
        ring_nf
        exact le_rfl
    · have hvU : v ∉ A \ U := by
        intro hU
        exact hv (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hU).1,
          fun hvB => (Finset.mem_sdiff.mp hU).2 (Finset.mem_union_right R hvB)⟩)
      have hbz : b v = 0 := by
        unfold b g
        rw [restrictOrig_zero_outside G c h.fair B hv, mul_zero]
      have hpz : p v = 0 := by unfold p outer; rw [if_neg hvU]
      simp [t₀, hbz, hpz, hvU]
  obtain ⟨t, ht, hr⟩ := X4hAux.x4h_subflow G (indCap G c A) (by norm_num : (0 : ℝ) ≤ 2)
    hs₀ ht₀ hroute (s := p) (fun v => ⟨hp0 v, le_max_left _ _⟩)
  exact ⟨t, fun v => ⟨(ht v).1, (ht v).2.trans (ht_bound v)⟩, hr⟩

end BlockFlow.Approx.Repair
