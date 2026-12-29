import BlockFlow.Approx.Repair.Setting
import BlockFlow.Approx.Repair.Push

/-!
# Mixing with the D22 surviving boundary weighting

LRW §5.4, Claim on property (algo-2), and App. B's mixing extension. The
cut-matching game supplies mixing of d on A ∖ R. The final fair cut gives
routing of the new boundary into sinks bounded by 24φd on A ∖ U, where
U=R∪B. Split a demand bounded by the sum of degree and boundary weight.
Transport its boundary part by `signed_push` and mix the sum of the degree
part and transported residual. All flows stay in the parent graph G[A].
-/

namespace BlockFlow.Approx.Repair

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

-- Sketch: When x+y is positive, scaling b by x/(x+y) gives an absolute bound x.
-- If the denominator is zero the scaled amount is zero by the field convention.
private theorem abs_share_le (x y b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : |b| ≤ x + y) :
    |b * x / (x + y)| ≤ x := by
  by_cases hz : x + y = 0
  · simp [hz, hx]
  · have hpos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hz)
    rw [abs_div, abs_mul, abs_of_nonneg hx, abs_of_pos hpos, div_le_iff₀ hpos, mul_comm x]
    exact mul_le_mul_of_nonneg_right hb hx

-- Sketch: Split b proportionally into a degree-weighted part and a boundary-weighted
-- part. Push the latter to the surviving sinks with its signed bounds preserved.
-- The remaining demand is zero-sum and has magnitude at most (1+24φ)d on the
-- surviving vertices. Route it using the base mixing guarantee scaled by that
-- factor, then add the two flows. Congestion is 2+(1+24φ)α.
theorem repair_mixes (hc : ∀ e, 0 < c e) {P : Fin n → ℕ} {A R U : Finset (Fin n)}
    (hRU : R ⊆ U) {φ α : ℝ} (hφ : 0 ≤ φ)
    (hr : Routing G c P A U φ)
    (hmix : Mixes G (indCap G c A) (fun v => if v ∈ A \ R then dW G c P A v else 0) α) :
    Mixes G (indCap G c A)
      (fun v => if v ∈ A \ U then dW G c P A v + capTo G (indCap G c A) U v else 0)
      (2 + (1 + 24 * φ) * α) := by
  classical
  let cap := indCap G c A
  let d := dW G c P A
  let w : Fin n → ℝ := fun v => if v ∈ A \ U then d v else 0
  let wR : Fin n → ℝ := fun v => if v ∈ A \ R then d v else 0
  let p := outer G c A U
  have hd0 : ∀ v, 0 ≤ d v := x4e_dW_nonneg G c hc P A
  have hw0 : ∀ v, 0 ≤ w v := fun v => by unfold w; split_ifs; exact hd0 v; exact le_rfl
  have hp0 : ∀ v, 0 ≤ p v := outer_nonneg G c (fun e => (hc e).le) A U
  have hwR : ∀ v, w v ≤ wR v := by
    intro v
    by_cases hv : v ∈ A \ U
    · have hvR := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1,
        fun hr => (Finset.mem_sdiff.mp hv).2 (hRU hr)⟩
      unfold w wR
      rw [if_pos hv, if_pos hvR]
    · unfold w wR
      rw [if_neg hv]
      split_ifs
      · exact hd0 v
      · exact le_rfl
  intro b hb0 hb
  have hb' : ∀ v, |b v| ≤ w v + p v := by
    intro v
    have hvb := hb v
    change |b v| ≤ if v ∈ A \ U then d v + capTo G cap U v else 0 at hvb
    unfold w p outer
    by_cases hv : v ∈ A \ U
    · simpa only [if_pos hv] using hvb
    · simpa only [if_neg hv, zero_add] using hvb
  let b₁ : Fin n → ℝ := fun v => b v * w v / (w v + p v)
  let b₂ : Fin n → ℝ := fun v => b v * p v / (w v + p v)
  have hb₁ : ∀ v, |b₁ v| ≤ w v := fun v => abs_share_le _ _ _ (hw0 v) (hp0 v) (hb' v)
  have hb₂ : ∀ v, |b₂ v| ≤ p v := by
    intro v
    simpa [b₂, add_comm (p v) (w v)] using
      abs_share_le (p v) (w v) (b v) (hp0 v) (hw0 v) (by simpa [add_comm] using hb' v)
  have hsum : ∀ v, b₁ v + b₂ v = b v := by
    intro v
    by_cases hz : w v + p v = 0
    · have hbz : b v = 0 := by simpa [hz] using hb' v
      simp [b₁, b₂, hz, hbz]
    · unfold b₁ b₂
      field_simp
  obtain ⟨t, ht, hroute⟩ := hr
  obtain ⟨z, hz, hztotal, hpush⟩ := signed_push G cap (cmg_indCap_nonneg G c (fun e => (hc e).le) A)
    hp0 (fun v => (ht v).1) (by norm_num) hroute b₂ hb₂
  have htz : ∀ v, |z v| ≤ 24 * φ * w v := by
    intro v
    apply (hz v).trans
    unfold w
    by_cases hv : v ∈ A \ U
    · simpa only [if_pos hv] using (ht v).2
    · simpa only [if_neg hv, mul_zero] using (ht v).2
  let k : ℝ := 1 + 24 * φ
  have hk : 0 < k := by unfold k; linarith
  let b' : Fin n → ℝ := fun v => (b₁ v + z v) / k
  have hzero : ZeroSum b' := by
    unfold ZeroSum b'
    rw [← Finset.sum_div, Finset.sum_add_distrib, hztotal, ← Finset.sum_add_distrib]
    simp_rw [hsum]
    rw [show (∑ v, b v) = 0 from hb0, zero_div]
  have hbb : ∀ v, |b' v| ≤ wR v := by
    intro v
    unfold b'
    rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
    calc
      _ ≤ |b₁ v| + |z v| := abs_add_le _ _
      _ ≤ w v + 24 * φ * w v := add_le_add (hb₁ v) (htz v)
      _ = w v * k := by unfold k; ring
      _ ≤ wR v * k := mul_le_mul_of_nonneg_right (hwR v) hk.le
  obtain ⟨f, hfdiv, hfedge⟩ := hmix b' hzero hbb
  obtain ⟨g, hgdiv, hgedge⟩ := hpush
  refine ⟨g + k • f, ?_, ?_⟩
  · intro v
    rw [G.inflow_add, G.inflow_smul, hfdiv, hgdiv]
    change (b₂ v - z v) + k * ((b₁ v + z v) / k) = b v
    rw [mul_comm k, div_mul_cancel₀ _ hk.ne']
    linarith [hsum v]
  · intro e
    calc
      |(g + k • f) e| ≤ |g e| + |k * f e| := abs_add_le _ _
      _ = |g e| + k * |f e| := by rw [abs_mul, abs_of_pos hk]
      _ ≤ 2 * cap e + k * (α * cap e) :=
        add_le_add (hgedge e) (mul_le_mul_of_nonneg_left (hfedge e) hk.le)
      _ = (2 + k * α) * cap e := by ring

end BlockFlow.Approx.Repair
