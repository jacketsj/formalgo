import BlockFlow.Approx.Hierarchy
import BlockFlow.Approx.FlowMatrix.Decomp

/-!
# Cut-matching: flow matrices and matching updates (LRW App. A) — task X4a

A pair matrix `M : V → V → ℝ` (`M u v ≥ 0` = amount commodity `u` sends to `v`) is routable with
congestion `κ` if there are flows, one per pair, each routing its amount from `u` to `v`, whose
total absolute load on every edge is at most `κ·c e`. Flow-matrices `F` of LRW are such pair
matrices (`F u v` = quantity of commodity `u` at `v`; the diagonal costs nothing).

Frozen (manager-written).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

/-- Unit demand from `u` to `v` (net inflow +1 at `v`, −1 at `u`). -/
def pairDemand (u v w : Fin n) : ℝ := (if w = v then 1 else 0) - (if w = u then 1 else 0)

/-- Simultaneous routability of a pair matrix with congestion `κ`. -/
def PairRoutable (M : Fin n → Fin n → ℝ) (κ : ℝ) : Prop :=
  ∃ f : Fin n → Fin n → Fin m → ℝ,
    (∀ u v w, G.inflow (f u v) w = M u v * pairDemand u v w) ∧
    ∀ e, ∑ u, ∑ v, |f u v e| ≤ κ * c e

-- Sketch: decompose the flow into paths from sources to sinks plus cycles (the decomposition used
-- in `FlowFacts`); M u v = total weight of u→v paths; each path is its own commodity; cycles are
-- dropped, so per-edge totals do not increase.
/-- **Pair decomposition** of a flow from sources `s` to sinks `t`. -/
theorem pair_decomp_nonneg (_hc : ∀ e, 0 ≤ c e) {s t : Fin n → ℝ} (hs : ∀ v, 0 ≤ s v)
    (ht : ∀ v, 0 ≤ t v) {κ : ℝ} (hκ : 0 ≤ κ) (hf : Routable G c (fun v => t v - s v) κ) :
    ∃ M : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ M u v) ∧ (∀ u, ∑ v, M u v = s u) ∧
      (∀ v, ∑ u, M u v = t v) ∧ PairRoutable G c M κ := by
  obtain ⟨M, f, hM0, hrow, hcol, hin, hedge⟩ :=
    x4a_pair_decomp_aux G c hs ht hκ hf
  exact ⟨M, hM0, hrow, hcol, f, fun u v w => by rw [hin u v w]; rfl, hedge⟩

-- Sketch: Specialize the induced-subgraph lemma to strictly positive capacities.
theorem pair_decomp (hc : ∀ e, 0 < c e) {s t : Fin n → ℝ} (hs : ∀ v, 0 ≤ s v)
    (ht : ∀ v, 0 ≤ t v) {κ : ℝ} (hκ : 0 ≤ κ) (hf : Routable G c (fun v => t v - s v) κ) :
    ∃ M : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ M u v) ∧ (∀ u, ∑ v, M u v = s u) ∧
      (∀ v, ∑ u, M u v = t v) ∧ PairRoutable G c M κ :=
  pair_decomp_nonneg G c (fun e => (hc e).le) hs ht hκ hf

/-- LRW's flow-matrix update with the matching `cM`. -/
noncomputable def fmUpdate (d : Fin n → ℝ) (F : Fin n → Fin n → ℝ) (cM : Fin n → Fin n → ℝ) :
    Fin n → Fin n → ℝ :=
  fun u w => F u w + ∑ v, cM u v / 2 * (F v w / d v - F u w / d u)

-- Sketch: symmetric matching mass moves along matched pairs; the update is an average of rows.
theorem fmUpdate_rowsum (d : Fin n → ℝ) (hd : ∀ v, 0 < d v) (F : Fin n → Fin n → ℝ)
    (hF : ∀ u, ∑ w, F u w = d u) (cM : Fin n → Fin n → ℝ) (u : Fin n) :
    ∑ w, fmUpdate d F cM u w = d u := by
  unfold fmUpdate
  rw [Finset.sum_add_distrib, hF u, Finset.sum_comm]
  have hterm : ∀ v, ∑ w, cM u v / 2 * (F v w / d v - F u w / d u) =
      cM u v / 2 * ((∑ w, F v w) / d v - (∑ w, F u w) / d u) := by
    intro v
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div]
  have hstep : (∑ v, ∑ w, cM u v / 2 * (F v w / d v - F u w / d u)) =
      ∑ v, cM u v / 2 * ((∑ w, F v w) / d v - (∑ w, F u w) / d u) := by
    apply Finset.sum_congr rfl
    intro v _
    exact hterm v
  rw [hstep]
  have hzero : (∑ v, cM u v / 2 * ((∑ w, F v w) / d v - (∑ w, F u w) / d u)) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rw [hF v, hF u]
    have hdv : d v ≠ 0 := ne_of_gt (hd v)
    have hdu : d u ≠ 0 := ne_of_gt (hd u)
    field_simp [hdv, hdu]
    ring
  rw [hzero, add_zero]

-- Sketch: the new commodity-u mass at w is F(u,w) plus transfers of fractions c_M(u,v)/(2 d(v))
-- of commodity v's distribution; route them by concatenating the matching route u ↔ v (scaled,
-- congestion ≤ c₂ in total by the row/column sum bounds) with v's existing routes (scaled by
-- factors whose sums are ≤ 1, congestion ≤ c₁).
/-- **Update keeps routability**: congestion adds. -/
theorem fmUpdate_routable_nonneg (hc : ∀ e, 0 ≤ c e) (d : Fin n → ℝ) (hd : ∀ v, 0 < d v)
    (F : Fin n → Fin n → ℝ) (hF0 : ∀ u w, 0 ≤ F u w) (hF : ∀ u, ∑ w, F u w = d u)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hFr : PairRoutable G c F c₁)
    (cM : Fin n → Fin n → ℝ) (hM0 : ∀ u v, 0 ≤ cM u v) (hMsym : ∀ u v, cM u v = cM v u)
    (hMrow : ∀ u, ∑ v, cM u v ≤ d u) (hMr : PairRoutable G c cM c₂) :
    PairRoutable G c (fmUpdate d F cM) (c₁ + c₂) := by
  rcases hFr with ⟨f, hfdiv, hfedge⟩
  rcases hMr with ⟨g, hgdiv, hgedge⟩
  let alpha : Fin n → ℝ := fun u => 1 - (∑ v, cM u v) / (2 * d u)
  let beta : Fin n → Fin n → ℝ := fun u v => cM u v / (2 * d v)
  let gamma : Fin n → Fin n → Fin n → ℝ := fun u v w => F v w / (2 * d v)
  let fnew : Fin n → Fin n → Fin m → ℝ := fun u w e =>
    alpha u * f u w e +
      ∑ v, (beta u v * f v w e + gamma u v w * g u v e)
  have hbeta0 : ∀ u v, 0 ≤ beta u v := by
    intro u v
    exact div_nonneg (hM0 u v) (by have hv := hd v; linarith)
  have hgamma0 : ∀ u v w, 0 ≤ gamma u v w := by
    intro u v w
    exact div_nonneg (hF0 v w) (by have hv := hd v; linarith)
  have halpha0 : ∀ u, 0 ≤ alpha u := by
    intro u
    have hdu := hd u
    have hsum0 : 0 ≤ ∑ v, cM u v := Finset.sum_nonneg fun v _ => hM0 u v
    have hle := hMrow u
    have hden : 0 < 2 * d u := by positivity
    have hratio : (∑ v, cM u v) / (2 * d u) ≤ 1 / 2 := by
      rw [div_le_iff₀ hden]
      nlinarith
    unfold alpha
    linarith
  have hF'_eq : ∀ u w, fmUpdate d F cM u w =
      alpha u * F u w + ∑ v, beta u v * F v w := by
    intro u w
    have hdu : d u ≠ 0 := ne_of_gt (hd u)
    have hterm : ∀ v, cM u v / 2 * (F v w / d v - F u w / d u) =
        cM u v / (2 * d v) * F v w - cM u v / (2 * d u) * F u w := by
      intro v
      have hdv : d v ≠ 0 := ne_of_gt (hd v)
      field_simp [hdv, hdu]
    have hleft : fmUpdate d F cM u w =
        F u w + ((∑ v, cM u v / (2 * d v) * F v w) -
          (∑ v, cM u v / (2 * d u)) * F u w) := by
      unfold fmUpdate
      rw [Finset.sum_congr rfl (fun v _ => hterm v)]
      rw [Finset.sum_sub_distrib, Finset.sum_mul]
    have hright : alpha u * F u w + ∑ v, beta u v * F v w =
        F u w - (∑ v, cM u v / (2 * d u)) * F u w +
          ∑ v, cM u v / (2 * d v) * F v w := by
      unfold alpha beta
      have hsum_div : (∑ v, cM u v) / (2 * d u) = ∑ v, cM u v / (2 * d u) := by
        rw [Finset.sum_div]
      rw [hsum_div, sub_mul]
      ring
    rw [hleft, hright]
    ring
  have hscale : ∀ (a : ℝ) (h : Fin m → ℝ) (z : Fin n),
      G.inflow (fun e => a * h e) z = a * G.inflow h z := by
    intro a h z
    rw [show (fun e => a * h e) = a • h by funext e; simp [Pi.smul_apply, smul_eq_mul]]
    exact G.inflow_smul a h z
  have hsum_inflow : ∀ (h : Fin n → Fin m → ℝ) (z : Fin n),
      G.inflow (fun e => ∑ i, h i e) z = ∑ i, G.inflow (h i) z := by
    intro h z
    unfold Digraph.inflow
    have hrewrite : (∑ e : Fin m,
        ((if G.head e = z then ∑ i, h i e else 0) -
         (if G.tail e = z then ∑ i, h i e else 0))) =
        ∑ e : Fin m, ∑ i : Fin n,
          ((if G.head e = z then h i e else 0) -
           (if G.tail e = z then h i e else 0)) := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases hh : G.head e = z <;> by_cases ht : G.tail e = z <;>
        simp [hh, ht, Finset.sum_sub_distrib]
    rw [hrewrite, Finset.sum_comm]
  have hpd_add : ∀ (a b cc z : Fin n),
      pairDemand a b z + pairDemand b cc z = pairDemand a cc z := by
    intro a b cc z
    unfold pairDemand
    by_cases hab : z = b <;> by_cases hbc : z = cc <;> by_cases hac : z = a <;>
      simp [hab, hbc, hac] <;> ring
  have hgamma_mul : ∀ u v w, gamma u v w * cM u v = beta u v * F v w := by
    intro u v w
    have hdv : d v ≠ 0 := ne_of_gt (hd v)
    unfold gamma beta
    field_simp [hdv]
  refine ⟨fnew, ?_, ?_⟩
  · intro u w z
    have hnew : G.inflow (fnew u w) z =
        alpha u * (F u w * pairDemand u w z) +
          ∑ v, (beta u v * (F v w * pairDemand v w z) +
            gamma u v w * (cM u v * pairDemand u v z)) := by
      change G.inflow (fun e => alpha u * f u w e +
        ∑ v, (beta u v * f v w e + gamma u v w * g u v e)) z = _
      have hsplit : (fun e => alpha u * f u w e +
          ∑ v, (beta u v * f v w e + gamma u v w * g u v e)) =
          (fun e => alpha u * f u w e) +
          (fun e => ∑ v, (beta u v * f v w e + gamma u v w * g u v e)) := rfl
      rw [hsplit, G.inflow_add, hscale,
        hsum_inflow (fun v : Fin n => fun e =>
          beta u v * f v w e + gamma u v w * g u v e) z]
      congr 1
      · rw [hfdiv]
      · apply Finset.sum_congr rfl
        intro v _
        have hsplit2 : (fun e => beta u v * f v w e + gamma u v w * g u v e) =
            (fun e => beta u v * f v w e) + (fun e => gamma u v w * g u v e) := rfl
        rw [hsplit2, G.inflow_add, hscale, hscale, hfdiv, hgdiv]
    rw [hnew]
    have hterm : ∀ v, beta u v * (F v w * pairDemand v w z) +
        gamma u v w * (cM u v * pairDemand u v z) =
        beta u v * F v w * pairDemand u w z := by
      intro v
      have hpd_sum : pairDemand v w z + pairDemand u v z = pairDemand u w z := by
        rw [add_comm]
        exact hpd_add u v w z
      calc
        beta u v * (F v w * pairDemand v w z) +
            gamma u v w * (cM u v * pairDemand u v z)
            = beta u v * F v w * pairDemand v w z +
                (gamma u v w * cM u v) * pairDemand u v z := by ring
        _ = beta u v * F v w * pairDemand v w z +
                (beta u v * F v w) * pairDemand u v z := by rw [hgamma_mul]
        _ = beta u v * F v w * (pairDemand v w z + pairDemand u v z) := by ring
        _ = beta u v * F v w * pairDemand u w z := by rw [hpd_sum]
    rw [Finset.sum_congr rfl (fun v _ => hterm v)]
    rw [hF'_eq u w, add_mul, Finset.sum_mul]
    congr 1
    ring
  · intro e
    have hbound : ∀ u w, |fnew u w e| ≤
        alpha u * |f u w e| +
          ∑ v, (beta u v * |f v w e| + gamma u v w * |g u v e|) := by
      intro u w
      have h1 : |fnew u w e| ≤
          |alpha u * f u w e| +
            |∑ v, (beta u v * f v w e + gamma u v w * g u v e)| := by
        exact abs_add_le _ _
      have h2 : |∑ v, (beta u v * f v w e + gamma u v w * g u v e)| ≤
          ∑ v, |beta u v * f v w e + gamma u v w * g u v e| :=
        Finset.abs_sum_le_sum_abs _ _
      have h3 : ∀ v, |beta u v * f v w e + gamma u v w * g u v e| ≤
          beta u v * |f v w e| + gamma u v w * |g u v e| := by
        intro v
        calc
          |beta u v * f v w e + gamma u v w * g u v e|
            ≤ |beta u v * f v w e| + |gamma u v w * g u v e| := abs_add_le _ _
          _ = beta u v * |f v w e| + gamma u v w * |g u v e| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hbeta0 u v),
              abs_of_nonneg (hgamma0 u v w)]
      calc
        |fnew u w e| ≤ |alpha u * f u w e| +
            |∑ v, (beta u v * f v w e + gamma u v w * g u v e)| := h1
        _ ≤ alpha u * |f u w e| +
            ∑ v, (beta u v * |f v w e| + gamma u v w * |g u v e|) := by
          have hα : |alpha u * f u w e| = alpha u * |f u w e| := by
            rw [abs_mul, abs_of_nonneg (halpha0 u)]
          rw [hα]
          exact add_le_add (le_refl _) (h2.trans (Finset.sum_le_sum fun v _ => h3 v))
    have hA : (∑ u, ∑ w, (alpha u * |f u w e| +
          ∑ v, beta u v * |f v w e|)) = ∑ u, ∑ w, |f u w e| := by
      have hsum_beta : ∀ u, (∑ v, beta v u) = (∑ w, cM u w) / (2 * d u) := by
        intro u
        unfold beta
        rw [← Finset.sum_div]
        congr 1
        apply Finset.sum_congr rfl
        intro v _
        exact hMsym v u
      have hcoef : ∀ u, alpha u + ∑ v, beta v u = 1 := by
        intro u
        rw [hsum_beta u]
        unfold alpha
        ring
      have hsecond : (∑ u, ∑ w, ∑ v, beta u v * |f v w e|) =
          ∑ v, ∑ w, (∑ u, beta u v) * |f v w e| := by
        calc
          (∑ u, ∑ w, ∑ v, beta u v * |f v w e|)
              = ∑ u, ∑ v, ∑ w, beta u v * |f v w e| := by
                apply Finset.sum_congr rfl
                intro u _
                rw [Finset.sum_comm]
          _ = ∑ v, ∑ u, ∑ w, beta u v * |f v w e| := Finset.sum_comm
          _ = ∑ v, ∑ w, ∑ u, beta u v * |f v w e| := by
                apply Finset.sum_congr rfl
                intro v _
                rw [Finset.sum_comm]
          _ = ∑ v, ∑ w, (∑ u, beta u v) * |f v w e| := by
                apply Finset.sum_congr rfl
                intro v _
                apply Finset.sum_congr rfl
                intro w _
                rw [Finset.sum_mul]
      calc
        (∑ u, ∑ w, (alpha u * |f u w e| + ∑ v, beta u v * |f v w e|))
            = (∑ u, ∑ w, alpha u * |f u w e|) +
              (∑ u, ∑ w, ∑ v, beta u v * |f v w e|) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro u _
                rw [Finset.sum_add_distrib]
        _ = (∑ u, ∑ w, alpha u * |f u w e|) +
              (∑ v, ∑ w, (∑ u, beta u v) * |f v w e|) := by rw [hsecond]
        _ = ∑ u, ∑ w, (alpha u + ∑ v, beta v u) * |f u w e| := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro u _
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro w _
              ring
        _ = ∑ u, ∑ w, |f u w e| := by
              apply Finset.sum_congr rfl
              intro u _
              apply Finset.sum_congr rfl
              intro w _
              rw [hcoef u, one_mul]
    have hB : (∑ u, ∑ w, ∑ v, gamma u v w * |g u v e|) =
        (1 / 2) * ∑ u, ∑ v, |g u v e| := by
      have hsum_gamma : ∀ u v, (∑ w, gamma u v w) = 1 / 2 := by
        intro u v
        unfold gamma
        rw [← Finset.sum_div, hF v]
        have hdv : d v ≠ 0 := ne_of_gt (hd v)
        field_simp [hdv]
      calc
        (∑ u, ∑ w, ∑ v, gamma u v w * |g u v e|)
            = ∑ u, ∑ v, ∑ w, gamma u v w * |g u v e| := by
              apply Finset.sum_congr rfl
              intro u _
              rw [Finset.sum_comm]
        _ = ∑ u, ∑ v, (∑ w, gamma u v w) * |g u v e| := by
              apply Finset.sum_congr rfl
              intro u _
              apply Finset.sum_congr rfl
              intro v _
              rw [Finset.sum_mul]
        _ = ∑ u, ∑ v, (1 / 2) * |g u v e| := by
              apply Finset.sum_congr rfl
              intro u _
              apply Finset.sum_congr rfl
              intro v _
              rw [hsum_gamma u v]
        _ = (1 / 2) * ∑ u, ∑ v, |g u v e| := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro u _
              rw [Finset.mul_sum]
    calc
      ∑ u, ∑ w, |fnew u w e|
          ≤ ∑ u, ∑ w, (alpha u * |f u w e| +
              ∑ v, (beta u v * |f v w e| + gamma u v w * |g u v e|)) := by
            apply Finset.sum_le_sum
            intro u _
            apply Finset.sum_le_sum
            intro w _
            exact hbound u w
      _ = (∑ u, ∑ w, (alpha u * |f u w e| +
              ∑ v, beta u v * |f v w e|)) +
            (∑ u, ∑ w, ∑ v, gamma u v w * |g u v e|) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro u _
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro w _
            rw [Finset.sum_add_distrib]
            ring
      _ = (∑ u, ∑ w, |f u w e|) +
            (1 / 2) * ∑ u, ∑ v, |g u v e| := by rw [hA, hB]
      _ ≤ c₁ * c e + (1 / 2) * (c₂ * c e) := by
            apply add_le_add (hfedge e)
            exact mul_le_mul_of_nonneg_left (hgedge e) (by norm_num)
      _ ≤ (c₁ + c₂) * c e := by
            nlinarith [mul_nonneg hc₂ (hc e)]

-- Sketch: Specialize the induced-subgraph lemma to strictly positive capacities.
theorem fmUpdate_routable (hc : ∀ e, 0 < c e) (d : Fin n → ℝ) (hd : ∀ v, 0 < d v)
    (F : Fin n → Fin n → ℝ) (hF0 : ∀ u w, 0 ≤ F u w) (hF : ∀ u, ∑ w, F u w = d u)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hFr : PairRoutable G c F c₁)
    (cM : Fin n → Fin n → ℝ) (hM0 : ∀ u v, 0 ≤ cM u v) (hMsym : ∀ u v, cM u v = cM v u)
    (hMrow : ∀ u, ∑ v, cM u v ≤ d u) (hMr : PairRoutable G c cM c₂) :
    PairRoutable G c (fmUpdate d F cM) (c₁ + c₂) :=
  fmUpdate_routable_nonneg G c (fun e => (hc e).le) d hd F hF0 hF hc₁ hc₂ hFr
    cM hM0 hMsym hMrow hMr

end BlockFlow.Approx
