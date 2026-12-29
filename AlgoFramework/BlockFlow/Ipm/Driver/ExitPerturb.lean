import BlockFlow.Ipm.Driver.ExitMargin

/-!
# L6: stability of the linear exit certificate

Paper §8 rounds both the flow and prices before evaluating the
final certificate. For linear cost the reduced-gradient change
is just the price-gradient change. Rounding prices near an
anchored price vector changes any edge difference by at most
twice the price tolerance. The certificate gap is the sum of
maxima of two products, so its perturbation is controlled
termwise by the flow/price tolerances and the magnitude bounds.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Certificate Finset

variable {I : BlockInstance}

/-- Express the certificate gap by the edge-wise maximum formula. -/
-- Sketch: Subtract the certificate definition and distribute the negation.
theorem gap_eq_max_sum (gC : (Fin I.J → ℝ) → Fin I.J → ℝ)
    (out : ExitResult I) :
    I.objective out.flow - certificateValue I gC out.flow out.price =
      ∑ e, max (reducedGrad I gC out.price out.flow e * (out.flow e - I.lower e))
        (-(reducedGrad I gC out.price out.flow e * (I.upper e - out.flow e))) := by
  unfold certificateValue
  rw [sub_add_cancel_left, ← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  set a := reducedGrad I gC out.price out.flow e * (out.flow e - I.lower e)
  set b := reducedGrad I gC out.price out.flow e * (I.upper e - out.flow e)
  rcases le_total (-a) b with h | h
  · rw [min_eq_left h, max_eq_left (by linarith : -b ≤ a), neg_neg]
  · rw [min_eq_right h, max_eq_right (by linarith : a ≤ -b)]

/-- Perturbing a gauge-anchored price by at most η changes the
reduced gradient of a constant-gradient cost by at most 2η. -/
-- Sketch: The constant gradient terms cancel. Write the difference
-- of price edge differences as the difference of the two endpoint errors.
theorem reducedGradient_price_perturb
    {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} (w : Fin I.J → ℝ) (hlin : ∀ z, gC z = w)
    (out next : ExitResult I) (root : Fin I.n) {η : ℝ}
    (hp : ∀ v, |next.price v - (out.price v - out.price root)| ≤ η) (e : Fin I.m) :
    |reducedGrad I gC next.price next.flow e - reducedGrad I gC out.price out.flow e| ≤
      2 * η := by
  unfold reducedGrad Digraph.grad
  simp only [hlin]
  have heq : I.coeff e * w (I.group e) -
      (next.price (I.G.head e) - next.price (I.G.tail e)) -
      (I.coeff e * w (I.group e) -
        (out.price (I.G.head e) - out.price (I.G.tail e))) =
      -((next.price (I.G.head e) - (out.price (I.G.head e) - out.price root)) -
        (next.price (I.G.tail e) - (out.price (I.G.tail e) - out.price root))) := by ring
  rw [heq, abs_neg]
  exact (abs_sub _ _).trans (by linarith [hp (I.G.head e), hp (I.G.tail e)])

/-- The error on an edge-wise product when its scalar coefficient and
bounded nonnegative factor are perturbed. -/
-- Sketch: Write g'a'−ga = (g'−g)a' + g(a'−a) and apply the triangle inequality.
theorem product_perturb {g g' a a' C H ηg ηa : ℝ}
    (hlo : 0 ≤ a') (hhi : a' ≤ C) (hH : |g| ≤ H)
    (hg : |g' - g| ≤ ηg) (ha : |a' - a| ≤ ηa) :
    |g' * a' - g * a| ≤ ηg * C + H * ηa := by
  have heq : g' * a' - g * a = (g' - g) * a' + g * (a' - a) := by ring
  rw [heq]
  calc
    _ ≤ |(g' - g) * a'| + |g * (a' - a)| := abs_add_le _ _
    _ = |g' - g| * a' + |g| * |a' - a| := by rw [abs_mul, abs_mul, abs_of_nonneg hlo]
    _ ≤ _ := add_le_add (mul_le_mul hg hhi hlo (by linarith [abs_nonneg (g' - g)]))
      (mul_le_mul hH ha (abs_nonneg _) (by linarith [abs_nonneg g]))

/-- The linear certificate gap changes by at most m times its
per-edge product error under bounded flow and anchored-price perturbations. -/
-- Sketch: In the maximum formula each new shifted flow and slack is
-- bounded by C. Both change by at most ηf; each reduced gradient
-- changes by at most 2ηp. Bound both products of each maximum.
theorem linear_gap_perturb {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    (w : Fin I.J → ℝ) (hlin : ∀ z, gC z = w)
    (out next : ExitResult I) (root : Fin I.n) {C H ηf ηp : ℝ}
    (hcap : ∀ e, I.cap e ≤ C)
    (hgrad : ∀ e, |reducedGrad I gC out.price out.flow e| ≤ H)
    (hnext : InBounds I next.flow)
    (hf : ∀ e, |next.flow e - out.flow e| ≤ ηf)
    (hp : ∀ v, |next.price v - (out.price v - out.price root)| ≤ ηp) :
    I.objective next.flow - certificateValue I gC next.flow next.price ≤
      I.objective out.flow - certificateValue I gC out.flow out.price +
        (I.m : ℝ) * (2 * ηp * C + H * ηf) := by
  rw [gap_eq_max_sum, gap_eq_max_sum]
  rw [← show ∑ _e : Fin I.m, (2 * ηp * C + H * ηf) =
      (I.m : ℝ) * (2 * ηp * C + H * ηf) by simp; ring, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  let g := reducedGrad I gC out.price out.flow e
  let g' := reducedGrad I gC next.price next.flow e
  let a := out.flow e - I.lower e
  let a' := next.flow e - I.lower e
  let b := I.upper e - out.flow e
  let b' := I.upper e - next.flow e
  let η := 2 * ηp * C + H * ηf
  have hg : |g' - g| ≤ 2 * ηp := reducedGradient_price_perturb w hlin out next root hp e
  have ha : |a' - a| ≤ ηf := by
    unfold a' a
    rw [show next.flow e - I.lower e - (out.flow e - I.lower e) =
      next.flow e - out.flow e by ring]
    exact hf e
  have hb : |b' - b| ≤ ηf := by
    unfold b' b
    rw [show I.upper e - next.flow e - (I.upper e - out.flow e) =
      out.flow e - next.flow e by ring, abs_sub_comm]
    exact hf e
  have hnext' := hnext e
  have hc := hcap e
  unfold BlockInstance.cap at hc
  have haprod : |g' * a' - g * a| ≤ η := product_perturb
    (show 0 ≤ a' by unfold a'; linarith [hnext'.1])
    (show a' ≤ C by unfold a'; linarith [hnext'.2]) (hgrad e) hg ha
  have hbprod : |g' * b' - g * b| ≤ η := product_perturb
    (show 0 ≤ b' by unfold b'; linarith [hnext'.2])
    (show b' ≤ C by unfold b'; linarith [hnext'.1]) (hgrad e) hg hb
  change max (g' * a') (-(g' * b')) ≤ max (g * a) (-(g * b)) + η
  apply max_le
  · linarith only [(abs_le.mp haprod).2, le_max_left (g * a) (-(g * b))]
  · linarith only [(abs_le.mp hbprod).1, le_max_right (g * a) (-(g * b))]

end BlockFlow.Ipm.Driver
