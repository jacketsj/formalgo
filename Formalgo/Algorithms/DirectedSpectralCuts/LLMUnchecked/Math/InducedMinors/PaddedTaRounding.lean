import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.ArbitraryH
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MetricRounding
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MixedSphereGraphs
import BlockFlow.Word.Applications.Direct.DualExports

set_option linter.all false

/-!
# Single-Scale Conroy–Filtser Padded Decompositions & `T_a(ξ)` Min-Cost Flow Rounding

Self-contained, zero-axiom formalization connecting sparse covers, padded / weak-diameter
separating decompositions, the random-sign `T_a(ξ)` linear potential functional, signed
minimum-cost flow duality (`tMinCostDual`), and balanced vertex separators:

1. **Single-Scale Conroy–Filtser Theorem 4 (`sparseCover_to_paddedDecomp`,
   `sparseCover_to_separatingDecomp`)**:
   Using a finite discrete truncated geometric offset distribution (zero MeasureTheory
   overhead), any `(σ, τ)`-sparse cover of `(Fin n, vertexDist Γ ℓ)` at scale `Δ > 0`
   (`1 ≤ σ`, `1 ≤ τ`) yields a finite probability distribution over weak-diameter-`≤ Δ`
   partitions that is simultaneously:
   - an `(α, 1 / 2, Δ)`-padded decomposition with `α = 28 * σ * Real.log (4 * τ)`, and
   - a weak-diameter `α`-separating decomposition (`HasWeakDiamSeparatingDecomp`).
2. **Weak-Diameter `β`-Separating Decomposition ⇒ `T_a(ξ)` Rounding
   (`separatingDecomp_to_Ta_lower_bound`, `Ta_rounding_of_separatingDecomp`)**:
   For any `κ`-balanced embedding `f` (`1 ≤ κ`) with `‖f u - f v‖₂ ≤ (ℓ u + ℓ v) / 2` and
   `a := 1 / (20 * β)` at scale `Δ = 1 / 10`, the random-sign potential functional `T_a(ξ)`
   satisfies `𝔼_ξ[T_a(ξ)] ≥ 1 / (4 * √κ)` (hence `≥ 1 / (4 * √(κ * log(20 * κ)))`),
   and threshold-sweeping yields a `(1 - 1 / (1024 * κ))`-component separator of size
   `≤ 320 * β * √κ * ∑ v, ℓ v` (hence `≤ 320 * β * √(κ * log(20 * κ)) * ∑ v, ℓ v`).
3. **Min-Cost Flow Duality Bridge (`minCostDual_nonnegCost_eq`,
   `minCostInput_acceptsDual_to_Ta_approx`, `tMinCostDual_Ta_potential_nearLinear`)**:
   Exact reduction of `T_a(g)` to a nonnegative-cost `MinCostInput` instance on `Fin (n + 1)`
   with ground vertex `Fin.last n`, solvable in genuine `Õ(n + m)` Word-RAM time by
   `tMinCostDual`.
4. **Generic Geometric & Region-Intersection Corollaries (`sparseCover_Ta_rounding`,
   `mixedBallSphere_2D_Ta_rounding`, `regionIntersection_Ta_rounding`)**:
   Immediate corollaries for sparse-coverable classes including 2D disk / mixed disk–circle
   graphs and region-intersection graphs.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Section 1: Sparse Covers, Padded & Separating Decompositions (Conroy–Filtser Thm 4) -/

section ConroyFiltser

/-- A `(σ, τ)`-sparse cover of `(Fin n, vertexDist Γ ℓ)` at scale `Δ > 0`:
`m` clusters `C : Fin m → Finset (Fin n)` of weak diameter `≤ Δ` such that every vertex
has its closed `(Δ / σ)`-ball contained in some cluster and belongs to at most `τ` clusters. -/
def HasSparseCover {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (Δ σ : ℝ) (τ : ℕ) : Prop :=
  ∃ (m : ℕ) (C : Fin m → Finset (Fin n)),
    (∀ i : Fin m, ∀ u ∈ C i, ∀ v ∈ C i, Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ Δ) ∧
    (∀ v : Fin n, ∃ i : Fin m, ∀ u : Fin n,
      Γ.Reachable v u → vertexDist Γ ℓ v u ≤ Δ / σ → u ∈ C i) ∧
    (∀ v : Fin n, (Finset.univ.filter (fun i : Fin m => v ∈ C i)).card ≤ τ)

open Classical in
/-- A finite `(α, δ, Δ)`-padded decomposition distribution of `(Fin n, vertexDist Γ ℓ)`:
a finite probability distribution `(M, p, P)` over weak-diameter-`≤ Δ` partitions `P` of `Fin n`
such that every `(Δ / α)`-ball is contained in a single cluster with probability `≥ δ`, and
every `(γ * Δ)`-ball (`0 ≤ γ ≤ 1 / (2 * α)`) is contained with probability `≥ exp (-α * γ)`. -/
def HasPaddedDecompDist {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (Δ α δ : ℝ) : Prop :=
  ∃ (M K : ℕ) (p : Fin M → ℝ) (P : Fin M → Fin n → Fin K),
    (∀ ω : Fin M, 0 ≤ p ω) ∧
    (∑ ω : Fin M, p ω = 1) ∧
    (∀ ω : Fin M, ∀ u v : Fin n, P ω u = P ω v →
      Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ Δ) ∧
    (∀ z : Fin n,
      δ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin M =>
        ∀ u : Fin n, Γ.Reachable z u → vertexDist Γ ℓ z u ≤ Δ / α → P ω u = P ω z), p ω) ∧
    (∀ z : Fin n, ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 / (2 * α) →
      Real.exp (-α * γ) ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin M =>
        ∀ u : Fin n, Γ.Reachable z u → vertexDist Γ ℓ z u ≤ γ * Δ → P ω u = P ω z), p ω)

open Classical in
/-- A finite weak-diameter `β`-separating decomposition of `(Fin n, vertexDist Γ ℓ)` at scale `Δ`:
a finite probability distribution `(M, p, P)` over partitions `P` of weak diameter `≤ Δ` such
that `Pr[P(u) ≠ P(v)] ≤ (β / Δ) * vertexDist Γ ℓ u v` for all reachable pairs `(u, v)`. -/
def HasWeakDiamSeparatingDecomp {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (Δ β : ℝ) : Prop :=
  ∃ (M K : ℕ) (p : Fin M → ℝ) (P : Fin M → Fin n → Fin K),
    (∀ ω : Fin M, 0 ≤ p ω) ∧
    (∑ ω : Fin M, p ω = 1) ∧
    (∀ ω : Fin M, ∀ u v : Fin n, P ω u = P ω v →
      Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ Δ) ∧
    (∀ u v : Fin n, Γ.Reachable u v →
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin M => P ω u ≠ P ω v), p ω) ≤
        (β / Δ) * vertexDist Γ ℓ u v)

open Classical in
/-- Edge-wise separation consequence of `HasWeakDiamSeparatingDecomp`:
for every edge `Γ.Adj u v`, `Pr[P(u) ≠ P(v)] ≤ (β / Δ) * ((ℓ u + ℓ v) / 2)`. -/
theorem HasWeakDiamSeparatingDecomp.edge_sep {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {Δ β : ℝ} (hΔ : 0 < Δ) (hβ : 0 ≤ β)
    {M K : ℕ} {p : Fin M → ℝ} {P : Fin M → Fin n → Fin K}
    (hsep : ∀ u v : Fin n, Γ.Reachable u v →
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin M => P ω u ≠ P ω v), p ω) ≤
        (β / Δ) * vertexDist Γ ℓ u v)
    {u v : Fin n} (huv : Γ.Adj u v) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin M => P ω u ≠ P ω v), p ω) ≤
      (β / Δ) * ((ℓ u + ℓ v) / 2) :=
  (hsep u v huv.reachable).trans
    (mul_le_mul_of_nonneg_left (vertexDist_le_adj Γ hℓ huv) (div_nonneg hβ (le_of_lt hΔ)))

/-- Discrete truncated geometric sum identity: for `r ∈ (0, 1)` and `a ≤ b ≤ N`,
`∑_{k ∈ [a, b)} r^k * (1 - r) / (1 - r^N) = (r^a - r^b) / (1 - r^N)`. -/
private theorem discrete_geom_interval_sum {N : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin N => a ≤ k.val ∧ k.val < b),
      r ^ k.val * (1 - r) / (1 - r ^ N)) = (r ^ a - r ^ b) / (1 - r ^ N) := by
  by_cases hN : N = 0
  · subst hN
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0; simp
  have hden : 1 - r ^ N ≠ 0 := by
    have : r ^ N < 1 := pow_lt_one₀ (le_of_lt hr0) hr1 hN
    linarith
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hemp : Finset.univ.filter (fun k : Fin N => b + 1 ≤ k.val ∧ k.val < b + 1) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hemp, Finset.sum_empty, sub_self, zero_div]
    · have hb_lt : b < N := by omega
      let kb : Fin N := ⟨b, hb_lt⟩
      have hsplit : Finset.univ.filter (fun k : Fin N => a ≤ k.val ∧ k.val < b + 1) =
          insert kb (Finset.univ.filter (fun k : Fin N => a ≤ k.val ∧ k.val < b)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, kb]
        omega
      have hnot : kb ∉ Finset.univ.filter (fun k : Fin N => a ≤ k.val ∧ k.val < b) := by
        simp [kb]
      rw [hsplit, Finset.sum_insert hnot, ih (by omega) (by omega)]
      dsimp only [kb]
      rw [pow_succ]
      field_simp [hden]
      ring

/-- Key discrete truncated geometric window inequality:
for `r ∈ (0, 1)`, `0 < N`, and any `a w : ℕ`,
`Pr[a ≤ k < a + w] ≤ ((1 - r^w) / r) * (Pr[a + 1 ≤ k] + r^N / (1 - r^N))`. -/
private theorem discrete_geom_window_le {N : ℕ} (hN : 0 < N) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (a w : ℕ) :
    let q : Fin N → ℝ := fun k => r ^ k.val * (1 - r) / (1 - r ^ N)
    (∑ k ∈ Finset.univ.filter (fun k : Fin N => a ≤ k.val ∧ k.val < a + w), q k) ≤
      ((1 - r ^ w) / r) *
        ((∑ k ∈ Finset.univ.filter (fun k : Fin N => a + 1 ≤ k.val), q k) +
          r ^ N / (1 - r ^ N)) := by
  intro q
  have hrN_lt1 : r ^ N < 1 := pow_lt_one₀ (le_of_lt hr0) hr1 (by omega)
  have hden_pos : 0 < 1 - r ^ N := by linarith
  have hq_nn : ∀ k : Fin N, 0 ≤ q k := fun k =>
    div_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr0) _) (by linarith)) (le_of_lt hden_pos)
  have hrw_le1 : r ^ w ≤ 1 := pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1)
  by_cases haN : N ≤ a
  · have hemp : Finset.univ.filter (fun k : Fin N => a ≤ k.val ∧ k.val < a + w) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hr0))
      (add_nonneg (Finset.sum_nonneg fun k _ => hq_nn k)
        (div_nonneg (pow_nonneg (le_of_lt hr0) _) (le_of_lt hden_pos)))
  · push Not at haN
    let b : ℕ := min N (a + w)
    have hfilt1 : Finset.univ.filter (fun k : Fin N => a ≤ k.val ∧ k.val < a + w) =
        Finset.univ.filter (fun k : Fin N => a ≤ k.val ∧ k.val < b) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, b]; omega
    have hfilt2 : Finset.univ.filter (fun k : Fin N => a + 1 ≤ k.val) =
        Finset.univ.filter (fun k : Fin N => a + 1 ≤ k.val ∧ k.val < N) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt1, discrete_geom_interval_sum hr0 hr1 (le_min (le_of_lt haN) (Nat.le_add_right a w))
      (min_le_left N _), hfilt2, discrete_geom_interval_sum hr0 hr1 (by omega) le_rfl]
    have hpow_le : r ^ (a + w) ≤ r ^ b :=
      pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) (min_le_right N (a + w))
    have hnum_le : r ^ a - r ^ b ≤ r ^ a * (1 - r ^ w) := by
      rw [pow_add] at hpow_le; linarith
    have hdiv_le : (r ^ a - r ^ b) / (1 - r ^ N) ≤ r ^ a * (1 - r ^ w) / (1 - r ^ N) :=
      div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
    have hrhs_eq : ((1 - r ^ w) / r) * ((r ^ (a + 1) - r ^ N) / (1 - r ^ N) +
        r ^ N / (1 - r ^ N)) = r ^ a * (1 - r ^ w) / (1 - r ^ N) := by
      rw [pow_succ]; field_simp [ne_of_gt hr0, ne_of_gt hden_pos]; ring
    linarith

/-- Elementary inequality: `Real.exp (-2 * x) ≤ 1 - x` for `0 ≤ x ≤ 1 / 2`. -/
private theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h2 : (1 - x) * (1 + 2 * x) ≥ 1 := by nlinarith
  have hexp_pos : 0 < Real.exp (2 * x) := Real.exp_pos _
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_eq_one_div,
    div_le_iff₀ hexp_pos]
  nlinarith

/-- Helper: `τ / (Real.exp (2 + 2 * Real.log τ) - 1) ≤ 1 / 6` for `1 ≤ τ`. -/
private theorem tau_div_exp_lam_sub_one_le {τ : ℕ} (hτ : 1 ≤ τ) :
    (τ : ℝ) / (Real.exp (2 + 2 * Real.log (τ : ℝ)) - 1) ≤ 1 / 6 := by
  have hτ_ge1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by linarith
  have hexp_eq : Real.exp (2 + 2 * Real.log (τ : ℝ)) = Real.exp 2 * (τ : ℝ) ^ 2 := by
    rw [Real.exp_add, show 2 * Real.log (τ : ℝ) = ((2 : ℕ) : ℝ) * Real.log (τ : ℝ) by norm_num,
      ← Real.log_pow, Real.exp_log (by positivity)]
  have hexp1_ge : (2.7 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hexp2_ge : (7 : ℝ) ≤ Real.exp 2 := by
    have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hden_ge : 6 * (τ : ℝ) ≤ Real.exp (2 + 2 * Real.log (τ : ℝ)) - 1 := by
    rw [hexp_eq]
    have hsq : (τ : ℝ) ≤ (τ : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hden_pos : 0 < Real.exp (2 + 2 * Real.log (τ : ℝ)) - 1 := by linarith
  rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 6)]
  linarith

/-- Helper: splitting a sum over `Fin m → Fin N` into coordinate `j` and the remaining
coordinates `Fin m \ {j}` for a product weight `∏ i, q (ω i)`. -/
private theorem sum_pi_extract_coord {m N : ℕ} (q : Fin N → ℝ) (j : Fin m)
    (φ : (Fin m → Fin N) → ℝ) :
    (∑ ω : Fin m → Fin N, (∏ i : Fin m, q (ω i)) * φ ω) =
      ∑ ω' : {i : Fin m // i ≠ j} → Fin N,
        (∏ i : {i : Fin m // i ≠ j}, q (ω' i)) *
          ∑ k : Fin N, q k * φ (fun i => if h : i = j then k else ω' ⟨i, h⟩) := by
  let e : (Fin m → Fin N) ≃ ({i : Fin m // i ≠ j} → Fin N) × Fin N :=
    { toFun := fun ω => (fun i => ω i.1, ω j)
      invFun := fun p i => if h : i = j then p.2 else p.1 ⟨i, h⟩
      left_inv := fun ω => by funext i; by_cases h : i = j <;> simp [h]
      right_inv := fun ⟨ω', k⟩ =>
        Prod.ext (funext fun i => by simp [i.2]) (by simp) }
  rw [Fintype.sum_equiv e _ (fun p =>
    (∏ i : {i : Fin m // i ≠ j}, q (p.1 i)) *
      (q p.2 * φ (fun i => if h : i = j then p.2 else p.1 ⟨i, h⟩)))]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro ω' _
    rw [Finset.mul_sum]
  · intro ω
    have hfun : (fun i => if h : i = j then ω j else ω i) = ω := by
      funext i; by_cases h : i = j <;> simp [h]
    have hprod : (∏ i : Fin m, q (ω i)) =
        (∏ i : {i : Fin m // i ≠ j}, q (ω i.1)) * q (ω j) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => q (ω i)) (Finset.mem_univ j), mul_comm]
      congr 1
      rw [← Finset.prod_coe_sort (Finset.univ.erase j)]
      refine Fintype.prod_equiv
        ({ toFun := fun i => ⟨i.1, (Finset.mem_erase.mp i.2).1⟩
           invFun := fun i => ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl } :
          {i : Fin m // i ∈ Finset.univ.erase j} ≃ {i : Fin m // i ≠ j}) _ _ (fun _ => rfl)
    simp only [e, Equiv.coe_fn_mk, hfun]
    rw [hprod]; ring

set_option maxHeartbeats 600000 in
-- Discrete truncated-geometric Conroy–Filtser proof has many local hypotheses in scope.
/-- **Single-Scale Conroy–Filtser Theorem 4 (Combined Padded & Separating Form)**:
any `(σ, τ)`-sparse cover of `(Fin n, vertexDist Γ ℓ)` on a connected graph `Γ` at scale
`Δ > 0` (`1 ≤ σ`, `1 ≤ τ`) yields a finite probability distribution over weak-diameter-`≤ Δ`
partitions that is simultaneously an `(α, 1 / 2, Δ)`-padded decomposition and a weak-diameter
`α`-separating decomposition with `α = 28 * σ * Real.log (4 * τ)`. -/
theorem sparseCover_to_padded_and_separating {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    {Δ σ : ℝ} (hΔ : 0 < Δ) (hσ : 1 ≤ σ) {τ : ℕ} (hτ : 1 ≤ τ)
    (hcover : HasSparseCover Γ ℓ Δ σ τ) :
    let α : ℝ := 28 * σ * Real.log (4 * (τ : ℝ))
    HasPaddedDecompDist Γ ℓ Δ α (1 / 2) ∧ HasWeakDiamSeparatingDecomp Γ ℓ Δ α := by
  classical
  intro α
  have hτ_ge1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hlog4τ_ge : (1 : ℝ) < Real.log (4 * (τ : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 4 * (τ : ℝ) := by linarith
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4
    linarith [Real.log_two_gt_d9]
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  obtain ⟨m, C, hC_diam, hC_pad, hC_sparse⟩ := hcover
  -- Trivial case: some cluster covers all of `Fin n`, so the 1-cluster partition works!
  by_cases huniv : ∃ i : Fin m, C i = Finset.univ
  · obtain ⟨i₀, hi₀⟩ := huniv
    have hall_diam : ∀ u v : Fin n, Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ Δ := fun u v =>
      hC_diam i₀ u (by rw [hi₀]; exact Finset.mem_univ u) v (by rw [hi₀]; exact Finset.mem_univ v)
    refine ⟨⟨1, 1, fun _ => 1, fun _ _ => 0, fun _ => by norm_num, by simp,
        fun _ u v _ => hall_diam u v, ?_, ?_⟩,
      ⟨1, 1, fun _ => 1, fun _ _ => 0, fun _ => by norm_num, by simp,
        fun _ u v _ => hall_diam u v, ?_⟩⟩
    · intro z
      have hf : Finset.univ.filter (fun _ : Fin 1 =>
          ∀ u : Fin n, Γ.Reachable z u → vertexDist Γ ℓ z u ≤ Δ / α → (0 : Fin 1) = 0) =
          Finset.univ := Finset.filter_true_of_mem (fun _ _ _ _ _ => rfl)
      rw [hf]; norm_num
    · intro z γ hγ0 _
      have hf : Finset.univ.filter (fun _ : Fin 1 =>
          ∀ u : Fin n, Γ.Reachable z u → vertexDist Γ ℓ z u ≤ γ * Δ → (0 : Fin 1) = 0) =
          Finset.univ := Finset.filter_true_of_mem (fun _ _ _ _ _ => rfl)
      rw [hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [one_smul, Real.exp_le_one_iff]
      nlinarith
    · intro u v _
      have hemp : Finset.univ.filter (fun _ : Fin 1 => (0 : Fin 1) ≠ 0) = ∅ := by ext; simp
      rw [hemp, Finset.sum_empty]
      exact mul_nonneg (div_nonneg (le_of_lt hα_pos) (le_of_lt hΔ)) (vertexDist_nonneg Γ hℓ u v)
  · -- Main case: every cluster has a nonempty complement `(C i)ᶜ`.
    push Not at huniv
    have hcompl_ne : ∀ i : Fin m, (C i)ᶜ.Nonempty := fun i => by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hemp
      exact huniv i hemp
    -- Distance from vertex `v` to `(C i)ᶜ`.
    let dC : Fin m → Fin n → ℝ := fun i v => vertexDistSet Γ ℓ v (C i)ᶜ
    have hdC_nn : ∀ i v, 0 ≤ dC i v := fun i v => vertexDistSet_nonneg Γ hℓ v (C i)ᶜ
    have hdC_lip : ∀ i u v, |dC i u - dC i v| ≤ vertexDist Γ ℓ u v := fun i u v =>
      (isEdgeVertexLip_iff_dist Γ hℓ _).mp (vertexDistSet_isEdgeVertexLip hconn hℓ (C i)ᶜ)
        u v (hconn u v)
    have hdC_out : ∀ i v, v ∉ C i → dC i v = 0 := fun i v hv =>
      vertexDistSet_eq_zero_of_mem Γ hℓ (Finset.mem_compl.mpr hv)
    have hdC_in : ∀ i v, 0 < dC i v → v ∈ C i := fun i v hpos => by
      by_contra hnot; linarith [hdC_out i v hnot]
    have hdC_pad : ∀ v : Fin n, ∃ i : Fin m, v ∈ C i ∧ Δ / σ ≤ dC i v := by
      intro v
      obtain ⟨i, hi⟩ := hC_pad v
      refine ⟨i, hi v (SimpleGraph.Reachable.refl v)
        (by rw [vertexDist_self Γ hℓ v]; positivity), ?_⟩
      dsimp only [dC, vertexDistSet]
      rw [dif_pos (hcompl_ne i)]
      apply Finset.le_inf' (hcompl_ne i); intro w hw
      by_contra hlt; push Not at hlt
      exact (Finset.mem_compl.mp hw) (hi w (hconn v w) (le_of_lt hlt))
    -- Minimum positive distance `d_min > 0` across all pairs in `Fin n`.
    let Dpos : Finset ℝ :=
      (Finset.univ.image (fun p : Fin n × Fin n => vertexDist Γ ℓ p.1 p.2)).filter (0 < ·)
    let d_min : ℝ := if h : Dpos.Nonempty then Dpos.min' h else Δ
    have hd_min_pos : 0 < d_min := by
      dsimp only [d_min]; split_ifs with h
      · exact (Finset.mem_filter.mp (Finset.min'_mem Dpos h)).2
      · exact hΔ
    have hd_min_le : ∀ u v : Fin n, 0 < vertexDist Γ ℓ u v → d_min ≤ vertexDist Γ ℓ u v := by
      intro u v hpos
      have hmem : vertexDist Γ ℓ u v ∈ Dpos :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩, hpos⟩
      dsimp only [d_min]; rw [dif_pos ⟨_, hmem⟩]
      exact Finset.min'_le Dpos _ hmem
    -- Discrete truncated geometric parameters: `lam = 2 + 2 ln τ`, fine grid `N`.
    let lam : ℝ := 2 + 2 * Real.log (τ : ℝ)
    have hlam_ge2 : (2 : ℝ) ≤ lam := by
      dsimp only [lam]; linarith [Real.log_nonneg hτ_ge1]
    have hlam_pos : 0 < lam := by linarith
    let N : ℕ := max 1 (max (Nat.ceil (10 * lam)) (Nat.ceil (10 * Δ / (4 * σ * d_min))))
    have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have h10lam_le_N : 10 * lam ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _))
    have hstep_le : 1 / (N : ℝ) ≤ (4 * σ * d_min) / (10 * Δ) := by
      have h1 : 10 * Δ / (4 * σ * d_min) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
      rw [div_le_div_iff₀ hN_posR (by positivity : (0 : ℝ) < 10 * Δ)]
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * σ * d_min)).mp h1
      linarith
    let r : ℝ := Real.exp (-lam / (N : ℝ))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 :=
      Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr (by positivity))
    have hr_ge : (9 / 10 : ℝ) ≤ r := by
      have h1 := Real.add_one_le_exp (-lam / (N : ℝ))
      rw [neg_div] at h1
      have h2 : lam / (N : ℝ) ≤ 1 / 10 := by
        rw [div_le_div_iff₀ hN_posR (by norm_num : (0 : ℝ) < 10)]; linarith
      dsimp only [r]; rw [neg_div]; linarith
    have hrN_eq : r ^ N = Real.exp (-lam) := by
      dsimp only [r]; rw [← Real.exp_nat_mul]
      congr 1; field_simp [ne_of_gt hN_posR]
    have hden_pos : 0 < 1 - r ^ N := by
      have := pow_lt_one₀ (le_of_lt hr_pos) hr_lt1 (by omega : N ≠ 0); linarith
    let q : Fin N → ℝ := fun k => r ^ k.val * (1 - r) / (1 - r ^ N)
    have hq_nn : ∀ k : Fin N, 0 ≤ q k := fun k =>
      div_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr_pos) _) (by linarith)) (le_of_lt hden_pos)
    have hq_sum : ∑ k : Fin N, q k = 1 := by
      have hfilt : (Finset.univ : Finset (Fin N)) =
          Finset.univ.filter (fun k : Fin N => 0 ≤ k.val ∧ k.val < N) := by
        ext k; simp
      rw [hfilt, discrete_geom_interval_sum hr_pos hr_lt1 (Nat.zero_le N) le_rfl, pow_zero,
        div_self (ne_of_gt hden_pos)]
    -- Score and deterministic argmax partition on `Ω := Fin m → Fin N`.
    let score : (Fin m → Fin N) → Fin m → Fin n → ℝ := fun ω i v =>
      dC i v + ((ω i).val : ℝ) / (N : ℝ) * (Δ / (2 * σ))
    have hscore_lip : ∀ ω i u v, |score ω i u - score ω i v| ≤ vertexDist Γ ℓ u v := by
      intro ω i u v
      have hsub : score ω i u - score ω i v = dC i u - dC i v := by dsimp only [score]; ring
      rw [hsub]; exact hdC_lip i u v
    have hscore_off_lt : ∀ ω i v, score ω i v < dC i v + Δ / (2 * σ) := by
      intro ω i v
      have hk_lt : ((ω i).val : ℝ) / (N : ℝ) < 1 := by
        rw [div_lt_one hN_posR]; exact_mod_cast (ω i).isLt
      have hmul : ((ω i).val : ℝ) / (N : ℝ) * (Δ / (2 * σ)) < 1 * (Δ / (2 * σ)) :=
        mul_lt_mul_of_pos_right hk_lt (by positivity)
      dsimp only [score]; linarith
    have hscore_off_ge : ∀ ω i v, dC i v ≤ score ω i v := by
      intro ω i v
      dsimp only [score]
      have : (0 : ℝ) ≤ ((ω i).val : ℝ) / (N : ℝ) * (Δ / (2 * σ)) := by positivity
      linarith
    -- Define `part ω v : Fin m` = smallest `i` maximizing `score ω i v` over `{i | v ∈ C i}`.
    have hcover_ne : ∀ v : Fin n, (Finset.univ.filter (fun i : Fin m => v ∈ C i)).Nonempty := by
      intro v; obtain ⟨i, hi, _⟩ := hdC_pad v
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let part : (Fin m → Fin N) → Fin n → Fin m := fun ω v =>
      let S := Finset.univ.filter (fun i : Fin m => v ∈ C i)
      let maxVal := (S.image (fun i => score ω i v)).max' ((hcover_ne v).image _)
      let T := S.filter (fun i => score ω i v = maxVal)
      have hT_ne : T.Nonempty := by
        obtain ⟨i, hiS, hiEq⟩ := Finset.mem_image.mp
          (Finset.max'_mem (S.image (fun i => score ω i v)) ((hcover_ne v).image _))
        exact ⟨i, Finset.mem_filter.mpr ⟨hiS, hiEq⟩⟩
      T.min' hT_ne
    have hpart_mem : ∀ ω v, v ∈ C (part ω v) := by
      intro ω v
      let S := Finset.univ.filter (fun i : Fin m => v ∈ C i)
      let maxVal := (S.image (fun i => score ω i v)).max' ((hcover_ne v).image _)
      let T := S.filter (fun i => score ω i v = maxVal)
      have hT_ne : T.Nonempty := by
        obtain ⟨i, hiS, hiEq⟩ := Finset.mem_image.mp
          (Finset.max'_mem (S.image (fun i => score ω i v)) ((hcover_ne v).image _))
        exact ⟨i, Finset.mem_filter.mpr ⟨hiS, hiEq⟩⟩
      have hmem : T.min' hT_ne ∈ T := Finset.min'_mem T hT_ne
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
    have hpart_max : ∀ ω v i, v ∈ C i → score ω i v ≤ score ω (part ω v) v := by
      intro ω v i hi
      let S := Finset.univ.filter (fun i : Fin m => v ∈ C i)
      let maxVal := (S.image (fun i => score ω i v)).max' ((hcover_ne v).image _)
      let T := S.filter (fun i => score ω i v = maxVal)
      have hT_ne : T.Nonempty := by
        obtain ⟨j, hjS, hjEq⟩ := Finset.mem_image.mp
          (Finset.max'_mem (S.image (fun i => score ω i v)) ((hcover_ne v).image _))
        exact ⟨j, Finset.mem_filter.mpr ⟨hjS, hjEq⟩⟩
      have h1 : score ω (part ω v) v = maxVal :=
        (Finset.mem_filter.mp (Finset.min'_mem T hT_ne)).2
      rw [h1]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun j => score ω j v)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
    have hpart_strict_unique : ∀ ω v j, v ∈ C j →
        (∀ i : Fin m, i ≠ j → v ∈ C i → score ω i v < score ω j v) → part ω v = j := by
      intro ω v j hj hstrict
      by_contra hne
      have hle := hpart_max ω v j hj
      have hlt := hstrict (part ω v) hne (hpart_mem ω v)
      linarith
    have hpart_ge_pad : ∀ ω v, Δ / σ ≤ score ω (part ω v) v := by
      intro ω v
      obtain ⟨i₀, hi₀, hd₀⟩ := hdC_pad v
      exact (hd₀.trans (hscore_off_ge ω i₀ v)).trans (hpart_max ω v i₀ hi₀)
    -- Zero-distance pairs always land in the same cluster!
    have hpart_zero_dist : ∀ ω u v, vertexDist Γ ℓ u v = 0 → part ω u = part ω v := by
      intro ω u v hd0
      have hd_eq : ∀ i, dC i u = dC i v := fun i => by
        have h1 := hdC_lip i u v; rw [hd0] at h1; linarith [abs_nonpos_iff.mp h1]
      have hsc_eq : ∀ i, score ω i u = score ω i v := fun i => by
        dsimp only [score]; rw [hd_eq i]
      have hwin_pos : ∀ w, 0 < dC (part ω w) w := fun w => by
        have h1 := hpart_ge_pad ω w
        have h2 := hscore_off_lt ω (part ω w) w
        have h3 : (0 : ℝ) < Δ / (2 * σ) := by positivity
        linarith [show Δ / σ = 2 * (Δ / (2 * σ)) by ring]
      have hpu_in_v : v ∈ C (part ω u) := hdC_in _ v (by rw [← hd_eq]; exact hwin_pos u)
      have hpv_in_u : u ∈ C (part ω v) := hdC_in _ u (by rw [hd_eq]; exact hwin_pos v)
      have hmax_eq : score ω (part ω u) u = score ω (part ω v) u :=
        le_antisymm
          (by rw [hsc_eq (part ω u), hsc_eq (part ω v)]; exact hpart_max ω v (part ω u) hpu_in_v)
          (hpart_max ω u (part ω v) hpv_in_u)
      have hle1 : part ω u ≤ part ω v := by
        let S := Finset.univ.filter (fun i : Fin m => u ∈ C i)
        let maxVal := (S.image (fun i => score ω i u)).max' ((hcover_ne u).image _)
        let T := S.filter (fun i => score ω i u = maxVal)
        have hT_ne : T.Nonempty := by
          obtain ⟨j, hjS, hjEq⟩ := Finset.mem_image.mp
            (Finset.max'_mem (S.image (fun i => score ω i u)) ((hcover_ne u).image _))
          exact ⟨j, Finset.mem_filter.mpr ⟨hjS, hjEq⟩⟩
        have hpu_eq : score ω (part ω u) u = maxVal :=
          (Finset.mem_filter.mp (Finset.min'_mem T hT_ne)).2
        exact Finset.min'_le T (part ω v)
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpv_in_u⟩,
            by rw [← hmax_eq, hpu_eq]⟩)
      have hle2 : part ω v ≤ part ω u := by
        let S := Finset.univ.filter (fun i : Fin m => v ∈ C i)
        let maxVal := (S.image (fun i => score ω i v)).max' ((hcover_ne v).image _)
        let T := S.filter (fun i => score ω i v = maxVal)
        have hT_ne : T.Nonempty := by
          obtain ⟨j, hjS, hjEq⟩ := Finset.mem_image.mp
            (Finset.max'_mem (S.image (fun i => score ω i v)) ((hcover_ne v).image _))
          exact ⟨j, Finset.mem_filter.mpr ⟨hjS, hjEq⟩⟩
        have hpv_eq : score ω (part ω v) v = maxVal :=
          (Finset.mem_filter.mp (Finset.min'_mem T hT_ne)).2
        exact Finset.min'_le T (part ω u)
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu_in_v⟩,
            by rw [← hsc_eq (part ω u), hmax_eq, hsc_eq (part ω v), hpv_eq]⟩)
      exact le_antisymm hle1 hle2
    -- Core probabilistic estimate on `Ω := Fin m → Fin N` for any `z` and `0 < γ ≤ 1 / (4 * σ)`.
    let P_prob : (Fin m → Fin N) → ℝ := fun ω => ∏ i : Fin m, q (ω i)
    have hP_nn : ∀ ω, 0 ≤ P_prob ω := fun ω => Finset.prod_nonneg fun i _ => hq_nn (ω i)
    have hP_sum : ∑ ω : Fin m → Fin N, P_prob ω = 1 := by
      dsimp only [P_prob]; rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun _ _ => hq_sum
    have hcut_prob : ∀ (z : Fin n) (γ : ℝ), 0 ≤ γ → γ ≤ 1 / (4 * σ) →
        (∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Fin N =>
          ∃ u : Fin n, vertexDist Γ ℓ z u ≤ γ * Δ ∧ part ω u ≠ part ω z), P_prob ω) ≤
          12 * σ * Real.log (4 * (τ : ℝ)) * γ := by
      intro z γ hγ0 hγ_le
      by_cases hsmall : γ * Δ < d_min
      · -- Every `u` with `d(z, u) ≤ γ * Δ < d_min` has `d(z, u) = 0`, so `part ω u = part ω z`!
        have hemp : Finset.univ.filter (fun ω : Fin m → Fin N =>
            ∃ u : Fin n, vertexDist Γ ℓ z u ≤ γ * Δ ∧ part ω u ≠ part ω z) = ∅ := by
          ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_exists, not_and, not_not]
          intro u hdu
          have hd0 : vertexDist Γ ℓ z u = 0 := by
            by_contra hne
            have hpos : 0 < vertexDist Γ ℓ z u :=
              lt_of_le_of_ne (vertexDist_nonneg Γ hℓ z u) (Ne.symm hne)
            linarith [hd_min_le z u hpos]
          exact (hpart_zero_dist ω z u hd0).symm
        rw [hemp, Finset.sum_empty]
        positivity
      · push Not at hsmall
        have hγ_pos : 0 < γ := by nlinarith
        -- Let `Sz := {j : Fin m | z ∈ C j}` (size ≤ τ).
        let Sz : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => z ∈ C j)
        -- If `u ∈ B(z, γ Δ)` has `part ω u ≠ part ω z`, then `j := part ω z ∈ Sz` satisfies:
        -- `∃ i ∈ Sz, i ≠ j ∧ score ω i z ≤ score ω j z ≤ score ω i z + 2 * γ * Δ`.
        let w : ℕ := Nat.floor (4 * σ * γ * (N : ℝ)) + 1
        let otherMax : (j : Fin m) → ({i : Fin m // i ≠ j} → Fin N) → ℝ := fun j ω' =>
          let others := Sz.erase j
          if h : others.Nonempty then
            (others.image (fun i =>
              dC i z + ((if hi : i = j then (⟨0, hN_pos⟩ : Fin N) else ω' ⟨i, hi⟩).val : ℝ) /
                (N : ℝ) * (Δ / (2 * σ)))).max' (h.image _)
          else -1
        let thresh : (j : Fin m) → ({i : Fin m // i ≠ j} → Fin N) → ℕ := fun j ω' =>
          let K := (Finset.range N).filter (fun k : ℕ =>
            otherMax j ω' ≤ dC j z + (k : ℝ) / (N : ℝ) * (Δ / (2 * σ)))
          if h : K.Nonempty then K.min' h else N
        -- Every cut outcome `ω` falls into the window `[thresh j ω_{-j}, thresh j ω_{-j} + w)`
        -- for `j = part ω z ∈ Sz`.
        let dropCoord : ∀ j : Fin m, (Fin m → Fin N) → ({i : Fin m // i ≠ j} → Fin N) :=
          fun j ω i => ω i.1
        have hcut_in_window : ∀ ω : Fin m → Fin N,
            (∃ u : Fin n, vertexDist Γ ℓ z u ≤ γ * Δ ∧ part ω u ≠ part ω z) →
            ∃ j ∈ Sz,
              thresh j (dropCoord j ω) ≤ (ω j).val ∧ (ω j).val < thresh j (dropCoord j ω) + w := by
          intro ω ⟨u, hdu, hne⟩
          let j := part ω z
          let i := part ω u
          have hjSz : j ∈ Sz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpart_mem ω z⟩
          -- Prove `z ∈ C i`, hence `i ∈ Sz.erase j`.
          have hj_in_u : u ∈ C j := by
            have h1 := hpart_ge_pad ω z
            have h2 := hscore_off_lt ω j z
            have h3 := abs_le.mp (hdC_lip j u z)
            have h4 : γ * Δ ≤ Δ / (4 * σ) := by
              have := mul_le_mul_of_nonneg_right hγ_le (le_of_lt hΔ)
              rwa [one_div_mul_eq_div] at this
            have h5 : (0 : ℝ) < Δ / (4 * σ) := by positivity
            have h6 : 0 < dC j u := by
              rw [vertexDist_symm] at h3
              linarith [show Δ / σ = 4 * (Δ / (4 * σ)) by ring,
                show Δ / (2 * σ) = 2 * (Δ / (4 * σ)) by ring]
            exact hdC_in j u h6
          have hiSz : i ∈ Sz := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
            by_contra hnot
            have hdz0 : dC i z = 0 := hdC_out i z hnot
            have hdu_le : dC i u ≤ γ * Δ := by
              have h1 := abs_le.mp (hdC_lip i u z)
              rw [vertexDist_symm] at h1; linarith
            have hsiu_lt : score ω i u < γ * Δ + Δ / (2 * σ) := by
              linarith [hscore_off_lt ω i u]
            have hsju_ge : Δ / σ - γ * Δ ≤ score ω j u := by
              have h1 := abs_le.mp (hscore_lip ω j z u)
              have h2 := hpart_ge_pad ω z
              linarith
            have hγ4 : 2 * γ * Δ ≤ Δ / (2 * σ) := by
              have := mul_le_mul_of_nonneg_right hγ_le (le_of_lt hΔ)
              linarith [show 1 / (4 * σ) * Δ = Δ / (4 * σ) by ring,
                show Δ / (2 * σ) = 2 * (Δ / (4 * σ)) by ring]
            have hlt : score ω i u < score ω j u := by
              linarith [show Δ / σ = 2 * (Δ / (2 * σ)) by ring]
            linarith [hpart_max ω u j hj_in_u]
          have hi_er : i ∈ Sz.erase j := Finset.mem_erase.mpr ⟨hne, hiSz⟩
          have hoth_ne : (Sz.erase j).Nonempty := ⟨i, hi_er⟩
          -- Compare `score ω j z` with `otherMax j (dropCoord j ω)`.
          have hM_le_j : otherMax j (dropCoord j ω) ≤ score ω j z := by
            dsimp only [otherMax]
            rw [dif_pos hoth_ne]
            apply Finset.max'_le
            intro y hy
            obtain ⟨k, hk_er, rfl⟩ := Finset.mem_image.mp hy
            have hkj : k ≠ j := (Finset.mem_erase.mp hk_er).1
            have hkC : z ∈ C k := (Finset.mem_filter.mp (Finset.mem_erase.mp hk_er).2).2
            simpa only [dif_neg hkj, dropCoord, score] using hpart_max ω z k hkC
          have hj_le_M : score ω j z ≤ otherMax j (dropCoord j ω) + 2 * γ * Δ := by
            have hsi_le_M : score ω i z ≤ otherMax j (dropCoord j ω) := by
              dsimp only [otherMax]
              rw [dif_pos hoth_ne]
              have hmem_im : score ω i z ∈ (Sz.erase j).image (fun k =>
                  dC k z +
                    ((if hk : k = j then (⟨0, hN_pos⟩ : Fin N)
                      else dropCoord j ω ⟨k, hk⟩).val : ℝ) /
                    (N : ℝ) * (Δ / (2 * σ))) := by
                refine Finset.mem_image.mpr ⟨i, hi_er, ?_⟩
                have hij : i ≠ j := hne
                simp only [dif_neg hij, dropCoord, score]
              exact Finset.le_max' _ _ hmem_im
            have h1 := hpart_max ω u j hj_in_u
            have h2 := abs_le.mp (hscore_lip ω j z u)
            have h3 := abs_le.mp (hscore_lip ω i u z)
            rw [vertexDist_symm] at h3
            linarith
          refine ⟨j, hjSz, ?_, ?_⟩
          · -- `thresh j (dropCoord j ω) ≤ (ω j).val`.
            dsimp only [thresh]
            have hmemK : (ω j).val ∈ (Finset.range N).filter (fun k : ℕ =>
                otherMax j (dropCoord j ω) ≤ dC j z + (k : ℝ) / (N : ℝ) * (Δ / (2 * σ))) :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ω j).isLt, hM_le_j⟩
            rw [dif_pos ⟨(ω j).val, hmemK⟩]
            exact Finset.min'_le _ _ hmemK
          · -- `(ω j).val < thresh j (dropCoord j ω) + w`.
            by_contra hge; push Not at hge
            have ha_ltN : thresh j (dropCoord j ω) < N := lt_of_le_of_lt (by omega) (ω j).isLt
            have hth_ge : otherMax j (dropCoord j ω) ≤
                dC j z + (thresh j (dropCoord j ω) : ℝ) / (N : ℝ) * (Δ / (2 * σ)) := by
              dsimp only [thresh] at ha_ltN ⊢
              split_ifs at ha_ltN ⊢ with hK
              · exact (Finset.mem_filter.mp (Finset.min'_mem _ hK)).2
              · omega
            have hw_gt : 4 * σ * γ * (N : ℝ) < (w : ℝ) := by
              dsimp only [w]; push_cast
              exact Nat.lt_floor_add_one _
            have hstep_gt : 2 * γ * Δ <
                ((w : ℝ) / (N : ℝ)) * (Δ / (2 * σ)) := by
              have h1 : 4 * σ * γ < (w : ℝ) / (N : ℝ) := (lt_div_iff₀ hN_posR).mpr hw_gt
              have h2 := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < Δ / (2 * σ))
              have heq : 4 * σ * γ * (Δ / (2 * σ)) = 2 * γ * Δ := by
                field_simp [show σ ≠ 0 by linarith]; ring
              linarith
            have hk_ge : (thresh j (dropCoord j ω) : ℝ) + (w : ℝ) ≤ ((ω j).val : ℝ) := by
              exact_mod_cast hge
            have hsc_gt : otherMax j (dropCoord j ω) + 2 * γ * Δ < score ω j z := by
              dsimp only [score]
              have hdiv : ((thresh j (dropCoord j ω) : ℝ) + (w : ℝ)) / (N : ℝ) ≤
                  ((ω j).val : ℝ) / (N : ℝ) :=
                div_le_div_of_nonneg_right hk_ge (le_of_lt hN_posR)
              have hmul := mul_le_mul_of_nonneg_right hdiv (by positivity : (0 : ℝ) ≤ Δ / (2 * σ))
              rw [add_div, add_mul] at hmul
              linarith
            linarith
        -- Define strict-winner events `E j := {ω | thresh j (dropCoord j ω) + 1 ≤ (ω j).val}`.
        let E : Fin m → Finset (Fin m → Fin N) := fun j =>
          Finset.univ.filter (fun ω => thresh j (dropCoord j ω) + 1 ≤ (ω j).val)
        -- Key: the events `E j` (`j ∈ Sz`) are PAIRWISE DISJOINT!
        have hE_disj : ∀ j₁ ∈ Sz, ∀ j₂ ∈ Sz, j₁ ≠ j₂ → Disjoint (E j₁) (E j₂) := by
          intro j₁ hj₁ j₂ hj₂ hne
          rw [Finset.disjoint_left]
          intro ω h1 h2
          have hgt : ∀ j ∈ Sz, ω ∈ E j →
              ∀ i ∈ Sz, i ≠ j → score ω i z < score ω j z := by
            intro j hj hEj i hi hij
            have hstep : thresh j (dropCoord j ω) + 1 ≤ (ω j).val := (Finset.mem_filter.mp hEj).2
            have ha_ltN : thresh j (dropCoord j ω) < N := lt_of_le_of_lt (by omega) (ω j).isLt
            have hth_ge : otherMax j (dropCoord j ω) ≤
                dC j z + (thresh j (dropCoord j ω) : ℝ) / (N : ℝ) * (Δ / (2 * σ)) := by
              dsimp only [thresh] at ha_ltN ⊢
              split_ifs at ha_ltN ⊢ with hK
              · exact (Finset.mem_filter.mp (Finset.min'_mem _ hK)).2
              · omega
            have hi_er : i ∈ Sz.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
            have hsi_le : score ω i z ≤ otherMax j (dropCoord j ω) := by
              dsimp only [otherMax]
              rw [dif_pos ⟨i, hi_er⟩]
              have hmem : score ω i z ∈ (Sz.erase j).image (fun k =>
                  dC k z +
                    ((if hk : k = j then (⟨0, hN_pos⟩ : Fin N)
                      else dropCoord j ω ⟨k, hk⟩).val : ℝ) /
                    (N : ℝ) * (Δ / (2 * σ))) :=
                Finset.mem_image.mpr ⟨i, hi_er, by simp only [dif_neg hij, dropCoord, score]⟩
              exact Finset.le_max' _ _ hmem
            have hk_gt : (thresh j (dropCoord j ω) : ℝ) < ((ω j).val : ℝ) := by
              exact_mod_cast (by omega : thresh j (dropCoord j ω) < (ω j).val)
            have hmul : (thresh j (dropCoord j ω) : ℝ) / (N : ℝ) * (Δ / (2 * σ)) <
                ((ω j).val : ℝ) / (N : ℝ) * (Δ / (2 * σ)) :=
              mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hk_gt hN_posR) (by positivity)
            dsimp only [score]; linarith
          have hlt1 := hgt j₁ hj₁ h1 j₂ hj₂ hne.symm
          have hlt2 := hgt j₂ hj₂ h2 j₁ hj₁ hne
          linarith
        have hsum_E_le1 : ∑ j ∈ Sz, ∑ ω ∈ E j, P_prob ω ≤ 1 := by
          rw [← Finset.sum_biUnion (fun j₁ hj₁ j₂ hj₂ hne => hE_disj j₁ hj₁ j₂ hj₂ hne)]
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun ω _ _ => hP_nn ω)).trans_eq hP_sum
        -- Per-cluster window probability bound via `sum_pi_extract_coord` + window lemma.
        have hper_j : ∀ j ∈ Sz,
            (∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Fin N =>
                thresh j (dropCoord j ω) ≤ (ω j).val ∧
                  (ω j).val < thresh j (dropCoord j ω) + w), P_prob ω) ≤
              ((1 - r ^ w) / r) * ((∑ ω ∈ E j, P_prob ω) + r ^ N / (1 - r ^ N)) := by
          intro j _
          have hrewL : (∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Fin N =>
                thresh j (dropCoord j ω) ≤ (ω j).val ∧
                  (ω j).val < thresh j (dropCoord j ω) + w), P_prob ω) =
              ∑ ω : Fin m → Fin N, P_prob ω *
                (if thresh j (dropCoord j ω) ≤ (ω j).val ∧
                    (ω j).val < thresh j (dropCoord j ω) + w then (1 : ℝ) else 0) := by
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
          have hrewR : (∑ ω ∈ E j, P_prob ω) =
              ∑ ω : Fin m → Fin N, P_prob ω *
                (if thresh j (dropCoord j ω) + 1 ≤ (ω j).val then (1 : ℝ) else 0) := by
            dsimp only [E]; rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
          rw [hrewL, hrewR]
          dsimp only [P_prob]
          rw [sum_pi_extract_coord q j, sum_pi_extract_coord q j]
          have hprod_sum1 : ∑ ω' : {i : Fin m // i ≠ j} → Fin N,
              (∏ i : {i : Fin m // i ≠ j}, q (ω' i)) = 1 := by
            rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => hq_sum
          have hrhs_rew : ((1 - r ^ w) / r) *
              ((∑ ω' : {i : Fin m // i ≠ j} → Fin N,
                (∏ i : {i : Fin m // i ≠ j}, q (ω' i)) *
                  ∑ k : Fin N, q k *
                    (if thresh j (dropCoord j (fun i => if h : i = j then k else ω' ⟨i, h⟩)) + 1 ≤
                        (if h : j = j then k else ω' ⟨j, h⟩).val then (1 : ℝ) else 0)) +
                r ^ N / (1 - r ^ N)) =
              ∑ ω' : {i : Fin m // i ≠ j} → Fin N,
                (∏ i : {i : Fin m // i ≠ j}, q (ω' i)) *
                  (((1 - r ^ w) / r) *
                    ((∑ k : Fin N, q k *
                      (if thresh j (dropCoord j (fun i => if h : i = j then k else ω' ⟨i, h⟩)) + 1 ≤
                          (if h : j = j then k else ω' ⟨j, h⟩).val then (1 : ℝ) else 0)) +
                      r ^ N / (1 - r ^ N))) := by
            have hconst : r ^ N / (1 - r ^ N) =
                ∑ ω' : {i : Fin m // i ≠ j} → Fin N,
                  (∏ i : {i : Fin m // i ≠ j}, q (ω' i)) * (r ^ N / (1 - r ^ N)) := by
              rw [← Finset.sum_mul, hprod_sum1, one_mul]
            conv_lhs => rw [hconst, ← Finset.sum_add_distrib, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro ω' _; ring
          rw [hrhs_rew]
          apply Finset.sum_le_sum; intro ω' _
          apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => hq_nn _)
          have hdrop : ∀ k : Fin N,
              dropCoord j (fun i => if h : i = j then k else ω' ⟨i, h⟩) = ω' := by
            intro k; funext ⟨i, hi⟩; simp [dropCoord, hi]
          have hsimpL : (∑ k : Fin N, q k *
              (if thresh j (dropCoord j (fun i => if h : i = j then k else ω' ⟨i, h⟩)) ≤
                  (if h : j = j then k else ω' ⟨j, h⟩).val ∧
                  (if h : j = j then k else ω' ⟨j, h⟩).val <
                    thresh j (dropCoord j (fun i => if h : i = j then k else ω' ⟨i, h⟩)) + w
                then (1 : ℝ) else 0)) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin N =>
                thresh j ω' ≤ k.val ∧ k.val < thresh j ω' + w), q k := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun k _ => by
              simp only [hdrop k, ↓reduceDIte]; split_ifs <;> ring
          have hsimpR : (∑ k : Fin N, q k *
              (if thresh j (dropCoord j (fun i => if h : i = j then k else ω' ⟨i, h⟩)) + 1 ≤
                  (if h : j = j then k else ω' ⟨j, h⟩).val then (1 : ℝ) else 0)) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin N => thresh j ω' + 1 ≤ k.val), q k := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun k _ => by
              simp only [hdrop k, ↓reduceDIte]; split_ifs <;> ring
          rw [hsimpL, hsimpR]
          exact discrete_geom_window_le hN_pos hr_pos hr_lt1 (thresh j ω') w
        -- Union bound over `j ∈ Sz`.
        have hunion : (∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Fin N =>
              ∃ u : Fin n, vertexDist Γ ℓ z u ≤ γ * Δ ∧ part ω u ≠ part ω z), P_prob ω) ≤
            ∑ j ∈ Sz, ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Fin N =>
              thresh j (dropCoord j ω) ≤ (ω j).val ∧
                (ω j).val < thresh j (dropCoord j ω) + w), P_prob ω := by
          have hsub : Finset.univ.filter (fun ω : Fin m → Fin N =>
                ∃ u : Fin n, vertexDist Γ ℓ z u ≤ γ * Δ ∧ part ω u ≠ part ω z) ⊆
              Sz.biUnion (fun j => Finset.univ.filter (fun ω : Fin m → Fin N =>
                thresh j (dropCoord j ω) ≤ (ω j).val ∧
                  (ω j).val < thresh j (dropCoord j ω) + w)) := by
            intro ω hω
            obtain ⟨j, hj, h1, h2⟩ := hcut_in_window ω (Finset.mem_filter.mp hω).2
            exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hP_nn ω)
          have hbi : ∀ (S : Finset (Fin m)) (f : Fin m → Finset (Fin m → Fin N)),
              (∑ ω ∈ S.biUnion f, P_prob ω) ≤ ∑ j ∈ S, ∑ ω ∈ f j, P_prob ω := by
            intro S f
            induction S using Finset.induction_on with
            | empty => simp
            | @insert a s ha ihs =>
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              have hu := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := P_prob)
              have hi_nn : 0 ≤ ∑ ω ∈ f a ∩ s.biUnion f, P_prob ω :=
                Finset.sum_nonneg fun ω _ => hP_nn ω
              linarith
          exact h1.trans (hbi Sz _)
        have htot : (∑ j ∈ Sz, ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Fin N =>
              thresh j (dropCoord j ω) ≤ (ω j).val ∧
                (ω j).val < thresh j (dropCoord j ω) + w), P_prob ω) ≤
            ((1 - r ^ w) / r) * (1 + (τ : ℝ) * (r ^ N / (1 - r ^ N))) := by
          calc
            _ ≤ ∑ j ∈ Sz, ((1 - r ^ w) / r) * ((∑ ω ∈ E j, P_prob ω) + r ^ N / (1 - r ^ N)) :=
              Finset.sum_le_sum hper_j
            _ = ((1 - r ^ w) / r) *
                ((∑ j ∈ Sz, ∑ ω ∈ E j, P_prob ω) + (Sz.card : ℝ) * (r ^ N / (1 - r ^ N))) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((1 - r ^ w) / r) * (1 + (τ : ℝ) * (r ^ N / (1 - r ^ N))) := by
              have hfac_nn : 0 ≤ (1 - r ^ w) / r :=
                div_nonneg (by linarith [pow_le_one₀ (le_of_lt hr_pos) (le_of_lt hr_lt1) (n := w)])
                  (le_of_lt hr_pos)
              have hSz_le : (Sz.card : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hC_sparse z
              have hterm : (Sz.card : ℝ) * (r ^ N / (1 - r ^ N)) ≤
                  (τ : ℝ) * (r ^ N / (1 - r ^ N)) :=
                mul_le_mul_of_nonneg_right hSz_le
                  (div_nonneg (pow_nonneg (le_of_lt hr_pos) _) (le_of_lt hden_pos))
              exact mul_le_mul_of_nonneg_left (by linarith) hfac_nn
        -- Final arithmetic simplification:
        -- `1 - r^w ≤ lam * w / N ≤ 4.4 * σ * lam * γ`, `r ≥ 9/10`, `τ * r^N / (1 - r^N) ≤ 1/6`.
        have h1mrw : 1 - r ^ w ≤ lam * ((w : ℝ) / (N : ℝ)) := by
          have hrw_eq : r ^ w = Real.exp (-(lam * ((w : ℝ) / (N : ℝ)))) := by
            dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
          rw [hrw_eq]
          linarith [Real.add_one_le_exp (-(lam * ((w : ℝ) / (N : ℝ))))]
        have hwN_le : (w : ℝ) / (N : ℝ) ≤ (44 / 10 : ℝ) * σ * γ := by
          have hw_le : (w : ℝ) ≤ 4 * σ * γ * (N : ℝ) + 1 := by
            dsimp only [w]; push_cast
            linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 4 * σ * γ * (N : ℝ))]
          have h1N : 1 / (N : ℝ) ≤ (4 / 10 : ℝ) * σ * γ := by
            have h1 : d_min / Δ ≤ γ := (div_le_iff₀ hΔ).mpr hsmall
            have h2 : (4 * σ * d_min) / (10 * Δ) = (4 / 10 : ℝ) * σ * (d_min / Δ) := by ring
            have h3 : (4 / 10 : ℝ) * σ * (d_min / Δ) ≤ (4 / 10 : ℝ) * σ * γ :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            linarith
          have hdiv : (w : ℝ) / (N : ℝ) ≤ 4 * σ * γ + 1 / (N : ℝ) := by
            rw [div_le_iff₀ hN_posR, add_mul, one_div_mul_cancel (ne_of_gt hN_posR)]
            linarith
          linarith
        have htau_tail : (τ : ℝ) * (r ^ N / (1 - r ^ N)) ≤ 1 / 6 := by
          rw [hrN_eq]
          have hrew : (τ : ℝ) * (Real.exp (-lam) / (1 - Real.exp (-lam))) =
              (τ : ℝ) / (Real.exp lam - 1) := by
            rw [Real.exp_neg]
            have hexp_pos : 0 < Real.exp lam := Real.exp_pos lam
            have hexp_gt1 : 1 < Real.exp lam := Real.one_lt_exp_iff.mpr hlam_pos
            field_simp [ne_of_gt hexp_pos, show Real.exp lam - 1 ≠ 0 by linarith]
          rw [hrew]
          exact tau_div_exp_lam_sub_one_le hτ
        have hfrac_le : (1 - r ^ w) / r ≤ (44 / 9 : ℝ) * σ * lam * γ := by
          have hnum : 1 - r ^ w ≤ (44 / 10 : ℝ) * σ * lam * γ := by
            have h1 := mul_le_mul_of_nonneg_left hwN_le (le_of_lt hlam_pos)
            linarith
          rw [div_le_iff₀ hr_pos]
          nlinarith only [hnum, hr_ge, show (0 : ℝ) ≤ σ * lam * γ by positivity]
        have hlam_le : lam ≤ 2 * Real.log (4 * (τ : ℝ)) := by
          dsimp only [lam]
          have hlog_eq : Real.log (4 * (τ : ℝ)) = Real.log 4 + Real.log (τ : ℝ) :=
            Real.log_mul (by norm_num) (by positivity)
          have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
            push_cast; linarith [Real.log_two_gt_d9]
          linarith
        have hprod_le : ((1 - r ^ w) / r) * (1 + (τ : ℝ) * (r ^ N / (1 - r ^ N))) ≤
            12 * σ * Real.log (4 * (τ : ℝ)) * γ := by
          have htail_nn : 0 ≤ 1 + (τ : ℝ) * (r ^ N / (1 - r ^ N)) :=
            add_nonneg zero_le_one
              (mul_nonneg (Nat.cast_nonneg τ)
                (div_nonneg (pow_nonneg (le_of_lt hr_pos) N) (le_of_lt hden_pos)))
          have hσlamγ_nn : 0 ≤ (44 / 9 : ℝ) * σ * lam * γ :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (le_of_lt hlam_pos))
              hγ0
          have h1 : ((1 - r ^ w) / r) * (1 + (τ : ℝ) * (r ^ N / (1 - r ^ N))) ≤
              ((44 / 9 : ℝ) * σ * lam * γ) * (7 / 6 : ℝ) :=
            mul_le_mul hfrac_le (by linarith) htail_nn hσlamγ_nn
          have h2 : ((44 / 9 : ℝ) * σ * lam * γ) * (7 / 6 : ℝ) ≤
              ((44 / 9 : ℝ) * σ * (2 * Real.log (4 * (τ : ℝ))) * γ) * (7 / 6 : ℝ) := by
            have hnn : 0 ≤ (44 / 9 : ℝ) * σ * γ * (7 / 6 : ℝ) :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hγ0) (by norm_num)
            nlinarith only [hlam_le, hnn]
          have h3 : 0 ≤ σ * Real.log (4 * (τ : ℝ)) * γ :=
            mul_nonneg (mul_nonneg (by linarith) (by linarith)) hγ0
          nlinarith only [h1, h2, h3]
        exact (hunion.trans htot).trans hprod_le
    -- Re-index `Ω := Fin m → Fin N` onto `Fin M` via `Fintype.equivFin`.
    let M : ℕ := Fintype.card (Fin m → Fin N)
    let eΩ : Fin M ≃ (Fin m → Fin N) := (Fintype.equivFin (Fin m → Fin N)).symm
    let pM : Fin M → ℝ := fun idx => P_prob (eΩ idx)
    let PM : Fin M → Fin n → Fin m := fun idx => part (eΩ idx)
    have hpM_nn : ∀ idx, 0 ≤ pM idx := fun idx => hP_nn (eΩ idx)
    have hpM_sum : ∑ idx : Fin M, pM idx = 1 :=
      (Fintype.sum_equiv eΩ pM P_prob (fun _ => rfl)).trans hP_sum
    have hPM_diam : ∀ idx u v, PM idx u = PM idx v → Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ Δ := by
      intro idx u v heq
      have hu := hpart_mem (eΩ idx) u
      have hv := hpart_mem (eΩ idx) v
      rw [show part (eΩ idx) v = part (eΩ idx) u from heq.symm] at hv
      exact hC_diam (part (eΩ idx) u) u hu v hv
    -- Helper: transfer cut-probability bound from `Ω` to `Fin M`.
    have hcut_M : ∀ (z : Fin n) (γ : ℝ), 0 ≤ γ → γ ≤ 1 / (4 * σ) →
        (∑ idx ∈ Finset.univ.filter (fun idx : Fin M =>
          ∃ u : Fin n, vertexDist Γ ℓ z u ≤ γ * Δ ∧ PM idx u ≠ PM idx z), pM idx) ≤
          12 * σ * Real.log (4 * (τ : ℝ)) * γ := by
      intro z γ hγ0 hγ_le
      have heq : (∑ idx ∈ Finset.univ.filter (fun idx : Fin M =>
            ∃ u : Fin n, vertexDist Γ ℓ z u ≤ γ * Δ ∧ PM idx u ≠ PM idx z), pM idx) =
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Fin N =>
            ∃ u : Fin n, vertexDist Γ ℓ z u ≤ γ * Δ ∧ part ω u ≠ part ω z), P_prob ω := by
        rw [Finset.sum_filter, Finset.sum_filter]
        exact Fintype.sum_equiv eΩ _ _ (fun _ => rfl)
      rw [heq]; exact hcut_prob z γ hγ0 hγ_le
    -- Complement identity: `Pr[∀ u ∈ B(z, γ Δ), P u = P z] = 1 - Pr[∃ u ∈ B(z, γ Δ), P u ≠ P z]`.
    have hpad_M : ∀ (z : Fin n) (γ : ℝ), 0 ≤ γ → γ ≤ 1 / (4 * σ) →
        1 - 12 * σ * Real.log (4 * (τ : ℝ)) * γ ≤
          ∑ idx ∈ Finset.univ.filter (fun idx : Fin M =>
            ∀ u : Fin n, Γ.Reachable z u → vertexDist Γ ℓ z u ≤ γ * Δ → PM idx u = PM idx z),
            pM idx := by
      intro z γ hγ0 hγ_le
      have hpart_sum :
          (∑ idx ∈ Finset.univ.filter (fun idx : Fin M =>
            ∀ u : Fin n, Γ.Reachable z u → vertexDist Γ ℓ z u ≤ γ * Δ → PM idx u = PM idx z),
            pM idx) +
          (∑ idx ∈ Finset.univ.filter (fun idx : Fin M =>
            ∃ u : Fin n, vertexDist Γ ℓ z u ≤ γ * Δ ∧ PM idx u ≠ PM idx z), pM idx) = 1 := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        have h1 : ∀ idx : Fin M,
            (if ∀ u : Fin n, Γ.Reachable z u → vertexDist Γ ℓ z u ≤ γ * Δ → PM idx u = PM idx z
              then pM idx else 0) +
            (if ∃ u : Fin n, vertexDist Γ ℓ z u ≤ γ * Δ ∧ PM idx u ≠ PM idx z
              then pM idx else 0) = pM idx := by
          intro idx
          by_cases h : ∃ u : Fin n, vertexDist Γ ℓ z u ≤ γ * Δ ∧ PM idx u ≠ PM idx z
          · rw [if_neg (by push Not; obtain ⟨u, h1, h2⟩ := h; exact ⟨u, hconn z u, h1, h2⟩),
              if_pos h, zero_add]
          · rw [if_pos (by intro u _ hdu; by_contra hne; exact h ⟨u, hdu, hne⟩),
              if_neg h, add_zero]
        rw [Finset.sum_congr rfl (fun idx _ => h1 idx), hpM_sum]
      linarith [hcut_M z γ hγ0 hγ_le]
    -- Assemble both `HasPaddedDecompDist` and `HasWeakDiamSeparatingDecomp`!
    refine ⟨⟨M, m, pM, PM, hpM_nn, hpM_sum, hPM_diam, ?_, ?_⟩,
      ⟨M, m, pM, PM, hpM_nn, hpM_sum, hPM_diam, ?_⟩⟩
    · -- Padding at `γ = 1 / α` gives `≥ 1 - 12 / 28 ≥ 1 / 2`.
      intro z
      have hγ_le : 1 / α ≤ 1 / (4 * σ) := by
        dsimp only [α]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h1 := hpad_M z (1 / α) (by positivity) hγ_le
      have heq_rad : (1 / α) * Δ = Δ / α := by ring
      rw [heq_rad] at h1
      have h12 : 12 * σ * Real.log (4 * (τ : ℝ)) * (1 / α) ≤ 1 / 2 := by
        dsimp only [α]
        have hpos : 0 < σ * Real.log (4 * (τ : ℝ)) := by positivity
        field_simp [ne_of_gt hpos]; norm_num
      linarith
    · -- Exponential padding for `0 ≤ γ ≤ 1 / (2 * α)`.
      intro z γ hγ0 hγ_le
      have hγ_le4 : γ ≤ 1 / (4 * σ) := by
        have h1 : 1 / (2 * α) ≤ 1 / (4 * σ) := by
          dsimp only [α]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        exact hγ_le.trans h1
      have h1 := hpad_M z γ hγ0 hγ_le4
      have hx_le : 12 * σ * Real.log (4 * (τ : ℝ)) * γ ≤ 1 / 2 := by
        have h2 : 12 * σ * Real.log (4 * (τ : ℝ)) * γ ≤
            12 * σ * Real.log (4 * (τ : ℝ)) * (1 / (2 * α)) :=
          mul_le_mul_of_nonneg_left hγ_le (by positivity)
        have h3 : 12 * σ * Real.log (4 * (τ : ℝ)) * (1 / (2 * α)) ≤ 1 / 2 := by
          dsimp only [α]
          have hpos : 0 < σ * Real.log (4 * (τ : ℝ)) := by positivity
          field_simp [ne_of_gt hpos]; norm_num
        linarith
      have hexp1 : Real.exp (-α * γ) ≤ Real.exp (-2 * (12 * σ * Real.log (4 * (τ : ℝ)) * γ)) := by
        apply Real.exp_le_exp_of_le
        dsimp only [α]
        nlinarith [show 0 ≤ σ * Real.log (4 * (τ : ℝ)) * γ by positivity]
      exact (hexp1.trans (exp_neg_two_mul_le_one_sub (by positivity) hx_le)).trans h1
    · -- Pairwise separation `Pr[P u ≠ P v] ≤ (α / Δ) * d(u, v)` for ALL `u, v : Fin n`.
      intro u v _
      by_cases hle4 : vertexDist Γ ℓ u v ≤ Δ / (4 * σ)
      · let γ : ℝ := vertexDist Γ ℓ u v / Δ
        have hγ0 : 0 ≤ γ := div_nonneg (vertexDist_nonneg Γ hℓ u v) (le_of_lt hΔ)
        have hγ_le : γ ≤ 1 / (4 * σ) := by
          dsimp only [γ]
          rw [div_le_div_iff₀ hΔ (by positivity : (0 : ℝ) < 4 * σ)]
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * σ)).mp hle4
          linarith
        have hsub : Finset.univ.filter (fun idx : Fin M => PM idx u ≠ PM idx v) ⊆
            Finset.univ.filter (fun idx : Fin M =>
              ∃ w : Fin n, vertexDist Γ ℓ v w ≤ γ * Δ ∧ PM idx w ≠ PM idx v) := by
          intro idx hidx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ idx, u, ?_, (Finset.mem_filter.mp hidx).2⟩
          dsimp only [γ]; rw [div_mul_cancel₀ _ (ne_of_gt hΔ), vertexDist_symm]
        have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun idx _ _ => hpM_nn idx)).trans
          (hcut_M v γ hγ0 hγ_le)
        have h2 : 12 * σ * Real.log (4 * (τ : ℝ)) * γ ≤ (α / Δ) * vertexDist Γ ℓ u v := by
          dsimp only [α, γ]
          have hnn : 0 ≤ σ * Real.log (4 * (τ : ℝ)) * (vertexDist Γ ℓ u v / Δ) :=
            mul_nonneg (by positivity) hγ0
          have heq : (28 * σ * Real.log (4 * (τ : ℝ)) / Δ) * vertexDist Γ ℓ u v =
              28 * (σ * Real.log (4 * (τ : ℝ)) * (vertexDist Γ ℓ u v / Δ)) := by ring
          linarith
        exact h1.trans h2
      · push Not at hle4
        have hle1 : (∑ idx ∈ Finset.univ.filter (fun idx : Fin M => PM idx u ≠ PM idx v), pM idx) ≤
            1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun idx _ _ => hpM_nn idx)).trans_eq hpM_sum
        have h1_le : (1 : ℝ) ≤ (α / Δ) * vertexDist Γ ℓ u v := by
          have h4 : (4 * σ : ℝ) ≤ α := by dsimp only [α]; nlinarith
          have h5 : (1 : ℝ) ≤ (4 * σ / Δ) * vertexDist Γ ℓ u v := by
            have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * σ)).mp hle4
            rw [div_mul_eq_mul_div, one_le_div hΔ]
            linarith
          have h6 : (4 * σ / Δ) * vertexDist Γ ℓ u v ≤ (α / Δ) * vertexDist Γ ℓ u v :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4 (le_of_lt hΔ))
              (vertexDist_nonneg Γ hℓ u v)
          linarith
        exact hle1.trans h1_le

/-- Direct Conroy–Filtser Theorem 4 corollary (padded decomposition form). -/
theorem sparseCover_to_paddedDecomp {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    {Δ σ : ℝ} (hΔ : 0 < Δ) (hσ : 1 ≤ σ) {τ : ℕ} (hτ : 1 ≤ τ)
    (hcover : HasSparseCover Γ ℓ Δ σ τ) :
    HasPaddedDecompDist Γ ℓ Δ (28 * σ * Real.log (4 * (τ : ℝ))) (1 / 2) :=
  (sparseCover_to_padded_and_separating hconn hℓ hΔ hσ hτ hcover).1

/-- Direct Conroy–Filtser Theorem 4 corollary (weak-diameter separating decomposition form). -/
theorem sparseCover_to_separatingDecomp {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    {Δ σ : ℝ} (hΔ : 0 < Δ) (hσ : 1 ≤ σ) {τ : ℕ} (hτ : 1 ≤ τ)
    (hcover : HasSparseCover Γ ℓ Δ σ τ) :
    HasWeakDiamSeparatingDecomp Γ ℓ Δ (28 * σ * Real.log (4 * (τ : ℝ))) :=
  (sparseCover_to_padded_and_separating hconn hℓ hΔ hσ hτ hcover).2

end ConroyFiltser

/-! ## Section 2: `T_a(ξ)` Potential Functional, Separating Decompositions & Rounding -/

section TaRounding

/-- Feasibility predicate for the `T_a` linear potential program:
`h : Fin n → [-1, 1]` and `|h u - h v| ≤ (ℓ u + ℓ v) / (2 * a)` on every edge of `Γ`. -/
def IsTaFeasible {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ) (a : ℝ)
    (h : Fin n → ℝ) : Prop :=
  (∀ v : Fin n, -1 ≤ h v ∧ h v ≤ 1) ∧ IsEdgeVertexLip Γ (fun v => ℓ v / a) h

/-- The random-sign linear potential functional `T_a(g)`:
maximum of `∑ v, π v * g v * h v` over all `h` satisfying `IsTaFeasible Γ ℓ a h`. -/
noncomputable def TaFunc {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    (ℓ : Fin n → ℝ) (a : ℝ) (g : Fin n → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ h : Fin n → ℝ, IsTaFeasible Γ ℓ a h ∧ r = ∑ v : Fin n, π v * g v * h v }

theorem TaFunc_bddAbove {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    (ℓ : Fin n → ℝ) (a : ℝ) (g : Fin n → ℝ) :
    BddAbove { r : ℝ | ∃ h : Fin n → ℝ, IsTaFeasible Γ ℓ a h ∧
      r = ∑ v : Fin n, π v * g v * h v } := by
  refine ⟨∑ v : Fin n, π v * |g v|, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  apply Finset.sum_le_sum; intro v _
  have habs : |h v| ≤ 1 := abs_le.mpr (hh.1 v)
  have h1 : g v * h v ≤ |g v| * 1 := by
    calc g v * h v ≤ |g v * h v| := le_abs_self _
      _ = |g v| * |h v| := abs_mul _ _
      _ ≤ |g v| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (π.pos v))
  linarith

theorem TaFunc_ge_of_feasible {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    (ℓ : Fin n → ℝ) (a : ℝ) (g h : Fin n → ℝ) (hh : IsTaFeasible Γ ℓ a h) :
    ∑ v : Fin n, π v * g v * h v ≤ TaFunc Γ π ℓ a g :=
  le_csSup (TaFunc_bddAbove Γ π ℓ a g) ⟨h, hh, rfl⟩

theorem TaFunc_nonneg {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {a : ℝ} (ha : 0 < a) (g : Fin n → ℝ) :
    0 ≤ TaFunc Γ π ℓ a g := by
  have h0 : IsTaFeasible Γ ℓ a (fun _ => 0) :=
    ⟨fun _ => ⟨by norm_num, by norm_num⟩,
      fun u v _ => by
        simp only [sub_self, abs_zero]
        exact div_nonneg (add_nonneg (div_nonneg (hℓ u) (le_of_lt ha))
          (div_nonneg (hℓ v) (le_of_lt ha))) (by norm_num)⟩
  simpa using TaFunc_ge_of_feasible Γ π ℓ a g (fun _ => 0) h0

private lemma localRadExpect_add {k : ℕ} (f g : (Fin k → Bool) → ℝ) :
    roundRadExpect k (fun ξ => f ξ + g ξ) = roundRadExpect k f + roundRadExpect k g := by
  unfold roundRadExpect; rw [Finset.sum_add_distrib, add_div]

private lemma localRadExpect_const_mul {k : ℕ} (c : ℝ) (f : (Fin k → Bool) → ℝ) :
    roundRadExpect k (fun ξ => c * f ξ) = c * roundRadExpect k f := by
  unfold roundRadExpect; rw [← Finset.mul_sum, mul_div_assoc]

/-- Exact 2nd moment and 4th moment bound for Rademacher dot products:
`𝔼[⟨ξ, x⟩²] = ‖x‖₂²` and `𝔼[⟨ξ, x⟩⁴] ≤ 3 * ‖x‖₂⁴`. -/
private theorem rademacher_moments {k : ℕ} (x : Fin k → ℝ) :
    roundRadExpect k (fun ξ => (roundRadDot ξ x) ^ 2) = vecNormSq x ∧
    roundRadExpect k (fun ξ => (roundRadDot ξ x) ^ 4) ≤ 3 * (vecNormSq x) ^ 2 := by
  induction k with
  | zero =>
    constructor
    · unfold roundRadExpect roundRadDot vecNormSq; simp
    · unfold roundRadExpect roundRadDot vecNormSq; simp
  | succ k ih =>
    let x' : Fin k → ℝ := fun i => x i.succ
    let c : ℝ := x 0
    have hsplit : ∀ φ : (Fin (k + 1) → Bool) → ℝ,
        roundRadExpect (k + 1) φ =
          (1 / 2 : ℝ) * (roundRadExpect k (fun ξ' => φ (Fin.cons true ξ')) +
            roundRadExpect k (fun ξ' => φ (Fin.cons false ξ'))) := by
      intro φ
      unfold roundRadExpect
      let e : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
        { toFun := fun ξ => (ξ 0, fun i => ξ i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun ξ => by
            funext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨b, ξ'⟩ => Prod.ext rfl (funext fun _ => rfl) }
      rw [Fintype.sum_equiv e φ (fun p => φ (Fin.cons p.1 p.2)) (fun ξ => by
        congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i)]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
      ring
    have hdot : ∀ (b : Bool) (ξ' : Fin k → Bool),
        roundRadDot (Fin.cons b ξ') x = roundRadSign b * c + roundRadDot ξ' x' := by
      intro b ξ'
      unfold roundRadDot
      rw [Fin.sum_univ_succ]
      rfl
    have hnorm : vecNormSq x = c ^ 2 + vecNormSq x' := by
      unfold vecNormSq; rw [Fin.sum_univ_succ]
    obtain ⟨ih2, ih4⟩ := ih x'
    constructor
    · rw [hsplit]
      have hterm : ∀ ξ' : Fin k → Bool,
          (roundRadDot (Fin.cons true ξ') x) ^ 2 + (roundRadDot (Fin.cons false ξ') x) ^ 2 =
            2 * c ^ 2 + 2 * (roundRadDot ξ' x') ^ 2 := by
        intro ξ'
        rw [hdot true ξ', hdot false ξ']
        simp only [roundRadSign, ↓reduceIte, Bool.false_eq_true]
        ring
      rw [← localRadExpect_add]
      have heq : (fun ξ' => (roundRadDot (Fin.cons true ξ') x) ^ 2 +
          (roundRadDot (Fin.cons false ξ') x) ^ 2) =
          (fun ξ' => 2 * c ^ 2 + 2 * (roundRadDot ξ' x') ^ 2) := funext hterm
      rw [heq, localRadExpect_add, roundRadExpect_const, localRadExpect_const_mul, ih2, hnorm]
      ring
    · rw [hsplit]
      have hterm : ∀ ξ' : Fin k → Bool,
          (roundRadDot (Fin.cons true ξ') x) ^ 4 + (roundRadDot (Fin.cons false ξ') x) ^ 4 =
            2 * c ^ 4 + 12 * c ^ 2 * (roundRadDot ξ' x') ^ 2 + 2 * (roundRadDot ξ' x') ^ 4 := by
        intro ξ'
        rw [hdot true ξ', hdot false ξ']
        simp only [roundRadSign, ↓reduceIte, Bool.false_eq_true]
        ring
      rw [← localRadExpect_add]
      have heq : (fun ξ' => (roundRadDot (Fin.cons true ξ') x) ^ 4 +
          (roundRadDot (Fin.cons false ξ') x) ^ 4) =
          (fun ξ' => (2 * c ^ 4 + 12 * c ^ 2 * (roundRadDot ξ' x') ^ 2) +
            2 * (roundRadDot ξ' x') ^ 4) := funext hterm
      rw [heq, localRadExpect_add, localRadExpect_add, roundRadExpect_const,
        localRadExpect_const_mul, localRadExpect_const_mul, ih2, hnorm]
      nlinarith [sq_nonneg c, vecNormSq_nonneg x']

/-- Elementary Khintchine lower bound:
`Real.sqrt (vecNormSq x) / Real.sqrt 3 ≤ roundRadExpect k (fun ξ => |roundRadDot ξ x|)`. -/
theorem ta_rademacher_abs_expect_ge {k : ℕ} (x : Fin k → ℝ) :
    Real.sqrt (vecNormSq x) / Real.sqrt 3 ≤ roundRadExpect k (fun ξ => |roundRadDot ξ x|) := by
  by_cases hx0 : vecNormSq x = 0
  · rw [hx0, Real.sqrt_zero, zero_div]
    unfold roundRadExpect
    exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  · have hpos : 0 < vecNormSq x := lt_of_le_of_ne (vecNormSq_nonneg x) (Ne.symm hx0)
    obtain ⟨hM2, hM4⟩ := rademacher_moments x
    let E1 := roundRadExpect k (fun ξ => |roundRadDot ξ x|)
    let E2 := roundRadExpect k (fun ξ => (roundRadDot ξ x) ^ 2)
    let E3 := roundRadExpect k (fun ξ => |roundRadDot ξ x| ^ 3)
    let E4 := roundRadExpect k (fun ξ => (roundRadDot ξ x) ^ 4)
    have hE1_nn : 0 ≤ E1 := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    have hE2_pos : 0 < E2 := by dsimp only [E2]; linarith
    have hE3_nn : 0 ≤ E3 := div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    -- Cauchy–Schwarz 1: `E2 ^ 2 ≤ E1 * E3`.
    have hcs1 : E2 ^ 2 ≤ E1 * E3 := by
      have hsum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Bool))
        (fun ξ => Real.sqrt |roundRadDot ξ x|)
        (fun ξ => Real.sqrt |roundRadDot ξ x| * |roundRadDot ξ x|)
      have hL : ∑ ξ : Fin k → Bool,
            Real.sqrt |roundRadDot ξ x| * (Real.sqrt |roundRadDot ξ x| * |roundRadDot ξ x|) =
          ∑ ξ : Fin k → Bool, (roundRadDot ξ x) ^ 2 := by
        apply Finset.sum_congr rfl; intro ξ _
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
      have hR1 : ∑ ξ : Fin k → Bool, Real.sqrt |roundRadDot ξ x| ^ 2 =
          ∑ ξ : Fin k → Bool, |roundRadDot ξ x| :=
        Finset.sum_congr rfl fun ξ _ => Real.sq_sqrt (abs_nonneg _)
      have hR2 : ∑ ξ : Fin k → Bool, (Real.sqrt |roundRadDot ξ x| * |roundRadDot ξ x|) ^ 2 =
          ∑ ξ : Fin k → Bool, |roundRadDot ξ x| ^ 3 :=
        Finset.sum_congr rfl fun ξ _ => by
          rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
      rw [hL, hR1, hR2] at hsum
      dsimp only [E1, E2, E3, roundRadExpect]
      rw [div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right hsum (by positivity)
    -- Cauchy–Schwarz 2: `E3 ^ 2 ≤ E2 * E4`.
    have hcs2 : E3 ^ 2 ≤ E2 * E4 := by
      have hsum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Bool))
        (fun ξ => |roundRadDot ξ x|) (fun ξ => (roundRadDot ξ x) ^ 2)
      have hL : ∑ ξ : Fin k → Bool, |roundRadDot ξ x| * (roundRadDot ξ x) ^ 2 =
          ∑ ξ : Fin k → Bool, |roundRadDot ξ x| ^ 3 :=
        Finset.sum_congr rfl fun ξ _ => by rw [← sq_abs (roundRadDot ξ x)]; ring
      have hR1 : ∑ ξ : Fin k → Bool, |roundRadDot ξ x| ^ 2 =
          ∑ ξ : Fin k → Bool, (roundRadDot ξ x) ^ 2 :=
        Finset.sum_congr rfl fun ξ _ => sq_abs _
      have hR2 : ∑ ξ : Fin k → Bool, ((roundRadDot ξ x) ^ 2) ^ 2 =
          ∑ ξ : Fin k → Bool, (roundRadDot ξ x) ^ 4 :=
        Finset.sum_congr rfl fun ξ _ => by ring
      rw [hL, hR1, hR2] at hsum
      dsimp only [E2, E3, E4, roundRadExpect]
      rw [div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right hsum (by positivity)
    -- Combine: `E2 ^ 4 ≤ E1 ^ 2 * E3 ^ 2 ≤ E1 ^ 2 * E2 * E4 ≤ 3 * E1 ^ 2 * E2 ^ 3`.
    have hsq1 : (E2 ^ 2) ^ 2 ≤ (E1 * E3) ^ 2 := pow_le_pow_left₀ (by positivity) hcs1 2
    have h4 : E2 ^ 4 ≤ 3 * E1 ^ 2 * E2 ^ 3 := by
      have h1 : (E1 * E3) ^ 2 = E1 ^ 2 * E3 ^ 2 := mul_pow E1 E3 2
      have h2 : E1 ^ 2 * E3 ^ 2 ≤ E1 ^ 2 * (E2 * E4) :=
        mul_le_mul_of_nonneg_left hcs2 (sq_nonneg E1)
      have h3 : E1 ^ 2 * (E2 * E4) ≤ E1 ^ 2 * (E2 * (3 * E2 ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by dsimp only [E2, E4]; rw [hM2]; exact hM4)
            (le_of_lt hE2_pos))
          (sq_nonneg E1)
      linarith [show (E2 ^ 2) ^ 2 = E2 ^ 4 by ring,
        show E1 ^ 2 * (E2 * (3 * E2 ^ 2)) = 3 * E1 ^ 2 * E2 ^ 3 by ring]
    have hE2_le : E2 ≤ 3 * E1 ^ 2 := by
      have hE2_3 : 0 < E2 ^ 3 := pow_pos hE2_pos 3
      nlinarith only [h4, hE2_3]
    have hsq_goal : (Real.sqrt (vecNormSq x) / Real.sqrt 3) ^ 2 ≤ E1 ^ 2 := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hpos), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      dsimp only [E2] at hE2_le; linarith
    have hs_nn : 0 ≤ Real.sqrt (vecNormSq x) / Real.sqrt 3 := by positivity
    nlinarith only [hsq_goal, hE1_nn, hs_nn]

/-- **Weak-Diameter `β`-Separating Decomposition ⇒ `T_a(ξ)` Expectation Lower Bound**:
for any `κ`-balanced embedding `f` (`1 ≤ κ`, `3 / 4 ≤ normSq π f`, `∀ v, vecNormSq (f v) ≤ κ`),
edge-Lipschitz vertex lengths `ℓ ≥ 0`, `0 < β`, and `HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β`,
at `a := 1 / (20 * β)` we have
`1 / (4 * Real.sqrt κ) ≤ roundRadExpect k (fun ξ => TaFunc Γ π ℓ a (fun v => roundRadDot ξ (f v)))`
(and hence also `≥ 1 / (4 * Real.sqrt (κ * Real.log (20 * κ)))`). -/
theorem separatingDecomp_to_Ta_lower_bound {n k : ℕ} {Γ : SimpleGraph (Fin n)}
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hnorm : (3 / 4 : ℝ) ≤ normSq π f)
    (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2)
    {β : ℝ} (hβ : 0 < β) (hsep : HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) :
    let a : ℝ := 1 / (20 * β)
    1 / (4 * Real.sqrt κ) ≤
      roundRadExpect k (fun ξ => TaFunc Γ π ℓ a (fun v => roundRadDot ξ (f v))) := by
  classical
  intro a
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  obtain ⟨M, K, p, P, hp_nn, hp_sum, hP_diam, hP_sep⟩ := hsep
  -- For each `ω : Fin M` and cluster `c : Fin K`, let `X ω c := ∑_{v : P ω v = c} π v * f v`.
  let clus : Fin M → Fin K → Finset (Fin n) := fun ω c =>
    Finset.univ.filter (fun v => P ω v = c)
  let X : Fin M → Fin K → Fin k → ℝ := fun ω c j =>
    ∑ v ∈ clus ω c, π v * f v j
  -- For each sign vector `ξ`, build the feasible test function `h_ξ`.
  let sgn : (Fin k → Bool) → Fin M → Fin K → ℝ := fun ξ ω c =>
    if 0 ≤ roundRadDot ξ (X ω c) then 1 else -1
  let hTest : (Fin k → Bool) → Fin n → ℝ := fun ξ v =>
    ∑ ω : Fin M, p ω * sgn ξ ω (P ω v)
  have hhTest_feas : ∀ ξ : Fin k → Bool, IsTaFeasible Γ ℓ a (hTest ξ) := by
    intro ξ
    refine ⟨fun v => ?_, fun u v huv => ?_⟩
    · have hlo : -1 ≤ hTest ξ v := by
        dsimp only [hTest]
        have h1 : ∑ ω : Fin M, p ω * (-1 : ℝ) ≤ ∑ ω : Fin M, p ω * sgn ξ ω (P ω v) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (by dsimp only [sgn]; split_ifs <;> norm_num) (hp_nn ω)
        rw [← Finset.sum_mul, hp_sum] at h1; linarith
      have hhi : hTest ξ v ≤ 1 := by
        dsimp only [hTest]
        have h1 : ∑ ω : Fin M, p ω * sgn ξ ω (P ω v) ≤ ∑ ω : Fin M, p ω * (1 : ℝ) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (by dsimp only [sgn]; split_ifs <;> norm_num) (hp_nn ω)
        rw [← Finset.sum_mul, hp_sum] at h1; linarith
      exact ⟨hlo, hhi⟩
    · -- Edge-Lipschitzness: `|hTest ξ u - hTest ξ v| ≤ 2 * Pr[P u ≠ P v] ≤ 20 β (ℓ u + ℓ v)/2`.
      have hdiff : hTest ξ u - hTest ξ v =
          ∑ ω : Fin M, p ω * (sgn ξ ω (P ω u) - sgn ξ ω (P ω v)) := by
        dsimp only [hTest]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      have habs : |hTest ξ u - hTest ξ v| ≤
          2 * ∑ ω ∈ Finset.univ.filter (fun ω : Fin M => P ω u ≠ P ω v), p ω := by
        rw [hdiff]
        calc
          |∑ ω : Fin M, p ω * (sgn ξ ω (P ω u) - sgn ξ ω (P ω v))|
              ≤ ∑ ω : Fin M, |p ω * (sgn ξ ω (P ω u) - sgn ξ ω (P ω v))| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ ω : Fin M, if P ω u ≠ P ω v then 2 * p ω else 0 := by
                apply Finset.sum_le_sum; intro ω _
                by_cases hEq : P ω u = P ω v
                · simp [hEq]
                · rw [if_pos hEq, abs_mul, abs_of_nonneg (hp_nn ω)]
                  have hs2 : |sgn ξ ω (P ω u) - sgn ξ ω (P ω v)| ≤ 2 := by
                    dsimp only [sgn]; split_ifs <;> norm_num
                  nlinarith [hp_nn ω]
          _ = 2 * ∑ ω ∈ Finset.univ.filter (fun ω : Fin M => P ω u ≠ P ω v), p ω := by
                rw [Finset.sum_filter, Finset.mul_sum]
                exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      have hsep_e := HasWeakDiamSeparatingDecomp.edge_sep hℓ (by norm_num : (0 : ℝ) < 1 / 10)
        (le_of_lt hβ) hP_sep huv
      have hrhs_eq : 2 * ((β / (1 / 10 : ℝ)) * ((ℓ u + ℓ v) / 2)) =
          (ℓ u / a + ℓ v / a) / 2 := by
        dsimp only [a]; field_simp [ne_of_gt hβ]; ring
      linarith
  -- Evaluate `∑ v, π v * g_ξ v * hTest ξ v = ∑ ω, p ω * ∑ c, |⟨ξ, X ω c⟩|`.
  have heval : ∀ ξ : Fin k → Bool,
      (∑ v : Fin n, π v * roundRadDot ξ (f v) * hTest ξ v) =
        ∑ ω : Fin M, p ω * ∑ c : Fin K, |roundRadDot ξ (X ω c)| := by
    intro ξ
    have h1 : ∀ v : Fin n, π v * roundRadDot ξ (f v) * hTest ξ v =
        ∑ ω : Fin M, p ω * (π v * roundRadDot ξ (f v) * sgn ξ ω (P ω v)) := by
      intro v; dsimp only [hTest]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ω _
    rw [← Finset.mul_sum]
    congr 1
    -- Partition `Fin n` by `P ω`.
    have hpart : (∑ v : Fin n, π v * roundRadDot ξ (f v) * sgn ξ ω (P ω v)) =
        ∑ c : Fin K, ∑ v ∈ clus ω c, π v * roundRadDot ξ (f v) * sgn ξ ω c := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := P ω) (fun v _ => Finset.mem_univ (P ω v))
        (fun v => π v * roundRadDot ξ (f v) * sgn ξ ω (P ω v))
      rw [← hfib]
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro v hv
      rw [(Finset.mem_filter.mp hv).2]
    rw [hpart]
    apply Finset.sum_congr rfl; intro c _
    have hdot_c : ∑ v ∈ clus ω c, π v * roundRadDot ξ (f v) = roundRadDot ξ (X ω c) := by
      unfold roundRadDot
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      dsimp only [X]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [← Finset.sum_mul, hdot_c]
    dsimp only [sgn]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · push Not at h; rw [mul_neg_one, abs_of_neg h]
  -- For EVERY fixed partition `ω : Fin M`, prove `1 / (2 * √κ) ≤ ∑ c, √(vecNormSq (X ω c))`.
  have hsum_X : ∀ ω : Fin M,
      1 / (2 * Real.sqrt κ) ≤ ∑ c : Fin K, Real.sqrt (vecNormSq (X ω c)) := by
    intro ω
    have hcluster_var : ∀ c : Fin K,
        (∑ u ∈ clus ω c, π u * vecNormSq (f u)) ≤
          Real.sqrt κ * Real.sqrt (vecNormSq (X ω c)) + (1 / 100 : ℝ) * π.measure (clus ω c) := by
      intro c
      by_cases hne : (clus ω c).Nonempty
      · set m_c : ℝ := π.measure (clus ω c)
        have hm_pos : 0 < m_c := π.measure_pos_of_nonempty hne
        let μ_c : Fin k → ℝ := fun j => X ω c j / m_c
        -- Exact variance decomposition: `∑ π u ‖f u‖² = m_c ‖μ_c‖² + ∑ π u ‖f u - μ_c‖²`.
        have hvar_eq : ∑ u ∈ clus ω c, π u * vecNormSq (f u) =
            m_c * vecNormSq μ_c +
              ∑ u ∈ clus ω c, π u * vecNormSq (fun j => f u j - μ_c j) := by
          have hcoord : ∀ j : Fin k,
              ∑ u ∈ clus ω c, π u * (f u j) ^ 2 =
                m_c * (μ_c j) ^ 2 + ∑ u ∈ clus ω c, π u * (f u j - μ_c j) ^ 2 := by
            intro j
            have hexp : ∀ u : Fin n,
                π u * (f u j - μ_c j) ^ 2 =
                  π u * (f u j) ^ 2 - 2 * μ_c j * (π u * f u j) + (μ_c j) ^ 2 * π u :=
              fun _ => by ring
            simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            have hXeq : ∑ u ∈ clus ω c, π u * f u j = m_c * μ_c j := by
              dsimp only [μ_c, X]; field_simp [ne_of_gt hm_pos]
            have hmeq : ∑ u ∈ clus ω c, π u = m_c := rfl
            rw [hXeq, hmeq]; ring
          unfold vecNormSq
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm, Finset.sum_comm (s := clus ω c), ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => hcoord j
        -- Diameter bound: for every `u ∈ clus ω c`, `‖f u - μ_c‖² ≤ 1 / 100`.
        have hdev_le : ∀ u ∈ clus ω c, vecNormSq (fun j => f u j - μ_c j) ≤ 1 / 100 := by
          intro u hu
          have hmean_diff : ∀ j : Fin k,
              f u j - μ_c j = (∑ v ∈ clus ω c, π v * (f u j - f v j)) / m_c := by
            intro j
            have h1 : ∑ v ∈ clus ω c, π v * (f u j - f v j) = m_c * f u j - X ω c j := by
              have hsub : ∀ v, π v * (f u j - f v j) = π v * f u j - π v * f v j := fun _ => by ring
              simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_mul]
              rfl
            rw [h1]; dsimp only [μ_c]; field_simp [ne_of_gt hm_pos]
          -- Jensen / Cauchy–Schwarz per coordinate:
          -- `(f u j - μ_c j)² ≤ (1/m_c) ∑ π v (f u j - f v j)²`.
          have hcoord_le : ∀ j : Fin k,
              (f u j - μ_c j) ^ 2 ≤ (∑ v ∈ clus ω c, π v * (f u j - f v j) ^ 2) / m_c := by
            intro j
            rw [hmean_diff j, div_pow, div_le_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (clus ω c)
              (fun v => Real.sqrt (π v)) (fun v => Real.sqrt (π v) * (f u j - f v j))
            have hL : ∑ v ∈ clus ω c, Real.sqrt (π v) * (Real.sqrt (π v) * (f u j - f v j)) =
                ∑ v ∈ clus ω c, π v * (f u j - f v j) :=
              Finset.sum_congr rfl fun v _ => by
                rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (π.pos v))]
            have hR1 : ∑ v ∈ clus ω c, Real.sqrt (π v) ^ 2 = m_c :=
              Finset.sum_congr rfl fun v _ => Real.sq_sqrt (le_of_lt (π.pos v))
            have hR2 : ∑ v ∈ clus ω c, (Real.sqrt (π v) * (f u j - f v j)) ^ 2 =
                ∑ v ∈ clus ω c, π v * (f u j - f v j) ^ 2 :=
              Finset.sum_congr rfl fun v _ => by
                rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos v))]
            rw [hL, hR1, hR2] at hcs
            nlinarith only [hcs, hm_pos]
          calc
            vecNormSq (fun j => f u j - μ_c j)
                ≤ ∑ j : Fin k, (∑ v ∈ clus ω c, π v * (f u j - f v j) ^ 2) / m_c :=
                  Finset.sum_le_sum fun j _ => hcoord_le j
            _ = (∑ v ∈ clus ω c, π v * sqDist f u v) / m_c := by
                  rw [← Finset.sum_div, Finset.sum_comm]
                  congr 1; apply Finset.sum_congr rfl; intro v _
                  rw [← Finset.mul_sum]; rfl
            _ ≤ (∑ v ∈ clus ω c, π v * (1 / 100 : ℝ)) / m_c := by
                  apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
                  apply Finset.sum_le_sum; intro v hv
                  apply mul_le_mul_of_nonneg_left _ (le_of_lt (π.pos v))
                  have hPu : P ω u = P ω v :=
                    (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
                  obtain ⟨hreach, hd10⟩ := hP_diam ω u v hPu
                  have hsq := sqrt_sqDist_le_vertexDist hf_lip hreach
                  have hle10 : Real.sqrt (sqDist f u v) ≤ 1 / 10 := hsq.trans hd10
                  have hsq2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle10 2
                  rw [Real.sq_sqrt (sqDist_nonneg f u v)] at hsq2
                  linarith
            _ = 1 / 100 := by
                  rw [← Finset.sum_mul]; change m_c * (1 / 100) / m_c = 1 / 100
                  field_simp [ne_of_gt hm_pos]
        -- `‖μ_c‖₂ ≤ √κ` and `m_c * ‖μ_c‖₂² = ‖μ_c‖₂ * ‖X ω c‖₂ ≤ √κ * ‖X ω c‖₂`.
        have hμ_le_κ : vecNormSq μ_c ≤ κ := by
          have h1 : m_c * vecNormSq μ_c ≤ ∑ u ∈ clus ω c, π u * vecNormSq (f u) := by
            have hnn : 0 ≤ ∑ u ∈ clus ω c, π u * vecNormSq (fun j => f u j - μ_c j) :=
              Finset.sum_nonneg fun u _ => mul_nonneg (le_of_lt (π.pos u)) (vecNormSq_nonneg _)
            linarith
          have h2 : ∑ u ∈ clus ω c, π u * vecNormSq (f u) ≤ m_c * κ := by
            calc ∑ u ∈ clus ω c, π u * vecNormSq (f u)
                ≤ ∑ u ∈ clus ω c, π u * κ :=
                  Finset.sum_le_sum fun u _ =>
                    mul_le_mul_of_nonneg_left (hbound u) (le_of_lt (π.pos u))
              _ = m_c * κ := by rw [← Finset.sum_mul]; rfl
          nlinarith only [h1, h2, hm_pos]
        have hX_norm : m_c * Real.sqrt (vecNormSq μ_c) = Real.sqrt (vecNormSq (X ω c)) := by
          have heq : vecNormSq (X ω c) = m_c ^ 2 * vecNormSq μ_c := by
            unfold vecNormSq; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            dsimp only [μ_c]; field_simp [ne_of_gt hm_pos]
          rw [heq, Real.sqrt_mul (sq_nonneg m_c), Real.sqrt_sq (le_of_lt hm_pos)]
        have hmμ_le : m_c * vecNormSq μ_c ≤ Real.sqrt κ * Real.sqrt (vecNormSq (X ω c)) := by
          rw [← hX_norm]
          have h1 : Real.sqrt (vecNormSq μ_c) ≤ Real.sqrt κ := Real.sqrt_le_sqrt hμ_le_κ
          have h2 : vecNormSq μ_c = Real.sqrt (vecNormSq μ_c) * Real.sqrt (vecNormSq μ_c) :=
            (Real.mul_self_sqrt (vecNormSq_nonneg μ_c)).symm
          have h3 : m_c * (Real.sqrt (vecNormSq μ_c) * Real.sqrt (vecNormSq μ_c)) ≤
              m_c * (Real.sqrt κ * Real.sqrt (vecNormSq μ_c)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) (le_of_lt hm_pos)
          calc m_c * vecNormSq μ_c
              = m_c * (Real.sqrt (vecNormSq μ_c) * Real.sqrt (vecNormSq μ_c)) := by rw [← h2]
            _ ≤ m_c * (Real.sqrt κ * Real.sqrt (vecNormSq μ_c)) := h3
            _ = Real.sqrt κ * (m_c * Real.sqrt (vecNormSq μ_c)) := by ring
        have hdev_sum : ∑ u ∈ clus ω c, π u * vecNormSq (fun j => f u j - μ_c j) ≤
            (1 / 100 : ℝ) * m_c := by
          calc ∑ u ∈ clus ω c, π u * vecNormSq (fun j => f u j - μ_c j)
              ≤ ∑ u ∈ clus ω c, π u * (1 / 100 : ℝ) :=
                Finset.sum_le_sum fun u hu =>
                  mul_le_mul_of_nonneg_left (hdev_le u hu) (le_of_lt (π.pos u))
            _ = (1 / 100 : ℝ) * m_c := by
                rw [← Finset.sum_mul]
                change m_c * (1 / 100 : ℝ) = (1 / 100 : ℝ) * m_c; ring
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne]; unfold ProbMeasure.measure
        simp only [Finset.sum_empty, mul_zero, add_zero]
        positivity
    have hsum_all : normSq π f ≤
        Real.sqrt κ * (∑ c : Fin K, Real.sqrt (vecNormSq (X ω c))) + 1 / 100 := by
      have hfib1 : normSq π f = ∑ c : Fin K, ∑ u ∈ clus ω c, π u * vecNormSq (f u) := by
        unfold normSq
        exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := P ω) (fun v _ => Finset.mem_univ (P ω v)) (fun u => π u * vecNormSq (f u))).symm
      have hfib2 : ∑ c : Fin K, π.measure (clus ω c) = 1 := by
        unfold ProbMeasure.measure
        have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := P ω) (fun v _ => Finset.mem_univ (P ω v)) (fun u => π u)
        rw [this]; exact π.sum_eq_one
      calc normSq π f
          = ∑ c : Fin K, ∑ u ∈ clus ω c, π u * vecNormSq (f u) := hfib1
        _ ≤ ∑ c : Fin K,
              (Real.sqrt κ * Real.sqrt (vecNormSq (X ω c)) +
                (1 / 100 : ℝ) * π.measure (clus ω c)) :=
            Finset.sum_le_sum fun c _ => hcluster_var c
        _ = Real.sqrt κ * (∑ c : Fin K, Real.sqrt (vecNormSq (X ω c))) + 1 / 100 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hfib2, mul_one]
    have hsκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by linarith)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt κ)]
    linarith
  -- Combine expectation over `ξ` using `rademacher_abs_expect_ge`!
  have hexp_ge : 1 / (4 * Real.sqrt κ) ≤
      roundRadExpect k (fun ξ => ∑ v : Fin n, π v * roundRadDot ξ (f v) * hTest ξ v) := by
    simp_rw [heval]
    have hswap : roundRadExpect k
          (fun ξ => ∑ ω : Fin M, p ω * ∑ c : Fin K, |roundRadDot ξ (X ω c)|) =
        ∑ ω : Fin M, p ω * ∑ c : Fin K, roundRadExpect k (fun ξ => |roundRadDot ξ (X ω c)|) := by
      unfold roundRadExpect
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl; intro ω _
      rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm, Finset.sum_div]
    rw [hswap]
    have hinner : ∀ ω : Fin M,
        1 / (2 * Real.sqrt 3 * Real.sqrt κ) ≤
          ∑ c : Fin K, roundRadExpect k (fun ξ => |roundRadDot ξ (X ω c)|) := by
      intro ω
      calc 1 / (2 * Real.sqrt 3 * Real.sqrt κ)
          = (1 / (2 * Real.sqrt κ)) / Real.sqrt 3 := by ring
        _ ≤ (∑ c : Fin K, Real.sqrt (vecNormSq (X ω c))) / Real.sqrt 3 :=
            div_le_div_of_nonneg_right (hsum_X ω) (Real.sqrt_nonneg 3)
        _ = ∑ c : Fin K, Real.sqrt (vecNormSq (X ω c)) / Real.sqrt 3 := Finset.sum_div _ _ _
        _ ≤ ∑ c : Fin K, roundRadExpect k (fun ξ => |roundRadDot ξ (X ω c)|) :=
            Finset.sum_le_sum fun c _ => ta_rademacher_abs_expect_ge (X ω c)
    have htot : 1 / (2 * Real.sqrt 3 * Real.sqrt κ) ≤
        ∑ ω : Fin M, p ω * ∑ c : Fin K, roundRadExpect k (fun ξ => |roundRadDot ξ (X ω c)|) := by
      calc 1 / (2 * Real.sqrt 3 * Real.sqrt κ)
          = ∑ ω : Fin M, p ω * (1 / (2 * Real.sqrt 3 * Real.sqrt κ)) := by
            rw [← Finset.sum_mul, hp_sum, one_mul]
        _ ≤ ∑ ω : Fin M, p ω * ∑ c : Fin K, roundRadExpect k (fun ξ => |roundRadDot ξ (X ω c)|) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hinner ω) (hp_nn ω)
    have h3lt4 : 2 * Real.sqrt 3 ≤ 4 := by
      have hsq : Real.sqrt 3 ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have hsκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by linarith)
    have h4le : 1 / (4 * Real.sqrt κ) ≤ 1 / (2 * Real.sqrt 3 * Real.sqrt κ) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact h4le.trans htot
  exact hexp_ge.trans (radExpect_mono fun ξ =>
    TaFunc_ge_of_feasible Γ π ℓ a (fun v => roundRadDot ξ (f v)) (hTest ξ) (hhTest_feas ξ))

/-- Layer-cake threshold sweep for any feasible potential `h : Fin n → [-1, 1]` with
`IsEdgeVertexLip Γ y h` and centred score `g` (`∑ v, π v * g v = 0`):
if `0 < γ₀ ≤ ∑ v, π v * g v * h v` and `Q := ∑ v, π v * (g v) ^ 2 > 0`, then there exists
`θ ∈ (0, 1)` such that `S := threshS ((h + 1) / 2) (y / 2) θ` has
`|S| ≤ (2 * √Q / γ₀) * ∑ v, y v` and every component of `Γ - S` has `π`-mass
`≤ 1 - γ₀ ^ 2 / (16 * Q)`. -/
theorem Ta_layerCake_threshold_sweep {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    {g h y : Fin n → ℝ} (hg_cent : ∑ v : Fin n, π v * g v = 0)
    (hh_box : ∀ v : Fin n, -1 ≤ h v ∧ h v ≤ 1)
    (hy_nn : ∀ v : Fin n, 0 ≤ y v) (hLip : IsEdgeVertexLip Γ y h)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hval : γ₀ ≤ ∑ v : Fin n, π v * g v * h v) :
    let Q : ℝ := ∑ v : Fin n, π v * (g v) ^ 2
    0 < Q ∧
    HasComponentSeparator Γ π ((2 * Real.sqrt Q / γ₀) * ∑ v : Fin n, y v)
      (1 - γ₀ ^ 2 / (16 * Q)) := by
  classical
  intro Q
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun v _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _)
  -- Cauchy–Schwarz upper bound: `|∑_{v ∈ U} π v * g v| ≤ √(π.measure U) * √Q`.
  have hcs_set : ∀ U : Finset (Fin n),
      |∑ v ∈ U, π v * g v| ≤ Real.sqrt (π.measure U) * Real.sqrt Q := by
    intro U
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq U
      (fun v => Real.sqrt (π v)) (fun v => Real.sqrt (π v) * g v)
    have hL : ∑ v ∈ U, Real.sqrt (π v) * (Real.sqrt (π v) * g v) = ∑ v ∈ U, π v * g v :=
      Finset.sum_congr rfl fun v _ => by rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (π.pos v))]
    have hR1 : ∑ v ∈ U, Real.sqrt (π v) ^ 2 = π.measure U :=
      Finset.sum_congr rfl fun v _ => Real.sq_sqrt (le_of_lt (π.pos v))
    have hR2 : ∑ v ∈ U, (Real.sqrt (π v) * g v) ^ 2 = ∑ v ∈ U, π v * (g v) ^ 2 :=
      Finset.sum_congr rfl fun v _ => by rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos v))]
    rw [hL, hR1, hR2] at hcs
    have hsub : ∑ v ∈ U, π v * (g v) ^ 2 ≤ Q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
        (fun v _ _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _))
    have hsq : |∑ v ∈ U, π v * g v| ^ 2 ≤ (Real.sqrt (π.measure U) * Real.sqrt Q) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (π.measure_nonneg U), Real.sq_sqrt hQ_nn]
      exact hcs.trans (mul_le_mul_of_nonneg_left hsub (π.measure_nonneg U))
    nlinarith [abs_nonneg (∑ v ∈ U, π v * g v),
      mul_nonneg (Real.sqrt_nonneg (π.measure U)) (Real.sqrt_nonneg Q)]
  have hQ_pos : 0 < Q := by
    by_contra hQ0
    have hQe : Q = 0 := le_antisymm (not_lt.mp hQ0) hQ_nn
    have hg0 : ∀ v : Fin n, g v = 0 := fun v => by
      have h1 : π v * (g v) ^ 2 ≤ Q :=
        Finset.single_le_sum (fun w _ => mul_nonneg (le_of_lt (π.pos w)) (sq_nonneg _))
          (Finset.mem_univ v)
      have h2 : (g v) ^ 2 = 0 := by nlinarith [π.pos v, sq_nonneg (g v)]
      exact sq_eq_zero_iff.mp h2
    have hsum0 : ∑ v : Fin n, π v * g v * h v = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [hg0 v]; ring
    linarith
  refine ⟨hQ_pos, ?_⟩
  -- Shift `h01 v := (h v + 1) / 2 ∈ [0, 1]`, `y2 v := y v / 2`.
  let h01 : Fin n → ℝ := fun v => (h v + 1) / 2
  let y2 : Fin n → ℝ := fun v => y v / 2
  have hh01_01 : ∀ v, 0 ≤ h01 v ∧ h01 v ≤ 1 := fun v => by
    dsimp only [h01]; constructor <;> linarith [(hh_box v).1, (hh_box v).2]
  have hy2_nn : ∀ v, 0 ≤ y2 v := fun v => by dsimp only [y2]; linarith [hy_nn v]
  have hLip2 : IsEdgeVertexLip Γ y2 h01 := fun u v huv => by
    have h1 := hLip u v huv
    have hdiff : h01 u - h01 v = (h u - h v) / 2 := by dsimp only [h01]; ring
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [y2]; linarith
  have hsum_h01 : γ₀ / 2 ≤ ∑ v : Fin n, π v * g v * h01 v := by
    have heq : ∑ v : Fin n, π v * g v * h01 v =
        (1 / 2 : ℝ) * (∑ v : Fin n, π v * g v * h v) + (1 / 2 : ℝ) * (∑ v : Fin n, π v * g v) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by dsimp only [h01]; ring
    rw [heq, hg_cent, mul_zero, add_zero]; linarith
  -- Build sorted breakpoint set `P` in `[0, 1]` containing `0`, `1`, all `h01 v`, and all
  -- `h01 v ± y2 v / 2` clipped to `[0, 1]`.
  let P : Finset ℝ :=
    ({0, 1} ∪ Finset.univ.image h01 ∪
      Finset.univ.image (fun v => h01 v - y2 v / 2) ∪
      Finset.univ.image (fun v => h01 v + y2 v / 2)).filter (fun t => 0 ≤ t ∧ t ≤ 1)
  have h0P : (0 : ℝ) ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_self 0 {1}))), le_rfl, by norm_num⟩
  have h1P : (1 : ℝ) ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)))), by norm_num, le_rfl⟩
  have hP_card : 2 ≤ P.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ P := fun t ht => by
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact h0P
      · rw [Finset.mem_singleton.mp ht']; exact h1P
    have h2 : ({0, 1} : Finset ℝ).card = 2 := by norm_num
    linarith [Finset.card_le_card hsub]
  let M : ℕ := P.card
  let x : Fin M ↪o ℝ := P.orderEmbOfFin rfl
  have hx_mem : ∀ i : Fin M, x i ∈ P := fun i => Finset.orderEmbOfFin_mem P rfl i
  have hmem_x : ∀ t ∈ P, ∃ i : Fin M, x i = t := fun t ht => by
    have h := (Finset.range_orderEmbOfFin P rfl).symm ▸ Finset.mem_coe.mpr ht
    exact Set.mem_range.mp h
  let L_end : Fin (M - 1) → ℝ := fun i => x ⟨i.val, by omega⟩
  let R_end : Fin (M - 1) → ℝ := fun i => x ⟨i.val + 1, by omega⟩
  let mid : Fin (M - 1) → ℝ := fun i => (L_end i + R_end i) / 2
  have hlen_pos : ∀ i : Fin (M - 1), 0 < R_end i - L_end i := fun i => by
    have hlt : L_end i < R_end i := x.strictMono (show (⟨i.val, by omega⟩ : Fin M) <
      ⟨i.val + 1, by omega⟩ from Nat.lt_succ_self i.val)
    linarith
  have hx0 : x ⟨0, by omega⟩ = 0 := by
    obtain ⟨i0, hi0⟩ := hmem_x 0 h0P
    exact le_antisymm (hi0 ▸ x.monotone (Nat.zero_le i0.val)) (Finset.mem_filter.mp (hx_mem _)).2.1
  have hxlast : x ⟨M - 1, by omega⟩ = 1 := by
    obtain ⟨i1, hi1⟩ := hmem_x 1 h1P
    exact le_antisymm (Finset.mem_filter.mp (hx_mem _)).2.2
      (hi1 ▸ x.monotone (show i1.val ≤ M - 1 by omega))
  -- Exact telescoping helper over subintervals of `x`.
  have htel : ∀ (p q : Fin M), p ≤ q →
      (∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
        (fun i => x p ≤ L_end i ∧ R_end i ≤ x q), (R_end i - L_end i)) = x q - x p := by
    intro p q hpq
    have hfilt : (Finset.univ : Finset (Fin (M - 1))).filter
        (fun i => x p ≤ L_end i ∧ R_end i ≤ x q) =
        (Finset.univ : Finset (Fin (M - 1))).filter (fun i => p.val ≤ i.val ∧ i.val < q.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, L_end, R_end, x.le_iff_le]
      change (p.val ≤ i.val ∧ i.val + 1 ≤ q.val) ↔ (p.val ≤ i.val ∧ i.val < q.val)
      omega
    rw [hfilt]
    have hrec : ∀ (a b : ℕ) (_hab : a ≤ b) (hb : b < M),
        (∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter (fun i => a ≤ i.val ∧ i.val < b),
          (R_end i - L_end i)) = x ⟨b, hb⟩ - x ⟨a, by omega⟩ := by
      intro a b
      induction b with
      | zero =>
        intro hab _
        have ha0 : a = 0 := by omega
        subst ha0; simp
      | succ b ihb =>
        intro hab hb
        rcases eq_or_lt_of_le hab with rfl | hlt
        · have hemp : (Finset.univ : Finset (Fin (M - 1))).filter
              (fun i => b + 1 ≤ i.val ∧ i.val < b + 1) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]; omega
          rw [hemp, Finset.sum_empty, sub_self]
        · let ib : Fin (M - 1) := ⟨b, by omega⟩
          have hsp : (Finset.univ : Finset (Fin (M - 1))).filter
              (fun i => a ≤ i.val ∧ i.val < b + 1) =
              insert ib ((Finset.univ : Finset (Fin (M - 1))).filter
                (fun i => a ≤ i.val ∧ i.val < b)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, ib]; omega
          have hni : ib ∉ (Finset.univ : Finset (Fin (M - 1))).filter
              (fun i => a ≤ i.val ∧ i.val < b) := by simp [ib]
          rw [hsp, Finset.sum_insert hni, ihb (by omega) (by omega)]
          dsimp only [ib, L_end, R_end]; ring
    exact hrec p.val q.val hpq q.isLt
  have hstep : ∀ (i : Fin (M - 1)) (t : ℝ), t ∈ P → L_end i < t → R_end i ≤ t := by
    intro i t ht hlt
    obtain ⟨j, rfl⟩ := hmem_x t ht
    have hij : i.val < j.val := x.lt_iff_lt.mp hlt
    exact x.monotone (show i.val + 1 ≤ j.val by omega)
  -- (1) Exact layer-cake integral:
  -- `∑ i, (R_end i - L_end i) * (∑_{v : mid i < h01 v} π v g v) = ∑ π v g v h01 v`.
  have hlayer : ∑ i : Fin (M - 1), (R_end i - L_end i) *
      (∑ v ∈ Finset.univ.filter (fun v : Fin n => mid i < h01 v), π v * g v) =
      ∑ v : Fin n, π v * g v * h01 v := by
    have hswap : (∑ i : Fin (M - 1), (R_end i - L_end i) *
        (∑ v ∈ Finset.univ.filter (fun v : Fin n => mid i < h01 v), π v * g v)) =
        ∑ v : Fin n, π v * g v *
          ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter (fun i => mid i < h01 v),
            (R_end i - L_end i) := by
      have h1 : ∀ i : Fin (M - 1), (R_end i - L_end i) *
            (∑ v ∈ Finset.univ.filter (fun v : Fin n => mid i < h01 v), π v * g v) =
          ∑ v : Fin n, if mid i < h01 v then (R_end i - L_end i) * (π v * g v) else 0 := by
        intro i; rw [Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      simp_rw [h1]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      rw [Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hswap]
    apply Finset.sum_congr rfl; intro v _
    congr 1
    have hvP : h01 v ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem h01 (Finset.mem_univ v)))), (hh01_01 v).1, (hh01_01 v).2⟩
    obtain ⟨jv, hjv⟩ := hmem_x (h01 v) hvP
    have hfilt : (Finset.univ : Finset (Fin (M - 1))).filter (fun i => mid i < h01 v) =
        (Finset.univ : Finset (Fin (M - 1))).filter
          (fun i => x ⟨0, by omega⟩ ≤ L_end i ∧ R_end i ≤ x jv) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx0, hjv]
      have hLi : 0 ≤ L_end i := (Finset.mem_filter.mp (hx_mem _)).2.1
      have hgap := hlen_pos i
      constructor
      · intro hm
        refine ⟨hLi, ?_⟩
        by_contra hgt; push Not at hgt
        have h1 := hstep i (h01 v) hvP (by dsimp only [mid] at hm; linarith)
        linarith
      · rintro ⟨_, hR⟩; dsimp only [mid]; linarith
    rw [hfilt, htel ⟨0, by omega⟩ jv (Nat.zero_le _), hx0, hjv, sub_zero]
  -- (2) Total separator integral:
  -- `∑ i, (R_end i - L_end i) * |threshS h01 y2 (mid i)| ≤ ∑ v, y2 v`.
  have hsep_int : ∑ i : Fin (M - 1), (R_end i - L_end i) *
      ((threshS h01 y2 (mid i)).card : ℝ) ≤ ∑ v : Fin n, y2 v := by
    have hper_v : ∀ v : Fin n,
        (∑ i : Fin (M - 1),
          if v ∈ threshS h01 y2 (mid i) then R_end i - L_end i else 0) ≤ y2 v := by
      intro v
      let loV : ℝ := max 0 (h01 v - y2 v / 2)
      let hiV : ℝ := min 1 (h01 v + y2 v / 2)
      have hloP : loV ∈ P := by
        dsimp only [loV]
        rcases le_total 0 (h01 v - y2 v / 2) with h1 | h1
        · rw [max_eq_right h1]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ v))),
             h1, by linarith [(hh01_01 v).2, hy2_nn v]⟩
        · rw [max_eq_left h1]; exact h0P
      have hhiP : hiV ∈ P := by
        dsimp only [hiV]
        rcases le_total 1 (h01 v + y2 v / 2) with h1 | h1
        · rw [min_eq_left h1]; exact h1P
        · rw [min_eq_right h1]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)),
             by linarith [(hh01_01 v).1, hy2_nn v], h1⟩
      obtain ⟨pV, hpV⟩ := hmem_x loV hloP
      obtain ⟨qV, hqV⟩ := hmem_x hiV hhiP
      have hlo_le_hi : loV ≤ hiV := by
        dsimp only [loV, hiV]
        exact max_le (le_min (by norm_num) (by linarith [(hh01_01 v).1, hy2_nn v]))
          (le_min (by linarith [(hh01_01 v).2, hy2_nn v]) (by linarith [hy2_nn v]))
      have hsub : (∑ i : Fin (M - 1),
            if v ∈ threshS h01 y2 (mid i) then R_end i - L_end i else 0) ≤
          ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
            (fun i => x pV ≤ L_end i ∧ R_end i ≤ x qV), (R_end i - L_end i) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => le_of_lt (hlen_pos i))
        intro i hi
        have hvS := abs_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
        have hLi0 : 0 ≤ L_end i := (Finset.mem_filter.mp (hx_mem _)).2.1
        have hRi1 : R_end i ≤ 1 := (Finset.mem_filter.mp (hx_mem _)).2.2
        have hgap := hlen_pos i
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
        · rw [hpV]; apply max_le hLi0
          by_contra hlt; push Not at hlt
          have hmP : h01 v - y2 v / 2 ∈ P := Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ v))),
             by linarith, by linarith [(hh01_01 v).2, hy2_nn v]⟩
          have h1 := hstep i (h01 v - y2 v / 2) hmP hlt
          dsimp only [mid] at hvS; linarith
        · rw [hqV]; apply le_min hRi1
          by_contra hgt; push Not at hgt
          have hmP : h01 v + y2 v / 2 ∈ P := Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)),
             by linarith [(hh01_01 v).1, hy2_nn v], by linarith⟩
          have h1 := hstep i (h01 v + y2 v / 2) hmP (by dsimp only [mid] at hvS; linarith)
          linarith
      have htelV := htel pV qV (x.le_iff_le.mp (by rw [hpV, hqV]; exact hlo_le_hi))
      rw [hpV, hqV] at htelV hsub
      have hdiff : hiV - loV ≤ y2 v := by
        dsimp only [loV, hiV]
        linarith [min_le_right 1 (h01 v + y2 v / 2), le_max_right 0 (h01 v - y2 v / 2)]
      linarith
    have hrew : ∑ i : Fin (M - 1), (R_end i - L_end i) * ((threshS h01 y2 (mid i)).card : ℝ) =
        ∑ v : Fin n, ∑ i : Fin (M - 1),
          if v ∈ threshS h01 y2 (mid i) then R_end i - L_end i else 0 := by
      have hrow : ∀ i : Fin (M - 1),
          (R_end i - L_end i) * ((threshS h01 y2 (mid i)).card : ℝ) =
            ∑ v : Fin n, if v ∈ threshS h01 y2 (mid i) then R_end i - L_end i else 0 := by
        intro i
        have hf : Finset.univ.filter (fun v => v ∈ threshS h01 y2 (mid i)) =
            threshS h01 y2 (mid i) := by
          ext v; simp
        rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_comm]
      simp_rw [hrow]; exact Finset.sum_comm
    rw [hrew]; exact Finset.sum_le_sum fun v _ => hper_v v
  -- Total length `∑ i, (R_end i - L_end i) = 1`.
  have hsum_len : ∑ i : Fin (M - 1), (R_end i - L_end i) = 1 := by
    have h1 := htel ⟨0, by omega⟩ ⟨M - 1, by omega⟩ (Nat.zero_le _)
    have hfilt : (Finset.univ : Finset (Fin (M - 1))).filter
        (fun i => x ⟨0, by omega⟩ ≤ L_end i ∧ R_end i ≤ x ⟨M - 1, by omega⟩) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx0, hxlast, iff_true]
      exact ⟨(Finset.mem_filter.mp (hx_mem _)).2.1, (Finset.mem_filter.mp (hx_mem _)).2.2⟩
    rw [hfilt, hx0, hxlast, sub_zero] at h1
    exact h1
  -- Case split on `∑ v, y v = 0` vs `0 < ∑ v, y v`.
  set Ly : ℝ := ∑ v : Fin n, y v
  have hLy_nn : 0 ≤ Ly := Finset.sum_nonneg fun v _ => hy_nn v
  have hsum_y2 : ∑ v : Fin n, y2 v = Ly / 2 := by
    dsimp only [y2, Ly]; rw [← Finset.sum_div]
  let lam_cut : ℝ := if Ly = 0 then 0 else γ₀ / (2 * Ly)
  have hlam_nn : 0 ≤ lam_cut := by dsimp only [lam_cut]; split_ifs <;> positivity
  have hlam_prod : lam_cut * (∑ v : Fin n, y2 v) ≤ γ₀ / 4 := by
    rw [hsum_y2]; dsimp only [lam_cut]
    split_ifs with h0
    · rw [h0]; linarith
    · field_simp [h0]; norm_num
  -- Pigeonhole over `i : Fin (M - 1)`: some `i₀` achieves
  -- `(∑_{v : mid i₀ < h01 v} π v g v) - lam_cut * |threshS h01 y2 (mid i₀)| ≥ γ₀ / 4`.
  have hex_i : ∃ i : Fin (M - 1),
      γ₀ / 4 ≤ (∑ v ∈ Finset.univ.filter (fun v : Fin n => mid i < h01 v), π v * g v) -
        lam_cut * ((threshS h01 y2 (mid i)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ i : Fin (M - 1), (R_end i - L_end i) *
          ((∑ v ∈ Finset.univ.filter (fun v : Fin n => mid i < h01 v), π v * g v) -
            lam_cut * ((threshS h01 y2 (mid i)).card : ℝ)) <
        ∑ i : Fin (M - 1), (R_end i - L_end i) * (γ₀ / 4) :=
      Finset.sum_lt_sum_of_nonempty
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i _ => mul_lt_mul_of_pos_left (hall i) (hlen_pos i))
    have hR : ∑ i : Fin (M - 1), (R_end i - L_end i) * (γ₀ / 4) = γ₀ / 4 := by
      rw [← Finset.sum_mul, hsum_len, one_mul]
    have hL : ∑ i : Fin (M - 1), (R_end i - L_end i) *
          ((∑ v ∈ Finset.univ.filter (fun v : Fin n => mid i < h01 v), π v * g v) -
            lam_cut * ((threshS h01 y2 (mid i)).card : ℝ)) =
        (∑ v : Fin n, π v * g v * h01 v) -
          lam_cut * ∑ i : Fin (M - 1),
            (R_end i - L_end i) * ((threshS h01 y2 (mid i)).card : ℝ) := by
      have hsp : ∀ i : Fin (M - 1), (R_end i - L_end i) *
            ((∑ v ∈ Finset.univ.filter (fun v : Fin n => mid i < h01 v), π v * g v) -
              lam_cut * ((threshS h01 y2 (mid i)).card : ℝ)) =
          (R_end i - L_end i) *
            (∑ v ∈ Finset.univ.filter (fun v : Fin n => mid i < h01 v), π v * g v) -
          lam_cut * ((R_end i - L_end i) * ((threshS h01 y2 (mid i)).card : ℝ)) := fun _ => by ring
      simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, hlayer]
    have hbound_cut := mul_le_mul_of_nonneg_left hsep_int hlam_nn
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_i
  let θ := mid i₀
  let S := threshS h01 y2 θ
  let U := Finset.univ.filter (fun v : Fin n => θ < h01 v)
  refine ⟨S, ?_, fun c => ?_⟩
  · -- Cut size bound: `|S| ≤ (2 * √Q / γ₀) * Ly`.
    by_cases hLy0 : Ly = 0
    · -- Every `y v = 0`, so `v ∈ S` implies `h01 v = θ = mid i₀`, impossible since `h01 v ∈ P`!
      have hy0 : ∀ v : Fin n, y2 v = 0 := fun v => by
        have h1 : y v ≤ Ly := Finset.single_le_sum (fun w _ => hy_nn w) (Finset.mem_univ v)
        dsimp only [y2]; linarith [hy_nn v]
      have hS0 : S = ∅ := by
        ext v; simp only [S, threshS, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rw [hy0 v, zero_div, abs_le]
        intro ⟨h1, h2⟩
        have hEq : h01 v = θ := by linarith
        have hvP : h01 v ∈ P := Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem h01 (Finset.mem_univ v)))), (hh01_01 v).1, (hh01_01 v).2⟩
        have hgap := hlen_pos i₀
        have hst := hstep i₀ (h01 v) hvP (by dsimp only [θ, mid] at hEq; linarith)
        dsimp only [θ, mid] at hEq; linarith
      rw [hS0, Finset.card_empty, Nat.cast_zero, hLy0, mul_zero]
    · have hLy_pos : 0 < Ly := lt_of_le_of_ne hLy_nn (Ne.symm hLy0)
      have hU_le : ∑ v ∈ U, π v * g v ≤ Real.sqrt Q := by
        have h1 := (le_abs_self _).trans (hcs_set U)
        have h2 : Real.sqrt (π.measure U) ≤ 1 := by
          rw [Real.sqrt_le_one]; exact π.measure_le_one U
        nlinarith [Real.sqrt_nonneg Q]
      have hlam_eq : lam_cut = γ₀ / (2 * Ly) := if_neg hLy0
      rw [hlam_eq] at hi₀
      have hS_le : (γ₀ * (S.card : ℝ)) / (2 * Ly) ≤ Real.sqrt Q := by
        have h1 : (γ₀ / (2 * Ly)) * (S.card : ℝ) ≤ Real.sqrt Q := by linarith
        rwa [div_mul_eq_mul_div] at h1
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Ly)).mp hS_le
      rw [show 2 * Real.sqrt Q / γ₀ * Ly = (2 * Ly * Real.sqrt Q) / γ₀ by ring,
        le_div_iff₀ hγ₀]
      linarith
  · -- Component balance bound: `π.measure (compVerts Γ S c) ≤ 1 - γ₀ ^ 2 / (16 * Q)`.
    have hU_ge : γ₀ / 4 ≤ ∑ v ∈ U, π v * g v := by
      have hnn : 0 ≤ lam_cut * (S.card : ℝ) := mul_nonneg hlam_nn (Nat.cast_nonneg _)
      linarith
    have hUc_eq : ∑ v ∈ Uᶜ, π v * g v = -(∑ v ∈ U, π v * g v) := by
      have hsp : (∑ v ∈ U, π v * g v) + (∑ v ∈ Uᶜ, π v * g v) = ∑ v : Fin n, π v * g v := by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      linarith
    have hU_mass : γ₀ ^ 2 / (16 * Q) ≤ π.measure U := by
      have h1 := hU_ge.trans ((le_abs_self _).trans (hcs_set U))
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, Real.sq_sqrt (π.measure_nonneg U), Real.sq_sqrt hQ_nn] at hsq
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * Q)]
      linarith
    have hUc_mass : γ₀ ^ 2 / (16 * Q) ≤ π.measure Uᶜ := by
      have h1 : γ₀ / 4 ≤ |∑ v ∈ Uᶜ, π v * g v| := by
        rw [hUc_eq, abs_neg]; exact hU_ge.trans (le_abs_self _)
      have h2 := h1.trans (hcs_set Uᶜ)
      have hsq := pow_le_pow_left₀ (by positivity) h2 2
      rw [mul_pow, Real.sq_sqrt (π.measure_nonneg Uᶜ), Real.sq_sqrt hQ_nn] at hsq
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * Q)]
      linarith
    -- Every component of `Γ - S` lies in `threshA h01 y2 θ ⊆ Uᶜ` or `threshB h01 y2 θ ⊆ U`!
    obtain ⟨hAS, hAB, hSB, huniv, hnoEdge⟩ := thresh_partition Γ hy2_nn hLip2 θ
    rcases compVerts_subset_left_or_right Γ hAS hAB hSB huniv hnoEdge c with hsubA | hsubB
    · have hAUc : threshA h01 y2 θ ⊆ Uᶜ := by
        intro v hv
        rw [Finset.mem_compl]; intro hvU
        have h1 := (Finset.mem_filter.mp hv).2
        have h2 := (Finset.mem_filter.mp hvU).2
        linarith [hy2_nn v]
      have h1 : π.measure (compVerts Γ S c) ≤ π.measure Uᶜ :=
        Finset.sum_le_sum_of_subset_of_nonneg (hsubA.trans hAUc)
          (fun v _ _ => le_of_lt (π.pos v))
      rw [π.measure_compl U] at h1; linarith
    · have hBU : threshB h01 y2 θ ⊆ U := by
        intro v hv
        have h1 := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by linarith [hy2_nn v]⟩
      have h1 : π.measure (compVerts Γ S c) ≤ π.measure U :=
        Finset.sum_le_sum_of_subset_of_nonneg (hsubB.trans hBU)
          (fun v _ _ => le_of_lt (π.pos v))
      have h2 : π.measure U = 1 - π.measure Uᶜ := by linarith [π.measure_add_compl U]
      linarith

/-- **Main `T_a(ξ)` Rounding Theorem from Weak-Diameter `β`-Separating Decomposition**:
for any `κ`-balanced embedding `f` (`1 ≤ κ`, `IsCentred π f`, `3 / 4 ≤ normSq π f ≤ 5 / 4`,
`∀ v, vecNormSq (f v) ≤ κ`), edge-Lipschitz `ℓ ≥ 0`, and
`HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β` (`0 < β`), `(Γ, π)` admits a
`(1 - 1 / (1024 * κ))`-component separator of size at most
`320 * β * Real.sqrt κ * ∑ v, ℓ v` (and hence also
`≤ 320 * β * Real.sqrt (κ * Real.log (20 * κ)) * ∑ v, ℓ v`). -/
theorem Ta_rounding_of_separatingDecomp {n k : ℕ} {Γ : SimpleGraph (Fin n)}
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hcent : IsCentred π f)
    (hnorm_lo : (3 / 4 : ℝ) ≤ normSq π f) (hnorm_hi : normSq π f ≤ 5 / 4)
    (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2)
    {β : ℝ} (hβ : 0 < β) (hsep : HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) :
    HasComponentSeparator Γ π (320 * β * Real.sqrt κ * ∑ v : Fin n, ℓ v)
      (1 - 1 / (1024 * κ)) := by
  classical
  let a : ℝ := 1 / (20 * β)
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  let gξ : (Fin k → Bool) → Fin n → ℝ := fun ξ v => roundRadDot ξ (f v)
  let Qξ : (Fin k → Bool) → ℝ := fun ξ => ∑ v : Fin n, π v * (gξ ξ v) ^ 2
  have hQ_nn : ∀ ξ, 0 ≤ Qξ ξ := fun ξ =>
    Finset.sum_nonneg fun v _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _)
  -- `𝔼[Qξ] = normSq π f ≤ 5 / 4`.
  have hEQ : roundRadExpect k Qξ = normSq π f := by
    dsimp only [Qξ, gξ, roundRadExpect, normSq]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl; intro v _
    rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    exact (rademacher_moments (f v)).1
  -- Jensen / Cauchy–Schwarz: `𝔼[√(Qξ)] ≤ √(𝔼[Qξ]) ≤ 5 / 4`.
  have hEsqrtQ : roundRadExpect k (fun ξ => Real.sqrt (Qξ ξ)) ≤ 5 / 4 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Bool))
      (fun _ => (1 : ℝ)) (fun ξ => Real.sqrt (Qξ ξ))
    have hR1 : ∑ _ξ : Fin k → Bool, (1 : ℝ) ^ 2 = (2 : ℝ) ^ k := by simp
    have hR2 : ∑ ξ : Fin k → Bool, Real.sqrt (Qξ ξ) ^ 2 = ∑ ξ : Fin k → Bool, Qξ ξ :=
      Finset.sum_congr rfl fun ξ _ => Real.sq_sqrt (hQ_nn ξ)
    simp only [one_mul] at hcs
    rw [hR1, hR2] at hcs
    have hsq : (roundRadExpect k (fun ξ => Real.sqrt (Qξ ξ))) ^ 2 ≤ roundRadExpect k Qξ := by
      dsimp only [roundRadExpect]
      rw [div_pow, div_le_div_iff₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ k) ^ 2)
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      have : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ k * (2 : ℝ) ^ k := sq _
      nlinarith only [hcs, this, show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
    have hnn : 0 ≤ roundRadExpect k (fun ξ => Real.sqrt (Qξ ξ)) :=
      div_nonneg (Finset.sum_nonneg fun ξ _ => Real.sqrt_nonneg _) (by positivity)
    nlinarith only [hsq, hEQ, hnorm_hi, hnn]
  -- Combine with `separatingDecomp_to_Ta_lower_bound`:
  -- `𝔼[T_a(g_ξ) - (1 / (8 * √κ)) * √(Qξ)] ≥ 1/(4√κ) - (5/4)/(8√κ) = 3/(32√κ) > 0`.
  have hETa := separatingDecomp_to_Ta_lower_bound π hκ hnorm_lo hbound hℓ hf_lip hβ hsep
  have hsκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by linarith)
  have hdiff_pos : 0 < roundRadExpect k
      (fun ξ => TaFunc Γ π ℓ a (gξ ξ) - (1 / (8 * Real.sqrt κ)) * Real.sqrt (Qξ ξ)) := by
    rw [radExpect_sub, localRadExpect_const_mul]
    have hmul : (1 / (8 * Real.sqrt κ)) * roundRadExpect k (fun ξ => Real.sqrt (Qξ ξ)) ≤
        (1 / (8 * Real.sqrt κ)) * (5 / 4) :=
      mul_le_mul_of_nonneg_left hEsqrtQ (by positivity)
    have hpos : (0 : ℝ) < 3 / (32 * Real.sqrt κ) := by positivity
    linarith [show (1 / (4 * Real.sqrt κ)) - (1 / (8 * Real.sqrt κ)) * (5 / 4) =
      3 / (32 * Real.sqrt κ) by ring]
  -- Extract a witness `ξ₀` with `(1 / (8 * √κ)) * √(Qξ ξ₀) < TaFunc Γ π ℓ a (gξ ξ₀)`.
  have hex_ξ : ∃ ξ : Fin k → Bool,
      (1 / (8 * Real.sqrt κ)) * Real.sqrt (Qξ ξ) < TaFunc Γ π ℓ a (gξ ξ) := by
    by_contra hnone; push Not at hnone
    have hle : roundRadExpect k
        (fun ξ => TaFunc Γ π ℓ a (gξ ξ) - (1 / (8 * Real.sqrt κ)) * Real.sqrt (Qξ ξ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (Finset.sum_nonpos fun ξ _ => by linarith [hnone ξ]) (by positivity)
    linarith
  obtain ⟨ξ₀, hξ₀⟩ := hex_ξ
  -- Extract a feasible `h` attaining `> (1 / (8 * √κ)) * √(Qξ ξ₀)` from the `sSup`.
  have hS_ne : { r : ℝ | ∃ h : Fin n → ℝ, IsTaFeasible Γ ℓ a h ∧
      r = ∑ v : Fin n, π v * gξ ξ₀ v * h v }.Nonempty :=
    ⟨0, fun _ => 0, ⟨fun _ => ⟨by norm_num, by norm_num⟩,
      fun u v _ => by
        simp only [sub_self, abs_zero]
        exact div_nonneg (add_nonneg (div_nonneg (hℓ u) (le_of_lt ha_pos))
          (div_nonneg (hℓ v) (le_of_lt ha_pos))) (by norm_num)⟩, by simp⟩
  obtain ⟨r₀, ⟨h₀, hh₀_feas, rfl⟩, hr₀_gt⟩ := exists_lt_of_lt_csSup hS_ne hξ₀
  -- Check `gξ ξ₀` is centred and `0 < Qξ ξ₀`.
  have hg_cent : ∑ v : Fin n, π v * gξ ξ₀ v = 0 := by
    dsimp only [gξ, roundRadDot]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro j _
    have h1 : ∑ v : Fin n, π v * (roundRadSign (ξ₀ j) * f v j) =
        roundRadSign (ξ₀ j) * ∑ v : Fin n, π v * f v j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
    rw [h1, hcent j, mul_zero]
  have hval_pos : 0 < ∑ v : Fin n, π v * gξ ξ₀ v * h₀ v :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hr₀_gt
  have hQ0_pos : 0 < Qξ ξ₀ := by
    by_contra h0
    have hQe : Qξ ξ₀ = 0 := le_antisymm (not_lt.mp h0) (hQ_nn ξ₀)
    have hg0 : ∀ v : Fin n, gξ ξ₀ v = 0 := fun v => by
      have h1 : π v * (gξ ξ₀ v) ^ 2 ≤ Qξ ξ₀ :=
        Finset.single_le_sum (fun w _ => mul_nonneg (le_of_lt (π.pos w)) (sq_nonneg _))
          (Finset.mem_univ v)
      have h2 : (gξ ξ₀ v) ^ 2 = 0 := by nlinarith [π.pos v, sq_nonneg (gξ ξ₀ v)]
      exact sq_eq_zero_iff.mp h2
    have hsum0 : ∑ v : Fin n, π v * gξ ξ₀ v * h₀ v = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [hg0 v]; ring
    linarith
  let γ₀ : ℝ := (1 / (8 * Real.sqrt κ)) * Real.sqrt (Qξ ξ₀)
  have hγ₀_pos : 0 < γ₀ := mul_pos (by positivity) (Real.sqrt_pos.mpr hQ0_pos)
  obtain ⟨_, Z, hZc, hZcomp⟩ := Ta_layerCake_threshold_sweep Γ π hg_cent hh₀_feas.1
    (fun v => div_nonneg (hℓ v) (le_of_lt ha_pos)) hh₀_feas.2 hγ₀_pos (le_of_lt hr₀_gt)
  refine ⟨Z, ?_, fun c => ?_⟩
  · have hsum_y : ∑ v : Fin n, ℓ v / a = 20 * β * ∑ v : Fin n, ℓ v := by
      dsimp only [a]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by field_simp [ne_of_gt hβ]
    have hcoef : 2 * Real.sqrt (Qξ ξ₀) / γ₀ * (20 * β * ∑ v : Fin n, ℓ v) =
        320 * β * Real.sqrt κ * ∑ v : Fin n, ℓ v := by
      dsimp only [γ₀]
      have hsQ_pos : 0 < Real.sqrt (Qξ ξ₀) := Real.sqrt_pos.mpr hQ0_pos
      field_simp [ne_of_gt hsQ_pos, ne_of_gt hsκ_pos]; ring
    rw [hsum_y, hcoef] at hZc
    exact hZc
  · have hbal_eq : γ₀ ^ 2 / (16 * Qξ ξ₀) = 1 / (1024 * κ) := by
      dsimp only [γ₀]
      rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ κ),
        Real.sq_sqrt (le_of_lt hQ0_pos)]
      field_simp [ne_of_gt hQ0_pos, show κ ≠ 0 by linarith]; norm_num
    rw [hbal_eq] at hZcomp
    exact hZcomp c

/-- Companion statement with the `√(κ * log(20 * κ))` factor explicitly displayed. -/
theorem Ta_rounding_of_separatingDecomp_logForm {n k : ℕ} {Γ : SimpleGraph (Fin n)}
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hcent : IsCentred π f)
    (hnorm_lo : (3 / 4 : ℝ) ≤ normSq π f) (hnorm_hi : normSq π f ≤ 5 / 4)
    (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2)
    {β : ℝ} (hβ : 0 < β) (hsep : HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) :
    HasComponentSeparator Γ π
      (320 * β * Real.sqrt (κ * Real.log (20 * κ)) * ∑ v : Fin n, ℓ v)
      (1 - 1 / (1024 * κ * Real.log (20 * κ))) := by
  obtain ⟨Z, hZc, hZcomp⟩ :=
    Ta_rounding_of_separatingDecomp π hκ hcent hnorm_lo hnorm_hi hbound hℓ hf_lip hβ hsep
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (20 * κ) := by
    have h4 : (4 : ℝ) ≤ 20 * κ := by linarith
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_gt_d9]
    exact hlog4.trans (Real.log_le_log (by norm_num) h4)
  have hL_nn : 0 ≤ ∑ v : Fin n, ℓ v := Finset.sum_nonneg fun v _ => hℓ v
  have hsq_le : Real.sqrt κ ≤ Real.sqrt (κ * Real.log (20 * κ)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hbal_le : 1 / (1024 * κ * Real.log (20 * κ)) ≤ 1 / (1024 * κ) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  refine ⟨Z, hZc.trans ?_, fun c => (hZcomp c).trans (by linarith)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by positivity)) hL_nn

end TaRounding

/-! ## Section 3: Min-Cost Flow Duality Bridge to `MinCostInput` & `tMinCostDual` -/

section MinCostBridge

open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word.Applications.Direct

/-- Closed-form Lagrangian dual `minCostDual x p` for ANY `MinCostInput` with `lower = 0`
and nonnegative edge costs `0 ≤ cost e` (generalizing `minCostDual_circulation_eq` to
arbitrary vertex demands `demand v`):
`minCostDual x p = ∑ v, p v * val(demand v) + ∑ e, val(upper e) * min (c_e / U + p_t - p_h) 0`. -/
theorem minCostDual_nonnegCost_eq (x : MinCostInput) (p : Fin x.1.n → ℝ)
    (hlow0 : ∀ e, x.1.lower e = 0) (hcost_nn : ∀ e, 0 ≤ x.1.cost e) :
    minCostDual x p =
      (∑ v : Fin x.1.n, p v * x.1.val (x.1.demand v)) +
        ∑ e : Fin x.1.m,
          x.1.val (x.1.upper e) *
            min ((x.1.cost e : ℝ) / x.1.U + p (x.1.tail e) - p (x.1.head e)) 0 := by
  classical
  let q : Fin x.1.m → ℝ := fun e => (x.1.cost e : ℝ) / x.1.U
  let u : Fin x.1.m → ℝ := fun e => x.1.val (x.1.upper e)
  let r : Fin x.1.m → ℝ := fun e => q e + p (x.1.tail e) - p (x.1.head e)
  have hu_nn : ∀ e, 0 ≤ u e := fun e => by
    have hint := x.2.net.interior e
    have hl := hlow0 e
    have hpos : (0 : ℤ) ≤ x.1.upper e := by omega
    exact div_nonneg (by exact_mod_cast hpos) x.2.net.U_pos.le
  have hsh : ∀ g : Fin x.1.m → ℝ, x.1.shiftedCost g = ∑ e : Fin x.1.m, q e * g e := by
    intro g
    unfold MinCostData.shiftedCost
    apply Finset.sum_congr rfl; intro e _
    rw [if_pos (hcost_nn e), hlow0 e]
    unfold NetData.val; simp [q]
  have hlag : ∀ g : Fin x.1.m → ℝ,
      x.1.shiftedCost g + ∑ v : Fin x.1.n, p v * (x.1.val (x.1.demand v) - x.1.graph.inflow g v) =
        (∑ v : Fin x.1.n, p v * x.1.val (x.1.demand v)) + ∑ e : Fin x.1.m, r e * g e := fun g => by
    rw [hsh g]
    have hsplit : ∑ v : Fin x.1.n, p v * (x.1.val (x.1.demand v) - x.1.graph.inflow g v) =
        (∑ v : Fin x.1.n, p v * x.1.val (x.1.demand v)) -
          ∑ v : Fin x.1.n, p v * x.1.graph.inflow g v := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit, x.1.graph.sum_mul_inflow p g]
    unfold BlockFlow.Digraph.grad
    have hsub : (∑ e : Fin x.1.m, q e * g e) -
        ∑ e : Fin x.1.m, (p (x.1.graph.head e) - p (x.1.graph.tail e)) * g e =
        ∑ e : Fin x.1.m, r e * g e := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by
        change q e * g e - (p (x.1.head e) - p (x.1.tail e)) * g e = r e * g e
        dsimp only [r]; ring
    linarith
  apply le_antisymm
  · let gstar : Fin x.1.m → ℝ := fun e => if r e < 0 then u e else 0
    have hgstar : ∀ e, x.1.val (x.1.lower e) ≤ gstar e ∧ gstar e ≤ x.1.val (x.1.upper e) := by
      intro e
      rw [hlow0 e]; unfold NetData.val; simp only [Int.cast_zero, zero_div]
      dsimp only [gstar]; split_ifs
      · exact ⟨hu_nn e, le_rfl⟩
      · exact ⟨le_rfl, hu_nn e⟩
    have hle := csInf_le (minCostDual_bddBelow x p) ⟨gstar, hgstar, rfl⟩
    dsimp only at hle
    rw [hlag gstar] at hle
    have hsum_eq : ∑ e : Fin x.1.m, r e * gstar e = ∑ e : Fin x.1.m, u e * min (r e) 0 := by
      apply Finset.sum_congr rfl; intro e _
      dsimp only [gstar]
      by_cases hr : r e < 0
      · rw [if_pos hr, min_eq_left hr.le]; ring
      · rw [if_neg hr, min_eq_right (not_lt.mp hr)]; ring
    rwa [hsum_eq] at hle
  · have hne : ((fun g : Fin x.1.m → ℝ =>
        x.1.shiftedCost g +
          ∑ v : Fin x.1.n, p v * (x.1.val (x.1.demand v) - x.1.graph.inflow g v)) ''
      {g : Fin x.1.m → ℝ |
        ∀ e, x.1.val (x.1.lower e) ≤ g e ∧ g e ≤ x.1.val (x.1.upper e)}).Nonempty := by
      refine ⟨_, ⟨fun _ => 0, fun e => ?_, rfl⟩⟩
      rw [hlow0 e]; unfold NetData.val; simp only [Int.cast_zero, zero_div]
      exact ⟨le_rfl, hu_nn e⟩
    refine le_csInf hne ?_
    rintro _ ⟨g, hg, rfl⟩
    dsimp only; rw [hlag g]
    have hsum_le : ∑ e : Fin x.1.m, u e * min (r e) 0 ≤ ∑ e : Fin x.1.m, r e * g e := by
      apply Finset.sum_le_sum; intro e _
      have hg0 : 0 ≤ g e := by
        have := (hg e).1; rw [hlow0 e] at this; unfold NetData.val at this
        simpa only [Int.cast_zero, zero_div] using this
      have hgu : g e ≤ u e := (hg e).2
      by_cases hr : r e < 0
      · rw [min_eq_left hr.le]; nlinarith
      · rw [min_eq_right (not_lt.mp hr), mul_zero]; exact mul_nonneg (not_lt.mp hr) hg0
    linarith

/-- Specification of a grounded `MinCostInput` instance encoding the `T_a(g)` dual LP for
`(Γ, π, ℓ, a, g)` on `n + 1` vertices (ground vertex `Fin.last n`) with capacity `U_cap > 0`:
- `x.1.n = n + 1`, `lower = 0`, `cost ≥ 0`,
- demands `x.1.val (x.1.demand v.castSucc) = π v * g v` and `x.1.demand (Fin.last n) = 0`,
- every vertex `v : Fin n` has both ground arcs `(last n, v.castSucc)` and `(v.castSucc, last n)`
  of cost `1` and capacity `≥ U_cap`,
- every edge `Γ.Adj u w` has a corresponding arc in `x` of cost `≤ (ℓ u + ℓ w) / (2 * a)` and
  capacity `≥ U_cap`, AND every arc of `x` is either a ground arc of cost `1` or a graph arc
  with endpoints `(u.castSucc, w.castSucc)` (`Γ.Adj u w`) and cost `≥ (ℓ u + ℓ w) / (2 * a)`. -/
structure IsGroundedTaMinCost {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    (ℓ : Fin n → ℝ) (a : ℝ) (g : Fin n → ℝ) (U_cap : ℝ) (x : MinCostInput) : Prop where
  hn : x.1.n = n + 1
  hlow0 : ∀ e, x.1.lower e = 0
  hcost_nn : ∀ e, 0 ≤ x.1.cost e
  hupper_ge : ∀ e : Fin x.1.m, U_cap ≤ x.1.val (x.1.upper e)
  hdem : ∀ v : Fin n, x.1.val (x.1.demand ⟨v.val, by omega⟩) = π v * g v
  hdem_last : x.1.demand ⟨n, by omega⟩ = 0
  hground_up : ∀ v : Fin n, ∃ e : Fin x.1.m,
    x.1.tail e = ⟨n, by omega⟩ ∧ x.1.head e = ⟨v.val, by omega⟩ ∧
    (x.1.cost e : ℝ) / x.1.U = 1
  hground_dn : ∀ v : Fin n, ∃ e : Fin x.1.m,
    x.1.tail e = ⟨v.val, by omega⟩ ∧ x.1.head e = ⟨n, by omega⟩ ∧
    (x.1.cost e : ℝ) / x.1.U = 1
  hgraph_cov : ∀ u w : Fin n, Γ.Adj u w → ∃ e : Fin x.1.m,
    x.1.tail e = ⟨u.val, by omega⟩ ∧ x.1.head e = ⟨w.val, by omega⟩ ∧
    (x.1.cost e : ℝ) / x.1.U ≤ (ℓ u + ℓ w) / (2 * a)
  harc_class : ∀ e : Fin x.1.m,
    ((x.1.tail e = ⟨n, by omega⟩ ∨ x.1.head e = ⟨n, by omega⟩) ∧
      1 ≤ (x.1.cost e : ℝ) / x.1.U) ∨
    (∃ u w : Fin n, Γ.Adj u w ∧
      x.1.tail e = ⟨u.val, by omega⟩ ∧ x.1.head e = ⟨w.val, by omega⟩ ∧
      (ℓ u + ℓ w) / (2 * a) ≤ (x.1.cost e : ℝ) / x.1.U)

/-- **Min-Cost Flow Duality Bridge for `T_a(g)`**:
on any grounded `MinCostInput` instance `x` for `(Γ, π, ℓ, a, g)` (`U_cap ≥ ∑ v, π v * |g v|`,
`0 < U_cap`, `0 < a`):
1. **Weak duality:** `TaFunc Γ π ℓ a g ≤ x.1.shiftedCost y.flow`.
2. **Dual-potential extraction from `MinCostInput.acceptsDual x y`:**
   clipping `h v := max (-1) (min 1 (y.price ⟨v.val, _⟩ - y.price ⟨n, _⟩))` yields a `[-1, 1]`
   potential achieving `(TaFunc Γ π ℓ a g - x.1.δ) / (1 + x.1.ε) ≤ ∑ v, π v * g v * h v`,
   edge-Lipschitz up to `viol e`, and violation bound
   `(U_cap - ∑ v, π v * |g v|) * ∑ e, viol e ≤ ∑ v, π v * |g v|` if `0 ≤ minCostDual x y.price`. -/
theorem minCostInput_acceptsDual_to_Ta_approx {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (π : ProbMeasure n) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    {a : ℝ} (ha : 0 < a) (g : Fin n → ℝ) {U_cap : ℝ} (_hU_pos : 0 < U_cap)
    (hU_ge : ∑ v : Fin n, π v * |g v| ≤ U_cap)
    (x : MinCostInput) (hx : IsGroundedTaMinCost Γ π ℓ a g U_cap x)
    (y : Output) (hy : MinCostInput.acceptsDual x y) :
    let idxLast : Fin x.1.n := ⟨n, by have := hx.hn; omega⟩
    let idxV : Fin n → Fin x.1.n := fun v => ⟨v.val, by have := hx.hn; omega⟩
    let p0 : ℝ := y.price idxLast
    let h : Fin n → ℝ := fun v => max (-1) (min 1 (y.price (idxV v) - p0))
    let viol : Fin x.1.m → ℝ := fun e =>
      max 0 (y.price (x.1.head e) - y.price (x.1.tail e) - (x.1.cost e : ℝ) / x.1.U)
    TaFunc Γ π ℓ a g ≤ x.1.shiftedCost y.flow ∧
    (∀ v : Fin n, -1 ≤ h v ∧ h v ≤ 1) ∧
    (TaFunc Γ π ℓ a g - x.1.δ) / (1 + x.1.ε) ≤ ∑ v : Fin n, π v * g v * h v ∧
    (∀ u w : Fin n, Γ.Adj u w →
      ∃ e : Fin x.1.m, |h w - h u| ≤ (ℓ u + ℓ w) / (2 * a) + viol e ∧
        ((x.1.tail e = idxV u ∧ x.1.head e = idxV w) ∨
          (x.1.tail e = idxV w ∧ x.1.head e = idxV u))) ∧
    (0 ≤ minCostDual x y.price →
      (U_cap - ∑ v : Fin n, π v * |g v|) * ∑ e : Fin x.1.m, viol e ≤
        ∑ v : Fin n, π v * |g v|) := by
  classical
  have hx_n := hx.hn
  intro idxLast idxV p0 h viol
  -- Step 1: Weak duality `TaFunc ≤ x.1.shiftedCost y.flow`.
  have hweak : TaFunc Γ π ℓ a g ≤ x.1.shiftedCost y.flow := by
    have hS_ne : { r : ℝ | ∃ h' : Fin n → ℝ, IsTaFeasible Γ ℓ a h' ∧
        r = ∑ v : Fin n, π v * g v * h' v }.Nonempty :=
      ⟨0, fun _ => 0, ⟨fun _ => ⟨by norm_num, by norm_num⟩, fun u v _ => by
        simp only [sub_self, abs_zero]
        exact div_nonneg (add_nonneg (div_nonneg (hℓ u) (le_of_lt ha))
          (div_nonneg (hℓ v) (le_of_lt ha))) (by norm_num)⟩, by simp⟩
    apply csSup_le hS_ne
    rintro _ ⟨h', hh', rfl⟩
    let p' : Fin x.1.n → ℝ := fun v => if hv : v.val < n then h' ⟨v.val, hv⟩ else 0
    have hdual_le : minCostDual x p' ≤ x.1.shiftedCost y.flow := by
      have hfeas := hy.2.2.2.1
      have h1 := csInf_le (minCostDual_bddBelow x p') ⟨y.flow, hfeas.1, rfl⟩
      dsimp only at h1
      change minCostDual x p' ≤ _ at h1
      have hdem0 :
          ∑ v : Fin x.1.n, p' v * (x.1.val (x.1.demand v) - x.1.graph.inflow y.flow v) = 0 :=
        Finset.sum_eq_zero fun v _ => by rw [hfeas.2 v, sub_self, mul_zero]
      linarith
    have hdual_eq := minCostDual_nonnegCost_eq x p' hx.hlow0 hx.hcost_nn
    have hsum_dem : ∑ v : Fin x.1.n, p' v * x.1.val (x.1.demand v) =
        ∑ v : Fin n, π v * g v * h' v := by
      let eN : Fin (n + 1) ≃ Fin x.1.n := finCongr hx.hn.symm
      rw [← Fintype.sum_equiv eN
        (fun v => p' (eN v) * x.1.val (x.1.demand (eN v))) _ (fun _ => rfl)]
      rw [Fin.sum_univ_castSucc]
      have hlast : p' (eN (Fin.last n)) * x.1.val (x.1.demand (eN (Fin.last n))) = 0 := by
        have hEq : eN (Fin.last n) = idxLast := Fin.ext rfl
        rw [hEq, hx.hdem_last]; unfold NetData.val; simp
      rw [hlast, add_zero]
      apply Finset.sum_congr rfl; intro v _
      have hEq : eN v.castSucc = idxV v := Fin.ext rfl
      rw [hEq, hx.hdem v]
      dsimp only [p', idxV]; rw [dif_pos v.isLt]; ring
    have hred_nn : ∀ e : Fin x.1.m,
        0 ≤ (x.1.cost e : ℝ) / x.1.U + p' (x.1.tail e) - p' (x.1.head e) := by
      intro e
      have hp'_box : ∀ v : Fin x.1.n, -1 ≤ p' v ∧ p' v ≤ 1 := fun v => by
        dsimp only [p']; split_ifs with hv
        · exact hh'.1 ⟨v.val, hv⟩
        · exact ⟨by norm_num, by norm_num⟩
      rcases hx.harc_class e with ⟨ht_or_h, hce⟩ | ⟨u, w, hadj, ht, hh, hce⟩
      · rcases ht_or_h with ht | hh
        · have hp0 : p' (x.1.tail e) = 0 := by rw [ht]; dsimp only [p']; simp
          linarith [(hp'_box (x.1.head e)).2]
        · have hp0 : p' (x.1.head e) = 0 := by rw [hh]; dsimp only [p']; simp
          linarith [(hp'_box (x.1.tail e)).1]
      · have hpt : p' (x.1.tail e) = h' u := by rw [ht]; dsimp only [p']; simp [u.isLt]
        have hph : p' (x.1.head e) = h' w := by rw [hh]; dsimp only [p']; simp [w.isLt]
        have hlip := abs_le.mp (hh'.2 u w hadj)
        have hdiv : (ℓ u / a + ℓ w / a) / 2 = (ℓ u + ℓ w) / (2 * a) := by ring
        rw [hpt, hph]; linarith
    have hmin0 : ∑ e : Fin x.1.m, x.1.val (x.1.upper e) *
        min ((x.1.cost e : ℝ) / x.1.U + p' (x.1.tail e) - p' (x.1.head e)) 0 = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [min_eq_right (hred_nn e), mul_zero]
    rw [hdual_eq, hsum_dem, hmin0, add_zero] at hdual_le
    exact hdual_le
  -- Step 2: Analyze `minCostDual x y.price` using `minCostDual_nonnegCost_eq`.
  have hdual_eq := minCostDual_nonnegCost_eq x y.price hx.hlow0 hx.hcost_nn
  have hdem_shift : ∑ v : Fin x.1.n, y.price v * x.1.val (x.1.demand v) =
      ∑ v : Fin n, π v * g v * (y.price (idxV v) - p0) +
        p0 * ∑ v : Fin n, π v * g v := by
    let eN : Fin (n + 1) ≃ Fin x.1.n := finCongr hx.hn.symm
    rw [← Fintype.sum_equiv eN (fun v => y.price (eN v) * x.1.val (x.1.demand (eN v))) _
      (fun _ => rfl), Fin.sum_univ_castSucc]
    have hlast : y.price (eN (Fin.last n)) * x.1.val (x.1.demand (eN (Fin.last n))) = 0 := by
      have hEq : eN (Fin.last n) = idxLast := Fin.ext rfl
      rw [hEq, hx.hdem_last]; unfold NetData.val; simp
    rw [hlast, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _
    have hEq : eN v.castSucc = idxV v := Fin.ext rfl
    rw [hEq, hx.hdem v]; ring
  have hmin_viol : ∀ e : Fin x.1.m,
      min ((x.1.cost e : ℝ) / x.1.U + y.price (x.1.tail e) - y.price (x.1.head e)) 0 = -viol e := by
    intro e; dsimp only [viol]
    rcases le_total ((x.1.cost e : ℝ) / x.1.U + y.price (x.1.tail e) - y.price (x.1.head e)) 0
      with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h1, max_eq_left (by linarith)]; ring
  have hsum_b0 : ∑ v : Fin n, π v * g v = 0 := by
    have hfeas := hy.2.2.2.1.2
    have hinf0 : ∑ v : Fin x.1.n, x.1.graph.inflow y.flow v = 0 := by
      have h := x.1.graph.sum_mul_inflow (fun _ => (1 : ℝ)) y.flow
      unfold BlockFlow.Digraph.grad at h
      simp only [one_mul, sub_self, zero_mul, Finset.sum_const_zero] at h
      exact h
    have hsum_d : ∑ v : Fin x.1.n, x.1.val (x.1.demand v) = 0 := by
      calc ∑ v : Fin x.1.n, x.1.val (x.1.demand v)
          = ∑ v : Fin x.1.n, x.1.graph.inflow y.flow v :=
            Finset.sum_congr rfl fun v _ => (hfeas v).symm
        _ = 0 := hinf0
    let eN : Fin (n + 1) ≃ Fin x.1.n := finCongr hx.hn.symm
    rw [← Fintype.sum_equiv eN (fun v => x.1.val (x.1.demand (eN v))) _ (fun _ => rfl),
      Fin.sum_univ_castSucc] at hsum_d
    have hlast : x.1.val (x.1.demand (eN (Fin.last n))) = 0 := by
      have hEq : eN (Fin.last n) = idxLast := Fin.ext rfl
      rw [hEq, hx.hdem_last]; unfold NetData.val; simp
    rw [hlast, add_zero] at hsum_d
    rw [← hsum_d]
    apply Finset.sum_congr rfl; intro v _
    have hEq : eN v.castSucc = idxV v := Fin.ext rfl
    rw [hEq, hx.hdem v]
  rw [hsum_b0, mul_zero, add_zero] at hdem_shift
  have hviol_nn : ∀ e : Fin x.1.m, 0 ≤ viol e := fun _ => le_max_left _ _
  -- Clipping deviation bound: `∑ v, π v g v (dv - h v) ≤ (∑ v, π v |g v|) * ∑ e, viol e`.
  have hclip_sum : (∑ v : Fin n, π v * g v * (y.price (idxV v) - p0)) -
      (∑ v : Fin n, π v * g v * h v) ≤
      (∑ v : Fin n, π v * |g v|) * ∑ e : Fin x.1.m, viol e := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_le_sum; intro v _
    set dv := y.price (idxV v) - p0
    have hdev_le : |dv - h v| ≤ ∑ e : Fin x.1.m, viol e := by
      by_cases hhi : 1 < dv
      · have hh1 : h v = 1 := by dsimp only [h, dv]; rw [min_eq_left (le_of_lt hhi)]; norm_num
        obtain ⟨e, ht, hh, hc1⟩ := hx.hground_up v
        have hve : dv - 1 ≤ viol e := by
          have ht' : x.1.tail e = idxLast := ht
          have hh' : x.1.head e = idxV v := hh
          dsimp only [viol, dv, p0]; rw [ht', hh', hc1]; exact le_max_right _ _
        have h1 : |dv - h v| = dv - 1 := by rw [hh1, abs_of_pos (by linarith)]
        rw [h1]
        exact hve.trans (Finset.single_le_sum (fun e' _ => hviol_nn e') (Finset.mem_univ e))
      · push Not at hhi
        by_cases hlo : dv < -1
        · have hhm1 : h v = -1 := by
            dsimp only [h, dv]; rw [min_eq_right hhi, max_eq_left (le_of_lt hlo)]
          obtain ⟨e, ht, hh, hc1⟩ := hx.hground_dn v
          have hve : -1 - dv ≤ viol e := by
            have ht' : x.1.tail e = idxV v := ht
            have hh' : x.1.head e = idxLast := hh
            dsimp only [viol, dv, p0]; rw [ht', hh', hc1]
            exact le_trans (by linarith) (le_max_right _ _)
          have h1 : |dv - h v| = -1 - dv := by rw [hhm1, abs_of_neg (by linarith)]; ring
          rw [h1]
          exact hve.trans (Finset.single_le_sum (fun e' _ => hviol_nn e') (Finset.mem_univ e))
        · push Not at hlo
          have hEq : h v = dv := by dsimp only [h, dv]; rw [min_eq_right hhi, max_eq_right hlo]
          rw [hEq, sub_self, abs_zero]
          exact Finset.sum_nonneg fun e' _ => hviol_nn e'
    have hdiff : π v * g v * dv - π v * g v * h v = π v * g v * (dv - h v) := by ring
    have habs : π v * g v * (dv - h v) ≤ π v * |g v| * |dv - h v| := by
      calc π v * g v * (dv - h v)
          ≤ |π v * g v * (dv - h v)| := le_abs_self _
        _ = π v * |g v| * |dv - h v| := by
          rw [abs_mul, abs_mul, abs_of_pos (π.pos v)]
    have hmul := mul_le_mul_of_nonneg_left hdev_le
      (mul_nonneg (le_of_lt (π.pos v)) (abs_nonneg (g v)))
    linarith
  have hU_viol : U_cap * ∑ e : Fin x.1.m, viol e ≤
      ∑ e : Fin x.1.m, x.1.val (x.1.upper e) * viol e := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hx.hupper_ge e) (hviol_nn e)
  have hdual_rew : minCostDual x y.price =
      (∑ v : Fin n, π v * g v * (y.price (idxV v) - p0)) -
        ∑ e : Fin x.1.m, x.1.val (x.1.upper e) * viol e := by
    rw [hdual_eq, hdem_shift]
    simp_rw [hmin_viol, mul_neg, Finset.sum_neg_distrib]
    ring
  have hdual_le_h : minCostDual x y.price ≤ ∑ v : Fin n, π v * g v * h v := by
    have h1 : (∑ v : Fin n, π v * |g v|) * ∑ e : Fin x.1.m, viol e ≤
        U_cap * ∑ e : Fin x.1.m, viol e :=
      mul_le_mul_of_nonneg_right hU_ge (Finset.sum_nonneg fun e _ => hviol_nn e)
    linarith
  have h1pe_pos : 0 < 1 + x.1.ε := by
    have hε_nn : 0 ≤ x.1.ε := div_nonneg (Nat.cast_nonneg _) x.2.net.U_pos.le
    linarith
  have hh_box : ∀ v : Fin n, -1 ≤ h v ∧ h v ≤ 1 :=
    fun v => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨hweak, hh_box, ?_, ?_, ?_⟩
  · -- `(TaFunc - δ) / (1 + ε) ≤ ∑ π v g v h v`.
    rw [div_le_iff₀ h1pe_pos]
    have hacc := hy.2.2.2.2
    have hmul := mul_le_mul_of_nonneg_left hdual_le_h (le_of_lt h1pe_pos)
    linarith
  · -- Clipped `h` is 1-Lipschitz wrt `y.price`, so `|h w - h u| ≤ (ℓ u + ℓ w) / (2 a) + viol e`.
    intro u w hadj
    have hclip_lip : ∀ a₁ a₂ : ℝ, |max (-1) (min 1 a₁) - max (-1) (min 1 a₂)| ≤ |a₁ - a₂| := by
      intro a₁ a₂
      have hmin_lip : ∀ b₁ b₂ : ℝ, min (1 : ℝ) b₁ - min (1 : ℝ) b₂ ≤ |b₁ - b₂| := fun b₁ b₂ => by
        rcases le_total (1 : ℝ) b₂ with h2 | h2
        · rw [min_eq_left h2]; linarith [min_le_left (1 : ℝ) b₁, abs_nonneg (b₁ - b₂)]
        · rw [min_eq_right h2]; linarith [min_le_right (1 : ℝ) b₁, le_abs_self (b₁ - b₂)]
      have hmax_lip : ∀ c₁ c₂ : ℝ, max (-1 : ℝ) c₁ - max (-1 : ℝ) c₂ ≤ |c₁ - c₂| := fun c₁ c₂ => by
        rcases le_total (-1 : ℝ) c₁ with h1 | h1
        · rw [max_eq_right h1]; linarith [le_max_right (-1 : ℝ) c₂, le_abs_self (c₁ - c₂)]
        · rw [max_eq_left h1]; linarith [le_max_left (-1 : ℝ) c₂, abs_nonneg (c₁ - c₂)]
      have hmin_abs : |min (1 : ℝ) a₁ - min (1 : ℝ) a₂| ≤ |a₁ - a₂| := by
        rw [abs_le]; constructor
        · have := hmin_lip a₂ a₁; rw [abs_sub_comm] at this; linarith
        · exact hmin_lip a₁ a₂
      rw [abs_le]; constructor
      · have hrev : |min (1 : ℝ) a₂ - min (1 : ℝ) a₁| ≤ |a₁ - a₂| := by
          rw [abs_sub_comm]; exact hmin_abs
        have := (hmax_lip (min 1 a₂) (min 1 a₁)).trans hrev
        linarith
      · exact (hmax_lip (min 1 a₁) (min 1 a₂)).trans hmin_abs
    by_cases hdir : y.price (idxV u) ≤ y.price (idxV w)
    · obtain ⟨e, ht, hh, hc_le⟩ := hx.hgraph_cov u w hadj
      have ht' : x.1.tail e = idxV u := ht
      have hh' : x.1.head e = idxV w := hh
      refine ⟨e, ?_, Or.inl ⟨ht', hh'⟩⟩
      have h1 := hclip_lip (y.price (idxV w) - p0) (y.price (idxV u) - p0)
      have h2 : |(y.price (idxV w) - p0) - (y.price (idxV u) - p0)| =
          y.price (idxV w) - y.price (idxV u) := by
        rw [show (y.price (idxV w) - p0) - (y.price (idxV u) - p0) =
          y.price (idxV w) - y.price (idxV u) by ring,
          abs_of_nonneg (by linarith)]
      have hve : y.price (idxV w) - y.price (idxV u) - (x.1.cost e : ℝ) / x.1.U ≤ viol e := by
        dsimp only [viol]; rw [ht', hh']; exact le_max_right _ _
      dsimp only [h]; linarith
    · push Not at hdir
      obtain ⟨e, ht, hh, hc_le⟩ := hx.hgraph_cov w u hadj.symm
      have ht' : x.1.tail e = idxV w := ht
      have hh' : x.1.head e = idxV u := hh
      refine ⟨e, ?_, Or.inr ⟨ht', hh'⟩⟩
      have h1 := hclip_lip (y.price (idxV w) - p0) (y.price (idxV u) - p0)
      have h2 : |(y.price (idxV w) - p0) - (y.price (idxV u) - p0)| =
          y.price (idxV u) - y.price (idxV w) := by
        rw [show (y.price (idxV w) - p0) - (y.price (idxV u) - p0) =
          -(y.price (idxV u) - y.price (idxV w)) by ring,
          abs_neg, abs_of_pos (by linarith)]
      have hve : y.price (idxV u) - y.price (idxV w) - (x.1.cost e : ℝ) / x.1.U ≤ viol e := by
        dsimp only [viol]; rw [ht', hh']; exact le_max_right _ _
      have hsym : (ℓ w + ℓ u) / (2 * a) = (ℓ u + ℓ w) / (2 * a) := by ring
      dsimp only [h]; linarith
  · -- Total violation sum bound when `0 ≤ minCostDual x y.price`.
    intro hdual_nn
    have hh_sum_le : ∑ v : Fin n, π v * g v * h v ≤ ∑ v : Fin n, π v * |g v| := by
      apply Finset.sum_le_sum; intro v _
      have habs : |h v| ≤ 1 := abs_le.mpr (hh_box v)
      calc π v * g v * h v ≤ |π v * g v * h v| := le_abs_self _
        _ = π v * |g v| * |h v| := by rw [abs_mul, abs_mul, abs_of_pos (π.pos v)]
        _ ≤ π v * |g v| * 1 := mul_le_mul_of_nonneg_left habs
            (mul_nonneg (le_of_lt (π.pos v)) (abs_nonneg _))
        _ = π v * |g v| := mul_one _
    nlinarith only [hdual_nn, hdual_rew, hclip_sum, hU_viol, hh_sum_le]

/-- **Genuine `Õ(n + m)` Word-RAM Solver for the `T_a(g)` Potential Functional:**
running `tMinCostDual` on any grounded `MinCostInput` instance `x` for `(Γ, π, ℓ, a, g)`
computes in near-linear Word-RAM time a flow `y.flow` and clipped dual potential `h ∈ [-1, 1]^n`
achieving `(TaFunc Γ π ℓ a g - x.1.δ) / (1 + x.1.ε) ≤ ∑ v, π v * g v * h v` with controlled
edge violations! -/
theorem tMinCostDual_Ta_potential_nearLinear (a_param : ℕ) :
    SolvesNearLinear MinCostInput (fun x y =>
      MinCostInput.acceptsDual x y ∧
      ∀ {n : ℕ} {Γ : SimpleGraph (Fin n)} (π : ProbMeasure n) {ℓ : Fin n → ℝ}
        (_hℓ : ∀ v, 0 ≤ ℓ v) {a : ℝ} (_ha : 0 < a) (g : Fin n → ℝ)
        {U_cap : ℝ} (_hU_pos : 0 < U_cap) (_hU_ge : ∑ v : Fin n, π v * |g v| ≤ U_cap)
        (hx : IsGroundedTaMinCost Γ π ℓ a g U_cap x),
        let idxLast : Fin x.1.n := ⟨n, by have := hx.hn; omega⟩
        let idxV : Fin n → Fin x.1.n := fun v => ⟨v.val, by have := hx.hn; omega⟩
        let p0 : ℝ := y.price idxLast
        let h : Fin n → ℝ := fun v => max (-1) (min 1 (y.price (idxV v) - p0))
        let viol : Fin x.1.m → ℝ := fun e =>
          max 0 (y.price (x.1.head e) - y.price (x.1.tail e) - (x.1.cost e : ℝ) / x.1.U)
        TaFunc Γ π ℓ a g ≤ x.1.shiftedCost y.flow ∧
        (∀ v : Fin n, -1 ≤ h v ∧ h v ≤ 1) ∧
        (TaFunc Γ π ℓ a g - x.1.δ) / (1 + x.1.ε) ≤ ∑ v : Fin n, π v * g v * h v ∧
        (∀ u w : Fin n, Γ.Adj u w →
          ∃ e : Fin x.1.m, |h w - h u| ≤ (ℓ u + ℓ w) / (2 * a) + viol e ∧
            ((x.1.tail e = idxV u ∧ x.1.head e = idxV w) ∨
              (x.1.tail e = idxV w ∧ x.1.head e = idxV u))) ∧
        (0 ≤ minCostDual x y.price →
          (U_cap - ∑ v : Fin n, π v * |g v|) * ∑ e : Fin x.1.m, viol e ≤
            ∑ v : Fin n, π v * |g v|)) a_param := by
  obtain ⟨time, bits, bad, run, pSol, solBudget, hcert, hle, hfail, hsol, hbud⟩ :=
    tMinCostDual a_param
  refine ⟨time, bits, bad, run, pSol, solBudget, hcert, hle, hfail, ?_, hbud⟩
  intro t
  rcases hsol t with ⟨hflag, hy⟩ | ⟨hflag, hbad⟩
  · exact Or.inl ⟨hflag, hy, fun {_n} {_Γ} π {_ℓ} hℓ {_a} ha g {_U} hU_pos hU_ge hx =>
      minCostInput_acceptsDual_to_Ta_approx π hℓ ha g hU_pos hU_ge t.input hx _ hy⟩
  · exact Or.inr ⟨hflag, hbad⟩

end MinCostBridge

/-! ## Section 4: Sparse-Cover, 2D Mixed Disk–Circle, and Region-Intersection Corollaries -/

section GenericCorollaries

/-- **Sparse-Cover ⇒ `T_a(ξ)` Balanced Separator Rounding:**
any connected graph `Γ` whose vertex-length metric `(Fin n, vertexDist Γ ℓ)` admits a
`(σ, τ)`-sparse cover at scale `Δ = 1 / 10` (`1 ≤ σ`, `1 ≤ τ`) rounds any `κ`-balanced
edge-Lipschitz embedding `f` (`1 ≤ κ`) to a `(1 - 1 / (1024 * κ))`-component separator of
size `≤ 8960 * σ * Real.log (4 * τ) * √κ * ∑ v, ℓ v` (via Conroy–Filtser Theorem 4 +
`Ta_rounding_of_separatingDecomp`). -/
theorem sparseCover_Ta_rounding {n k : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hcent : IsCentred π f)
    (hnorm_lo : (3 / 4 : ℝ) ≤ normSq π f) (hnorm_hi : normSq π f ≤ 5 / 4)
    (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2)
    {σ : ℝ} (hσ : 1 ≤ σ) {τ : ℕ} (hτ : 1 ≤ τ)
    (hcover : HasSparseCover Γ ℓ (1 / 10) σ τ) :
    HasComponentSeparator Γ π
      (8960 * σ * Real.log (4 * (τ : ℝ)) * Real.sqrt κ * ∑ v : Fin n, ℓ v)
      (1 - 1 / (1024 * κ)) := by
  have hsep := sparseCover_to_separatingDecomp hconn hℓ
    (by norm_num : (0 : ℝ) < 1 / 10) hσ hτ hcover
  have hlog4 : (1 : ℝ) ≤ Real.log (4 * (τ : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 4 * (τ : ℝ) := by
      have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
      linarith
    have hl : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_gt_d9]
    exact hl.trans (Real.log_le_log (by norm_num) h4)
  have hβ_pos : 0 < 28 * σ * Real.log (4 * (τ : ℝ)) := by positivity
  have hres := Ta_rounding_of_separatingDecomp π hκ hcent hnorm_lo hnorm_hi hbound hℓ hf_lip
    hβ_pos hsep
  have hEq : 320 * (28 * σ * Real.log (4 * (τ : ℝ))) * Real.sqrt κ * ∑ v : Fin n, ℓ v =
      8960 * σ * Real.log (4 * (τ : ℝ)) * Real.sqrt κ * ∑ v : Fin n, ℓ v := by ring
  rwa [hEq] at hres

/-- Companion `√(κ * log(20 * κ))` form of `sparseCover_Ta_rounding`. -/
theorem sparseCover_Ta_rounding_logForm {n k : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hcent : IsCentred π f)
    (hnorm_lo : (3 / 4 : ℝ) ≤ normSq π f) (hnorm_hi : normSq π f ≤ 5 / 4)
    (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2)
    {σ : ℝ} (hσ : 1 ≤ σ) {τ : ℕ} (hτ : 1 ≤ τ)
    (hcover : HasSparseCover Γ ℓ (1 / 10) σ τ) :
    HasComponentSeparator Γ π
      (8960 * σ * Real.log (4 * (τ : ℝ)) * Real.sqrt (κ * Real.log (20 * κ)) * ∑ v : Fin n, ℓ v)
      (1 - 1 / (1024 * κ * Real.log (20 * κ))) := by
  have hsep := sparseCover_to_separatingDecomp hconn hℓ
    (by norm_num : (0 : ℝ) < 1 / 10) hσ hτ hcover
  have hlog4 : (1 : ℝ) ≤ Real.log (4 * (τ : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 4 * (τ : ℝ) := by
      have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
      linarith
    have hl : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_gt_d9]
    exact hl.trans (Real.log_le_log (by norm_num) h4)
  have hβ_pos : 0 < 28 * σ * Real.log (4 * (τ : ℝ)) := by positivity
  have hres := Ta_rounding_of_separatingDecomp_logForm π hκ hcent hnorm_lo hnorm_hi hbound hℓ
    hf_lip hβ_pos hsep
  have hEq : 320 * (28 * σ * Real.log (4 * (τ : ℝ))) * Real.sqrt (κ * Real.log (20 * κ)) *
      ∑ v : Fin n, ℓ v =
      8960 * σ * Real.log (4 * (τ : ℝ)) * Real.sqrt (κ * Real.log (20 * κ)) *
      ∑ v : Fin n, ℓ v := by ring
  rwa [hEq] at hres

/-- **2D Mixed Disk–Circle / String-Graph Corollary (`IsMixedBallSphereGraph 2 Γ`):**
any connected 2D mixed disk–circle graph (including 2D disk graphs and 2D circle graphs)
whose vertex-length metric admits a weak-diameter `β`-separating decomposition (e.g. from
an `(O(1), O(1))`-sparse cover via `sparseCover_to_separatingDecomp`) rounds any `κ`-balanced
edge-Lipschitz embedding to a `(1 - 1 / (1024 * κ))`-component separator of size
`≤ 320 * β * √κ * ∑ v, ℓ v` (and `≤ 320 * β * √(κ * log(20 * κ)) * ∑ v, ℓ v`). -/
theorem mixedBallSphere_2D_Ta_rounding {n k : ℕ} {Γ : SimpleGraph (Fin n)}
    (_hmix : IsMixedBallSphereGraph 2 Γ)
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hcent : IsCentred π f)
    (hnorm_lo : (3 / 4 : ℝ) ≤ normSq π f) (hnorm_hi : normSq π f ≤ 5 / 4)
    (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2)
    {β : ℝ} (hβ : 0 < β) (hsep : HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) :
    HasComponentSeparator Γ π (320 * β * Real.sqrt κ * ∑ v : Fin n, ℓ v)
      (1 - 1 / (1024 * κ)) :=
  Ta_rounding_of_separatingDecomp π hκ hcent hnorm_lo hnorm_hi hbound hℓ hf_lip hβ hsep

/-- A simple graph `Γ` on `Fin n` is a **region-intersection graph** over a host graph
`H_host : SimpleGraph (Fin N)` if each vertex `v : Fin n` corresponds to a nonempty connected
region `R v ⊆ Fin N` in `H_host`, and two distinct vertices `u ≠ v` are adjacent in `Γ` iff
`R u ∩ R v ≠ ∅` (generalizing string graphs and planar / minor-free region-intersection graphs). -/
def IsRegionIntersectionGraph {n N : ℕ} (H_host : SimpleGraph (Fin N))
    (Γ : SimpleGraph (Fin n)) : Prop :=
  ∃ R : Fin n → Finset (Fin N),
    (∀ v : Fin n, (R v).Nonempty) ∧
    (∀ v : Fin n, (H_host.induce (R v : Set (Fin N))).Connected) ∧
    (∀ u v : Fin n, Γ.Adj u v ↔ u ≠ v ∧ (R u ∩ R v).Nonempty)

/-- **Region-Intersection Graph Corollary:**
any connected region-intersection graph over a host graph `H_host` whose vertex-length metric
admits a `(σ, τ)`-sparse cover at scale `1 / 10` (`1 ≤ σ`, `1 ≤ τ`) rounds any `κ`-balanced
edge-Lipschitz embedding to a `(1 - 1 / (1024 * κ))`-component separator of size
`≤ 8960 * σ * Real.log (4 * τ) * √κ * ∑ v, ℓ v`. -/
theorem regionIntersection_Ta_rounding {n N k : ℕ} {H_host : SimpleGraph (Fin N)}
    {Γ : SimpleGraph (Fin n)} (_hreg : IsRegionIntersectionGraph H_host Γ)
    (hconn : Γ.Connected) (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hcent : IsCentred π f)
    (hnorm_lo : (3 / 4 : ℝ) ≤ normSq π f) (hnorm_hi : normSq π f ≤ 5 / 4)
    (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2)
    {σ : ℝ} (hσ : 1 ≤ σ) {τ : ℕ} (hτ : 1 ≤ τ)
    (hcover : HasSparseCover Γ ℓ (1 / 10) σ τ) :
    HasComponentSeparator Γ π
      (8960 * σ * Real.log (4 * (τ : ℝ)) * Real.sqrt κ * ∑ v : Fin n, ℓ v)
      (1 - 1 / (1024 * κ)) :=
  sparseCover_Ta_rounding hconn π hκ hcent hnorm_lo hnorm_hi hbound hℓ hf_lip hσ hτ hcover

end GenericCorollaries

end Formalgo.Algorithms.DirectedSpectralCuts.Math
