import BlockFlow.Rbcd.System
import BlockFlow.Gen.Bisection

/-!
# Local block solves (paper §5.2 "Implementation"), tasks R4 + R4a

* `approx_close`: an `ω`-inexact block response is close to the exact one (strong
  monotonicity). This lets the solver analysis replace exact by approximate solves.
* `bisect_root`: generic bisection for a monotone Lipschitz function.
* `solve1D`: for a block with one coordinate (the max-flow case), bisection produces an
  `ω`-inexact response. Bracket, continuity and Lipschitz constant are hypotheses
  supplied by the P layer (P6). The ellipsoid solver for larger blocks is task R4b (later).

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Rbcd.SaddleSystem

open BlockFlow Finset

variable (S : SaddleSystem)

/-- Number of coordinates of block `i`. -/
def blockDim (i : Fin S.q) : ℕ := (univ.filter fun c => S.blk c = i).card

private lemma blockRate_pos (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) {i : Fin S.q}
    (hne : (univ.filter fun c => S.blk c = i).Nonempty) : 0 < S.blockRate r v i := by
  unfold blockRate bCoef
  have hcard : (1 : ℝ) ≤ ((univ.filter fun c => S.blk c = i).card : ℝ) := by
    have hcpos : 0 < (univ.filter fun c => S.blk c = i).card := Finset.card_pos.mpr hne
    exact_mod_cast hcpos
  have hsumabs : 0 ≤ ∑ c with S.blk c = i, |r c| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsumF : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsumM : 0 ≤ ∑ j, S.mBlock i j * S.aCoef v j := by
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg
    · unfold mBlock
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · unfold aCoef
      have := abs_nonneg (v j)
      linarith
  have hb : 0 < ((univ.filter fun c => S.blk c = i).card : ℝ) +
      ∑ c with S.blk c = i, |r c| := by linarith
  nlinarith

private lemma D1_add_swap (x y : ℝ) : D1 x y + D1 y x = (H x - H y) * (x - y) := by
  unfold D1
  ring

private lemma H_diff_mul_ge {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    (x - y) ^ 2 / (1 + M) ≤ (H x - H y) * (x - y) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg x) hx
  have hdenM : 0 < 1 + M := by linarith
  let ma : ℝ := max |x| |y|
  have hma0 : 0 ≤ ma := le_trans (abs_nonneg x) (le_max_left _ _)
  have hdenma : 0 < 1 + ma := by linarith
  have hmaM : ma ≤ M := max_le hx hy
  have h1 := D1_lower x y
  have h2 := D1_lower y x
  have hmaxeq : max |y| |x| = ma := max_comm |y| |x|
  rw [hmaxeq] at h2
  have hsum := add_le_add h1 h2
  have hswap : (y - x) ^ 2 = (x - y) ^ 2 := by ring
  rw [hswap] at hsum
  have hhalf : (x - y) ^ 2 / (2 * (1 + ma)) + (x - y) ^ 2 / (2 * (1 + ma)) =
      (x - y) ^ 2 / (1 + ma) := by
    field_simp
    ring
  rw [hhalf] at hsum
  have hmono : (x - y) ^ 2 / (1 + M) ≤ (x - y) ^ 2 / (1 + ma) := by
    rw [div_le_div_iff₀ hdenM hdenma]
    nlinarith [sq_nonneg (x - y), hmaM]
  have hD := D1_add_swap x y
  linarith

private lemma block_sum_filter_eq_zero (f : Fin S.N → ℝ) :
    (∀ c, S.blk c ≠ i → f c = 0) →
    (∑ c with S.blk c = i, f c) = ∑ c, f c := by
  intro hf
  have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin S.N)))
    (p := fun c => S.blk c = i) (f := f)
  have hzero : (∑ c ∈ Finset.univ.filter (fun c => ¬ S.blk c = i), f c) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    exact hf c (Finset.mem_filter.mp hc).2
  rw [hzero, add_zero] at h
  simpa [Finset.sum_filter] using h

-- Sketch: Let `a = r'`, `b = r''` (equal off block i). Subtract the two block equations:
-- for c in block i, `(H a_c − H b_c) + (F a_c − F b_c)/R_i = e_c` with `|e_c| ≤ ω` (the
-- exact equation has zero error). Multiply by `(a_c − b_c)` and sum over the block. The F
-- part is `(1/R_i) Σ_c (F a − F b)(a − b)`, and summing over the block equals summing over
-- all c (off-block terms vanish), hence ≥ 0 by `F_mono` (R_i > 0: rate ≥ 200·b_i > 0, or
-- ≥ 200 when the block is nonempty). For each c, `(H a_c − H b_c)(a_c − b_c) ≥
-- (a_c − b_c)²/(1+M)` (slope of H ≥ 1/(1+|t|); use `BlockFlow.D1_lower` on both orders,
-- since D1 x y + D1 y x = (H x − H y)(x − y) by unfolding D1). So
-- `Σ (a−b)²/(1+M) ≤ ω Σ |a − b| ≤ ω √d ‖a − b‖₂` (Cauchy–Schwarz), giving the bound.
/-- An inexact block response is within `(1+M)·√d·ω` (Euclidean, on the block) of the
exact response, when both are bounded by `M` on the block. -/
theorem approx_close {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} {i : Fin S.q} {ω M : ℝ}
    {r' r'' : Fin S.N → ℝ} (hω : 0 ≤ ω) (hM : 0 ≤ M)
    (h' : S.IsApproxBlockResponse r v i ω r') (h'' : S.IsBlockResponse r v i r'')
    (hb' : ∀ c, S.blk c = i → |r' c| ≤ M) (hb'' : ∀ c, S.blk c = i → |r'' c| ≤ M) :
    Real.sqrt (∑ c with S.blk c = i, (r' c - r'' c) ^ 2) ≤
      (1 + M) * Real.sqrt (S.blockDim i) * ω := by
  by_cases hcard0 : S.blockDim i = 0
  · have hempty : (univ.filter fun c => S.blk c = i) = ∅ := by
      apply Finset.card_eq_zero.mp
      simpa [blockDim] using hcard0
    have hsum0 : (∑ c with S.blk c = i, (r' c - r'' c) ^ 2) = 0 := by
      simp [hempty]
    rw [hsum0, hcard0]
    simp
  · have hposcard : 0 < (univ.filter fun c => S.blk c = i).card :=
      Nat.pos_of_ne_zero (by simpa [blockDim] using hcard0)
    have hne : (univ.filter fun c => S.blk c = i).Nonempty := Finset.card_pos.mp hposcard
    have hR : 0 < S.blockRate r v i := blockRate_pos S r v hne
    have hA : 0 < 1 + M := by linarith
    have hdom' := h'.1
    have hdom'' := h''.1
    have hoff' := h'.2.1
    have hoff'' := h''.2.1
    have happrox := h'.2.2
    let d : Fin S.N → ℝ := fun c => r' c - r'' c
    have hpoint : ∀ c, S.blk c = i →
        d c ^ 2 / (1 + M) ≤
          (H (r' c) - H (r'' c)) * d c ∧
        (H (r' c) - H (r'' c)) * d c
          + (S.F r' c - S.F r'' c) / S.blockRate r v i * d c ≤ ω * |d c| := by
      intro c hc
      have hHd := H_diff_mul_ge (hx := hb' c hc) (hy := hb'' c hc)
      have hL := happrox c hc
      have hex := h''.2.2 c hc
      have he : (H (r' c) - H (r'' c)) +
          (S.F r' c - S.F r'' c) / S.blockRate r v i =
          (H (r' c) + S.F r' c / S.blockRate r v i) -
            (H (r c) + (S.Mv (S.predict r v) c - S.mu * H (r c)) /
              S.blockRate r v i) := by
        rw [← hex]
        ring
      have heabs : |(H (r' c) - H (r'' c)) +
          (S.F r' c - S.F r'' c) / S.blockRate r v i| ≤ ω := by
        rw [he]; exact hL
      have hrew : (H (r' c) - H (r'' c)) * d c +
          (S.F r' c - S.F r'' c) / S.blockRate r v i * d c =
          ((H (r' c) - H (r'' c)) +
            (S.F r' c - S.F r'' c) / S.blockRate r v i) * d c := by ring
      have hbound : ((H (r' c) - H (r'' c)) +
          (S.F r' c - S.F r'' c) / S.blockRate r v i) * d c ≤ ω * |d c| := by
        calc ((H (r' c) - H (r'' c)) +
              (S.F r' c - S.F r'' c) / S.blockRate r v i) * d c
            ≤ |((H (r' c) - H (r'' c)) +
              (S.F r' c - S.F r'' c) / S.blockRate r v i) * d c| := le_abs_self _
          _ = |(H (r' c) - H (r'' c)) +
              (S.F r' c - S.F r'' c) / S.blockRate r v i| * |d c| := abs_mul _ _
          _ ≤ ω * |d c| := mul_le_mul_of_nonneg_right heabs (abs_nonneg _)
      rw [← hrew] at hbound
      have hHd' : d c ^ 2 / (1 + M) ≤ (H (r' c) - H (r'' c)) * d c := by
        simpa [d] using hHd
      exact ⟨hHd', hbound⟩
    have hFfull_nonneg : 0 ≤ ∑ c, (S.F r' c - S.F r'' c) * d c := by
      have h := S.F_mono r' r'' hdom' hdom''
      simpa [d] using h
    have hFblock : (∑ c with S.blk c = i, (S.F r' c - S.F r'' c) * d c) =
        ∑ c, (S.F r' c - S.F r'' c) * d c := by
      apply block_sum_filter_eq_zero
      intro c hc
      have : r' c - r'' c = 0 := by rw [hoff' c hc, hoff'' c hc, sub_self]
      simp [d, this]
    have hFsum_nonneg : 0 ≤ ∑ c with S.blk c = i,
        (S.F r' c - S.F r'' c) / S.blockRate r v i * d c := by
      have hrew : (∑ c with S.blk c = i,
          (S.F r' c - S.F r'' c) / S.blockRate r v i * d c) =
          (∑ c with S.blk c = i, (S.F r' c - S.F r'' c) * d c) /
            S.blockRate r v i := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro c _
        ring
      rw [hrew, hFblock]
      exact div_nonneg hFfull_nonneg (le_of_lt hR)
    have hsumH : (∑ c with S.blk c = i, d c ^ 2 / (1 + M)) ≤
        ∑ c with S.blk c = i, (H (r' c) - H (r'' c)) * d c := by
      apply Finset.sum_le_sum
      intro c hc
      exact (hpoint c (Finset.mem_filter.mp hc).2).1
    have hsumbound : (∑ c with S.blk c = i,
        ((H (r' c) - H (r'' c)) * d c
          + (S.F r' c - S.F r'' c) / S.blockRate r v i * d c)) ≤
        ∑ c with S.blk c = i, ω * |d c| := by
      apply Finset.sum_le_sum
      intro c hc
      exact (hpoint c (Finset.mem_filter.mp hc).2).2
    have hsumE : (∑ c with S.blk c = i,
        ((H (r' c) - H (r'' c)) * d c
          + (S.F r' c - S.F r'' c) / S.blockRate r v i * d c)) =
        (∑ c with S.blk c = i, (H (r' c) - H (r'' c)) * d c) +
          ∑ c with S.blk c = i,
            (S.F r' c - S.F r'' c) / S.blockRate r v i * d c :=
      Finset.sum_add_distrib
    have hsumW : (∑ c with S.blk c = i, ω * |d c|) =
        ω * ∑ c with S.blk c = i, |d c| := by
      rw [Finset.mul_sum]
    have hmain : (∑ c with S.blk c = i, d c ^ 2) / (1 + M) ≤
        ω * ∑ c with S.blk c = i, |d c| := by
      have hsumdiv : (∑ c with S.blk c = i, d c ^ 2) / (1 + M) =
          ∑ c with S.blk c = i, d c ^ 2 / (1 + M) := by
        rw [Finset.sum_div]
      rw [hsumdiv]
      calc (∑ c with S.blk c = i, d c ^ 2 / (1 + M))
            ≤ ∑ c with S.blk c = i, (H (r' c) - H (r'' c)) * d c := hsumH
        _ ≤ (∑ c with S.blk c = i, (H (r' c) - H (r'' c)) * d c) +
              ∑ c with S.blk c = i,
                (S.F r' c - S.F r'' c) / S.blockRate r v i * d c :=
            le_add_of_nonneg_right hFsum_nonneg
        _ = ∑ c with S.blk c = i,
              ((H (r' c) - H (r'' c)) * d c
                + (S.F r' c - S.F r'' c) / S.blockRate r v i * d c) := by
            rw [hsumE]
        _ ≤ ∑ c with S.blk c = i, ω * |d c| := hsumbound
        _ = ω * ∑ c with S.blk c = i, |d c| := hsumW
    set S2 : ℝ := ∑ c with S.blk c = i, d c ^ 2 with hS2def
    have hS2_nonneg : 0 ≤ S2 :=
      Finset.sum_nonneg fun c _ => sq_nonneg (d c)
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt
      (s := Finset.univ.filter fun c => S.blk c = i)
      (f := fun c => |d c|) (g := fun _ => (1 : ℝ))
    have hsqabs : (∑ c ∈ Finset.univ.filter (fun c => S.blk c = i), |d c| ^ 2) = S2 := by
      rw [hS2def]
      apply Finset.sum_congr rfl
      intro c _
      rw [sq_abs]
    have hcard1 : (∑ c ∈ Finset.univ.filter (fun c => S.blk c = i), (1 : ℝ) ^ 2) =
        (S.blockDim i : ℝ) := by
      simp [blockDim]
    have hCauchy : (∑ c with S.blk c = i, |d c|) ≤
        Real.sqrt S2 * Real.sqrt (S.blockDim i) := by
      have hCS' : (∑ c ∈ Finset.univ.filter (fun c => S.blk c = i), |d c| * 1) ≤
          Real.sqrt (∑ c ∈ Finset.univ.filter (fun c => S.blk c = i), |d c| ^ 2) *
            Real.sqrt (∑ c ∈ Finset.univ.filter (fun c => S.blk c = i), (1 : ℝ) ^ 2) :=
        hCS
      rw [hsqabs, hcard1] at hCS'
      simpa [Finset.sum_filter] using hCS'
    have hmain' : S2 / (1 + M) ≤ ω * (Real.sqrt S2 * Real.sqrt (S.blockDim i)) := by
      calc S2 / (1 + M) ≤ ω * ∑ c with S.blk c = i, |d c| := by
            simpa [S2, d] using hmain
        _ ≤ ω * (Real.sqrt S2 * Real.sqrt (S.blockDim i)) :=
            mul_le_mul_of_nonneg_left hCauchy hω
    have hS2le : S2 ≤ (1 + M) * ω * (Real.sqrt S2 * Real.sqrt (S.blockDim i)) := by
      have := mul_le_mul_of_nonneg_left hmain' (le_of_lt hA)
      field_simp [ne_of_gt hA] at this
      nlinarith
    have hsqrtSq : Real.sqrt S2 * Real.sqrt S2 = S2 := by
      rw [← sq, Real.sq_sqrt hS2_nonneg]
    have hKnonneg : 0 ≤ (1 + M) * Real.sqrt (S.blockDim i) * ω := by
      have hs : 0 ≤ Real.sqrt (S.blockDim i) := Real.sqrt_nonneg _
      positivity
    by_cases hs0 : Real.sqrt S2 = 0
    · rw [hs0]
      exact hKnonneg
    · have hspos : 0 < Real.sqrt S2 := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
      have hineq : Real.sqrt S2 * Real.sqrt S2 ≤
          ((1 + M) * Real.sqrt (S.blockDim i) * ω) * Real.sqrt S2 := by
        calc Real.sqrt S2 * Real.sqrt S2 = S2 := hsqrtSq
          _ ≤ (1 + M) * ω * (Real.sqrt S2 * Real.sqrt (S.blockDim i)) := hS2le
          _ = ((1 + M) * Real.sqrt (S.blockDim i) * ω) * Real.sqrt S2 := by ring
      exact le_of_mul_le_mul_right hineq hspos
    

-- Sketch: by `Gen.Bisection.bisect_finds`-style facts: the final interval `[l, u]` has
-- `φ l ≤ 0` (`bisectInterval_lower`), `¬ φ u ≤ 0` (`bisectInterval_upper`),
-- width `(b − a)/2^n` (`bisectInterval_width`) and lies in `[a, b]`. Then
-- `0 ≥ φ l ≥ φ u − L(u − l) > −L(b−a)/2^n`, so `|φ l| ≤ L (b − a)/2^n`.
/-- Bisection finds an approximate root of a monotone Lipschitz function. -/
theorem bisect_root (φ : ℝ → ℝ) [DecidablePred fun x => φ x ≤ 0] {a b L : ℝ} (n : ℕ)
    (hab : a ≤ b) (hL : 0 ≤ L) (hmono : MonotoneOn φ (Set.Icc a b))
    (hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |φ x - φ y| ≤ L * |x - y|)
    (ha : φ a ≤ 0) (hb : 0 < φ b) :
    a ≤ Gen.Bisection.bisect a b (fun x => φ x ≤ 0) n ∧
      Gen.Bisection.bisect a b (fun x => φ x ≤ 0) n ≤ b ∧
      |φ (Gen.Bisection.bisect a b (fun x => φ x ≤ 0) n)| ≤ L * (b - a) / 2 ^ n := by
  let P : ℝ → Prop := fun x => φ x ≤ 0
  have hPn : ¬ P b := by
    dsimp [P]
    exact not_le.mpr hb
  have hlP : P (Gen.Bisection.bisect a b P n) := by
    simpa [Gen.Bisection.bisect] using
      Gen.Bisection.bisectInterval_lower a b P n (by simpa [P] using ha)
  have huP : ¬ P (Gen.Bisection.bisectInterval a b P n).2 :=
    Gen.Bisection.bisectInterval_upper a b P n hPn
  have hmem := Gen.Bisection.bisectInterval_mem a b P n hab
  have hw := Gen.Bisection.bisectInterval_width a b P n
  let l := Gen.Bisection.bisect a b P n
  let u := (Gen.Bisection.bisectInterval a b P n).2
  have hl_eq : l = (Gen.Bisection.bisectInterval a b P n).1 := rfl
  have hlu : l ≤ u := by
    have hwidth_nonneg : 0 ≤ u - l := by
      rw [show u - l = (b - a) / 2 ^ n by
        dsimp [u, l, Gen.Bisection.bisect]; exact hw]
      positivity
    linarith
  have hlmema : a ≤ l ∧ l ≤ b := by
    have := hmem.1
    have h2 := hmem.2
    constructor <;> linarith
  have humema : a ≤ u ∧ u ≤ b := by
    constructor
    · linarith [hmem.1]
    · exact hmem.2
  have hmono_lu : φ l ≤ φ u := hmono hlmema humema hlu
  have hφu_pos : 0 < φ u := by
    have : ¬ φ u ≤ 0 := huP
    exact not_le.mp this
  have hlip_lu := hlip l hlmema u humema
  have hlu_abs : |l - u| = u - l := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [hlu_abs] at hlip_lu
  have hdiff_le : φ u - φ l ≤ L * (u - l) := by
    rw [abs_of_nonpos (by linarith : φ l - φ u ≤ 0)] at hlip_lu
    linarith
  have hwidth : u - l = (b - a) / 2 ^ n := by
    dsimp [u, l]; exact hw
  have hLw_nonneg : 0 ≤ L * (b - a) / 2 ^ n := by positivity
  have hfinal : -φ l ≤ L * (b - a) / 2 ^ n := by
    have hdiff_le' : φ u - φ l ≤ L * (b - a) / 2 ^ n := by
      have : L * (b - a) / 2 ^ n = L * (u - l) := by rw [hwidth]; ring
      rw [this]
      exact hdiff_le
    have hrew : -(φ l) = (φ u - φ l) - φ u := by ring
    rw [hrew]
    linarith
  refine ⟨by simpa [P, l] using hlmema.1, ?_, ?_⟩
  · simpa [P, l] using hlmema.2
  · rw [abs_of_nonpos (by simpa [P, l] using hlP)]
    exact hfinal

/-- The scalar block equation of a one-coordinate block `{c}` as a function of the new
value `t`: `H t + F(r[c ↦ t])_c / R_i − (H(r_c) + ((M v̂)_c − µ H(r_c)) / R_i)`. -/
noncomputable def phi1 (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (c : Fin S.N) (t : ℝ) : ℝ :=
  H t + S.F (Function.update r c t) c / S.blockRate r v (S.blk c) -
    (H (r c) + (S.Mv (S.predict r v) c - S.mu * H (r c)) / S.blockRate r v (S.blk c))

private lemma phi1_monoOn {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} {c : Fin S.N}
    (hr : S.Dom r) {a b : ℝ} (hlo : S.lo c < a) :
    MonotoneOn (S.phi1 r v c) (Set.Icc a b) := by
  have hR : 0 < S.blockRate r v (S.blk c) :=
    blockRate_pos S r v ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩⟩
  intro x hx y hy hxy
  have hxlo : S.lo c < x := lt_of_lt_of_le hlo hx.1
  have hylo : S.lo c < y := lt_of_lt_of_le hlo hy.1
  have hdomx : S.Dom (Function.update r c x) := by
    intro c'
    by_cases hc' : c' = c
    · subst hc'; simpa [Function.update_self] using hxlo
    · simpa [Function.update_of_ne hc'] using hr c'
  have hdomy : S.Dom (Function.update r c y) := by
    intro c'
    by_cases hc' : c' = c
    · subst hc'; simpa [Function.update_self] using hylo
    · simpa [Function.update_of_ne hc'] using hr c'
  have hFmono := S.F_mono (Function.update r c x) (Function.update r c y) hdomx hdomy
  have hFsum : (∑ c', (S.F (Function.update r c x) c' - S.F (Function.update r c y) c') *
      (Function.update r c x c' - Function.update r c y c')) =
      (S.F (Function.update r c x) c - S.F (Function.update r c y) c) * (x - y) := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'
      simp [Function.update_of_ne hc']
    · intro hc
      simp at hc
  rw [hFsum] at hFmono
  have hFle : S.F (Function.update r c x) c ≤ S.F (Function.update r c y) c := by
    by_cases hxy' : x = y
    · subst hxy'; exact le_rfl
    · have hlt : x < y := lt_of_le_of_ne hxy hxy'
      by_contra hnot
      have hgt : S.F (Function.update r c y) c < S.F (Function.update r c x) c := lt_of_not_ge hnot
      have hpos : 0 < S.F (Function.update r c x) c - S.F (Function.update r c y) c := by linarith
      have hneg : x - y < 0 := by linarith
      have hlt0 : (S.F (Function.update r c x) c - S.F (Function.update r c y) c) *
          (x - y) < 0 := mul_neg_of_pos_of_neg hpos hneg
      linarith
  have hHle : H x ≤ H y := H_strictMono.monotone hxy
  have hdiv : S.F (Function.update r c x) c / S.blockRate r v (S.blk c) ≤
      S.F (Function.update r c y) c / S.blockRate r v (S.blk c) :=
    div_le_div_of_nonneg_right hFle (le_of_lt hR)
  unfold phi1
  linarith

-- Sketch: Let t = bisect a b (phi1 ≤ 0) n. `bisect_root` (monotonicity of phi1: H is
-- strictly increasing (`BlockFlow.H_strictMono`) and t ↦ F(r[c↦t])_c is nondecreasing on
-- (lo c, ∞) by `F_mono` applied to two updates of r at c, whose sum reduces to coordinate
-- c; R_i > 0) gives |phi1 t| ≤ L(b−a)/2^n ≤ ω and t ∈ [a,b] ⊆ (lo c, ∞). Then
-- `Function.update r c t` satisfies `IsApproxBlockResponse`: Dom (other coordinates
-- unchanged, r ∈ Dom), agrees off block (block = {c} by hsingle), and the residual at c is
-- phi1 t (unfold; `Function.update_self`).
/-- **One-dimensional local solve** (paper §5.2: "In dimension one use bisection"). -/
theorem solve1D {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (hr : S.Dom r) {c : Fin S.N}
    (hsingle : ∀ c', S.blk c' = S.blk c → c' = c)
    {a b L ω : ℝ} (n : ℕ) (hlo : S.lo c < a) (hab : a ≤ b) (hL : 0 ≤ L)
    [DecidablePred fun x => S.phi1 r v c x ≤ 0]
    (hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |S.phi1 r v c x - S.phi1 r v c y| ≤ L * |x - y|)
    (ha : S.phi1 r v c a ≤ 0) (hb : 0 < S.phi1 r v c b)
    (hn : L * (b - a) / 2 ^ n ≤ ω) :
    S.IsApproxBlockResponse r v (S.blk c) ω
      (Function.update r c (Gen.Bisection.bisect a b (fun x => S.phi1 r v c x ≤ 0) n)) := by
  let t := Gen.Bisection.bisect a b (fun x => S.phi1 r v c x ≤ 0) n
  have hmono : MonotoneOn (S.phi1 r v c) (Set.Icc a b) :=
    phi1_monoOn S hr hlo
  have hroot := bisect_root (S.phi1 r v c) n hab hL hmono hlip ha hb
  have htmem : a ≤ t ∧ t ≤ b := ⟨hroot.1, hroot.2.1⟩
  have hbound : |S.phi1 r v c t| ≤ L * (b - a) / 2 ^ n := hroot.2.2
  have hbound_le : |S.phi1 r v c t| ≤ ω := le_trans hbound hn
  have htlo : S.lo c < t := lt_of_lt_of_le hlo htmem.1
  have hdom : S.Dom (Function.update r c t) := by
    intro c'
    by_cases hc' : c' = c
    · subst hc'; simpa [Function.update_self] using htlo
    · simpa [Function.update_of_ne hc'] using hr c'
  refine ⟨hdom, ?_, ?_⟩
  · intro c' hc'
    have hne : c' ≠ c := by
      intro heq
      subst heq
      exact hc' rfl
    simpa [Function.update_of_ne hne]
  · intro c' hc'
    have hc'_eq : c' = c := hsingle c' hc'
    subst c'
    simp only [Function.update_self]
    have hres : (H t + S.F (Function.update r c t) c / S.blockRate r v (S.blk c)) -
        (H (r c) + (S.Mv (S.predict r v) c - S.mu * H (r c)) /
          S.blockRate r v (S.blk c)) = S.phi1 r v c t := by
      unfold phi1
      ring
    rw [hres]
    exact hbound_le

end BlockFlow.Rbcd.SaddleSystem
