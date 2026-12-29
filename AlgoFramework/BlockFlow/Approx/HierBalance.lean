import BlockFlow.Approx.Routing
import BlockFlow.Approx.HierPush

/-!
# LRW Claim 4.8 (task X1c)

Frozen (manager-written). Source: `briefs/sources/LRW25_sec3_4.tex.txt`. Index shift: the paper's
levels `1..L` are our `0..L-1` (paper level `i` = our `i-1`).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

private lemma balance_degIn_nonneg (hc : ∀ e, 0 < c e) (F : Fin m → Prop) [DecidablePred F]
    (v : Fin n) : 0 ≤ degIn G c F v := by
  unfold degIn
  apply Finset.sum_nonneg
  intro e _
  exact le_of_lt (hc e)

private lemma balance_routable_neg {b : Fin n → ℝ} {α : ℝ} (hb : Routable G c b α) :
    Routable G c (fun v => -b v) α := by
  rcases hb with ⟨f, hfdiv, hfb⟩
  refine ⟨fun e => -f e, ?_, ?_⟩
  · intro v
    have h : G.inflow (fun e => -f e) v = -G.inflow f v := by
      unfold Digraph.inflow
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hh : G.head e = v <;> by_cases ht : G.tail e = v <;>
        simp [hh, ht] <;> ring
    rw [h, hfdiv v]
  · intro e
    rw [abs_neg]
    exact hfb e

private lemma balance_cutDemand_sub {f g : Fin n → ℝ} (C : Finset (Fin n)) :
    cutDemand (fun v => f v - g v) C = cutDemand f C - cutDemand g C := by
  unfold cutDemand
  rw [Finset.sum_sub_distrib]

private lemma balance_cutDemand_congr {f g : Fin n → ℝ} (C : Finset (Fin n))
    (h : ∀ v, f v = g v) : cutDemand f C = cutDemand g C := by
  unfold cutDemand
  apply Finset.sum_congr rfl
  intro v _
  rw [h v]

private lemma balance_positive_part {P : ℕ → Fin n → ℕ} {L : ℕ} {α β : ℝ}
    (hc : ∀ e, 0 < c e) (h : Hyp G c P L α β) (i : ℕ) (hi : i + 1 < L)
    {x : Fin n → ℝ} (hx : ∀ v, |x v| ≤ degIn G c (CrossR G P L i) v) :
    ∃ y : Fin n → ℝ,
      (∀ v, 0 ≤ y v ∧
        y v ≤ 2 * degIn G c (CrossP G (P i)) v +
          2 * L * β * degIn G c (CrossP G (P (i + 1))) v) ∧
      (∀ C : Clusters (P (i + 1)),
        cutDemand (fun v => max (x v) 0 - y v) C.1 = 0) ∧
      Routable G c (fun v => max (x v) 0 - y v) (2 * ((L : ℝ) - 1 - i) * β) := by
  classical
  let s : Fin n → ℝ := fun v => max (x v) 0
  have hs_nonneg : ∀ v, 0 ≤ s v := fun v => le_max_right _ _
  have hs_le : ∀ v, s v ≤ degIn G c (CrossR G P L i) v := by
    intro v
    have h1 : s v ≤ |x v| := max_le (le_abs_self (x v)) (abs_nonneg (x v))
    exact le_trans h1 (hx v)
  have hilt : i < L := by omega
  obtain ⟨y', hy'bounds, hy'flow⟩ :=
    push G c hc h i hilt (x := s) (fun v => ⟨hs_nonneg v, hs_le v⟩)
  have hβ_nonneg : 0 ≤ β := le_trans (by norm_num) h.one_le_β
  have hκ_nonneg : 0 ≤ 2 * ((L : ℝ) - 1 - i) * β := by
    have hcast : (i : ℝ) + 1 < (L : ℝ) := by exact_mod_cast hi
    have hdiff : 0 ≤ (L : ℝ) - 1 - (i : ℝ) := by linarith
    positivity
  obtain ⟨y, hy_bounds, hy_bal, hy_flow⟩ :=
    truncate G c hκ_nonneg hc (P (i + 1)) (x := s) (y' := y')
      hs_nonneg (fun v => (hy'bounds v).1) (by
        -- flow `y' - s` is exactly the push output
        exact hy'flow)
  have hκ_le : 2 * ((L : ℝ) - 1 - i) * β ≤ 2 * (L : ℝ) * β := by
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith [h.one_le_β]
  refine ⟨y, ?_, ?_, ?_⟩
  · intro v
    have hy0 := (hy_bounds v).1
    have hyup := (hy_bounds v).2
    have hy'up := (hy'bounds v).2
    have hdegP : 0 ≤ degIn G c (CrossP G (P (i + 1))) v :=
      balance_degIn_nonneg G c hc (CrossP G (P (i + 1))) v
    have hmul := mul_le_mul_of_nonneg_right hκ_le hdegP
    refine ⟨hy0, ?_⟩
    nlinarith
  · intro C
    exact hy_bal C
  · have hneg := balance_routable_neg G c hy_flow
    have hcongr : ∀ v, -(y v - s v) = max (x v) 0 - y v := by
      intro v
      dsimp only [s]
      ring
    exact route_congr G c hcongr hneg

-- Sketch (paper Subclaims 4.11 and Claim 4.8): for x ≥ 0 apply `push` then `truncate` (X0) with
-- the partition `P (i+1)` (congestion 2(L-1-i)β ≤ 2Lβ); for general x split into positive and
-- negative parts and subtract the two flows (congestion 4Lβ).
theorem balance {P : ℕ → Fin n → ℕ} {L : ℕ} {α β : ℝ} (hc : ∀ e, 0 < c e) (h : Hyp G c P L α β)
    (i : ℕ) (hi : i + 1 < L) {x : Fin n → ℝ} (hx : ∀ v, |x v| ≤ degIn G c (CrossR G P L i) v) :
    ∃ y : Fin n → ℝ,
      (∀ v, |y v| ≤ 2 * degIn G c (CrossP G (P i)) v +
        2 * L * β * degIn G c (CrossP G (P (i + 1))) v) ∧
      (∀ C : Clusters (P (i + 1)), cutDemand (fun v => x v - y v) C.1 = 0) ∧
      Routable G c (fun v => x v - y v) (4 * L * β) := by
  classical
  -- positive and negative parts of x
  let xp : Fin n → ℝ := fun v => max (x v) 0
  let xn : Fin n → ℝ := fun v => max (-x v) 0
  have hx_eq : ∀ v, x v = xp v - xn v := by
    intro v
    dsimp only [xp, xn]
    rcases le_total (x v) 0 with hle | hle
    · rw [max_eq_right hle, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left hle, max_eq_right (by linarith)]
      ring
  have hxp_nonneg : ∀ v, 0 ≤ xp v := fun v => le_max_right _ _
  have hxn_nonneg : ∀ v, 0 ≤ xn v := fun v => le_max_right _ _
  have hxp_le : ∀ v, xp v ≤ degIn G c (CrossR G P L i) v := by
    intro v
    have h1 : xp v ≤ |x v| := max_le (le_abs_self (x v)) (abs_nonneg (x v))
    exact le_trans h1 (hx v)
  have hxn_le : ∀ v, xn v ≤ degIn G c (CrossR G P L i) v := by
    intro v
    have h1 : xn v ≤ |x v| := max_le (neg_le_abs (x v)) (abs_nonneg (x v))
    exact le_trans h1 (hx v)
  -- apply positive-part lemma to xp and to -x (whose positive part is xn)
  obtain ⟨yp, hyp_bounds, hyp_bal, hyp_flow⟩ :=
    balance_positive_part G c hc h i hi (x := x) hx
  have hxneg : ∀ v, |(-x) v| ≤ degIn G c (CrossR G P L i) v := by
    intro v
    simpa [abs_neg] using hx v
  obtain ⟨yn, hyn_bounds, hyn_bal, hyn_flow⟩ :=
    balance_positive_part G c hc h i hi (x := fun v => -x v) hxneg
  let y : Fin n → ℝ := fun v => yp v - yn v
  have hβ_nonneg : 0 ≤ β := le_trans (by norm_num) h.one_le_β
  have hLβ : 0 ≤ L * β := mul_nonneg (Nat.cast_nonneg L) hβ_nonneg
  have hbound : ∀ v, |y v| ≤
      2 * degIn G c (CrossP G (P i)) v +
        2 * L * β * degIn G c (CrossP G (P (i + 1))) v := by
    intro v
    let B := 2 * degIn G c (CrossP G (P i)) v +
        2 * L * β * degIn G c (CrossP G (P (i + 1))) v
    have hBp : yp v ≤ B := (hyp_bounds v).2
    have hBn : yn v ≤ B := (hyn_bounds v).2
    have hyp0 : 0 ≤ yp v := (hyp_bounds v).1
    have hyn0 : 0 ≤ yn v := (hyn_bounds v).1
    have hyb : y v = yp v - yn v := rfl
    rw [hyb]
    have hmax : |yp v - yn v| ≤ B := by
      rw [abs_le]
      constructor <;> linarith
    exact hmax
  have hbal : ∀ C : Clusters (P (i + 1)), cutDemand (fun v => x v - y v) C.1 = 0 := by
    intro C
    -- xp - yp = x - yp ; xn - yn = -x - yn
    have h1 : cutDemand (fun v => xp v - yp v) C.1 = 0 := hyp_bal C
    have h2 : cutDemand (fun v => xn v - yn v) C.1 = 0 := by
      exact hyn_bal C
    have hfun : (fun v => x v - y v) =
        fun v => (xp v - yp v) - (xn v - yn v) := by
      funext v
      rw [hx_eq v]
      dsimp only [y]
      ring
    change cutDemand (fun v => x v - y v) C.1 = 0
    rw [hfun, balance_cutDemand_sub]
    rw [h1, h2]
    ring
  have hflow : Routable G c (fun v => x v - y v) (4 * L * β) := by
    have hneg_n := balance_routable_neg G c hyn_flow
    have hsum := route_add G c hyp_flow hneg_n
    have hfun : (fun v => (xp v - yp v) + -(xn v - yn v)) =
        fun v => x v - y v := by
      funext v
      rw [hx_eq v]
      dsimp only [y]
      ring
    rw [hfun] at hsum
    apply route_mono G c (fun e => (hc e).le) _ hsum
    -- 2 * ((L - 1 - i) * β) ≤ 4 * L * β
    have hcast : (i : ℝ) + 1 < (L : ℝ) := by exact_mod_cast hi
    have hβ := hβ_nonneg
    nlinarith
  exact ⟨y, hbound, hbal, hflow⟩

end BlockFlow.Approx
