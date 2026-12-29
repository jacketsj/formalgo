import BlockFlow.Ipm.Saddle
import BlockFlow.Rbcd.LocalSolve

/-!
# Brackets for the one-dimensional local solves (paper §5.2), task P6b

For linear costs and one-coordinate blocks (the max-flow case), each block equation is the
scalar equation `φ(t) = H(t) + (A − B/(1 + h t))/R − rhs = 0` on `t > −1/h`, with `B > 0` (the
barrier). Explicitly:
* `bracket`: with `Q = |rhs| + (|A| + B)/R + 1` and `Q' = |A|/R + |rhs| + 1`, the points
  `a = min 0 ((B/(R Q') − 1)/h)` and `b = 2^(⌈Q⌉₊ + 1)` satisfy `−1/h < a ≤ b`, `φ a ≤ 0 < φ b`,
  and `φ` is `(1 + B h/(R (1 + h a)²))`-Lipschitz and monotone on `[a, b]`;
* `phi1_linear`: for a cost gradient that is constant (`gC z = w`), the solver's scalar block
  function `phi1` (R4) of the refinement system has exactly this form.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.Bracket

open BlockFlow

/-- The scalar block function. -/
noncomputable def phiS (A B R h rhs : ℝ) (t : ℝ) : ℝ := H t + (A - B / (1 + h * t)) / R - rhs

private lemma H_lipschitz_diff (a b : ℝ) : |H a - H b| ≤ |a - b| := by
  have hsum : D1 a b + D1 b a = (H a - H b) * (a - b) := by
    unfold D1; ring
  have h1 := D1_nonneg a b
  have h2 := D1_nonneg b a
  have hu := D1_upper a b
  have hu2 := D1_upper b a
  have hing : (b - a) ^ 2 = (a - b) ^ 2 := by ring
  have habsprod : |(H a - H b) * (a - b)| ≤ (a - b) ^ 2 := by
    rw [← hsum]
    have hpos : 0 ≤ D1 a b + D1 b a := by linarith
    rw [abs_of_nonneg hpos]
    linarith
  have habsprod' : |H a - H b| * |a - b| ≤ |a - b| ^ 2 := by
    rw [abs_mul, ← sq_abs (a - b)] at habsprod
    exact habsprod
  by_cases h : |a - b| = 0
  · have hz : a - b = 0 := abs_eq_zero.mp h
    have hab : a = b := sub_eq_zero.mp hz
    subst hab
    simp
  · have hpos : 0 < |a - b| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
    have hsq : |a - b| ^ 2 = |a - b| * |a - b| := by ring
    rw [hsq] at habsprod'
    exact le_of_mul_le_mul_right habsprod' hpos

-- Sketch: (b side) H(2^j − 1) = j and H monotone: H b ≥ ⌈Q⌉₊ + 1 ≥ Q + 1 for b = 2^(⌈Q⌉₊+1)
-- (b ≥ 2^(⌈Q⌉₊+1) − 1); −B/(R(1+hb)) ≥ −B/R (b ≥ 0); so φ b ≥ Q + 1 − |A|/R − B/R − |rhs| = 2 > 0.
-- (a side) if B/(R Q') ≥ 1 then a = 0 and φ 0 = (A − B)/R − rhs ≤ |A|/R − Q' − ... ≤ −1 < 0;
-- else 1 + h a = B/(R Q') > 0 and H a ≤ 0 (a ≤ 0), so φ a ≤ |A|/R − Q' + |rhs|·… = |A|/R −
-- B/(R(1+ha)) + |rhs| = |A|/R − Q' + |rhs| = −1 < 0. Also a > −1/h since 1 + h a > 0, a ≤ 0 ≤ b.
-- (Lipschitz/monotone) H is 1-Lipschitz and increasing; t ↦ −B/(R(1+ht)) is increasing with
-- derivative B h/(R(1+ht)²) ≤ B h/(R(1+ha)²) on [a,b] (mean value theorem or direct algebra on
-- the difference quotient).
/-- **Explicit bracket** for the scalar block equation. -/
theorem bracket {A B R h rhs : ℝ} (hB : 0 < B) (hR : 0 < R) (hh : 0 < h) :
    let Q := abs rhs + (abs A + B) / R + 1
    let Q' := abs A / R + abs rhs + 1
    let a := min 0 ((B / (R * Q') - 1) / h)
    let b : ℝ := 2 ^ (⌈Q⌉₊ + 1)
    (-1) / h < a ∧ a ≤ b ∧ phiS A B R h rhs a ≤ 0 ∧ 0 < phiS A B R h rhs b ∧
      MonotoneOn (phiS A B R h rhs) (Set.Icc a b) ∧
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        abs (phiS A B R h rhs x - phiS A B R h rhs y) ≤
          (1 + B * h / (R * (1 + h * a) ^ 2)) * abs (x - y) := by
  dsimp only
  set Q : ℝ := abs rhs + (abs A + B) / R + 1
  set Q' : ℝ := abs A / R + abs rhs + 1
  set a : ℝ := min 0 ((B / (R * Q') - 1) / h)
  set b : ℝ := (2 : ℝ) ^ (⌈Q⌉₊ + 1)
  have hQ'pos : 0 < Q' := by
    dsimp [Q']
    have h1 : 0 ≤ |A| / R := div_nonneg (abs_nonneg A) hR.le
    have h2 : 0 ≤ |rhs| := abs_nonneg rhs
    linarith
  have hRQ'pos : 0 < R * Q' := mul_pos hR hQ'pos
  have hBratio : 0 < B / (R * Q') := div_pos hB hRQ'pos
  have hx_pos : 0 < 1 + h * a := by
    rcases le_total 0 ((B / (R * Q') - 1) / h) with h0 | h0
    · have ha0 : a = 0 := min_eq_left h0
      rw [ha0]
      norm_num
    · have hax : a = (B / (R * Q') - 1) / h := min_eq_right h0
      rw [hax]
      have hcalc : 1 + h * ((B / (R * Q') - 1) / h) = B / (R * Q') := by
        field_simp [hh.ne']
        ring
      rw [hcalc]
      exact hBratio
  have hha : (-1) / h < a := by
    have hmul : -1 < h * a := by linarith
    rw [div_lt_iff₀ hh]
    nlinarith
  have ha0le : a ≤ 0 := by
    dsimp [a]; exact min_le_left _ _
  have hbpos : 0 < b := by
    dsimp [b]; positivity
  have hab : a ≤ b := le_trans ha0le hbpos.le
  have hphi_a : phiS A B R h rhs a ≤ 0 := by
    rcases le_total 0 ((B / (R * Q') - 1) / h) with h0 | h0
    · have ha0 : a = 0 := min_eq_left h0
      have hnum : 0 ≤ B / (R * Q') - 1 := by
        have hm := mul_nonneg hh.le h0
        have hxmul : ((B / (R * Q') - 1) / h) * h = B / (R * Q') - 1 := by
          field_simp [hh.ne']
        nlinarith [hm, hxmul]
      have hBge : R * Q' ≤ B := by
        have := (le_div_iff₀ hRQ'pos).mp (by linarith : 1 ≤ B / (R * Q'))
        nlinarith
      have hBR : Q' ≤ B / R := by
        rw [le_div_iff₀ hR]
        nlinarith
      have hA : A / R ≤ |A| / R := div_le_div_of_nonneg_right (le_abs_self A) hR.le
      have hrhs : -rhs ≤ |rhs| := neg_le_abs rhs
      have hQ'eq : Q' = |A| / R + |rhs| + 1 := rfl
      have hval : phiS A B R h rhs a = (A - B) / R - rhs := by
        dsimp [phiS]
        rw [ha0, H_zero]
        norm_num
      rw [hval]
      have hdiv : (A - B) / R = A / R - B / R := by field_simp [hR.ne']
      rw [hdiv]
      linarith
    · have hax : a = (B / (R * Q') - 1) / h := min_eq_right h0
      have hfac : 1 + h * a = B / (R * Q') := by
        rw [hax]
        field_simp [hh.ne']
        ring
      have hdivB : B / (1 + h * a) = R * Q' := by
        rw [hfac]
        field_simp [hB.ne', hRQ'pos.ne']
      have hHa : H a ≤ 0 := H_nonpos_of_nonpos ha0le
      have hA : A / R ≤ |A| / R := div_le_div_of_nonneg_right (le_abs_self A) hR.le
      have hrhs : -rhs ≤ |rhs| := neg_le_abs rhs
      have hval : phiS A B R h rhs a = H a + (A - R * Q') / R - rhs := by
        dsimp [phiS]
        rw [hdivB]
      rw [hval]
      have hdiv : (A - R * Q') / R = A / R - Q' := by
        field_simp [hR.ne']
      rw [hdiv]
      dsimp [Q']
      linarith
  have hphi_b : 0 < phiS A B R h rhs b := by
    let n : ℕ := ⌈Q⌉₊
    have hb_eq : b = (2 : ℝ) ^ (n + 1) := rfl
    have hpoint : (2 : ℝ) ^ (n + 1) - 1 < b := by
      rw [hb_eq]
      have := pow_pos (by norm_num : (0 : ℝ) < 2) (n + 1)
      linarith
    have hHpow : (n : ℝ) + 1 ≤ H b := by
      have hle : H ((2 : ℝ) ^ (n + 1) - 1) ≤ H b :=
        H_strictMono.monotone hpoint.le
      rw [H_on_powers (n + 1)] at hle
      push_cast at hle
      linarith
    have hQle : Q ≤ (n : ℝ) := by
      dsimp [n]
      exact Nat.le_ceil Q
    have hden : 1 ≤ 1 + h * b := by
      nlinarith [mul_pos hh hbpos]
    have hBdiv : B / (1 + h * b) ≤ B := by
      rw [div_le_iff₀ (by linarith : 0 < 1 + h * b)]
      nlinarith
    have hAneg : -|A| ≤ A := neg_abs_le A
    have hrhs : rhs ≤ |rhs| := le_abs_self rhs
    have hval : phiS A B R h rhs b = H b + (A - B / (1 + h * b)) / R - rhs := rfl
    rw [hval]
    have hlow1 : (A - B / (1 + h * b)) / R ≥ -((abs A + B) / R) := by
      rw [ge_iff_le, ← neg_div, div_le_div_iff_of_pos_right hR]
      linarith
    dsimp [Q] at hQle
    linarith
  refine ⟨hha, hab, hphi_a, hphi_b, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx_lo : -1 / h < x := lt_of_lt_of_le hha hx.1
    have hy_lo : -1 / h < y := lt_of_lt_of_le hha hy.1
    have hx_pos : 0 < 1 + h * x := by
      have hm := mul_lt_mul_of_pos_left hx_lo hh
      have hcalc : h * (-1 / h) = -1 := by field_simp [hh.ne']
      linarith
    have hy_pos : 0 < 1 + h * y := by
      have hm := mul_lt_mul_of_pos_left hy_lo hh
      have hcalc : h * (-1 / h) = -1 := by field_simp [hh.ne']
      linarith
    have hHxy : H x ≤ H y := H_strictMono.monotone hxy
    have hbar : 1 / (1 + h * x) ≥ 1 / (1 + h * y) := by
      rw [ge_iff_le, div_le_div_iff₀ hy_pos hx_pos]
      nlinarith
    have hdiff : phiS A B R h rhs y - phiS A B R h rhs x =
        (H y - H x) + (B / R) * (1 / (1 + h * x) - 1 / (1 + h * y)) := by
      dsimp [phiS]
      field_simp
      ring
    have hnonneg : 0 ≤ phiS A B R h rhs y - phiS A B R h rhs x := by
      rw [hdiff]
      have : 0 ≤ B / R * (1 / (1 + h * x) - 1 / (1 + h * y)) :=
        mul_nonneg (div_nonneg hB.le hR.le) (by linarith)
      linarith
    linarith
  · intro x hx y hy
    have ha_pos : 0 < 1 + h * a := hx_pos
    have hx_ge : a ≤ x := hx.1
    have hy_ge : a ≤ y := hy.1
    have hx_pos : 0 < 1 + h * x := by
      have : 1 + h * a ≤ 1 + h * x := by nlinarith
      linarith
    have hy_pos : 0 < 1 + h * y := by
      have : 1 + h * a ≤ 1 + h * y := by nlinarith
      linarith
    have hHxy : |H x - H y| ≤ |x - y| := H_lipschitz_diff x y
    have hident : phiS A B R h rhs x - phiS A B R h rhs y =
        (H x - H y) + (B * h / (R * (1 + h * x) * (1 + h * y))) * (x - y) := by
      dsimp [phiS]
      field_simp [hh.ne', hx_pos.ne', hy_pos.ne']
      ring
    have hmpos : 0 < 1 + h * a := ha_pos
    have hux : 1 + h * a ≤ 1 + h * x := by nlinarith
    have huy : 1 + h * a ≤ 1 + h * y := by nlinarith
    have hden_le : (1 + h * a) ^ 2 ≤ (1 + h * x) * (1 + h * y) := by
      have h1 : (1 + h * a) * (1 + h * a) ≤ (1 + h * x) * (1 + h * a) :=
        mul_le_mul_of_nonneg_right hux hmpos.le
      have h2 : (1 + h * x) * (1 + h * a) ≤ (1 + h * x) * (1 + h * y) :=
        mul_le_mul_of_nonneg_left huy hx_pos.le
      nlinarith
    have hcoef : B * h / (R * (1 + h * x) * (1 + h * y)) ≤
        B * h / (R * (1 + h * a) ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity : 0 ≤ B * h)
      · positivity
      · have hRpos : 0 < R := hR
        have hdpos : 0 < (1 + h * a) ^ 2 := sq_pos_of_pos hmpos
        nlinarith [hden_le, hdpos]
    calc
      abs (phiS A B R h rhs x - phiS A B R h rhs y)
          = abs ((H x - H y) +
              (B * h / (R * (1 + h * x) * (1 + h * y))) * (x - y)) := by rw [hident]
      _ ≤ |H x - H y| +
            |(B * h / (R * (1 + h * x) * (1 + h * y))) * (x - y)| := abs_add_le _ _
      _ = |H x - H y| +
            (B * h / (R * (1 + h * x) * (1 + h * y))) * |x - y| := by
          rw [abs_mul]
          have hc : 0 ≤ B * h / (R * (1 + h * x) * (1 + h * y)) := by positivity
          rw [abs_of_nonneg hc]
      _ ≤ |x - y| + (B * h / (R * (1 + h * a) ^ 2)) * |x - y| := by
          gcongr
      _ = (1 + B * h / (R * (1 + h * a) ^ 2)) * |x - y| := by ring

end BlockFlow.Ipm.Bracket

namespace BlockFlow.Ipm.Saddle

open BlockFlow

variable {I : BlockInstance}

private lemma blockRate_pos_aux (S : Rbcd.SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    {i : Fin S.q} (hne : (Finset.univ.filter fun c => S.blk c = i).Nonempty) :
    0 < S.blockRate r v i := by
  unfold Rbcd.SaddleSystem.blockRate Rbcd.SaddleSystem.bCoef
  have hcard : (1 : ℝ) ≤ ((Finset.univ.filter fun c => S.blk c = i).card : ℝ) := by
    have hcpos : 0 < (Finset.univ.filter fun c => S.blk c = i).card := Finset.card_pos.mpr hne
    exact_mod_cast hcpos
  have hsumabs : 0 ≤ ∑ c with S.blk c = i, |r c| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsumF : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsumM : 0 ≤ ∑ j, S.mBlock i j * S.aCoef v j := by
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg
    · unfold Rbcd.SaddleSystem.mBlock
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · unfold Rbcd.SaddleSystem.aCoef
      have := abs_nonneg (v j)
      linarith
  have hb : 0 < ((Finset.univ.filter fun c => S.blk c = i).card : ℝ) +
      ∑ c with S.blk c = i, |r c| := by linarith
  nlinarith

-- Sketch: unfold `phi1` and `system`'s F at `Function.update r c t` (on the domain `moved` is
-- X(1 + h t) at c; other coordinates unchanged): F_c(t) = X_c/(αh)·(st.c c + [τ w]_c −
-- k_c/(X_c(1 + h t)) − AT y c), with the cost term constant since gC ≡ w. So A = X_c(c + τ w −
-- AT y)_c/(αh) and B = k_c/(αh) > 0 (mult_pos), R = blockRate, rhs as in phi1. Algebra.
/-- For linear costs the scalar block function has the bracketed form. -/
theorem phi1_linear (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (w : Fin I.J → ℝ) (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (r : Fin (Fintype.card I.Coord) → ℝ) (v : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) → ℝ)
    (c : Fin (Fintype.card I.Coord)) :
    ∃ A B rhs : ℝ, 0 < B ∧ ∀ t, -1 / h < t →
      (system X y st (fun _ => w) 𝒞 hyp hτ).phi1 r v c t =
        Bracket.phiS A B ((system X y st (fun _ => w) 𝒞 hyp hτ).blockRate r v
          ((system X y st (fun _ => w) 𝒞 hyp hτ).blk c)) h rhs t := by
  let S := system X y st (fun _ => w) 𝒞 hyp hτ
  change ∃ A B rhs : ℝ, 0 < B ∧ ∀ t, -1 / h < t →
    S.phi1 r v c t =
      Bracket.phiS A B (S.blockRate r v (S.blk c)) h rhs t
  let c' : I.Coord := (Fintype.equivFin I.Coord).symm c
  let G : ℝ := match c' with
    | .inl e => st.c (.inl e)
    | .inr (.inl e) => st.c (.inr (.inl e))
    | .inr (.inr j) => st.tau * w j + st.c (.inr (.inr j))
  let R := S.blockRate r v (S.blk c)
  let B := I.mult c' / (α * h)
  let rhs := H (r c)
  let A := X c' / (α * h) * (G - I.AT y c') - S.Mv (S.predict r v) c + mu * H (r c)
  refine ⟨A, B, rhs, ?_, ?_⟩
  · have hαh : 0 < α * h := mul_pos hyp.α_pos hyp.h_pos
    exact div_pos (I.mult_pos c') hαh
  · intro t ht
    have hαh : 0 < α * h := mul_pos hyp.α_pos hyp.h_pos
    have hRpos : 0 < R := by
      dsimp only [R]
      apply blockRate_pos_aux
      exact ⟨c, by simp⟩
    have hRne : R ≠ 0 := hRpos.ne'
    have hαhne : α * h ≠ 0 := hαh.ne'
    have hfac_pos : 0 < 1 + h * t := by
      have hm := mul_lt_mul_of_pos_left ht hyp.h_pos
      have hcalc : h * (-1 / h) = -1 := by field_simp [hyp.h_pos.ne']
      linarith
    have hfacne : 1 + h * t ≠ 0 := hfac_pos.ne'
    let r_t : Fin (Fintype.card I.Coord) → ℝ := Function.update r c t
    have hrt_c' : (fun d => r_t (Fintype.equivFin I.Coord d)) c' = t := by
      simp [r_t, c']
    have hmoved : moved I X h (fun d => r_t (Fintype.equivFin I.Coord d)) c' =
        X c' * (1 + h * t) := by
      unfold moved
      rw [hrt_c']
      rw [if_pos hfac_pos]
    have hgrad : I.gradPsi (fun _ => w) st
        (moved I X h (fun d => r_t (Fintype.equivFin I.Coord d))) c' =
        G - I.mult c' / (X c' * (1 + h * t)) := by
      rcases c' with e | e | j
      · simp only [BlockInstance.gradPsi, G, BlockInstance.mult]
        rw [hmoved]
      · simp only [BlockInstance.gradPsi, G, BlockInstance.mult]
        rw [hmoved]
      · simp only [BlockInstance.gradPsi, G, BlockInstance.mult]
        rw [hmoved]
    have hXne : X c' ≠ 0 := (hyp.pos c').ne'
    have hF : S.F r_t c = X c' / (α * h) * (G - I.AT y c') - B / (1 + h * t) := by
      dsimp only [S, system, systemWith]
      change X c' / (α * h) *
          (I.gradPsi (fun _ => w) st
            (moved I X h (fun d => r_t (Fintype.equivFin I.Coord d))) c' -
            I.AT y c') = _
      rw [hgrad]
      dsimp only [B]
      field_simp [hXne, hαhne, hfacne]
      ring
    have hmu : S.mu = mu := rfl
    have hphi1_unfold : S.phi1 r v c t =
        H t + S.F (Function.update r c t) c / R -
          (H (r c) + (S.Mv (S.predict r v) c - S.mu * H (r c)) / R) := by
      dsimp only [Rbcd.SaddleSystem.phi1, R]
    rw [hphi1_unfold, hmu]
    change H t + S.F r_t c / R -
        (H (r c) + (S.Mv (S.predict r v) c - mu * H (r c)) / R) =
      H t + (A - B / (1 + h * t)) / R - rhs
    rw [hF]
    dsimp only [A, rhs]
    field_simp [hRne]
    ring

end BlockFlow.Ipm.Saddle
