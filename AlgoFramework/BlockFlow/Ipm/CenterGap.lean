import BlockFlow.Ipm.Certificate
import BlockFlow.Core.System

/-!
# The certificate gap at a center (paper §6 "Prices"), task P10e

At an exact center `X*` of a stage with `c = 0`, `τ > 0`, with prices `y*` (zero residual),
the flow `f = f* + ℓ` and vertex prices `p = y*_bal/τ` have certificate gap at most `ν/τ`:
`C(z(f)) − 𝒞(f, p) ≤ ν/τ`. Derivation: the slack and load rows give `y_cap = −1/s` and
`y_load = τ∇C − k/z`, so the flow row gives `τ g_e = 1/f_e − 1/s_e + a_e k_j/z_j` for the
reduced gradient `g`. Each gap term `max(g f, −g s) ≤ (1 + a_e k_j f_e/z_j)/τ`, and
`Σ_e (1 + a_e k_j f_e/z_j) = m + Σ_j k_j = 2m ≤ ν` using `z = P f` at the center.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.CenterGap

open BlockFlow Finset

variable {I : BlockInstance}

/-- Recover the (unshifted) flow `f* + ℓ` of a lifted point. -/
def flowBack (I : BlockInstance) (X : I.Coord → ℝ) : Fin I.m → ℝ :=
  fun e => I.flowOf X e + I.lower e

/-- Vertex prices `y_bal / τ`. -/
noncomputable def vertexPrices (I : BlockInstance) (y : I.Row → ℝ) (τ : ℝ) : Fin I.n → ℝ :=
  fun v => y (.inl v) / τ

-- Sketch: unfold `Ipm.Certificate.certificateValue` (P1): objective f − 𝒞 = Σ_e max(g_e f'_e, −g_e(u'_e − f'_e))
-- with f' = flowOf X (shifted flow) and u' − f' = slackOf X (capacity row of the slice), and
-- g = reducedGrad gC p f where load f = loadOf X (slice load row: `load_eq_P`). From the zero
-- residual (unfold `residual`, `gradPsi`, `AT` at the three kinds of coordinates, with c = 0):
-- slack: −1/s − y_cap = 0; load: τ gC(z)_j − k_j/z_j − y_load j = 0; flow: −1/f − (Δy_bal + y_cap −
-- a y_load) = 0. Eliminate y_cap, y_load: τ g_e = 1/f − 1/s + a k/z (g_e = a gC(z)_j − Δp with
-- Δp = Δy_bal/τ). Then τ·max(g f, −g s) = max(1 − f/s + a k f/z, 1 − s/f − a k s/z) ≤ 1 + a k f/z
-- (all quantities positive). Sum: Σ_e (1 + a_e k_{j(e)} f_e/z_{j(e)}) = m + Σ_j k_j (Σ_{e∈j} a f)/z_j
-- = m + Σ_j k_j = m + m (z_j = Σ_{e∈j} a_e f_e; Σ_j groupSize j = m). And 2m ≤ ν = 3m.
/-- **Certificate gap at the center** ≤ `ν/τ`. -/
theorem center_gap (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage) (hτ : 0 < st.tau)
    (hc : ∀ i, st.c i = 0) {Xs : I.Coord → ℝ} {ys : I.Row → ℝ} (hpos : I.Pos Xs)
    (hslice : I.OnSlice Xs) (hres : ∀ i, I.residual gC st Xs ys i = 0) :
    I.objective (flowBack I Xs) -
        Ipm.Certificate.certificateValue I gC (flowBack I Xs) (vertexPrices I ys st.tau) ≤
      I.nu / st.tau := by
  let F : Fin I.m → ℝ := flowBack I Xs
  let p : Fin I.n → ℝ := vertexPrices I ys st.tau
  let f' : Fin I.m → ℝ := I.flowOf Xs
  let s' : Fin I.m → ℝ := I.slackOf Xs
  let z : Fin I.J → ℝ := I.loadOf Xs
  have hfpos : ∀ e, 0 < f' e := fun e => hpos (.inl e)
  have hspos : ∀ e, 0 < s' e := fun e => hpos (.inr (.inl e))
  have hzpos : ∀ j, 0 < z j := fun j => hpos (.inr (.inr j))
  have hfne : ∀ e, f' e ≠ 0 := fun e => ne_of_gt (hfpos e)
  have hsne : ∀ e, s' e ≠ 0 := fun e => ne_of_gt (hspos e)
  have hzne : ∀ j, z j ≠ 0 := fun j => ne_of_gt (hzpos j)
  have htau_ne : st.tau ≠ 0 := ne_of_gt hτ
  have hbal_slice : ∀ v : Fin I.n, I.G.inflow f' v = I.shiftedDemand v := by
    intro v
    have h := hslice (.inl v)
    simpa [BlockInstance.A, BlockInstance.rhs, BlockInstance.flowOf, f'] using h
  have hcap_slice : ∀ e : Fin I.m, f' e + s' e = I.cap e := by
    intro e
    have h := hslice (.inr (.inl e))
    simpa [BlockInstance.A, BlockInstance.rhs, BlockInstance.flowOf, BlockInstance.slackOf, f', s']
      using h
  have hload_slice : ∀ j : Fin I.J, z j = I.P f' j := by
    intro j
    have h := hslice (.inr (.inr j))
    have h' : z j - I.P f' j = 0 := by
      simpa [BlockInstance.A, BlockInstance.rhs, BlockInstance.loadOf, BlockInstance.flowOf, f', z]
        using h
    linarith
  have hloadF : I.load F = z := by
    funext j
    rw [show z j = I.P f' j from hload_slice j]
    unfold BlockInstance.load BlockInstance.P f' F flowBack
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hres_slack : ∀ e : Fin I.m,
      ys (.inr (.inl e)) = -(1 / s' e) := by
    intro e
    have h := hres (.inr (.inl e))
    unfold BlockInstance.residual at h
    have hc' := hc (.inr (.inl e))
    simp only [BlockInstance.gradPsi, BlockInstance.AT, hc'] at h
    rw [show s' e = Xs (.inr (.inl e)) from rfl]
    linarith
  have hres_load : ∀ j : Fin I.J,
      ys (.inr (.inr j)) =
        st.tau * gC z j - (I.groupSize j : ℝ) / z j := by
    intro j
    have h := hres (.inr (.inr j))
    unfold BlockInstance.residual at h
    have hc' := hc (.inr (.inr j))
    simp only [BlockInstance.gradPsi, BlockInstance.AT, hc'] at h
    rw [show z j = Xs (.inr (.inr j)) from rfl]
    linarith
  have hres_flow : ∀ e : Fin I.m,
      ys (.inl (I.G.head e)) - ys (.inl (I.G.tail e)) =
        -(1 / f' e) - ys (.inr (.inl e))
          + I.coeff e * ys (.inr (.inr (I.group e))) := by
    intro e
    have h := hres (.inl e)
    unfold BlockInstance.residual at h
    have hc' := hc (.inl e)
    simp only [BlockInstance.gradPsi, BlockInstance.AT, hc'] at h
    rw [show f' e = Xs (.inl e) from rfl]
    linarith
  have htau_g : ∀ e : Fin I.m,
      st.tau * Ipm.Certificate.reducedGrad I gC p F e =
        1 / f' e - 1 / s' e +
          I.coeff e * (I.groupSize (I.group e) : ℝ) / z (I.group e) := by
    intro e
    unfold Ipm.Certificate.reducedGrad Digraph.grad p vertexPrices
    rw [hloadF]
    have hgradp : st.tau * (ys (.inl (I.G.head e)) / st.tau -
        ys (.inl (I.G.tail e)) / st.tau) =
        ys (.inl (I.G.head e)) - ys (.inl (I.G.tail e)) := by
      field_simp [htau_ne]
    calc
      st.tau * (I.coeff e * gC z (I.group e) -
          (ys (.inl (I.G.head e)) / st.tau - ys (.inl (I.G.tail e)) / st.tau))
          = st.tau * (I.coeff e * gC z (I.group e)) -
              st.tau * (ys (.inl (I.G.head e)) / st.tau -
                ys (.inl (I.G.tail e)) / st.tau) := by ring
      _ = st.tau * (I.coeff e * gC z (I.group e)) -
            (ys (.inl (I.G.head e)) - ys (.inl (I.G.tail e))) := by rw [hgradp]
      _ = 1 / f' e - 1 / s' e +
            I.coeff e * (I.groupSize (I.group e) : ℝ) / z (I.group e) := by
            rw [hres_flow e, hres_slack e, hres_load (I.group e)]
            ring
  let B : Fin I.m → ℝ := fun e =>
    1 + I.coeff e * (I.groupSize (I.group e) : ℝ) * f' e / z (I.group e)
  have hB_nonneg : ∀ e : Fin I.m, 0 ≤ B e - 1 := by
    intro e
    have h1 : 0 ≤ I.coeff e * (I.groupSize (I.group e) : ℝ) * f' e :=
      mul_nonneg (mul_nonneg (le_of_lt (I.coeff_pos e))
        (Nat.cast_nonneg (I.groupSize (I.group e)))) (le_of_lt (hfpos e))
    have h2 : 0 ≤ I.coeff e * (I.groupSize (I.group e) : ℝ) * f' e /
        z (I.group e) := div_nonneg h1 (le_of_lt (hzpos _))
    dsimp [B]
    linarith
  have hterm : ∀ e : Fin I.m,
      - min (-(Ipm.Certificate.reducedGrad I gC p F e * (F e - I.lower e)))
          (Ipm.Certificate.reducedGrad I gC p F e * (I.upper e - F e)) ≤
        B e / st.tau := by
    intro e
    set g := Ipm.Certificate.reducedGrad I gC p F e
    have hfl : F e - I.lower e = f' e := by simp [F, flowBack, f']
    have huf : I.upper e - F e = s' e := by
      have hc' := hcap_slice e
      simp only [BlockInstance.cap, F, flowBack, f', s'] at hc' ⊢
      linarith
    have hgf : st.tau * (g * f' e) ≤ B e := by
      calc
        st.tau * (g * f' e) = (st.tau * g) * f' e := by ring
        _ = (1 / f' e - 1 / s' e +
              I.coeff e * (I.groupSize (I.group e) : ℝ) / z (I.group e)) * f' e := by
              rw [htau_g e]
        _ = 1 - f' e / s' e +
              I.coeff e * (I.groupSize (I.group e) : ℝ) * f' e / z (I.group e) := by
              field_simp [hfne e, hsne e, hzne (I.group e)]
        _ ≤ 1 + I.coeff e * (I.groupSize (I.group e) : ℝ) * f' e / z (I.group e) := by
              have hdiv : 0 ≤ f' e / s' e := div_nonneg (le_of_lt (hfpos e)) (le_of_lt (hspos e))
              linarith
        _ = B e := rfl
    have hA : -(B e / st.tau) ≤ -(g * f' e) := by
      have hle : g * f' e ≤ B e / st.tau := by
        rw [le_div_iff₀ hτ]
        linarith
      linarith
    have hgs : st.tau * (-(g * s' e)) ≤ B e := by
      calc
        st.tau * (-(g * s' e)) = -((st.tau * g) * s' e) := by ring
        _ = -(1 / f' e - 1 / s' e +
              I.coeff e * (I.groupSize (I.group e) : ℝ) / z (I.group e)) * s' e := by
              rw [htau_g e]
              ring
        _ = 1 - s' e / f' e -
              I.coeff e * (I.groupSize (I.group e) : ℝ) * s' e / z (I.group e) := by
              field_simp [hfne e, hsne e, hzne (I.group e)]
              ring
        _ ≤ 1 + I.coeff e * (I.groupSize (I.group e) : ℝ) * f' e / z (I.group e) := by
              have hdiv : 0 ≤ s' e / f' e := div_nonneg (le_of_lt (hspos e)) (le_of_lt (hfpos e))
              have hprod : 0 ≤ I.coeff e * (I.groupSize (I.group e) : ℝ) * s' e :=
                mul_nonneg (mul_nonneg (le_of_lt (I.coeff_pos e))
                  (Nat.cast_nonneg (I.groupSize (I.group e)))) (le_of_lt (hspos e))
              have hdiv2 : 0 ≤ I.coeff e * (I.groupSize (I.group e) : ℝ) * s' e /
                  z (I.group e) := div_nonneg hprod (le_of_lt (hzpos _))
              linarith [hB_nonneg e]
        _ = B e := rfl
    have hBtmp : -(B e / st.tau) ≤ g * s' e := by
      have hle : -(g * s' e) ≤ B e / st.tau := by
        rw [le_div_iff₀ hτ]
        linarith
      linarith
    rw [hfl, huf]
    have hmin : -(B e / st.tau) ≤ min (-(g * f' e)) (g * s' e) := le_min hA hBtmp
    linarith
  have hregroup : ∑ e : Fin I.m,
      I.coeff e * (I.groupSize (I.group e) : ℝ) * f' e / z (I.group e) =
      ∑ j : Fin I.J, (I.groupSize j : ℝ) := by
    have h1 : ∑ e : Fin I.m,
        I.coeff e * (I.groupSize (I.group e) : ℝ) * f' e / z (I.group e) =
        ∑ j : Fin I.J, ∑ e with I.group e = j,
          I.coeff e * (I.groupSize (I.group e) : ℝ) * f' e / z (I.group e) := by
      symm
      exact Finset.sum_fiberwise Finset.univ I.group
        (fun e => I.coeff e * (I.groupSize (I.group e) : ℝ) * f' e / z (I.group e))
    rw [h1]
    apply Finset.sum_congr rfl
    intro j _
    calc
      ∑ e with I.group e = j,
          I.coeff e * (I.groupSize (I.group e) : ℝ) * f' e / z (I.group e)
          = ∑ e with I.group e = j,
              (I.groupSize j : ℝ) * (I.coeff e * f' e / z j) := by
            apply Finset.sum_congr rfl
            intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            rw [he]
            ring
      _ = (I.groupSize j : ℝ) *
            ∑ e with I.group e = j, I.coeff e * f' e / z j := by
            rw [Finset.mul_sum]
      _ = (I.groupSize j : ℝ) *
            ((∑ e with I.group e = j, I.coeff e * f' e) / z j) := by
            rw [Finset.sum_div]
      _ = (I.groupSize j : ℝ) := by
            have hP : (∑ e with I.group e = j, I.coeff e * f' e) = z j := by
              rw [hload_slice j]
              rfl
            rw [hP, div_self (hzne j), mul_one]
  have hgroup : (∑ j : Fin I.J, (I.groupSize j : ℝ)) = (I.m : ℝ) := by
    have hcard : ∑ j : Fin I.J, I.groupSize j = I.m := by
      have h := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin I.m)))
        (t := (Finset.univ : Finset (Fin I.J)))
        (f := I.group) (fun _ _ => Finset.mem_univ _)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      symm
      rw [h]
      apply Finset.sum_congr rfl
      intro j _
      unfold BlockInstance.groupSize
      rfl
    exact_mod_cast hcard
  have hsum_B : ∑ e : Fin I.m, B e = 2 * (I.m : ℝ) := by
    have hBsum : ∑ e : Fin I.m, B e =
        (I.m : ℝ) + ∑ e : Fin I.m,
          I.coeff e * (I.groupSize (I.group e) : ℝ) * f' e / z (I.group e) := by
      dsimp [B]
      rw [Finset.sum_add_distrib]
      simp
    rw [hBsum, hregroup, hgroup]
    ring
  have hnu_le : ∑ e : Fin I.m, B e ≤ I.nu := by
    rw [hsum_B]
    unfold BlockInstance.nu
    have hm0 : (0 : ℝ) ≤ I.m := Nat.cast_nonneg I.m
    linarith
  have hcert :
      I.objective F - Ipm.Certificate.certificateValue I gC F p =
        ∑ e : Fin I.m, - min (-(Ipm.Certificate.reducedGrad I gC p F e * (F e - I.lower e)))
          (Ipm.Certificate.reducedGrad I gC p F e * (I.upper e - F e)) := by
    unfold Ipm.Certificate.certificateValue
    calc
      I.objective F -
          (I.objective F + ∑ e : Fin I.m,
            min (-(Ipm.Certificate.reducedGrad I gC p F e * (F e - I.lower e)))
              (Ipm.Certificate.reducedGrad I gC p F e * (I.upper e - F e)))
          = -(∑ e : Fin I.m,
            min (-(Ipm.Certificate.reducedGrad I gC p F e * (F e - I.lower e)))
              (Ipm.Certificate.reducedGrad I gC p F e * (I.upper e - F e))) := by ring
      _ = ∑ e : Fin I.m, - min (-(Ipm.Certificate.reducedGrad I gC p F e * (F e - I.lower e)))
            (Ipm.Certificate.reducedGrad I gC p F e * (I.upper e - F e)) := by
            rw [Finset.sum_neg_distrib]
  rw [hcert]
  calc
    ∑ e : Fin I.m, - min (-(Ipm.Certificate.reducedGrad I gC p F e * (F e - I.lower e)))
        (Ipm.Certificate.reducedGrad I gC p F e * (I.upper e - F e))
        ≤ ∑ e : Fin I.m, B e / st.tau := Finset.sum_le_sum fun e _ => hterm e
    _ = (∑ e : Fin I.m, B e) / st.tau := by rw [Finset.sum_div]
    _ ≤ I.nu / st.tau := div_le_div_of_nonneg_right hnu_le (le_of_lt hτ)

end BlockFlow.Ipm.CenterGap
