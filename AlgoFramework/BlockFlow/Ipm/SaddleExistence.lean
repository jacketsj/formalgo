import BlockFlow.Ipm.Saddle
import BlockFlow.Rbcd.Existence

/-!
# The refinement system has a potential (task P8a-inst)

For the system of P8c with the true cost gradient, `F` is the gradient of
`φ(r) = ψ(X ∘ (1 + h r)) / (αh²) − Σ_c (Aᵀy)_c X_c r_c / (αh)` on the domain `r > −1/h`.
`φ` is convex, has an affine lower bound (`−log t ≥ 1 − t`, cost ≥ 0, `c ≥ 0`), and blows up
at the boundary (log barrier). Hence, by P8a, Eq. (5) and every block equation Eq. (6) have
unique solutions.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.Saddle

open BlockFlow Finset

variable {I : BlockInstance}

private noncomputable def coordR (I : BlockInstance) (r : Fin (Fintype.card I.Coord) → ℝ) :
    I.Coord → ℝ :=
  fun d => r (Fintype.equivFin I.Coord d)

private noncomputable def zAff (I : BlockInstance) (X : I.Coord → ℝ) (h : ℝ)
    (r : Fin (Fintype.card I.Coord) → ℝ) : I.Coord → ℝ :=
  fun d => X d * (1 + h * coordR I r d)

private noncomputable def phiAff (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (h α : ℝ) (r : Fin (Fintype.card I.Coord) → ℝ) : ℝ :=
  I.psi st (zAff I X h r) / (α * h ^ 2)
    - (∑ d : I.Coord, I.AT y d * X d * coordR I r d) / (α * h)

private noncomputable def affConst (I : BlockInstance) (X : I.Coord → ℝ) (h α : ℝ) : ℝ :=
  (∑ d : I.Coord, I.mult d * (1 - X d)) / (α * h ^ 2)

private noncomputable def affCoef (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (h α : ℝ) (c : Fin (Fintype.card I.Coord)) : ℝ :=
  let d := (Fintype.equivFin I.Coord).symm c
  (- (I.mult d * X d * h) / (α * h ^ 2) - (I.AT y d * X d) / (α * h))

private lemma coordR_comb (I : BlockInstance) (a b : ℝ) (x y : Fin (Fintype.card I.Coord) → ℝ) :
    coordR I (a • x + b • y) = a • coordR I x + b • coordR I y := by
  funext d
  simp only [coordR, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma zAff_comb (I : BlockInstance) (X : I.Coord → ℝ) (h a b : ℝ)
    (x y : Fin (Fintype.card I.Coord) → ℝ) (hab : a + b = 1) :
    zAff I X h (a • x + b • y) = a • zAff I X h x + b • zAff I X h y := by
  funext d
  simp only [zAff, coordR, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(X d)) * hab

private lemma zAff_eq_moved (I : BlockInstance) (X : I.Coord → ℝ) (h : ℝ)
    (r : Fin (Fintype.card I.Coord) → ℝ) (hpos : 0 < h)
    (hr : ∀ c, -1 / h < r c) :
    zAff I X h r = moved I X h (coordR I r) := by
  funext d
  unfold zAff moved
  have hfac : 0 < 1 + h * coordR I r d := by
    have h1 := mul_lt_mul_of_pos_left (hr (Fintype.equivFin I.Coord d)) hpos
    have hmul : h * (-1 / h) = -1 := by field_simp
    have hc : coordR I r d = r (Fintype.equivFin I.Coord d) := rfl
    rw [hc]
    linarith
  rw [if_pos hfac]

private lemma zAff_pos (I : BlockInstance) (X : I.Coord → ℝ) (h : ℝ)
    (r : Fin (Fintype.card I.Coord) → ℝ) (hX : I.Pos X) (hpos : 0 < h)
    (hr : ∀ c, -1 / h < r c) (d : I.Coord) : 0 < zAff I X h r d := by
  unfold zAff
  apply mul_pos (hX d)
  have h1 := mul_lt_mul_of_pos_left (hr (Fintype.equivFin I.Coord d)) hpos
  have hmul : h * (-1 / h) = -1 := by field_simp
  have hc : coordR I r d = r (Fintype.equivFin I.Coord d) := rfl
  rw [hc]
  linarith

private lemma dom_convex (I : BlockInstance) (h : ℝ) :
    Convex ℝ {r : Fin (Fintype.card I.Coord) → ℝ | ∀ c, -1 / h < r c} := by
  intro x hx y hy a b ha hb hab c
  have hxc := hx c
  have hyc := hy c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h3 : a * (-1 / h) + b * (-1 / h) = -1 / h := by
    rw [← add_mul, hab, one_mul]
  have hlt : a * (-1 / h) + b * (-1 / h) < a * x c + b * y c := by
    rcases lt_or_ge 0 a with ha0 | ha0
    · have h1 : a * (-1 / h) < a * x c := mul_lt_mul_of_pos_left hxc ha0
      have h2 : b * (-1 / h) ≤ b * y c := mul_le_mul_of_nonneg_left (le_of_lt hyc) hb
      exact add_lt_add_of_lt_of_le h1 h2
    · have haeq : a = 0 := le_antisymm ha0 ha
      have hbpos : 0 < b := by linarith
      have h1 : a * (-1 / h) ≤ a * x c := by simp [haeq]
      have h2 : b * (-1 / h) < b * y c := mul_lt_mul_of_pos_left hyc hbpos
      exact add_lt_add_of_le_of_lt h1 h2
  rwa [h3] at hlt

private lemma aff_sum_eq (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (h α : ℝ) (hpos : 0 < h) (hα : 0 < α) (r : Fin (Fintype.card I.Coord) → ℝ) :
    affConst I X h α + ∑ c, affCoef I X y h α c * r c =
      (∑ d : I.Coord, I.mult d * (1 - zAff I X h r d)) / (α * h ^ 2)
        - (∑ d : I.Coord, I.AT y d * X d * coordR I r d) / (α * h) := by
  have hre : (∑ c, affCoef I X y h α c * r c) =
      ∑ d : I.Coord,
        ((- (I.mult d * X d * h) / (α * h ^ 2) - (I.AT y d * X d) / (α * h)) *
          r (Fintype.equivFin I.Coord d)) := by
    rw [← Equiv.sum_comp (Fintype.equivFin I.Coord).symm
      (fun d : I.Coord => ((- (I.mult d * X d * h) / (α * h ^ 2) -
        (I.AT y d * X d) / (α * h)) * r (Fintype.equivFin I.Coord d)))]
    apply Finset.sum_congr rfl
    intro c _
    simp only [affCoef, Equiv.apply_symm_apply]
  have hsum1 : (∑ d : I.Coord,
      (- (I.mult d * X d * h) / (α * h ^ 2) - (I.AT y d * X d) / (α * h)) *
        r (Fintype.equivFin I.Coord d)) =
      - (∑ d : I.Coord, I.mult d * X d * h * r (Fintype.equivFin I.Coord d)) /
          (α * h ^ 2)
        - (∑ d : I.Coord, I.AT y d * X d * r (Fintype.equivFin I.Coord d)) /
          (α * h) := by
    calc
      (∑ d : I.Coord,
          (- (I.mult d * X d * h) / (α * h ^ 2) - (I.AT y d * X d) / (α * h)) *
            r (Fintype.equivFin I.Coord d))
          = ∑ d : I.Coord,
              (-(I.mult d * X d * h * r (Fintype.equivFin I.Coord d)) / (α * h ^ 2) -
                (I.AT y d * X d * r (Fintype.equivFin I.Coord d)) / (α * h)) := by
            apply Finset.sum_congr rfl
            intro d _
            field_simp
      _ = (∑ d : I.Coord,
              -(I.mult d * X d * h * r (Fintype.equivFin I.Coord d)) / (α * h ^ 2)) -
            ∑ d : I.Coord,
              (I.AT y d * X d * r (Fintype.equivFin I.Coord d)) / (α * h) := by
            rw [Finset.sum_sub_distrib]
      _ = - (∑ d : I.Coord,
              I.mult d * X d * h * r (Fintype.equivFin I.Coord d)) / (α * h ^ 2) -
            (∑ d : I.Coord,
              I.AT y d * X d * r (Fintype.equivFin I.Coord d)) / (α * h) := by
            rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  have hnum_split : (∑ d : I.Coord, I.mult d * (1 - zAff I X h r d)) =
      (∑ d : I.Coord, I.mult d * (1 - X d)) -
        ∑ d : I.Coord, I.mult d * X d * h * r (Fintype.equivFin I.Coord d) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    simp only [zAff, coordR]
    ring
  unfold affConst
  rw [hre, hsum1, hnum_split]
  have hd1 : α * h ^ 2 ≠ 0 := by positivity
  have hd2 : α * h ≠ 0 := by positivity
  simp only [coordR]
  field_simp [hd1, hd2]
  ring

/-- The potential of the refinement system, on `Fin N` coordinates. -/
noncomputable def phiOf (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (h α : ℝ) :
    (Fin (Fintype.card I.Coord) → ℝ) → ℝ :=
  fun r =>
    let r' : I.Coord → ℝ := fun d => r (Fintype.equivFin I.Coord d)
    I.psi st (moved I X h r') / (α * h ^ 2) - (∑ c, I.AT y c * X c * r' c) / (α * h)

private lemma phiOf_eq_phiAff (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (h α : ℝ) (hpos : 0 < h)
    (r : Fin (Fintype.card I.Coord) → ℝ) (hr : ∀ c, -1 / h < r c) :
    phiOf X y st h α r = phiAff I X y st h α r := by
  have hm : zAff I X h r = moved I X h (coordR I r) := zAff_eq_moved I X h r hpos hr
  unfold phiOf phiAff
  rw [hm]
  rfl

private lemma affine_lower_bound (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) {h α : ℝ} (hX : I.Pos X) (hpos : 0 < h) (hα : 0 < α)
    (hτ : 0 ≤ st.tau) (hc : ∀ i, 0 ≤ st.c i) :
    ∀ r : Fin (Fintype.card I.Coord) → ℝ, (∀ c, -1 / h < r c) →
      affConst I X h α + ∑ c, affCoef I X y h α c * r c ≤ phiOf X y st h α r := by
  intro r hr
  have hzpos : ∀ d, 0 < zAff I X h r d := zAff_pos I X h r hX hpos hr
  have hphi : phiOf X y st h α r =
      (I.psi st (zAff I X h r)) / (α * h ^ 2)
        - (∑ d : I.Coord, I.AT y d * X d * coordR I r d) / (α * h) := by
    rw [phiOf_eq_phiAff I X y st h α hpos r hr]
    rfl
  rw [hphi, aff_sum_eq I X y h α hpos hα r]
  have hden1 : 0 < α * h ^ 2 := mul_pos hα (sq_pos_of_ne_zero hpos.ne')
  have hnum : (∑ d : I.Coord, I.mult d * (1 - zAff I X h r d)) ≤
      I.psi st (zAff I X h r) := by
    have hcost : 0 ≤ st.tau * I.totalCost (I.loadOf (zAff I X h r)) := by
      apply mul_nonneg hτ
      unfold BlockInstance.totalCost
      apply Finset.sum_nonneg
      intro B _
      exact I.cost_nonneg B _ (fun j => le_of_lt (hzpos (.inr (.inr j))))
    have hlin : 0 ≤ ∑ c : I.Coord, st.c c * zAff I X h r c := by
      apply Finset.sum_nonneg
      intro c _
      exact mul_nonneg (hc c) (le_of_lt (hzpos c))
    have hbar : ∑ d : I.Coord, I.mult d * (1 - zAff I X h r d) ≤
        ∑ d : I.Coord, -(I.mult d * Real.log (zAff I X h r d)) := by
      apply Finset.sum_le_sum
      intro d _
      have hlog := Real.log_le_sub_one_of_pos (hzpos d)
      have hm := le_of_lt (I.mult_pos d)
      nlinarith
    have hsplit : -(∑ d : I.Coord, I.mult d * Real.log (zAff I X h r d)) =
        ∑ d : I.Coord, -(I.mult d * Real.log (zAff I X h r d)) := by
      rw [Finset.sum_neg_distrib]
    unfold BlockInstance.psi BlockInstance.Gval
    calc
      (∑ d : I.Coord, I.mult d * (1 - zAff I X h r d))
          ≤ ∑ d : I.Coord, -(I.mult d * Real.log (zAff I X h r d)) := hbar
      _ = -(∑ d : I.Coord, I.mult d * Real.log (zAff I X h r d)) := hsplit.symm
      _ ≤ st.tau * I.totalCost (I.loadOf (zAff I X h r)) +
            ∑ c : I.Coord, st.c c * zAff I X h r c -
            ∑ d : I.Coord, I.mult d * Real.log (zAff I X h r d) := by linarith
  calc
    (∑ d : I.Coord, I.mult d * (1 - zAff I X h r d)) / (α * h ^ 2) -
        (∑ d : I.Coord, I.AT y d * X d * coordR I r d) / (α * h)
        ≤ I.psi st (zAff I X h r) / (α * h ^ 2) -
            (∑ d : I.Coord, I.AT y d * X d * coordR I r d) / (α * h) := by
          exact sub_le_sub_right (div_le_div_of_nonneg_right hnum (le_of_lt hden1)) _
    _ = _ := rfl

private lemma phiAff_convex (I : BlockInstance) (X : I.Coord → ℝ) (yr : I.Row → ℝ)
    (st : I.Stage) {h α L : ℝ} (hX : I.Pos X) (hpos : 0 < h) (hα : 0 < α)
    (hτ : 0 ≤ st.tau) (hcurv : Gen.Curvature.CurvatureBound L I.totalCost) :
    ConvexOn ℝ {r : Fin (Fintype.card I.Coord) → ℝ | ∀ c, -1 / h < r c}
      (phiAff I X yr st h α) := by
  refine ⟨dom_convex I h, ?_⟩
  intro x hx y hy a b ha hb hab
  let xc := a • x + b • y
  have hxc : xc ∈ {r : Fin (Fintype.card I.Coord) → ℝ | ∀ c, -1 / h < r c} :=
    (dom_convex I h) hx hy ha hb hab
  have hxpos : ∀ d, 0 < zAff I X h x d := fun d => zAff_pos I X h x hX hpos hx d
  have hypos : ∀ d, 0 < zAff I X h y d := fun d => zAff_pos I X h y hX hpos hy d
  have hzcomb : zAff I X h xc = a • zAff I X h x + b • zAff I X h y :=
    zAff_comb I X h a b x y hab
  have hzcomb_d : ∀ d, zAff I X h xc d =
      a * zAff I X h x d + b * zAff I X h y d := by
    intro d
    have hd := congrFun hzcomb d
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hd
  have hcost_conv : I.totalCost (I.loadOf (zAff I X h xc)) ≤
      a * I.totalCost (I.loadOf (zAff I X h x)) +
        b * I.totalCost (I.loadOf (zAff I X h y)) := by
    have hpx : I.loadOf (zAff I X h x) ∈ Gen.Curvature.posOrthant :=
      fun j => hxpos (.inr (.inr j))
    have hpy : I.loadOf (zAff I X h y) ∈ Gen.Curvature.posOrthant :=
      fun j => hypos (.inr (.inr j))
    have hload : I.loadOf (zAff I X h xc) =
        a • I.loadOf (zAff I X h x) + b • I.loadOf (zAff I X h y) := by
      funext j
      simp only [BlockInstance.loadOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hzcomb_d (.inr (.inr j))]
    have hcc := hcurv.2.2.2.1.2 hpx hpy ha hb hab
    rw [← hload] at hcc
    simpa [smul_eq_mul] using hcc
  have hlinZ_eq : ∑ d : I.Coord, st.c d * zAff I X h xc d =
      a * (∑ d : I.Coord, st.c d * zAff I X h x d) +
        b * (∑ d : I.Coord, st.c d * zAff I X h y d) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [hzcomb_d d]
    ring
  have hbar_conv : -(∑ d : I.Coord, I.mult d * Real.log (zAff I X h xc d)) ≤
      a * (-(∑ d : I.Coord, I.mult d * Real.log (zAff I X h x d))) +
        b * (-(∑ d : I.Coord, I.mult d * Real.log (zAff I X h y d))) := by
    have hcoord : ∀ d : I.Coord,
        -(I.mult d * Real.log (zAff I X h xc d)) ≤
          a * (-(I.mult d * Real.log (zAff I X h x d))) +
            b * (-(I.mult d * Real.log (zAff I X h y d))) := by
      intro d
      have hconc := strictConcaveOn_log_Ioi.concaveOn.2
        (show zAff I X h x d ∈ Set.Ioi (0 : ℝ) from hxpos d)
        (show zAff I X h y d ∈ Set.Ioi (0 : ℝ) from hypos d) ha hb hab
      simp only [smul_eq_mul] at hconc
      have hz : a * zAff I X h x d + b * zAff I X h y d = zAff I X h xc d :=
        (hzcomb_d d).symm
      rw [hz] at hconc
      have hm := le_of_lt (I.mult_pos d)
      have hmul := mul_le_mul_of_nonneg_left hconc hm
      nlinarith [hmul]
    have hxrew : (∑ d : I.Coord, -(a * (I.mult d * Real.log (zAff I X h x d)))) =
        a * (-(∑ d : I.Coord, I.mult d * Real.log (zAff I X h x d))) := by
      calc
        ∑ d : I.Coord, -(a * (I.mult d * Real.log (zAff I X h x d)))
            = -(∑ d : I.Coord, a * (I.mult d * Real.log (zAff I X h x d))) := by
              rw [Finset.sum_neg_distrib]
        _ = -(a * ∑ d : I.Coord, I.mult d * Real.log (zAff I X h x d)) := by
              rw [Finset.mul_sum]
        _ = _ := by ring
    have hyrew : (∑ d : I.Coord, -(b * (I.mult d * Real.log (zAff I X h y d)))) =
        b * (-(∑ d : I.Coord, I.mult d * Real.log (zAff I X h y d))) := by
      calc
        ∑ d : I.Coord, -(b * (I.mult d * Real.log (zAff I X h y d)))
            = -(∑ d : I.Coord, b * (I.mult d * Real.log (zAff I X h y d))) := by
              rw [Finset.sum_neg_distrib]
        _ = -(b * ∑ d : I.Coord, I.mult d * Real.log (zAff I X h y d)) := by
              rw [Finset.mul_sum]
        _ = _ := by ring
    calc
      -(∑ d : I.Coord, I.mult d * Real.log (zAff I X h xc d))
          = ∑ d : I.Coord, -(I.mult d * Real.log (zAff I X h xc d)) := by
            rw [Finset.sum_neg_distrib]
      _ ≤ ∑ d : I.Coord, (a * (-(I.mult d * Real.log (zAff I X h x d))) +
            b * (-(I.mult d * Real.log (zAff I X h y d)))) :=
            Finset.sum_le_sum fun d _ => hcoord d
      _ = (∑ d : I.Coord, -(a * (I.mult d * Real.log (zAff I X h x d)))) +
            ∑ d : I.Coord, -(b * (I.mult d * Real.log (zAff I X h y d))) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · apply Finset.sum_congr rfl; intro d _; ring
            · apply Finset.sum_congr rfl; intro d _; ring
      _ = _ := by rw [hxrew, hyrew]
  have hpsi_conv : I.psi st (zAff I X h xc) ≤
      a * I.psi st (zAff I X h x) + b * I.psi st (zAff I X h y) := by
    have htauC : st.tau * I.totalCost (I.loadOf (zAff I X h xc)) ≤
        st.tau * (a * I.totalCost (I.loadOf (zAff I X h x)) +
          b * I.totalCost (I.loadOf (zAff I X h y))) :=
      mul_le_mul_of_nonneg_left hcost_conv hτ
    unfold BlockInstance.psi BlockInstance.Gval
    calc
      st.tau * I.totalCost (I.loadOf (zAff I X h xc)) +
          ∑ c : I.Coord, st.c c * zAff I X h xc c -
          ∑ d : I.Coord, I.mult d * Real.log (zAff I X h xc d)
        ≤ st.tau * (a * I.totalCost (I.loadOf (zAff I X h x)) +
            b * I.totalCost (I.loadOf (zAff I X h y))) +
          (a * (∑ c : I.Coord, st.c c * zAff I X h x c) +
            b * (∑ c : I.Coord, st.c c * zAff I X h y c)) +
          (a * (-(∑ d : I.Coord, I.mult d * Real.log (zAff I X h x d))) +
            b * (-(∑ d : I.Coord, I.mult d * Real.log (zAff I X h y d)))) := by
            linarith [htauC, hlinZ_eq, hbar_conv]
      _ = a * (st.tau * I.totalCost (I.loadOf (zAff I X h x)) +
            ∑ c : I.Coord, st.c c * zAff I X h x c -
            ∑ d : I.Coord, I.mult d * Real.log (zAff I X h x d)) +
          b * (st.tau * I.totalCost (I.loadOf (zAff I X h y)) +
            ∑ c : I.Coord, st.c c * zAff I X h y c -
            ∑ d : I.Coord, I.mult d * Real.log (zAff I X h y d)) := by ring
  have hLcomb : (∑ d : I.Coord, I.AT yr d * X d * coordR I xc d) =
      a * (∑ d : I.Coord, I.AT yr d * X d * coordR I x d) +
        b * (∑ d : I.Coord, I.AT yr d * X d * coordR I y d) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    have hcoord := congrFun (coordR_comb I a b x y) d
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcoord
    rw [hcoord]
    ring
  have hden1 : 0 < α * h ^ 2 := mul_pos hα (sq_pos_of_ne_zero hpos.ne')
  have hden2 : 0 < α * h := mul_pos hα hpos
  simp only [smul_eq_mul]
  unfold phiAff
  have htarget : a * (I.psi st (zAff I X h x) / (α * h ^ 2) -
        (∑ d : I.Coord, I.AT yr d * X d * coordR I x d) / (α * h)) +
      b * (I.psi st (zAff I X h y) / (α * h ^ 2) -
        (∑ d : I.Coord, I.AT yr d * X d * coordR I y d) / (α * h)) =
      (a * I.psi st (zAff I X h x) + b * I.psi st (zAff I X h y)) / (α * h ^ 2) -
        (a * (∑ d : I.Coord, I.AT yr d * X d * coordR I x d) +
          b * (∑ d : I.Coord, I.AT yr d * X d * coordR I y d)) / (α * h) := by
    field_simp [hden1.ne', hden2.ne']
    ring
  rw [htarget, ← hLcomb]
  exact sub_le_sub_right (div_le_div_of_nonneg_right hpsi_conv (le_of_lt hden1)) _

private lemma barrier_blowup (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) {h α : ℝ} (hX : I.Pos X) (hpos : 0 < h) (hα : 0 < α)
    (hτ : 0 ≤ st.tau) (hc : ∀ i, 0 ≤ st.c i) :
    ∀ M : ℝ, ∃ ε > 0, ∀ r : Fin (Fintype.card I.Coord) → ℝ,
      (∀ c, -1 / h < r c) →
      (∃ c, r c < (-1 / h) + ε) →
      M + affConst I X h α + ∑ c, affCoef I X y h α c * r c ≤ phiOf X y st h α r := by
  intro M
  by_cases hne : Nonempty I.Coord
  · haveI : Nonempty I.Coord := hne
    obtain ⟨dmin, -, hmin⟩ :=
      Finset.exists_min_image (Finset.univ : Finset I.Coord) I.mult Finset.univ_nonempty
    let K : ℝ := I.mult dmin
    have hKpos : 0 < K := I.mult_pos dmin
    have hKle : ∀ d : I.Coord, K ≤ I.mult d := fun d => hmin d (Finset.mem_univ d)
    let Xsum : ℝ := ∑ d : I.Coord, X d
    have hXsum_pos : 0 < Xsum :=
      Finset.sum_pos (fun d _ => hX d) Finset.univ_nonempty
    have hXle : ∀ d : I.Coord, X d ≤ Xsum := fun d =>
      Finset.single_le_sum (f := X) (fun d' _ => le_of_lt (hX d')) (Finset.mem_univ d)
    let M0 : ℝ := max M 0
    let N : ℝ := M0 * (α * h ^ 2) / K + 2
    let ε : ℝ := Real.exp (-(N + 1)) / (2 * Xsum * h)
    have hεpos : 0 < ε := by
      unfold ε
      exact div_pos (Real.exp_pos _) (by positivity)
    refine ⟨ε, hεpos, ?_⟩
    intro r hr hnear
    let Z : I.Coord → ℝ := zAff I X h r
    have hzpos : ∀ d, 0 < Z d := fun d => zAff_pos I X h r hX hpos hr d
    have hden1 : 0 < α * h ^ 2 := mul_pos hα (sq_pos_of_ne_zero hpos.ne')
    have hden2 : 0 < α * h := mul_pos hα hpos
    have hphi : phiOf X y st h α r =
        I.psi st Z / (α * h ^ 2)
          - (∑ d : I.Coord, I.AT y d * X d * coordR I r d) / (α * h) := by
      rw [phiOf_eq_phiAff I X y st h α hpos r hr]
      rfl
    rcases hnear with ⟨c0, hc0⟩
    let d0 : I.Coord := (Fintype.equivFin I.Coord).symm c0
    have hcd0 : coordR I r d0 = r c0 := by
      simp only [coordR, d0, Equiv.apply_symm_apply]
    have hfactor : 1 + h * r c0 < h * ε := by
      have h1 : h * r c0 < h * ((-1 / h) + ε) := mul_lt_mul_of_pos_left hc0 hpos
      have h2 : h * ((-1 / h) + ε) = -1 + h * ε := by
        field_simp [hpos.ne']
      linarith
    have hzd : Z d0 < Xsum * h * ε := by
      have hZeq : Z d0 = X d0 * (1 + h * r c0) := by
        simp only [Z, zAff, hcd0]
      calc
        Z d0 = X d0 * (1 + h * r c0) := hZeq
        _ < X d0 * (h * ε) := mul_lt_mul_of_pos_left hfactor (hX d0)
        _ ≤ Xsum * (h * ε) :=
          mul_le_mul_of_nonneg_right (hXle d0) (mul_nonneg hpos.le hεpos.le)
        _ = Xsum * h * ε := by ring
    have hargpos : 0 < Xsum * h * ε := mul_pos (mul_pos hXsum_pos hpos) hεpos
    have harg_eq : Xsum * h * ε = Real.exp (-(N + 1)) / 2 := by
      unfold ε
      field_simp [hXsum_pos.ne', hpos.ne']
    have harg_le : Xsum * h * ε ≤ Real.exp (-(N + 1)) := by
      rw [harg_eq]
      have := Real.exp_pos (-(N + 1))
      linarith
    have hlog_le : Real.log (Xsum * h * ε) ≤ -(N + 1) := by
      calc
        Real.log (Xsum * h * ε) ≤ Real.log (Real.exp (-(N + 1))) :=
          Real.log_le_log hargpos harg_le
        _ = -(N + 1) := Real.log_exp _
    have hlogZ : Real.log (Z d0) < -(N + 1) :=
      lt_of_lt_of_le (Real.log_lt_log (hzpos d0) hzd) hlog_le
    have hterm_d : M * (α * h ^ 2) ≤ I.mult d0 * (Z d0 - 1 - Real.log (Z d0)) := by
      have hlog_ge : N ≤ -Real.log (Z d0) - 1 := by linarith
      have hbr : 0 ≤ Z d0 - 1 - Real.log (Z d0) := by
        have hlog := Real.log_le_sub_one_of_pos (hzpos d0)
        linarith
      have h1 : K * (-Real.log (Z d0) - 1) ≤ K * (Z d0 - 1 - Real.log (Z d0)) := by
        apply mul_le_mul_of_nonneg_left _ hKpos.le
        have hZpos := hzpos d0
        linarith
      have h2 : K * (Z d0 - 1 - Real.log (Z d0)) ≤
          I.mult d0 * (Z d0 - 1 - Real.log (Z d0)) :=
        mul_le_mul_of_nonneg_right (hKle d0) hbr
      have h3 : K * N ≤ K * (-Real.log (Z d0) - 1) :=
        mul_le_mul_of_nonneg_left hlog_ge hKpos.le
      have h4 : K * N = M0 * (α * h ^ 2) + 2 * K := by
        unfold N
        field_simp [hKpos.ne']
      have hMle : M * (α * h ^ 2) ≤ M0 * (α * h ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left M 0) (le_of_lt hden1)
      linarith
    have hcost : 0 ≤ st.tau * I.totalCost (I.loadOf Z) := by
      apply mul_nonneg hτ
      unfold BlockInstance.totalCost
      apply Finset.sum_nonneg
      intro B _
      exact I.cost_nonneg B _ (fun j => le_of_lt (hzpos (.inr (.inr j))))
    have hlin : 0 ≤ ∑ c : I.Coord, st.c c * Z c := by
      apply Finset.sum_nonneg
      intro c _
      exact mul_nonneg (hc c) (le_of_lt (hzpos c))
    have hsum_ge_d : I.mult d0 * (Z d0 - 1 - Real.log (Z d0)) ≤
        ∑ c : I.Coord, I.mult c * (Z c - 1 - Real.log (Z c)) := by
      apply Finset.single_le_sum
        (f := fun c : I.Coord => I.mult c * (Z c - 1 - Real.log (Z c)))
      · intro c _
        apply mul_nonneg (le_of_lt (I.mult_pos c))
        have hlog := Real.log_le_sub_one_of_pos (hzpos c)
        linarith
      · exact Finset.mem_univ d0
    have hdecomp : I.psi st Z - (∑ c : I.Coord, I.mult c * (1 - Z c)) =
        st.tau * I.totalCost (I.loadOf Z) + (∑ c : I.Coord, st.c c * Z c) +
          ∑ c : I.Coord, I.mult c * (Z c - 1 - Real.log (Z c)) := by
      have h1 : (∑ c : I.Coord, I.mult c * (Z c - 1 - Real.log (Z c))) =
          (∑ c : I.Coord, I.mult c * Z c) - (∑ c : I.Coord, I.mult c) -
            (∑ c : I.Coord, I.mult c * Real.log (Z c)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro c _
        ring
      have h2 : (∑ c : I.Coord, I.mult c * (1 - Z c)) =
          (∑ c : I.Coord, I.mult c) - (∑ c : I.Coord, I.mult c * Z c) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro c _
        ring
      rw [h1]
      unfold BlockInstance.psi BlockInstance.Gval
      rw [h2]
      ring
    have hsum_all : M * (α * h ^ 2) ≤
        ∑ c : I.Coord, I.mult c * (Z c - 1 - Real.log (Z c)) :=
      le_trans hterm_d hsum_ge_d
    have hpsi_lower : M * (α * h ^ 2) + (∑ c : I.Coord, I.mult c * (1 - Z c)) ≤
        I.psi st Z := by
      linarith [hcost, hlin, hsum_all, hdecomp]
    have hdiv : M + (∑ c : I.Coord, I.mult c * (1 - Z c)) / (α * h ^ 2) ≤
        I.psi st Z / (α * h ^ 2) := by
      have hMden : M + (∑ c : I.Coord, I.mult c * (1 - Z c)) / (α * h ^ 2) =
          (M * (α * h ^ 2) + ∑ c : I.Coord, I.mult c * (1 - Z c)) / (α * h ^ 2) := by
        field_simp [hden1.ne']
      rw [hMden]
      exact div_le_div_of_nonneg_right hpsi_lower hden1.le
    rw [hphi]
    have haff := aff_sum_eq I X y h α hpos hα r
    rw [show M + affConst I X h α + ∑ c, affCoef I X y h α c * r c =
        M + (affConst I X h α + ∑ c, affCoef I X y h α c * r c) by ring, haff]
    calc
      M + ((∑ d : I.Coord, I.mult d * (1 - zAff I X h r d)) / (α * h ^ 2) -
          (∑ d : I.Coord, I.AT y d * X d * coordR I r d) / (α * h))
          = (M + (∑ d : I.Coord, I.mult d * (1 - zAff I X h r d)) / (α * h ^ 2)) -
              (∑ d : I.Coord, I.AT y d * X d * coordR I r d) / (α * h) := by
            ring
      _ ≤ I.psi st Z / (α * h ^ 2) -
            (∑ d : I.Coord, I.AT y d * X d * coordR I r d) / (α * h) := by
            exact sub_le_sub_right hdiv _
  · haveI : IsEmpty I.Coord := not_nonempty_iff.mp hne
    have hcard : Fintype.card I.Coord = 0 := Fintype.card_eq_zero_iff.mpr inferInstance
    refine ⟨1, one_pos, ?_⟩
    intro r hr hnear
    rcases hnear with ⟨c, _⟩
    have hlt : c.val < 0 := by simpa [hcard] using c.isLt
    exact absurd hlt (Nat.not_lt_zero c.val)

private lemma hasFDerivAt_phiAff (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) {h α L : ℝ} (hX : I.Pos X) (hpos : 0 < h) (hα : 0 < α)
    (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (r : Fin (Fintype.card I.Coord) → ℝ) (hr : ∀ c, -1 / h < r c) :
    HasFDerivAt (phiAff I X y st h α)
      (∑ d : I.Coord,
        (X d / (α * h) *
          (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st (zAff I X h r) d - I.AT y d)) •
          (ContinuousLinearMap.proj (Fintype.equivFin I.Coord d) :
            (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ)) r := by
  let gC := Gen.Curvature.costGrad I.totalCost
  let z := zAff I X h r
  let Dz : I.Coord → ((Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ) := fun d =>
    (h * X d) • (ContinuousLinearMap.proj (Fintype.equivFin I.Coord d) :
      (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ)
  have hzpos : ∀ d, 0 < z d := fun d => zAff_pos I X h r hX hpos hr d
  have hz_deriv : ∀ d : I.Coord,
      HasFDerivAt (fun r : Fin (Fintype.card I.Coord) → ℝ => zAff I X h r d) (Dz d) r := by
    intro d
    have hproj : HasFDerivAt (fun r : Fin (Fintype.card I.Coord) → ℝ => coordR I r d)
        (ContinuousLinearMap.proj (Fintype.equivFin I.Coord d) :
          (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ) r := by
      have hbase : HasFDerivAt
          (⇑(ContinuousLinearMap.proj (Fintype.equivFin I.Coord d) :
            (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ))
          (ContinuousLinearMap.proj (Fintype.equivFin I.Coord d) :
            (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ) r :=
        ContinuousLinearMap.hasFDerivAt _
      have hf : (⇑(ContinuousLinearMap.proj (Fintype.equivFin I.Coord d) :
            (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ)) =
          fun r : Fin (Fintype.card I.Coord) → ℝ => coordR I r d := by
        funext r
        rfl
      rwa [hf] at hbase
    have hscreen : HasFDerivAt
        (fun r : Fin (Fintype.card I.Coord) → ℝ => 1 + h * coordR I r d)
        (h • (ContinuousLinearMap.proj (Fintype.equivFin I.Coord d) :
          (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ)) r := by
      simpa using (hproj.const_mul h).const_add 1
    have hfinal := hscreen.const_mul (X d)
    simpa [Dz, zAff, smul_smul, mul_comm, mul_left_comm, mul_assoc] using hfinal
  let zMap : (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] (Fin I.J → ℝ) :=
    ContinuousLinearMap.pi (fun j : Fin I.J =>
      (h * X (.inr (.inr j))) •
        (ContinuousLinearMap.proj (Fintype.equivFin I.Coord (.inr (.inr j))) :
          (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ))
  have hloader : HasFDerivAt
      (fun r : Fin (Fintype.card I.Coord) → ℝ => I.loadOf (zAff I X h r)) zMap r := by
    have hfun : (fun r : Fin (Fintype.card I.Coord) → ℝ => I.loadOf (zAff I X h r)) =
        fun r : Fin (Fintype.card I.Coord) → ℝ =>
          (fun j : Fin I.J => X (.inr (.inr j))) + zMap r := by
      funext r j
      simp only [BlockInstance.loadOf, Pi.add_apply, zAff, coordR, zMap,
        ContinuousLinearMap.pi_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    rw [hfun]
    exact (ContinuousLinearMap.hasFDerivAt zMap).const_add
      (fun j : Fin I.J => X (.inr (.inr j)))
  have hz0 : I.loadOf z ∈ Gen.Curvature.posOrthant :=
    fun j => hzpos (.inr (.inr j))
  have htot := Gen.Curvature.hasFDerivAt_of_mem_posOrthant hcurv hz0
  let dcost : (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ :=
    (fderiv ℝ I.totalCost (I.loadOf z)).comp zMap
  have hcost : HasFDerivAt
      (fun r : Fin (Fintype.card I.Coord) → ℝ => I.totalCost (I.loadOf (zAff I X h r)))
      dcost r := by
    have h := htot.comp r hloader
    dsimp only [dcost, z]
    exact h
  let dlin : (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ :=
    ∑ d : I.Coord, st.c d • Dz d
  have hlin : HasFDerivAt
      (fun r : Fin (Fintype.card I.Coord) → ℝ => ∑ d : I.Coord, st.c d * zAff I X h r d)
      dlin r := by
    have hterm : ∀ d ∈ (Finset.univ : Finset I.Coord),
        HasFDerivAt (fun r : Fin (Fintype.card I.Coord) → ℝ =>
          st.c d * zAff I X h r d) (st.c d • Dz d) r := by
      intro d _
      exact (hz_deriv d).const_mul (st.c d)
    simpa [dlin] using HasFDerivAt.fun_sum hterm
  let dbar : (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ :=
    ∑ d : I.Coord, I.mult d • ((z d)⁻¹ • Dz d)
  have hbar : HasFDerivAt
      (fun r : Fin (Fintype.card I.Coord) → ℝ =>
        ∑ d : I.Coord, I.mult d * Real.log (zAff I X h r d)) dbar r := by
    have hterm : ∀ d ∈ (Finset.univ : Finset I.Coord),
        HasFDerivAt (fun r : Fin (Fintype.card I.Coord) → ℝ =>
          I.mult d * Real.log (zAff I X h r d)) (I.mult d • ((z d)⁻¹ • Dz d)) r := by
      intro d _
      have hlog := (hz_deriv d).log (ne_of_gt (hzpos d))
      exact hlog.const_mul (I.mult d)
    simpa [dbar] using HasFDerivAt.fun_sum hterm
  have hsumG : HasFDerivAt
      (fun r : Fin (Fintype.card I.Coord) → ℝ =>
        st.tau * I.totalCost (I.loadOf (zAff I X h r)) +
          ∑ d : I.Coord, st.c d * zAff I X h r d)
      (st.tau • dcost + dlin) r :=
    (hcost.const_mul st.tau).add hlin
  have hpsi : HasFDerivAt
      (fun r : Fin (Fintype.card I.Coord) → ℝ => I.psi st (zAff I X h r))
      ((st.tau • dcost + dlin) - dbar) r := by
    have hderiv := hsumG.sub hbar
    have hfun : (fun r : Fin (Fintype.card I.Coord) → ℝ =>
        st.tau * I.totalCost (I.loadOf (zAff I X h r)) +
          ∑ d : I.Coord, st.c d * zAff I X h r d) -
        (fun r : Fin (Fintype.card I.Coord) → ℝ =>
          ∑ d : I.Coord, I.mult d * Real.log (zAff I X h r d)) =
        fun r : Fin (Fintype.card I.Coord) → ℝ => I.psi st (zAff I X h r) := by
      funext r
      simp only [Pi.sub_apply, BlockInstance.psi, BlockInstance.Gval]
    rw [hfun] at hderiv
    exact hderiv
  have hpsi_div : HasFDerivAt
      (fun r : Fin (Fintype.card I.Coord) → ℝ =>
        I.psi st (zAff I X h r) / (α * h ^ 2))
      ((α * h ^ 2)⁻¹ • ((st.tau • dcost + dlin) - dbar)) r := by
    have hfun : (fun r : Fin (Fintype.card I.Coord) → ℝ =>
        I.psi st (zAff I X h r) / (α * h ^ 2)) =
        fun r : Fin (Fintype.card I.Coord) → ℝ =>
          (α * h ^ 2)⁻¹ * I.psi st (zAff I X h r) := by
      funext r
      rw [div_eq_mul_inv, mul_comm]
    rw [hfun]
    exact hpsi.const_mul ((α * h ^ 2)⁻¹)
  let dlinAT : (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ :=
    ∑ d : I.Coord,
      (I.AT y d * X d / (α * h)) •
        (ContinuousLinearMap.proj (Fintype.equivFin I.Coord d) :
          (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ)
  have hlinAT : HasFDerivAt
      (fun r : Fin (Fintype.card I.Coord) → ℝ =>
        (∑ d : I.Coord, I.AT y d * X d * coordR I r d) / (α * h)) dlinAT r := by
    have hterm : ∀ d ∈ (Finset.univ : Finset I.Coord),
        HasFDerivAt (fun r : Fin (Fintype.card I.Coord) → ℝ =>
          (I.AT y d * X d / (α * h)) * coordR I r d)
          ((I.AT y d * X d / (α * h)) •
            (ContinuousLinearMap.proj (Fintype.equivFin I.Coord d) :
              (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ)) r := by
      intro d _
      have hproj : HasFDerivAt (fun r : Fin (Fintype.card I.Coord) → ℝ => coordR I r d)
          (ContinuousLinearMap.proj (Fintype.equivFin I.Coord d) :
            (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ) r := by
        have hbase : HasFDerivAt
            (⇑(ContinuousLinearMap.proj (Fintype.equivFin I.Coord d) :
              (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ))
            (ContinuousLinearMap.proj (Fintype.equivFin I.Coord d) :
              (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ) r :=
          ContinuousLinearMap.hasFDerivAt _
        have hf : (⇑(ContinuousLinearMap.proj (Fintype.equivFin I.Coord d) :
              (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ)) =
            fun r : Fin (Fintype.card I.Coord) → ℝ => coordR I r d := by
          funext r
          rfl
        rwa [hf] at hbase
      exact hproj.const_mul (I.AT y d * X d / (α * h))
    have hsum := HasFDerivAt.fun_sum hterm
    have hfun : (fun r : Fin (Fintype.card I.Coord) → ℝ =>
        (∑ d : I.Coord, I.AT y d * X d * coordR I r d) / (α * h)) =
        fun r : Fin (Fintype.card I.Coord) → ℝ =>
          ∑ d : I.Coord, (I.AT y d * X d / (α * h)) * coordR I r d := by
      funext r
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [hfun]
    simpa [dlinAT] using hsum
  have hphiAff : HasFDerivAt (phiAff I X y st h α)
      (((α * h ^ 2)⁻¹ • ((st.tau • dcost + dlin) - dbar)) - dlinAT) r := by
    have hfun : phiAff I X y st h α =
        (fun r : Fin (Fintype.card I.Coord) → ℝ =>
          I.psi st (zAff I X h r) / (α * h ^ 2)) -
        (fun r : Fin (Fintype.card I.Coord) → ℝ =>
          (∑ d : I.Coord, I.AT y d * X d * coordR I r d) / (α * h)) := by
      funext r
      rfl
    rw [hfun]
    exact hpsi_div.sub hlinAT
  apply hphiAff.congr_fderiv
  ext v
  have hcost_eval : dcost v = ∑ j : Fin I.J,
      Gen.Curvature.costGrad I.totalCost (I.loadOf z) j *
        ((h * X (.inr (.inr j))) *
          v (Fintype.equivFin I.Coord (.inr (.inr j)))) := by
    dsimp only [dcost]
    rw [ContinuousLinearMap.comp_apply]
    rw [Gen.Curvature.fderiv_eq_sum_costGrad I.totalCost (I.loadOf z) (zMap v)]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
  have hlin_eval : dlin v = ∑ d : I.Coord,
      st.c d * ((h * X d) * v (Fintype.equivFin I.Coord d)) := by
    dsimp only [dlin]
    simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Dz, smul_eq_mul]
  have hbar_eval : dbar v = ∑ d : I.Coord,
      I.mult d * ((z d)⁻¹ * ((h * X d) * v (Fintype.equivFin I.Coord d))) := by
    dsimp only [dbar]
    simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Dz, smul_eq_mul]
  have hlinAT_eval : dlinAT v = ∑ d : I.Coord,
      (I.AT y d * X d / (α * h)) * v (Fintype.equivFin I.Coord d) := by
    dsimp only [dlinAT]
    simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hLHS : (((α * h ^ 2)⁻¹ • ((st.tau • dcost + dlin) - dbar)) - dlinAT) v =
      (α * h ^ 2)⁻¹ * ((st.tau * dcost v + dlin v) - dbar v) - dlinAT v := by
    simp only [ContinuousLinearMap.sub_apply, smul_apply,
      ContinuousLinearMap.add_apply, smul_eq_mul]
  have htarget_eval : (∑ d : I.Coord,
        (X d / (α * h) *
          (I.gradPsi gC st z d - I.AT y d)) •
          (ContinuousLinearMap.proj (Fintype.equivFin I.Coord d) :
            (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ)) v =
      ∑ d : I.Coord,
        (X d / (α * h) * (I.gradPsi gC st z d - I.AT y d)) *
          v (Fintype.equivFin I.Coord d) := by
    simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hlin_split : dlin v =
      (∑ e : Fin I.m, st.c (.inl e) *
        ((h * X (.inl e)) * v (Fintype.equivFin I.Coord (.inl e)))) +
      (∑ e : Fin I.m, st.c (.inr (.inl e)) *
        ((h * X (.inr (.inl e))) * v (Fintype.equivFin I.Coord (.inr (.inl e))))) +
      (∑ j : Fin I.J, st.c (.inr (.inr j)) *
        ((h * X (.inr (.inr j))) * v (Fintype.equivFin I.Coord (.inr (.inr j))))) := by
    rw [hlin_eval]
    simp_rw [Fintype.sum_sum_type]
    ring
  have hbar_split : dbar v =
      (∑ e : Fin I.m, I.mult (.inl e) *
        ((z (.inl e))⁻¹ * ((h * X (.inl e)) * v (Fintype.equivFin I.Coord (.inl e))))) +
      (∑ e : Fin I.m, I.mult (.inr (.inl e)) *
        ((z (.inr (.inl e)))⁻¹ *
          ((h * X (.inr (.inl e))) * v (Fintype.equivFin I.Coord (.inr (.inl e)))))) +
      (∑ j : Fin I.J, I.mult (.inr (.inr j)) *
        ((z (.inr (.inr j)))⁻¹ *
          ((h * X (.inr (.inr j))) * v (Fintype.equivFin I.Coord (.inr (.inr j)))))) := by
    rw [hbar_eval]
    simp_rw [Fintype.sum_sum_type]
    ring
  have hlinAT_split : dlinAT v =
      (∑ e : Fin I.m, (I.AT y (.inl e) * X (.inl e) / (α * h)) *
        v (Fintype.equivFin I.Coord (.inl e))) +
      (∑ e : Fin I.m, (I.AT y (.inr (.inl e)) * X (.inr (.inl e)) / (α * h)) *
        v (Fintype.equivFin I.Coord (.inr (.inl e)))) +
      (∑ j : Fin I.J, (I.AT y (.inr (.inr j)) * X (.inr (.inr j)) / (α * h)) *
        v (Fintype.equivFin I.Coord (.inr (.inr j)))) := by
    rw [hlinAT_eval]
    simp_rw [Fintype.sum_sum_type]
    ring
  have htarget_split : (∑ d : I.Coord,
        (X d / (α * h) * (I.gradPsi gC st z d - I.AT y d)) *
          v (Fintype.equivFin I.Coord d)) =
      (∑ e : Fin I.m, X (.inl e) / (α * h) *
        (I.gradPsi gC st z (.inl e) - I.AT y (.inl e)) *
          v (Fintype.equivFin I.Coord (.inl e))) +
      (∑ e : Fin I.m, X (.inr (.inl e)) / (α * h) *
        (I.gradPsi gC st z (.inr (.inl e)) - I.AT y (.inr (.inl e))) *
          v (Fintype.equivFin I.Coord (.inr (.inl e)))) +
      (∑ j : Fin I.J, X (.inr (.inr j)) / (α * h) *
        (I.gradPsi gC st z (.inr (.inr j)) - I.AT y (.inr (.inr j))) *
          v (Fintype.equivFin I.Coord (.inr (.inr j)))) := by
    simp_rw [Fintype.sum_sum_type]
    ring
  have hflow_eq :
      (α * h ^ 2)⁻¹ *
          ((∑ e : Fin I.m, st.c (.inl e) *
              ((h * X (.inl e)) * v (Fintype.equivFin I.Coord (.inl e)))) -
            (∑ e : Fin I.m, I.mult (.inl e) *
              ((z (.inl e))⁻¹ *
                ((h * X (.inl e)) * v (Fintype.equivFin I.Coord (.inl e)))))) -
          (∑ e : Fin I.m, (I.AT y (.inl e) * X (.inl e) / (α * h)) *
            v (Fintype.equivFin I.Coord (.inl e))) =
      ∑ e : Fin I.m, X (.inl e) / (α * h) *
        (I.gradPsi gC st z (.inl e) - I.AT y (.inl e)) *
          v (Fintype.equivFin I.Coord (.inl e)) := by
    have hAB : (∑ e : Fin I.m, st.c (.inl e) *
              ((h * X (.inl e)) * v (Fintype.equivFin I.Coord (.inl e)))) -
            (∑ e : Fin I.m, I.mult (.inl e) *
              ((z (.inl e))⁻¹ *
                ((h * X (.inl e)) * v (Fintype.equivFin I.Coord (.inl e))))) =
        ∑ e : Fin I.m,
          (st.c (.inl e) *
              ((h * X (.inl e)) * v (Fintype.equivFin I.Coord (.inl e))) -
            I.mult (.inl e) *
              ((z (.inl e))⁻¹ *
                ((h * X (.inl e)) * v (Fintype.equivFin I.Coord (.inl e))))) :=
      (by rw [Finset.sum_sub_distrib])
    rw [hAB, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp only [BlockInstance.gradPsi, BlockInstance.mult, gC]
    field_simp [hpos.ne', hα.ne']
  have hslack_eq :
      (α * h ^ 2)⁻¹ *
          ((∑ e : Fin I.m, st.c (.inr (.inl e)) *
              ((h * X (.inr (.inl e))) * v (Fintype.equivFin I.Coord (.inr (.inl e))))) -
            (∑ e : Fin I.m, I.mult (.inr (.inl e)) *
              ((z (.inr (.inl e)))⁻¹ *
                ((h * X (.inr (.inl e))) *
                  v (Fintype.equivFin I.Coord (.inr (.inl e))))))) -
          (∑ e : Fin I.m, (I.AT y (.inr (.inl e)) * X (.inr (.inl e)) / (α * h)) *
            v (Fintype.equivFin I.Coord (.inr (.inl e)))) =
      ∑ e : Fin I.m, X (.inr (.inl e)) / (α * h) *
        (I.gradPsi gC st z (.inr (.inl e)) - I.AT y (.inr (.inl e))) *
          v (Fintype.equivFin I.Coord (.inr (.inl e))) := by
    have hAB : (∑ e : Fin I.m, st.c (.inr (.inl e)) *
              ((h * X (.inr (.inl e))) * v (Fintype.equivFin I.Coord (.inr (.inl e))))) -
            (∑ e : Fin I.m, I.mult (.inr (.inl e)) *
              ((z (.inr (.inl e)))⁻¹ *
                ((h * X (.inr (.inl e))) *
                  v (Fintype.equivFin I.Coord (.inr (.inl e)))))) =
        ∑ e : Fin I.m,
          (st.c (.inr (.inl e)) *
              ((h * X (.inr (.inl e))) * v (Fintype.equivFin I.Coord (.inr (.inl e)))) -
            I.mult (.inr (.inl e)) *
              ((z (.inr (.inl e)))⁻¹ *
                ((h * X (.inr (.inl e))) *
                  v (Fintype.equivFin I.Coord (.inr (.inl e)))))) :=
      (by rw [Finset.sum_sub_distrib])
    rw [hAB, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp only [BlockInstance.gradPsi, BlockInstance.mult, gC]
    field_simp [hpos.ne', hα.ne']
  have hload_eq :
      (α * h ^ 2)⁻¹ *
          (st.tau * (∑ j : Fin I.J,
              Gen.Curvature.costGrad I.totalCost (I.loadOf z) j *
                ((h * X (.inr (.inr j))) *
                  v (Fintype.equivFin I.Coord (.inr (.inr j))))) +
            (∑ j : Fin I.J, st.c (.inr (.inr j)) *
              ((h * X (.inr (.inr j))) *
                v (Fintype.equivFin I.Coord (.inr (.inr j))))) -
            (∑ j : Fin I.J, I.mult (.inr (.inr j)) *
              ((z (.inr (.inr j)))⁻¹ *
                ((h * X (.inr (.inr j))) *
                  v (Fintype.equivFin I.Coord (.inr (.inr j))))))) -
          (∑ j : Fin I.J, (I.AT y (.inr (.inr j)) * X (.inr (.inr j)) / (α * h)) *
            v (Fintype.equivFin I.Coord (.inr (.inr j)))) =
      ∑ j : Fin I.J, X (.inr (.inr j)) / (α * h) *
        (I.gradPsi gC st z (.inr (.inr j)) - I.AT y (.inr (.inr j))) *
          v (Fintype.equivFin I.Coord (.inr (.inr j))) := by
    have hnum : st.tau * (∑ j : Fin I.J,
              Gen.Curvature.costGrad I.totalCost (I.loadOf z) j *
                ((h * X (.inr (.inr j))) *
                  v (Fintype.equivFin I.Coord (.inr (.inr j))))) +
            (∑ j : Fin I.J, st.c (.inr (.inr j)) *
              ((h * X (.inr (.inr j))) *
                v (Fintype.equivFin I.Coord (.inr (.inr j))))) -
            (∑ j : Fin I.J, I.mult (.inr (.inr j)) *
              ((z (.inr (.inr j)))⁻¹ *
                ((h * X (.inr (.inr j))) *
                  v (Fintype.equivFin I.Coord (.inr (.inr j)))))) =
        ∑ j : Fin I.J,
          (st.tau * (Gen.Curvature.costGrad I.totalCost (I.loadOf z) j *
                ((h * X (.inr (.inr j))) *
                  v (Fintype.equivFin I.Coord (.inr (.inr j))))) +
            st.c (.inr (.inr j)) *
              ((h * X (.inr (.inr j))) *
                v (Fintype.equivFin I.Coord (.inr (.inr j)))) -
            I.mult (.inr (.inr j)) *
              ((z (.inr (.inr j)))⁻¹ *
                ((h * X (.inr (.inr j))) *
                  v (Fintype.equivFin I.Coord (.inr (.inr j)))))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [hnum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [BlockInstance.gradPsi, BlockInstance.mult, gC]
    field_simp [hpos.ne', hα.ne']
  rw [hLHS, hcost_eval, hlin_split, hbar_split, hlinAT_split,
    htarget_eval, htarget_split]
  calc
    (α * h ^ 2)⁻¹ *
        (st.tau * (∑ j : Fin I.J,
            Gen.Curvature.costGrad I.totalCost (I.loadOf z) j *
              ((h * X (.inr (.inr j))) *
                v (Fintype.equivFin I.Coord (.inr (.inr j))))) +
          ((∑ e : Fin I.m, st.c (.inl e) *
              ((h * X (.inl e)) * v (Fintype.equivFin I.Coord (.inl e)))) +
            (∑ e : Fin I.m, st.c (.inr (.inl e)) *
              ((h * X (.inr (.inl e))) *
                v (Fintype.equivFin I.Coord (.inr (.inl e))))) +
            (∑ j : Fin I.J, st.c (.inr (.inr j)) *
              ((h * X (.inr (.inr j))) *
                v (Fintype.equivFin I.Coord (.inr (.inr j)))))) -
          ((∑ e : Fin I.m, I.mult (.inl e) *
              ((z (.inl e))⁻¹ *
                ((h * X (.inl e)) * v (Fintype.equivFin I.Coord (.inl e))))) +
            (∑ e : Fin I.m, I.mult (.inr (.inl e)) *
              ((z (.inr (.inl e)))⁻¹ *
                ((h * X (.inr (.inl e))) *
                  v (Fintype.equivFin I.Coord (.inr (.inl e)))))) +
            (∑ j : Fin I.J, I.mult (.inr (.inr j)) *
              ((z (.inr (.inr j)))⁻¹ *
                ((h * X (.inr (.inr j))) *
                  v (Fintype.equivFin I.Coord (.inr (.inr j)))))))) -
        ((∑ e : Fin I.m, (I.AT y (.inl e) * X (.inl e) / (α * h)) *
            v (Fintype.equivFin I.Coord (.inl e))) +
          (∑ e : Fin I.m, (I.AT y (.inr (.inl e)) * X (.inr (.inl e)) / (α * h)) *
            v (Fintype.equivFin I.Coord (.inr (.inl e)))) +
          (∑ j : Fin I.J, (I.AT y (.inr (.inr j)) * X (.inr (.inr j)) / (α * h)) *
            v (Fintype.equivFin I.Coord (.inr (.inr j))))) =
    ((α * h ^ 2)⁻¹ *
          ((∑ e : Fin I.m, st.c (.inl e) *
              ((h * X (.inl e)) * v (Fintype.equivFin I.Coord (.inl e)))) -
            (∑ e : Fin I.m, I.mult (.inl e) *
              ((z (.inl e))⁻¹ *
                ((h * X (.inl e)) * v (Fintype.equivFin I.Coord (.inl e)))))) -
          (∑ e : Fin I.m, (I.AT y (.inl e) * X (.inl e) / (α * h)) *
            v (Fintype.equivFin I.Coord (.inl e)))) +
      ((α * h ^ 2)⁻¹ *
          ((∑ e : Fin I.m, st.c (.inr (.inl e)) *
              ((h * X (.inr (.inl e))) *
                v (Fintype.equivFin I.Coord (.inr (.inl e))))) -
            (∑ e : Fin I.m, I.mult (.inr (.inl e)) *
              ((z (.inr (.inl e)))⁻¹ *
                ((h * X (.inr (.inl e))) *
                  v (Fintype.equivFin I.Coord (.inr (.inl e))))))) -
          (∑ e : Fin I.m, (I.AT y (.inr (.inl e)) * X (.inr (.inl e)) / (α * h)) *
            v (Fintype.equivFin I.Coord (.inr (.inl e))))) +
      ((α * h ^ 2)⁻¹ *
          (st.tau * (∑ j : Fin I.J,
              Gen.Curvature.costGrad I.totalCost (I.loadOf z) j *
                ((h * X (.inr (.inr j))) *
                  v (Fintype.equivFin I.Coord (.inr (.inr j))))) +
            (∑ j : Fin I.J, st.c (.inr (.inr j)) *
              ((h * X (.inr (.inr j))) *
                v (Fintype.equivFin I.Coord (.inr (.inr j))))) -
            (∑ j : Fin I.J, I.mult (.inr (.inr j)) *
              ((z (.inr (.inr j)))⁻¹ *
                ((h * X (.inr (.inr j))) *
                  v (Fintype.equivFin I.Coord (.inr (.inr j))))))) -
          (∑ j : Fin I.J, (I.AT y (.inr (.inr j)) * X (.inr (.inr j)) / (α * h)) *
            v (Fintype.equivFin I.Coord (.inr (.inr j))))) := by ring
    _ = _ := by rw [hflow_eq, hslack_eq, hload_eq]

-- Sketch: (convex) on the domain `moved = X(1+hr)` is affine in r with positive coordinates;
-- ψ is convex on the positive orthant (totalCost convex there by the curvature bound,
-- c-term linear, −k log strictly convex); composition with an affine map preserves
-- convexity; subtract a linear term. (grad) chain rule: d/dr_c ψ(X(1+hr)) = h X_c ∂_c ψ, with
-- ∂ψ = gradPsi (costGrad) from `HasFDerivAt` of totalCost at positive loads (ContDiffOn ⇒
-- differentiable on the open orthant), and `Real.hasDerivAt_log`; divide by αh² and match
-- `system`'s F (reindex with `Fintype.equivFin`). (affine_lb) `Real.log_le_sub_one_of_pos`
-- gives −k log(X(1+hr)) ≥ k(1 − X(1+hr)), affine; totalCost ≥ 0 on positive loads
-- (`cost_nonneg`); c·X' ≥ 0 since c ≥ 0 — careful: c·X' is linear in r, which is also fine
-- as part of the affine bound. (barrier) with the same affine bound, the deficit
-- φ − affine ≥ −k_c log(1 + h r_c)/(αh²) − k_c(1 − (1 + h r_c))… the term for the coordinate c
-- near the boundary tends to +∞ as 1 + h r_c → 0⁺: choose ε with −log(h ε) ≥ M·αh²/k_c + 1.
/-- The refinement system satisfies the potential hypotheses of P8a. -/
theorem system_potential (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu L : ℝ}
    (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (hyp : Hyp I X 𝒞 (Gen.Curvature.costGrad I.totalCost) h α mu) (hτ : 0 ≤ st.tau)
    (hc : ∀ i, 0 ≤ st.c i) :
    (system X y st (Gen.Curvature.costGrad I.totalCost) 𝒞 hyp hτ).Potential
      (phiOf X y st h α) := by
  set S := system X y st (Gen.Curvature.costGrad I.totalCost) 𝒞 hyp hτ with hS
  change S.Potential (phiOf X y st h α)
  have hdom : ∀ r : Fin (Fintype.card I.Coord) → ℝ,
      S.Dom r ↔ ∀ c, -1 / h < r c := fun r => Iff.rfl
  have hdom_eq : {r : Fin (Fintype.card I.Coord) → ℝ | S.Dom r} =
      {r : Fin (Fintype.card I.Coord) → ℝ | ∀ c, -1 / h < r c} := by
    ext r
    rfl
  have hdom_open : IsOpen {r : Fin (Fintype.card I.Coord) → ℝ | ∀ c, -1 / h < r c} := by
    have hset : {r : Fin (Fintype.card I.Coord) → ℝ | ∀ c, -1 / h < r c} =
        ⋂ c : Fin (Fintype.card I.Coord), {r : Fin (Fintype.card I.Coord) → ℝ | -1 / h < r c} := by
      ext r
      simp
    rw [hset]
    exact isOpen_iInter_of_finite (fun c =>
      isOpen_lt continuous_const (continuous_apply c))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- convexity
    change ConvexOn ℝ {r : Fin (Fintype.card I.Coord) → ℝ | ∀ c, -1 / h < r c}
      (phiOf X y st h α)
    have hconv := phiAff_convex I X y st hyp.pos hyp.h_pos hyp.α_pos hτ hcurv
    exact hconv.congr (fun r hr =>
      (phiOf_eq_phiAff I X y st h α hyp.h_pos r hr).symm)
  · -- gradient
    intro r hr
    change Fin (Fintype.card I.Coord) → ℝ at r
    change ∀ c, -1 / h < r c at hr
    have hderiv := hasFDerivAt_phiAff I X y st hyp.pos hyp.h_pos hyp.α_pos hcurv r hr
    have hev : (fun r : Fin (Fintype.card I.Coord) → ℝ => phiOf X y st h α r)
        =ᶠ[nhds r] (fun r : Fin (Fintype.card I.Coord) → ℝ => phiAff I X y st h α r) := by
      apply Filter.Eventually.mono (hdom_open.mem_nhds hr)
      intro x hx
      exact phiOf_eq_phiAff I X y st h α hyp.h_pos x hx
    refine (hderiv.congr_of_eventuallyEq hev).congr_fderiv ?_
    change (∑ d : I.Coord,
        (X d / (α * h) * (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st
          (zAff I X h r) d - I.AT y d)) •
          (ContinuousLinearMap.proj (Fintype.equivFin I.Coord d) :
            (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ)) =
      ∑ c : Fin (Fintype.card I.Coord),
        (let c' := (Fintype.equivFin I.Coord).symm c
         let r' : I.Coord → ℝ := fun d => r (Fintype.equivFin I.Coord d)
         X c' / (α * h) * (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st
           (moved I X h r') c' - I.AT y c')) •
          (ContinuousLinearMap.proj c : (Fin (Fintype.card I.Coord) → ℝ) →L[ℝ] ℝ)
    ext v
    simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hR : (∑ x : Fin (Fintype.card I.Coord),
        X ((Fintype.equivFin I.Coord).symm x) / (α * h) *
          (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st
            (moved I X h (fun d => r (Fintype.equivFin I.Coord d)))
            ((Fintype.equivFin I.Coord).symm x) -
            I.AT y ((Fintype.equivFin I.Coord).symm x)) * v x) =
        ∑ d : I.Coord,
          (X d / (α * h) * (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st
            (moved I X h (fun e => r (Fintype.equivFin I.Coord e))) d - I.AT y d)) *
            v (Fintype.equivFin I.Coord d) := by
      let g : I.Coord → ℝ := fun d =>
        (X d / (α * h) * (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st
          (moved I X h (fun e => r (Fintype.equivFin I.Coord e))) d - I.AT y d)) *
          v (Fintype.equivFin I.Coord d)
      simpa [g] using
        (Equiv.sum_comp (Fintype.equivFin I.Coord).symm g)
    rw [hR]
    apply Finset.sum_congr rfl
    intro d _
    have hm : zAff I X h r = moved I X h (fun e => r (Fintype.equivFin I.Coord e)) := by
      have h := zAff_eq_moved I X h r hyp.h_pos hr
      unfold coordR at h
      exact h
    rw [hm]
  · -- affine lower bound
    refine ⟨affConst I X h α, affCoef I X y h α, ?_⟩
    intro r hr
    change Fin (Fintype.card I.Coord) → ℝ at r
    change ∀ c, -1 / h < r c at hr
    exact affine_lower_bound I X y st hyp.pos hyp.h_pos hyp.α_pos hτ hc r hr
  · -- barrier
    refine ⟨affConst I X h α, affCoef I X y h α, ?_⟩
    intro M
    obtain ⟨ε, hε, hεprop⟩ :=
      barrier_blowup I X y st hyp.pos hyp.h_pos hyp.α_pos hτ hc M
    refine ⟨ε, hε, ?_⟩
    intro r hr hnear
    change Fin (Fintype.card I.Coord) → ℝ at r
    change ∀ c, -1 / h < r c at hr
    exact hεprop r hr hnear

end BlockFlow.Ipm.Saddle
