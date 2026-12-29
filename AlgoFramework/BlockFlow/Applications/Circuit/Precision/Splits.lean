import BlockFlow.Applications.Circuit.Precision.Routes

/-! # Complementary split proportions

The reverse pass uses the rounded forward values only at addition
gates. The local split provider rounds one share in [0,1], and the
other share is its exact complement, so weighted degree mass
cannot increase through an addition even after rounding.
-/
namespace BlockFlow.Applications.Circuit.Precision

variable {J n : Nat}

def Split (δ : ℝ) (split : ℝ → ℝ) : Prop :=
  ∀ p, 0 ≤ p → p ≤ 1 → 0 ≤ split p ∧ split p ≤ 1 ∧ |split p-p| ≤ δ

theorem split_id : Split 0 id := by
  intro p hp hp'
  exact ⟨hp,hp',by simp⟩

noncomputable def route (g : Gate J n) (v : Vector ℝ n) (split : ℝ → ℝ) : Route J n :=
  match g with
  | .input j => .input j
  | .constant _ _ => .stop
  | .add i j =>
    if v[i.val]+v[j.val] = 0 then .stop else
      let p := split (v[i.val]/(v[i.val]+v[j.val]))
      .pair i j p (1-p)
  | .mul i j => if v[i.val]*v[j.val] = 0 then .stop else .pair i j 1 1
  | .div i j => if v[i.val] = 0 then .stop else .pair i j 1 (-1)

theorem share_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a/(a+b) ∧ a/(a+b) ≤ 1 := by
  refine ⟨div_nonneg ha (add_nonneg ha hb),?_⟩
  by_cases h : a+b=0
  · simp [h]
  · exact (div_le_one (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h))).mpr (by linarith)

theorem share_error {a b A B E : ℝ} (hE : 0 ≤ E) (hsmall : 2*E ≤ 1)
    (ha : Rel E a A) (hb : Rel E b B) (h : a+b ≠ 0) :
    |A/(A+B)-a/(a+b)| ≤ 6*E := by
  have hsum := ha.add_same hb
  have hr := ha.div hsum (lt_of_le_of_ne hsum.nonneg h.symm)
  have herr := hr.abs_error (by positivity) (by linarith)
  have hshare := (share_bounds ha.nonneg hb.nonneg).2
  nlinarith [mul_le_mul_of_nonneg_left hshare (show 0 ≤ 3*(E+E) by positivity)]

-- Sketch: The complementary coefficients of an addition are
-- nonnegative and sum to one. Product and quotient pass unit
-- signed coefficients, with degree equal to the sum of degrees.
theorem route_fits (g : Gate J n) (v : Vector ℝ n) (D : Vector Nat n)
    (hD : ∀ i : Fin n, 1 ≤ D[i.val]) (hv : ∀ i : Fin n, 0 ≤ v[i.val])
    (split : ℝ → ℝ) {δ : ℝ} (hs : Split δ split) :
    (route g v split).Fits D (g.degree D) := by
  cases g with
  | input j => simp [route,Route.Fits,Gate.degree]
  | constant a ha => simp [route,Route.Fits,Gate.degree]
  | add i j =>
    have hi : (D[i.val] : ℝ) ≤ max D[i.val] D[j.val] := by exact_mod_cast le_max_left D[i.val] D[j.val]
    have hj : (D[j.val] : ℝ) ≤ max D[i.val] D[j.val] := by exact_mod_cast le_max_right D[i.val] D[j.val]
    have hm : 1 ≤ max D[i.val] D[j.val] := (hD i).trans (le_max_left _ _)
    have hb := share_bounds (hv i) (hv j)
    have hp := hs _ hb.1 hb.2
    by_cases h : v[i.val]+v[j.val] = 0
    · simpa [route,h,Route.Fits,Gate.degree] using hm
    · simp only [route,h,if_false,Route.Fits,Gate.degree]
      refine ⟨hm,le_max_left _ _,le_max_right _ _,?_⟩
      rw [abs_of_nonneg hp.1,abs_of_nonneg (sub_nonneg.mpr hp.2.1)]
      calc
        _ ≤ split (v[i.val]/(v[i.val]+v[j.val]))*(max D[i.val] D[j.val] : Nat)+
            (1-split (v[i.val]/(v[i.val]+v[j.val])))*(max D[i.val] D[j.val] : Nat) :=
          add_le_add (mul_le_mul_of_nonneg_left hi hp.1)
            (mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hp.2.1))
        _ = _ := by ring
  | mul i j =>
    have hi := hD i
    have hj := hD j
    by_cases h : v[i.val]*v[j.val] = 0
    · simp [route,h,Route.Fits,Gate.degree]; omega
    · simp [route,h,Route.Fits,Gate.degree]; omega
  | div i j =>
    have hi := hD i
    have hj := hD j
    by_cases h : v[i.val] = 0
    · simp [route,h,Route.Fits,Gate.degree]; omega
    · simp [route,h,Route.Fits,Gate.degree]; omega

-- Sketch: Exact and rounded forward values have identical zero
-- support. Nonzero sum shares differ by at most 6E; the local
-- split rounding adds δ, equally for both complementary shares.
theorem route_near (g : Gate J n) (v w : Vector ℝ n) {E δ : ℝ}
    (hE : 0 ≤ E) (hsmall : 2*E ≤ 1) (hs : Split δ split)
    (h : ∀ i : Fin n, Rel E v[i.val] w[i.val]) :
    (route g v id).Near (6*E+δ) (route g w split) := by
  cases g with
  | input j => exact .input j
  | constant a ha => exact .stop
  | add i j =>
    have hsum := (h i).add_same (h j)
    by_cases hz : v[i.val]+v[j.val] = 0
    · simp [route,hz,hsum.zero_iff.mpr hz]
      exact .stop
    · have hw : w[i.val]+w[j.val] ≠ 0 := fun h0 => hz (hsum.zero_iff.mp h0)
      simp only [route,hz,hw,if_false,id_eq]
      have hb := share_bounds (h i).approx_nonneg (h j).approx_nonneg
      have hp := hs _ hb.1 hb.2
      have he := share_error hE hsmall (h i) (h j) hz
      have hdiff : |split (w[i.val]/(w[i.val]+w[j.val])) -
          v[i.val]/(v[i.val]+v[j.val])| ≤ 6*E+δ := by
        calc
          _ ≤ |split (w[i.val]/(w[i.val]+w[j.val]))-w[i.val]/(w[i.val]+w[j.val])|+
              |w[i.val]/(w[i.val]+w[j.val])-v[i.val]/(v[i.val]+v[j.val])| := abs_sub_le _ _ _
          _ ≤ δ+6*E := add_le_add hp.2.2 he
          _ = _ := by ring
      apply Route.Near.pair _ _ _ _ _ _ hdiff
      convert hdiff using 1
      rw [show 1-split (w[i.val]/(w[i.val]+w[j.val]))-
          (1-v[i.val]/(v[i.val]+v[j.val])) =
          -(split (w[i.val]/(w[i.val]+w[j.val]))-v[i.val]/(v[i.val]+v[j.val])) by ring,abs_neg]
  | mul i j =>
    have hm := (h i).mul (h j)
    by_cases hz : v[i.val]*v[j.val] = 0
    · simp [route,hz,hm.zero_iff.mpr hz]; exact .stop
    · simp only [route,hz,show w[i.val]*w[j.val] ≠ 0 from fun h0 => hz (hm.zero_iff.mp h0),if_false]
      exact .pair _ _ _ _ _ _ (by simp; linarith [ (hs 0 le_rfl zero_le_one).2.2, abs_nonneg (split 0-0)])
        (by simp; linarith [(hs 0 le_rfl zero_le_one).2.2,abs_nonneg (split 0-0)])
  | div i j =>
    by_cases hz : v[i.val] = 0
    · simp [route,hz,(h i).zero_iff.mpr hz]; exact .stop
    · simp only [route,hz,show w[i.val] ≠ 0 from fun h0 => hz ((h i).zero_iff.mp h0),if_false]
      exact .pair _ _ _ _ _ _ (by simp; linarith [(hs 0 le_rfl zero_le_one).2.2,abs_nonneg (split 0-0)])
        (by simp; linarith [(hs 0 le_rfl zero_le_one).2.2,abs_nonneg (split 0-0)])

end BlockFlow.Applications.Circuit.Precision
