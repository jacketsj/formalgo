import Engine.Library.Form

/-! Monotonicity and error bounds for integer numerators of nonnegative forms. -/

namespace Engine.Library.Form

variable {J : Type} [Fintype J]

/-- Increasing the scale and each coordinate can only increase evaluation. -/
theorem atScale_mono (p : Form J) {d d' : Nat} {x y : J → Nat}
    (hd : d ≤ d') (h : ∀ j, x j ≤ y j) :
    p.atScale d x ≤ p.atScale d' y := by
  change p.base * d + (∑ j, p.coeff j * x j) ≤
    p.base * d' + (∑ j, p.coeff j * y j)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hd)
    (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (h j))

/-- A coordinatewise additive loss propagates with the form's coefficients. -/
theorem atScale_le_add_error (p : Form J) (d : Nat) {x y e : J → Nat}
    (h : ∀ j, x j ≤ y j + e j) :
    p.atScale d x ≤ p.atScale d y + ∑ j, p.coeff j * e j := by
  calc
    p.atScale d x ≤ p.atScale d (fun j => y j + e j) :=
      atScale_mono p (Nat.le_refl d) h
    _ = p.atScale d y + ∑ j, p.coeff j * e j := by
      simp [eval, Nat.mul_add, Finset.sum_add_distrib, Nat.add_assoc]

/-- Uniform coordinate error is bounded by the total coefficient mass. -/
theorem atScale_le_add_uniform (p : Form J) (d T : Nat) {x y : J → Nat}
    (h : ∀ j, x j ≤ y j + T) :
    p.atScale d x ≤ p.atScale d y + T * ∑ j, p.coeff j := by
  rw [Nat.mul_comm T, Finset.sum_mul]
  exact atScale_le_add_error p d (e := fun _ => T) h

/-- Scaling the constant and all coordinates scales evaluation exactly. -/
theorem atScale_mul (p : Form J) (L d : Nat) (x : J → Nat) :
    p.atScale (L * d) (fun j => L * x j) = L * p.atScale d x := by
  simp only [eval, Nat.cast_id, Nat.mul_add, Finset.mul_sum]
  congr 1
  · ac_rfl
  · apply Finset.sum_congr rfl
    intro j _
    ac_rfl

/-- Clipped subtraction cannot increase scaled evaluation. -/
theorem atScale_clip_le (p : Form J) (L T d : Nat) (x : J → Nat) :
    p.atScale (L * d) (fun j => L * x j - T) ≤ L * p.atScale d x := by
  rw [← atScale_mul]
  exact atScale_mono p (Nat.le_refl _) (fun j => Nat.sub_le _ _)

/-- Clipping scaled coordinates loses at most the threshold times the total
coefficient mass. The constant term is scaled without clipping. -/
theorem atScale_le_clip_add (p : Form J) (L T d : Nat) (x : J → Nat) :
    L * p.atScale d x ≤
      p.atScale (L * d) (fun j => L * x j - T) + T * ∑ j, p.coeff j := by
  rw [← atScale_mul]
  exact atScale_le_add_uniform p (L * d) T
    (fun j => by omega)

/-- Masked evaluation only needs comparisons at the selected coordinates. -/
theorem mask_atScale_mono (s : J → Prop) [DecidablePred s]
    (d d' : Nat) {x y : J → Nat} (h : ∀ j, s j → x j ≤ y j) :
    (mask s).atScale d x ≤ (mask s).atScale d' y := by
  simp only [eval_mask]
  apply Finset.sum_le_sum
  intro j _
  by_cases hs : s j
  · simpa [hs] using h j hs
  · simp [hs]

/-- A mask uses at most one copy of each coordinate. -/
theorem mask_coeff_sum_le_card (s : J → Prop) [DecidablePred s] :
    (∑ j, (mask s).coeff j) ≤ Fintype.card J := by
  calc
    (∑ j, (mask s).coeff j) ≤ ∑ _j : J, 1 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hs : s j <;> simp [mask, hs]
    _ = Fintype.card J := by simp

/-- Every selected coordinate is bounded by its masked sum. -/
theorem le_mask_atScale (s : J → Prop) [DecidablePred s]
    (d : Nat) (x : J → Nat) {j : J} (hj : s j) :
    x j ≤ (mask s).atScale d x := by
  simp only [eval_mask]
  simpa only [if_pos hj] using
    (Finset.single_le_sum (f := fun k : J => if s k then x k else 0)
      (fun k _ => Nat.zero_le _) (Finset.mem_univ j))

/-- The masked sum of bounded coordinates is bounded by the ambient card
times the coordinate bound. -/
theorem mask_atScale_le_card_mul (s : J → Prop) [DecidablePred s]
    (d T : Nat) (x : J → Nat) (h : ∀ j, s j → x j ≤ T) :
    (mask s).atScale d x ≤ Fintype.card J * T := by
  simp only [eval_mask]
  calc
    (∑ j, if s j then x j else 0) ≤ ∑ _j : J, T := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hs : s j
      · simpa [hs] using h j hs
      · simp [hs]
    _ = Fintype.card J * T := by simp

/-- A uniform additive loss on selected coordinates propagates by the size
of the coordinate set. -/
theorem mask_atScale_le_add_uniform (s : J → Prop) [DecidablePred s]
    (d d' T : Nat) {x y : J → Nat} (h : ∀ j, s j → x j ≤ y j + T) :
    (mask s).atScale d x ≤ (mask s).atScale d' y + T * Fintype.card J := by
  calc
    (mask s).atScale d x ≤ (mask s).atScale d' (fun j => y j + T) :=
      mask_atScale_mono s d d' h
    _ ≤ (mask s).atScale d' y + T * ∑ j, (mask s).coeff j :=
      atScale_le_add_uniform (mask s) d' T (fun _ => Nat.le_refl _)
    _ ≤ (mask s).atScale d' y + T * Fintype.card J :=
      Nat.add_le_add_left (Nat.mul_le_mul_left T (mask_coeff_sum_le_card s)) _

/-- Uniform clipping of a masked form is bounded by the ambient card. -/
theorem mask_atScale_le_clip_add (s : J → Prop) [DecidablePred s]
    (L T d : Nat) (x : J → Nat) :
    L * (mask s).atScale d x ≤
      (mask s).atScale (L * d) (fun j => L * x j - T) + T * Fintype.card J := by
  rw [← atScale_mul]
  exact mask_atScale_le_add_uniform s (L * d) (L * d) T (fun j _ => by omega)

end Engine.Library.Form
