import BlockFlow.Gen.RatWidthOps

/-!
# Magnitude budgets alongside a shared rational denominator

The denominator is an explicit positive integer shared by all
entries. Magnitude exponents grow by one on addition and add on
multiplication. Keeping the two bounds separate avoids multiplying
the accumulated denominator by itself after every sum.
-/

namespace BlockFlow.Gen

def GridSize (w D : ℕ) : Prop := 0 < D ∧ D ≤ 2 ^ w

structure GridValue (D w : ℕ) (x : ℚ) : Prop where
  grid : Denom D x
  mag : |x| ≤ (2 : ℚ) ^ w

variable {D E w v : ℕ} {x y : ℚ}

theorem GridSize.mono (h : GridSize w D) (hv : w ≤ v) : GridSize v D :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_right (by decide) hv)⟩

theorem GridSize.mul (h : GridSize w D) (g : GridSize v E) : GridSize (w + v) (D * E) :=
  ⟨Nat.mul_pos h.1 g.1, (Nat.mul_le_mul h.2 g.2).trans_eq (pow_add _ _ _).symm⟩

theorem GridSize.pow (h : GridSize w D) (k : ℕ) : GridSize (w * k) (D ^ k) :=
  ⟨pow_pos h.1 k, (Nat.pow_le_pow_left h.2 k).trans_eq (pow_mul _ _ _).symm⟩

namespace GridValue

theorem width (h : GridValue D w x) (g : GridSize v D) : RatWidth (v + w + 1) x :=
  h.grid.width (M := 2 ^ w) g.1 (by exact_mod_cast h.mag) g.2 le_rfl

theorem mono (h : GridValue D w x) (hv : w ≤ v) : GridValue D v x :=
  ⟨h.grid, h.mag.trans (pow_le_pow_right₀ (by norm_num) hv)⟩

theorem enlarge (h : GridValue D w x) (he : D ∣ E) : GridValue E w x :=
  ⟨h.grid.mono he, h.mag⟩

theorem zero : GridValue D w 0 :=
  ⟨Denom.zero _, by rw [abs_zero]; positivity⟩

theorem one : GridValue D w 1 :=
  ⟨Denom.one _, by rw [abs_one]; exact one_le_pow₀ (by norm_num)⟩

theorem neg (h : GridValue D w x) : GridValue D w (-x) :=
  ⟨h.grid.neg, by rw [abs_neg]; exact h.mag⟩

theorem abs (h : GridValue D w x) : GridValue D w |x| :=
  ⟨h.grid.abs, by rw [abs_abs]; exact h.mag⟩

theorem add (h : GridValue D w x) (g : GridValue D w y) : GridValue D (w + 1) (x + y) :=
  ⟨h.grid.add g.grid, (abs_add_le x y).trans
    ((add_le_add h.mag g.mag).trans_eq (by rw [pow_succ]; ring))⟩

theorem sub (h : GridValue D w x) (g : GridValue D w y) : GridValue D (w + 1) (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem mul (h : GridValue D w x) (g : GridValue E v y) :
    GridValue (D * E) (w + v) (x * y) := by
  refine ⟨h.grid.mul g.grid, ?_⟩
  rw [abs_mul, pow_add]
  exact mul_le_mul h.mag g.mag (abs_nonneg _) (by positivity)

theorem div_nat (h : GridValue D w x) (k : ℕ) : GridValue (D * k) w (x / k) := by
  refine ⟨h.grid.div_nat k, ?_⟩
  by_cases he : k = 0
  · rw [he, Nat.cast_zero, div_zero, abs_zero]
    positivity
  · have hk : (1 : ℚ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero he
    rw [abs_div, abs_of_nonneg (show (0 : ℚ) ≤ k from Nat.cast_nonneg k)]
    exact (div_le_self (abs_nonneg _) hk).trans h.mag

theorem ofWidth (h : RatWidth w x) : GridValue x.den w x :=
  ⟨dvd_refl _, by exact_mod_cast h.abs_le⟩

end GridValue
end BlockFlow.Gen
