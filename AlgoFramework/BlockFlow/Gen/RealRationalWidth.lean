import BlockFlow.Gen.RatWidthOps

/-! Apply exact rational bit bounds to mathematical real fields
known to come from rational data. A shared denominator is witnessed
by a rational lift; no lift needs to be evaluated at runtime. -/

namespace BlockFlow.Gen

def RealDenom (D : Nat) (v : ℝ) : Prop :=
  ∃ q : ℚ, Denom D q ∧ (q : ℝ) = v

namespace RealDenom

variable {D E : Nat} {u v : ℝ}

theorem ofRat {q : ℚ} (h : Denom D q) : RealDenom D (q : ℝ) := ⟨q, h, rfl⟩

theorem onRat {q : ℚ} (h : RealDenom D (q : ℝ)) : Denom D q := by
  obtain ⟨r, hr, he⟩ := h
  have hq : r = q := by exact_mod_cast he
  exact hq ▸ hr

theorem mono (h : RealDenom D v) (hd : D ∣ E) : RealDenom E v := by
  obtain ⟨q, hq, he⟩ := h
  exact ⟨q, hq.mono hd, he⟩

theorem natCast (n D : Nat) : RealDenom D (n : ℝ) :=
  ⟨n, Denom.natCast n D, Rat.cast_natCast n⟩

theorem zero (D : Nat) : RealDenom D 0 := by simpa using natCast 0 D

theorem one (D : Nat) : RealDenom D 1 := by simpa using natCast 1 D

theorem neg (h : RealDenom D v) : RealDenom D (-v) := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨-q, hq.neg, Rat.cast_neg _⟩

theorem add (hu : RealDenom D u) (hv : RealDenom D v) : RealDenom D (u+v) := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  exact ⟨a+b, ha.add hb, Rat.cast_add _ _⟩

theorem sub (hu : RealDenom D u) (hv : RealDenom D v) : RealDenom D (u-v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

theorem mul (hu : RealDenom D u) (hv : RealDenom E v) : RealDenom (D*E) (u*v) := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  exact ⟨a*b, ha.mul hb, Rat.cast_mul _ _⟩

theorem abs (h : RealDenom D v) : RealDenom D |v| := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨|q|, hq.abs, Rat.cast_abs _⟩

theorem sum {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, RealDenom D (f i)) : RealDenom D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

/-- A nonzero value on a positive common grid has magnitude at least
one grid unit. The inverse-zero convention is also bounded. -/
theorem abs_inv_le (h : RealDenom D v) (hd : 0 < D) : |v⁻¹| ≤ (D : ℝ) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨i, hi⟩ := hq.exists_integer hd
  rw [hi, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, inv_div, abs_div,
    abs_of_nonneg (show (0 : ℝ) ≤ D by positivity)]
  by_cases hz : i = 0
  · simp [hz]
  have hp : (1 : ℝ) ≤ |(i : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |i| by
      have := abs_pos.mpr hz
      omega)
  exact div_le_self (Nat.cast_nonneg _) hp

/-- A fixed rational reciprocal has one denominator, regardless of
the number of later products that reuse it. Its denominator is
bounded by the original shared denominator times the magnitude. -/
theorem inverse_bounded {w m : Nat} (h : RealDenom D v) (hd : 0 < D)
    (hD : D ≤ 2 ^ w) (hm : |v| ≤ (2 ^ m : Nat)) :
    ∃ E : Nat, 0 < E ∧ E ≤ 2 ^ (w+m) ∧ RealDenom E v⁻¹ := by
  obtain ⟨q, hq, rfl⟩ := h
  refine ⟨q⁻¹.den, Rat.den_pos _, ?_, ⟨q⁻¹, dvd_rfl, Rat.cast_inv _⟩⟩
  rw [Rat.den_inv]
  split
  · exact Nat.one_le_pow _ _ (by decide)
  · have hm' : |q| ≤ (2 ^ m : Nat) := by exact_mod_cast hm
    have hn := hq.num_le hd hm'
    rw [Nat.add_comm w m, Nat.pow_add]
    exact hn.trans (Nat.mul_le_mul_left _ hD)

theorem width {w m : Nat} {q : ℚ} (h : RealDenom D (q : ℝ)) (hd : 0 < D)
    (hD : D ≤ 2 ^ w) (hm : |(q : ℝ)| ≤ (2 ^ m : Nat)) : RatWidth (w+m+1) q :=
  h.onRat.width hd (by exact_mod_cast hm) hD le_rfl

end RealDenom

def RealWidth (w : Nat) (v : ℝ) : Prop :=
  ∃ q : ℚ, RatWidth w q ∧ (q : ℝ) = v

namespace RealWidth

variable {w k : Nat} {u v : ℝ}

theorem ofRat {q : ℚ} (h : RatWidth w q) : RealWidth w (q : ℝ) := ⟨q, h, rfl⟩

theorem onRat {q : ℚ} (h : RealWidth w (q : ℝ)) : RatWidth w q := by
  obtain ⟨r, hr, he⟩ := h
  have hq : r = q := by exact_mod_cast he
  exact hq ▸ hr

theorem mono (h : RealWidth w v) (hk : w ≤ k) : RealWidth k v := by
  obtain ⟨q, hq, he⟩ := h
  exact ⟨q, hq.mono hk, he⟩

theorem natCast {n : Nat} (h : n ≤ 2 ^ w) : RealWidth (w+1) (n : ℝ) :=
  ⟨n, RatWidth.ofNat h, Rat.cast_natCast n⟩

theorem one : RealWidth 1 1 := ⟨1, RatWidth.one, by simp⟩

theorem add (hu : RealWidth w u) (hv : RealWidth k v) :
    RealWidth (2*(w+k)+2) (u+v) := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  exact ⟨a+b, ha.add hb, Rat.cast_add _ _⟩

theorem sub (hu : RealWidth w u) (hv : RealWidth k v) :
    RealWidth (2*(w+k)+2) (u-v) := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  exact ⟨a-b, ha.sub hb, Rat.cast_sub _ _⟩

theorem mul (hu : RealWidth w u) (hv : RealWidth k v) :
    RealWidth (2*(w+k)+1) (u*v) := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  exact ⟨a*b, ha.mul hb, Rat.cast_mul _ _⟩

theorem div (hu : RealWidth w u) (hv : RealWidth k v) :
    RealWidth (2*(w+k)+1) (u/v) := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  exact ⟨a/b, ha.div hb, Rat.cast_div _ _⟩

theorem abs_le (h : RealWidth w v) : |v| ≤ (2 ^ w : Nat) := by
  obtain ⟨q, hq, rfl⟩ := h
  exact_mod_cast hq.abs_le

end RealWidth
end BlockFlow.Gen
