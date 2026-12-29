import Engine.UniformInterval
import Mathlib.Algebra.Order.Floor.Ring

/-! Agreement of tests performed on a common uniform integer draw. -/
namespace Engine.Independent.Law

open scoped BigOperators

variable {D : Nat} [NeZero D]

private theorem threshold_disagree_of_le (k l : Nat) (hk : k ≤ D) (hl : l ≤ D)
    (hkl : k ≤ l) :
    (uniform (Fin D)).event (fun i => ¬(i.val < k ↔ i.val < l)) =
      (l : ℚ) / D - (k : ℚ) / D := by
  rw [← uniform_interval l hl, ← uniform_interval k hk]
  simp only [event, ← Finset.sum_sub_distrib, ← mul_sub]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  by_cases h₁ : i.val < k
  · have h₂ : i.val < l := lt_of_lt_of_le h₁ hkl
    simp [h₁, h₂]
  · by_cases h₂ : i.val < l <;> simp [h₁, h₂]

/-- Two thresholds on the same draw disagree on the interval between them. -/
theorem threshold_disagree (k l : Nat) (hk : k ≤ D) (hl : l ≤ D) :
    (uniform (Fin D)).event (fun i => ¬(i.val < k ↔ i.val < l)) =
      |(k : ℚ) / D - (l : ℚ) / D| := by
  rcases le_total k l with h | h
  · rw [threshold_disagree_of_le k l hk hl h, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))
  · have heq : (fun i : Fin D => ¬(i.val < k ↔ i.val < l)) =
        (fun i : Fin D => ¬(i.val < l ↔ i.val < k)) := by
      funext i
      rw [iff_comm]
    rw [heq, threshold_disagree_of_le l k hl hk h, abs_of_nonneg]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))

/-- Round a rational probability down to the grid of denominator D. -/
def tick (D : Nat) (p : ℚ) : Nat := ⌊(D : ℚ) * p⌋₊

theorem tick_le (D : Nat) (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    tick D p ≤ D := by
  have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg D) hp)
  have h' : (D : ℚ) * p ≤ D := by
    simpa using mul_le_mul_of_nonneg_left hp' (show (0 : ℚ) ≤ D by positivity)
  exact_mod_cast h.trans h'

/-- The rounded probability differs from its original by at most one grid step. -/
theorem tick_close (p : ℚ) (hp : 0 ≤ p) (_hp' : p ≤ 1) :
    |(tick D p : ℚ) / D - p| ≤ 1 / (D : ℚ) := by
  have hd : (0 : ℚ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hfloor : (tick D p : ℚ) ≤ (D : ℚ) * p :=
    Nat.floor_le (mul_nonneg hd.le hp)
  have hstep : (D : ℚ) * p < (tick D p : ℚ) + 1 :=
    Nat.lt_floor_add_one _
  have hle : (tick D p : ℚ) / D ≤ p := by
    apply (div_le_iff₀ hd).mpr
    simpa [mul_comm] using hfloor
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  have hstep' : p < ((tick D p : ℚ) + 1) / D := by
    apply (lt_div_iff₀ hd).mpr
    simpa [mul_comm] using hstep
  rw [add_div] at hstep'
  linarith

/-- Approximation error and grid rounding add in a disagreement bound. -/
theorem threshold_approx (k : Nat) (hk : k ≤ D) (q ρ : ℚ)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hρ : |(k : ℚ) / D - q| ≤ ρ) :
    (uniform (Fin D)).event (fun i => ¬(i.val < k ↔ i.val < tick D q)) ≤
      ρ + 1 / (D : ℚ) := by
  rw [threshold_disagree k (tick D q) hk (tick_le D q hq hq')]
  calc
    _ ≤ |(k : ℚ) / D - q| + |q - (tick D q : ℚ) / D| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add hρ (by rw [abs_sub_comm]; exact tick_close q hq hq')

/-- A finite family of tests on one draw obeys the union bound. -/
theorem shared_threshold_approx {ι : Type*} [Fintype ι]
    (k : ι → Nat) (q ρ : ι → ℚ) (hk : ∀ j, k j ≤ D)
    (hq : ∀ j, 0 ≤ q j) (hq' : ∀ j, q j ≤ 1)
    (hρ : ∀ j, |(k j : ℚ) / D - q j| ≤ ρ j) :
    (uniform (Fin D)).event (fun i => ∃ j, ¬(i.val < k j ↔ i.val < tick D (q j))) ≤
      ∑ j, (ρ j + 1 / (D : ℚ)) := by
  classical
  let P (j : ι) (i : Fin D) : Prop := ¬(i.val < k j ↔ i.val < tick D (q j))
  have h : ∀ i : Fin D, indicator (∃ j, P j i) ≤ ∑ j, indicator (P j i) := by
    intro i
    have hnonneg (j : ι) : 0 ≤ indicator (P j i) := by
      by_cases hp : P j i <;> simp [hp]
    by_cases hit : ∃ j, P j i
    · rw [indicator_true hit]
      obtain ⟨j, hj⟩ := hit
      simpa [hj] using Finset.single_le_sum (f := fun j => indicator (P j i))
        (fun j _ => hnonneg j) (Finset.mem_univ j)
    · rw [indicator_false hit]
      exact Finset.sum_nonneg (fun j _ => hnonneg j)
  change (uniform (Fin D)).event (fun i => ∃ j, P j i) ≤ _
  calc
    _ ≤ ∑ i, (uniform (Fin D)).mass i * ∑ j, indicator (P j i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) ((uniform (Fin D)).nonneg i)
    _ = ∑ j, (uniform (Fin D)).event (P j) := by
      simp only [event, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum (fun j _ => threshold_approx (k j) (hk j) (q j) (ρ j)
      (hq j) (hq' j) (hρ j))

/-- Dividing a fine-grid draw by H aligns a coarse-grid threshold with
its integer lift to the fine grid. -/
theorem threshold_approx_two_grids {H : Nat} [NeZero H]
    (k : Nat) (hk : k ≤ H * D) (q ρ : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hρ : |(k : ℚ) / (H * D : Nat) - q| ≤ ρ) :
    (uniform (Fin (H * D))).event (fun i => ¬(i.val < k ↔ i.val / H < tick D q)) ≤
      ρ + 1 / (D : ℚ) := by
  have hH : 0 < H := Nat.pos_of_ne_zero (NeZero.ne H)
  have hle : H * tick D q ≤ H * D := Nat.mul_le_mul_left H (tick_le D q hq hq')
  have heq : (fun i : Fin (H * D) => ¬(i.val < k ↔ i.val / H < tick D q)) =
      (fun i : Fin (H * D) => ¬(i.val < k ↔ i.val < H * tick D q)) := by
    funext i
    rw [Nat.div_lt_iff_lt_mul hH, Nat.mul_comm (tick D q) H]
  rw [heq, threshold_disagree k (H * tick D q) hk hle]
  have hratio : ((H * tick D q : Nat) : ℚ) / (H * D : Nat) =
      (tick D q : ℚ) / D := by
    push_cast
    field_simp
  rw [hratio]
  calc
    _ ≤ |(k : ℚ) / (H * D : Nat) - q| + |q - (tick D q : ℚ) / D| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add hρ (by rw [abs_sub_comm]; exact tick_close q hq hq')

end Engine.Independent.Law
