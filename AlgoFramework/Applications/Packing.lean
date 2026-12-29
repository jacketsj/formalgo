import Bench.Cached
import Mathlib.Data.Rat.Floor

namespace Applications.Packing

open Weights
open scoped BigOperators

variable {m n : ℕ}

abbrev Matrix (m n : ℕ) := Fin (m+1) → Fin (n+1) → ℚ

def columnTotal (A : Matrix m n) (j : Fin (n+1)) : ℚ := ∑ i, A i j

def minColumn (A : Matrix m n) : Fin (n+1) :=
  bestColumn (columnTotal A) 0 (List.finRange (n+1))

def widthLower (A : Matrix m n) : ℚ := columnTotal A (minColumn A)

theorem widthLower_le (A : Matrix m n) (j : Fin (n+1)) :
    widthLower A ≤ columnTotal A j :=
  (bestColumn_spec (columnTotal A) 0 (List.finRange (n+1))).2 j (by simp)

def rate (ε : ℚ) := ε / 2

def roundTarget (A : Matrix m n) (ε : ℚ) : ℚ :=
  let η := rate ε
  let c := η / (1 + η)
  ((m+1 : ℕ) : ℚ)^2 / (η * c * widthLower A)

def rounds (A : Matrix m n) (ε : ℚ) : ℕ := ⌈roundTarget A ε⌉₊ + 1

def solve (A : Matrix m n) (ε : ℚ) : Vector ℚ (n+1) :=
  Cached.packingVector A (rate ε) (rounds A ε)

def Feasible (A : Matrix m n) (x : Fin (n+1) → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, x j * (A i j : ℝ) ≤ 1

theorem rounds_bound (A : Matrix m n) {ε : ℚ} (he : 0 < ε) (ha : 0 < widthLower A) :
    (rounds A ε : ℚ) < roundTarget A ε + 2 := by
  have ht : 0 ≤ roundTarget A ε := by
    unfold roundTarget rate
    positivity
  have hc := Nat.ceil_lt_add_one ht
  simp only [rounds, Nat.cast_add, Nat.cast_one]
  linarith

/-- The round budget is quadratic in inverse accuracy for `0 < ε ≤ 1`. -/
theorem rounds_accuracy (A : Matrix m n) {ε : ℚ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (ha : 0 < widthLower A) :
    (rounds A ε : ℚ) <
      6 * ((m+1 : ℕ) : ℚ)^2 / (ε^2 * widthLower A) + 2 := by
  have hden : 0 < ε^2 * widthLower A := by positivity
  have hform : roundTarget A ε =
      ((m+1 : ℕ) : ℚ)^2 * (4 + 2 * ε) / (ε^2 * widthLower A) := by
    unfold roundTarget rate
    field_simp; ring
  apply (rounds_bound A he ha).trans_le
  rw [hform]
  apply add_le_add _ le_rfl
  apply div_le_div_of_nonneg_right _ hden.le
  nlinarith [mul_nonneg (show 0 ≤ ((m+1 : ℕ) : ℚ)^2 by positivity)
    (show 0 ≤ 1 - ε by linarith)]

private theorem mass_cap (A : Matrix m n) (x : Fin (n+1) → ℝ) (hx : Feasible A x) :
    (widthLower A : ℝ) * (∑ j, x j) ≤ ((m+1 : ℕ) : ℝ) := by
  calc
    _ = ∑ j, x j * (widthLower A : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ ≤ ∑ j, x j * (∑ i, (A i j : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hx.1 j)
      have h : (widthLower A : ℝ) ≤ (columnTotal A j : ℝ) := by
        exact_mod_cast widthLower_le A j
      simpa [columnTotal] using h
    _ = ∑ i, ∑ j, x j * (A i j : ℝ) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ _ : Fin (m+1), (1 : ℝ) := Finset.sum_le_sum fun i _ => hx.2 i
    _ = _ := by simp

private theorem solve_feasible (A : Matrix m n) {ε : ℚ} (he : 0 < ε)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) :
    Feasible A (fun j => (solve A ε)[j]) := by
  let p : Fin (n+1) → ℝ := fun j => if j = 0 then 1 else 0
  have hp : ∀ j, 0 ≤ p j := by intro j; simp [p, apply_ite]
  have hp₁ : ∑ j, p j = 1 := by simp [p]
  have hl : ∀ i, ∑ j, p j * (A i j : ℝ) ≤ 1 := by
    intro i
    have h : (A i 0 : ℝ) ≤ 1 := by exact_mod_cast (hA i 0).2
    simpa [p, ite_mul] using h
  obtain ⟨nonneg, feasible, _⟩ := rationalPacking_spec A (rate ε) 1 p (rounds A ε)
    (by unfold rate; positivity) zero_le_one hA hp hp₁ hl
  constructor
  · intro j
    change 0 ≤ ((solve A ε)[j] : ℝ)
    rw [solve, Cached.packingVector_spec]
    exact_mod_cast nonneg j
  · intro i
    simp only [solve, Cached.packingVector_spec, ← Rat.cast_mul, ← Rat.cast_sum]
    exact_mod_cast feasible i

/-- Every bounded instance with entries in `[0,1]` has a positive minimum
column sum. The computed feasible point has at least (1/(1+ε)) of the mass
of any real feasible comparator. -/
theorem solve_spec (A : Matrix m n) {ε : ℚ} (he : 0 < ε) (ha : 0 < widthLower A)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) :
    Feasible A (fun j => (solve A ε)[j]) ∧
      ∀ x, Feasible A x → (∑ j, x j) / (1 + (ε : ℝ)) ≤ ∑ j : Fin (n+1), (↑((solve A ε)[j] : ℚ) : ℝ) := by
  have feasible := solve_feasible A he hA
  refine ⟨feasible, ?_⟩
  intro x hx
  let M := ∑ j, x j
  have hM₀ : 0 ≤ M := Finset.sum_nonneg fun j _ => hx.1 j
  by_cases hM : M = 0
  · change M / _ ≤ _
    rw [hM, zero_div]
    exact Finset.sum_nonneg fun j _ => feasible.1 j
  have hpM : 0 < M := lt_of_le_of_ne hM₀ (Ne.symm hM)
  let p : Fin (n+1) → ℝ := fun j => x j / M
  have hp : ∀ j, 0 ≤ p j := fun j => div_nonneg (hx.1 j) hpM.le
  have hp₁ : ∑ j, p j = 1 := by
    simp only [p, ← Finset.sum_div]
    exact div_self hM
  have hl : ∀ i, ∑ j, p j * (A i j : ℝ) ≤ 1 / M := by
    intro i
    simp only [p, div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hx.2 i) hpM.le
  let η : ℝ := (rate ε : ℚ)
  let c := η / (1 + η)
  let α : ℝ := (widthLower A : ℚ)
  let R : ℝ := ((m+1 : ℕ) : ℝ)
  let T := rounds A ε
  have heR : 0 < (ε : ℝ) := by exact_mod_cast he
  have hηeq : η = (ε : ℝ) / 2 := by simp [η, rate]
  have hη : 0 < η := by rw [hηeq]; positivity
  have hc : 0 < c := div_pos hη (by positivity)
  have hα : 0 < α := by dsimp [α]; exact_mod_cast ha
  have hR : 0 < R := by dsimp [R]; positivity
  have hT : 0 < (T : ℝ) := by dsimp [T, rounds]; positivity
  have acc : R^2 ≤ (T : ℝ) * (η * c * α) := by
    apply (div_le_iff₀ (by positivity : 0 < η * c * α)).mp
    have hq : roundTarget A ε ≤ (T : ℚ) :=
      (Nat.le_ceil _).trans (by simp [T, rounds])
    have hr : (roundTarget A ε : ℝ) ≤ (T : ℝ) := by exact_mod_cast hq
    simpa [roundTarget, R, η, c, α] using hr
  have cap : α * M ≤ R := mass_cap A x hx
  have main : R * M ≤ (T : ℝ) * (η * c) := by
    apply le_of_mul_le_mul_left _ hR
    calc
      R * (R * M) = R^2 * M := by ring
      _ ≤ ((T : ℝ) * (η * c * α)) * M := mul_le_mul_of_nonneg_right acc hpM.le
      _ = ((T : ℝ) * (η * c)) * (α * M) := by ring
      _ ≤ ((T : ℝ) * (η * c)) * R := mul_le_mul_of_nonneg_left cap (by positivity)
      _ = R * ((T : ℝ) * (η * c)) := mul_comm _ _
  have logBound : Real.log R + 1 ≤ R := by linarith [Real.log_le_sub_one_of_pos hR]
  have slack : ((Real.log R + 1) / c) * M ≤ η * (T : ℝ) := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hc).mpr
    calc
      (Real.log R + 1) * M ≤ R * M := mul_le_mul_of_nonneg_right logBound hpM.le
      _ ≤ (T : ℝ) * (η * c) := main
      _ = η * (T : ℝ) * c := by ring
  let B := (1 + η) * (1 / M) * (T : ℝ) + (Real.log R + 1) / c
  have hR₁ : 1 ≤ R := by dsimp [R]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR₁
  have hB : 0 < B := by dsimp [B]; positivity
  have hb : B * M ≤ (1 + (ε : ℝ)) * T := by
    have identity : (1 + η) * (1 / M) * (T : ℝ) * M = (1 + η) * (T : ℝ) := by
      field_simp
    dsimp only [B]
    rw [add_mul, identity]
    linarith [show (ε : ℝ) * T = 2 * (η * T) by rw [hηeq]; ring]
  have denom : M / (1 + (ε : ℝ)) ≤ (T : ℝ) / B :=
    (div_le_div_iff₀ (by positivity) hB).mpr (by simpa only [mul_comm] using hb)
  have mass := (rationalPacking_spec A (rate ε) (1 / M) p T
    (by unfold rate; positivity) (by positivity) hA hp hp₁ hl).2.2
  apply denom.trans
  simpa only [solve, Cached.packingVector_spec, Rat.cast_sum] using
    (show (T : ℝ) / B ≤ (∑ j, rationalPacking A (rate ε) T j : ℚ) from mass)

inductive Result (n : ℕ)
  | unbounded (column : Fin (n+1))
  | packing (point : Vector ℚ (n+1))

/-- A zero column certifies unboundedness. Otherwise run the approximation. -/
def optimize (A : Matrix m n) (ε : ℚ) : Result n :=
  if widthLower A = 0 then .unbounded (minColumn A) else .packing (solve A ε)

theorem optimize_spec (A : Matrix m n) {ε : ℚ} (he : 0 < ε)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) :
    match optimize A ε with
    | .unbounded j =>
      (∀ i, A i j = 0) ∧ ∀ z : ℝ, 0 ≤ z → ∃ x, Feasible A x ∧ (∑ k, x k) = z
    | .packing point =>
      Feasible A (fun j => (point[j] : ℝ)) ∧
      ∀ x, Feasible A x → (∑ j, x j) / (1 + (ε : ℝ)) ≤
        ∑ j : Fin (n+1), (↑(point[j] : ℚ) : ℝ) := by
  by_cases hz : widthLower A = 0
  · rw [optimize, if_pos hz]
    have zero (i : Fin (m+1)) : A i (minColumn A) = 0 := by
      have le : A i (minColumn A) ≤ widthLower A :=
        Finset.single_le_sum (fun k _ => (hA k (minColumn A)).1) (Finset.mem_univ i)
      rw [hz] at le
      exact le_antisymm le (hA _ _).1
    refine ⟨zero, ?_⟩
    intro z hz
    let x : Fin (n+1) → ℝ := fun j => if j = minColumn A then z else 0
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · intro j
      simp [x, apply_ite, hz]
    · intro i
      simp [x, ite_mul, zero]
    · simp [x]
  · rw [optimize, if_neg hz]
    have nonneg : 0 ≤ widthLower A := Finset.sum_nonneg fun i _ => (hA i _).1
    exact solve_spec A he (lt_of_le_of_ne nonneg (Ne.symm hz)) hA

private def identity : Matrix 1 1 := fun i j => if i = j then 1 else 0

#guard match optimize identity 1 with
  | .unbounded _ => false
  | .packing point => point.toList == [12 / 13, 1]

#guard match optimize (m := 1) (n := 1) (fun i j => if j = 0 then 0 else i.val) 1 with
  | .unbounded j => j == 0
  | .packing _ => false

end Applications.Packing
