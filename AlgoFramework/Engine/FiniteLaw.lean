import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.Push

/-! Rational expectation for independent draws from a finite probability law. -/

open scoped BigOperators

namespace Engine.Independent

/-- A probability law with rational masses, indexed by a finite type. -/
structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℚ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law

variable {Ω : Type*} [Fintype Ω]

/-- Normalize a nonnegative weight function with positive total weight. -/
def ofWeights (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x) (h : 0 < ∑ x, w x) : Law Ω where
  mass x := w x / ∑ y, w y
  nonneg x := div_nonneg (hw x) h.le
  total := by rw [← Finset.sum_div, div_self h.ne']

@[simp] theorem ofWeights_mass (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x)
    (h : 0 < ∑ x, w x) (x : Ω) : (ofWeights w hw h).mass x = w x / ∑ y, w y := rfl

variable (d : Law Ω)

/-- A list of exactly the prescribed number of draws. -/
abbrev Sample (Ω : Type*) (n : ℕ) := {xs : List Ω // xs.length = n}

/-- Prepend one draw to a fixed-length sample. -/
def cons {n : ℕ} (x : Ω) (xs : Sample Ω n) : Sample Ω (n + 1) :=
  ⟨x :: xs.val, by simp [xs.property]⟩

/-- Expectation of a function on exactly `n` independent draws. -/
def expect (d : Law Ω) : (n : ℕ) → (Sample Ω n → ℚ) → ℚ
  | 0, f => f ⟨[], rfl⟩
  | n + 1, f => ∑ x, d.mass x * expect d n (fun xs => f (cons x xs))

/-- Expectation written with an ordinary list as its argument. -/
def average (n : ℕ) (f : List Ω → ℚ) : ℚ :=
  d.expect n (fun xs => f xs.val)

@[simp] theorem average_zero (f : List Ω → ℚ) : d.average 0 f = f [] := rfl

theorem average_succ (n : ℕ) (f : List Ω → ℚ) :
    d.average (n + 1) f = ∑ x, d.mass x * d.average n (fun xs => f (x :: xs)) := rfl

variable {d}

theorem expect_mono (n : ℕ) {f g : Sample Ω n → ℚ} (h : ∀ xs, f xs ≤ g xs) :
    d.expect n f ≤ d.expect n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (ih (fun xs => h (cons x xs))) (d.nonneg x)

theorem average_mono (n : ℕ) {f g : List Ω → ℚ}
    (h : ∀ xs, xs.length = n → f xs ≤ g xs) : d.average n f ≤ d.average n g :=
  expect_mono n fun xs => h xs.val xs.property

variable (d)

@[simp] theorem expect_const (n : ℕ) (c : ℚ) : d.expect n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [expect, ih, ← Finset.sum_mul, d.total, one_mul]

@[simp] theorem average_const (n : ℕ) (c : ℚ) : d.average n (fun _ => c) = c :=
  d.expect_const n c

theorem expect_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → Sample Ω n → ℚ) :
    d.expect n (fun xs => ∑ i ∈ s, f i xs) = ∑ i ∈ s, d.expect n (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expect, ih, Finset.mul_sum]
    exact Finset.sum_comm

theorem average_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → List Ω → ℚ) :
    d.average n (fun xs => ∑ i ∈ s, f i xs) = ∑ i ∈ s, d.average n (f i) :=
  d.expect_sum n s (fun i xs => f i xs.val)

theorem average_add (T : ℕ) (f g : List Ω → ℚ) :
    d.average T (fun xs => f xs + g xs) = d.average T f + d.average T g := by
  induction T generalizing f g with
  | zero => rfl
  | succ T ih => simp only [d.average_succ, ih, mul_add, Finset.sum_add_distrib]

theorem expect_scale (n : ℕ) (c : ℚ) (f : Sample Ω n → ℚ) :
    d.expect n (fun xs => c * f xs) = c * d.expect n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expect, ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

theorem average_scale (n : ℕ) (c : ℚ) (f : List Ω → ℚ) :
    d.average n (fun xs => c * f xs) = c * d.average n f :=
  d.expect_scale n c (fun xs => f xs.val)

/-- The expectation of a product of position-specific factors is the product of
their single-draw expectations. -/
theorem average_zip_prod (fs : List (Ω → ℚ)) :
    d.average fs.length (fun xs => (List.zipWith (fun f x => f x) fs xs).prod) =
      (fs.map fun f => ∑ x, d.mass x * f x).prod := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.length_cons, average_succ, List.zipWith_cons_cons, List.prod_cons,
      average_scale, ih, List.map_cons]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring

/-- A product of the same per-draw factor has the corresponding power as its expectation. -/
theorem average_prod (n : ℕ) (f : Ω → ℚ) :
    d.average n (fun xs => (xs.map f).prod) = (∑ x, d.mass x * f x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [average_succ, List.map_cons, List.prod_cons, average_scale, ih, pow_succ']
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring

/-- If the total expected charge is less than one and every bad sample has charge at
least one, a good sample exists. -/
theorem exists_of_charge_lt_one {n : ℕ} {good : Sample Ω n → Prop}
    {charge : Sample Ω n → ℚ} (hbad : ∀ xs, ¬good xs → 1 ≤ charge xs)
    (hmean : d.expect n charge < 1) : ∃ xs, good xs := by
  by_contra h
  push Not at h
  have hle := expect_mono (d := d) n (f := fun _ => 1) (fun xs => hbad xs (h xs))
  rw [d.expect_const] at hle
  exact (not_le_of_gt hmean) hle

/-- A finite union bound in charge form. Every failed condition must incur a
charge of at least one, and all charges are nonnegative. -/
theorem exists_forall_of_sum_lt_one {ι : Type*} (s : Finset ι) {n : ℕ}
    {good : ι → Sample Ω n → Prop} {charge : ι → Sample Ω n → ℚ}
    (hnonneg : ∀ i ∈ s, ∀ xs, 0 ≤ charge i xs)
    (hbad : ∀ i ∈ s, ∀ xs, ¬good i xs → 1 ≤ charge i xs)
    (hmean : ∑ i ∈ s, d.expect n (charge i) < 1) :
    ∃ xs, ∀ i ∈ s, good i xs := by
  refine d.exists_of_charge_lt_one (charge := fun xs => ∑ i ∈ s, charge i xs) ?_ ?_
  · intro xs h
    push Not at h
    obtain ⟨i, hi, hfail⟩ := h
    exact (hbad i hi xs hfail).trans
      (Finset.single_le_sum (f := fun j => charge j xs) (fun j hj => hnonneg j hj xs) hi)
  · rwa [d.expect_sum]

theorem exists_list_forall_of_sum_lt_one {ι : Type*} (s : Finset ι) {n : ℕ}
    {good : ι → List Ω → Prop} {charge : ι → List Ω → ℚ}
    (hnonneg : ∀ i ∈ s, ∀ xs, xs.length = n → 0 ≤ charge i xs)
    (hbad : ∀ i ∈ s, ∀ xs, xs.length = n → ¬good i xs → 1 ≤ charge i xs)
    (hmean : ∑ i ∈ s, d.average n (charge i) < 1) :
    ∃ xs, xs.length = n ∧ ∀ i ∈ s, good i xs := by
  obtain ⟨xs, hxs⟩ := d.exists_forall_of_sum_lt_one s
    (good := fun i xs => good i xs.val) (charge := fun i xs => charge i xs.val)
    (fun i hi xs => hnonneg i hi xs.val xs.property)
    (fun i hi xs => hbad i hi xs.val xs.property) hmean
  exact ⟨xs.val, xs.property, hxs⟩

end Law
end Engine.Independent
