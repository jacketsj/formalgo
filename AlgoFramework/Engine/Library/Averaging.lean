import Engine.BasicAnalysis

/-! A finite family of affine inequalities on a unit cube. Each side is
represented separately so no rounding or subtraction is hidden in the
statement. The iteration is independent of a representation of the two
finite index sets. -/

namespace Engine.Library

open FinitePairing

structure AffineTable (I J : Type) where
  base : I → Nat
  coeff : I → J → Nat

namespace AffineTable
variable {I J R : Type} [Fintype I] [Fintype J]

/-- Evaluate at a common denominator without division. -/
def atScale (p : AffineTable I J) (d : Nat) (x : J → Nat) (i : I) :=
  d * p.base i + mulVec p.coeff x i

/-- Evaluate the same table in the comparison domain. -/
def value [Semiring R] (p : AffineTable I J) (x : J → R) (i : I) :=
  (p.base i : R) + mulVec (liftMatrix R p.coeff) x i

/-- The weighted coefficient of a column. -/
def price (p : AffineTable I J) (w : I → Nat) (j : J) : Nat :=
  pair w (fun i => p.coeff i j)

omit [Fintype I] in
theorem cast_at_one [Semiring R] (p : AffineTable I J) (x : J → Nat) (i : I) :
    (p.atScale 1 x i : R) = p.value (fun j => (x j : R)) i := by
  simp only [atScale, one_mul, Nat.cast_add, cast_mulVec, value]
  rfl

theorem dual [CommSemiring R] (p : AffineTable I J) (w : I → Nat) (x : J → R) :
    pair (fun i => (w i : R)) (p.value x) =
      (pair w p.base : R) + pair x (fun j => (p.price w j : R)) := by
  unfold value
  have h := adjoint (liftMatrix R p.coeff) x (fun i => (w i : R))
  simp only [pair, mul_add, Finset.sum_add_distrib] at h ⊢
  rw [h]
  simp only [mulVec, transpose, liftMatrix, price, pair, Nat.cast_sum, Nat.cast_mul,
    mul_comm]

omit [Fintype I] in
theorem across (p : AffineTable I J) (xs : Nat → J → Nat) (t : Nat) (i : I) :
    ∑ k ∈ Finset.range t, p.atScale 1 (xs k) i =
      p.atScale t (fun j => ∑ k ∈ Finset.range t, xs k j) i := by
  simp only [atScale, one_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    Finset.card_range, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]

end AffineTable

namespace Averaging
variable {I J : Type} [Fintype I] [Fintype J] (p q : AffineTable I J)

def best (w : I → Nat) (j : J) := if p.price w j ≤ q.price w j then 1 else 0

omit [Fintype J] in
theorem best_le_one (w : I → Nat) (j : J) : best p q w j ≤ 1 := by
  unfold best
  split <;> decide

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Independent minimization in each coordinate competes with every
fractional point in the box. -/
theorem compare (w : I → Nat) (x : J → R) (lo : ∀ j, 0 ≤ x j) (hi : ∀ j, x j ≤ 1) :
    pair (fun j => (best p q w j : R)) (fun j => (p.price w j : R)) +
    pair x (fun j => (q.price w j : R)) ≤
    pair (fun j => (best p q w j : R)) (fun j => (q.price w j : R)) +
    pair x (fun j => (p.price w j : R)) := by
  simp only [pair, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  unfold best
  split
  · rename_i h
    have a := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h : (p.price w j : R) ≤ _)
      (sub_nonneg.mpr (hi j))
    simp only [Nat.cast_one, one_mul]
    linarith
  · rename_i h
    simp only [Nat.cast_zero, zero_mul, zero_add]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge h)) (lo j)

/-- If the simultaneous inequalities have a witness, every choice of
nonnegative row prices admits a response with no weighted deficit. -/
theorem respond (w : I → Nat) (x : J → R) (lo : ∀ j, 0 ≤ x j) (hi : ∀ j, x j ≤ 1)
    (fits : ∀ i, p.value x i ≤ q.value x i) :
    pair w (p.atScale 1 (best p q w)) ≤ pair w (q.atScale 1 (best p q w)) := by
  apply (Nat.cast_le (α := R)).mp
  have h := pair_mono (fun i => (w i : R)) (p.value x) (q.value x)
    (fun i => Nat.cast_nonneg _) fits
  rw [p.dual, q.dual] at h
  have cast (a : AffineTable I J) : (pair w (a.atScale 1 (best p q w)) : R) =
      pair (fun i => (w i : R)) (a.value (fun j => (best p q w j : R))) := by
    rw [cast_pair]
    simp only [AffineTable.cast_at_one]
  rw [cast p, cast q, p.dual, q.dual]
  linarith only [h, compare p q w x lo hi]

abbrev State (I J : Type) := (I → Nat) × (J → Nat)

def step (s : State I J) : State I J :=
  let y := best p q s.1
  (fun i => s.1 i + p.atScale 1 y i - q.atScale 1 y i,
   fun j => s.2 j + y j)

def path := History.atStep (step p q) ((fun _ => 0), fun _ => 0)

def counts (T : Nat) := (path p q T).2

def choice (t : Nat) := best p q (path p q t).1

theorem counts_eq (t : Nat) (j : J) :
    counts p q t j = ∑ k ∈ Finset.range t, choice p q k j := by
  have h : History.Running (· + ·) (fun t => counts p q t j)
      (fun k => choice p q k j) := by
    constructor
    intro k
    unfold counts choice path
    rw [History.atStep_succ]
    rfl
  simpa [counts, path] using h.sum_eq t

theorem counts_le (t : Nat) (j : J) : counts p q t j ≤ t := by
  rw [counts_eq]
  simpa using Finset.sum_le_sum (s := Finset.range t)
    (f := fun k => choice p q k j) (g := fun _ => 1)
    (fun k _ => best_le_one p q (path p q k).1 j)

/-- Each side is bounded on the box by its value at the all-ones vertex. -/
def Small (a : AffineTable I J) (B : Nat) :=
  ∀ i, a.base i + total (a.coeff i) ≤ B

private theorem range_bound (a : AffineTable I J) {B : Nat}
    (h : Small a B) (k : Nat) (i : I) : a.atScale 1 (choice p q k) i ≤ B := by
  have step := pair_le (a.coeff i) (choice p q k) 1 (fun _ => Nat.zero_le _)
    (best_le_one p q (path p q k).1)
  rw [Nat.mul_one] at step
  unfold AffineTable.atScale
  rw [one_mul]
  exact (Nat.add_le_add_left step _).trans (h i)

/-- The output is always a vector with entries in [0,T]. If both sides
are bounded by B and an exact fractional solution exists, every inequality
has additive error at most one in the average of the T responses. -/
theorem accuracy (x : J → R) (lo : ∀ j, 0 ≤ x j) (hi : ∀ j, x j ≤ 1)
    (fits : ∀ i, p.value x i ≤ q.value x i)
    {B T : Nat} (hp : Small p B) (hq : Small q B) (rate : Fintype.card I * B ^ 2 ≤ T)
    (i : I) : p.atScale T (counts p q T) i ≤ q.atScale T (counts p q T) i + T := by
  let w := fun t => (path p q t).1
  let lhs := fun t => p.atScale 1 (choice p q t)
  let rhs := fun t => q.atScale 1 (choice p q t)
  have run : ∀ t < T, ∀ j, w (t+1) j = w t j + lhs t j - rhs t j := by
    intro t _ j
    unfold w path
    rw [History.atStep_succ]
    rfl
  have h := Quadratic.cumulative_rate (w := w) (inc := lhs) (fee := rhs)
    (fun _ => rfl) run (fun t _ => respond p q (w t) x lo hi fits)
    (fun t _ => range_bound p q p hp t) (fun t _ => range_bound p q q hq t) rate i
  have hc : counts p q T = fun j => ∑ k ∈ Finset.range T, choice p q k j :=
    funext (counts_eq p q T)
  rw [hc, ← p.across, ← q.across]
  exact h

end Averaging
end Engine.Library
