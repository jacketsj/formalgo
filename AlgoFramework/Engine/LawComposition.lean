import Engine.Chance
import Mathlib.Algebra.BigOperators.Field

/-! Composition of finite laws and one-draw means. -/

namespace Engine.Independent.Law

open scoped BigOperators

variable {Ω Θ : Type*} [Fintype Ω] [Fintype Θ]

/-- A deterministic draw with value `a`. -/
noncomputable def point (a : Ω) : Law Ω := by
  classical
  exact {
    mass := fun x => if x = a then 1 else 0
    nonneg := fun x => by split <;> norm_num
    total := by simp
  }

@[simp] theorem point_mass_self (a : Ω) : (point a).mass a = 1 := by
  classical
  simp [point]

@[simp] theorem point_mass_of_ne {a x : Ω} (h : x ≠ a) : (point a).mass x = 0 := by
  classical
  simp [point, h]

/-- Draw from `d`, then draw from the law selected by the first outcome. -/
def bind (d : Law Ω) (k : Ω → Law Θ) : Law Θ where
  mass y := ∑ x, d.mass x * (k x).mass y
  nonneg y := Finset.sum_nonneg (fun x _ => mul_nonneg (d.nonneg x) ((k x).nonneg y))
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Law.total, mul_one]

theorem bind_mass (d : Law Ω) (k : Ω → Law Θ) (y : Θ) :
    (d.bind k).mass y = ∑ x, d.mass x * (k x).mass y := rfl

/-- The law of a deterministic observation of a draw. -/
noncomputable def map (d : Law Ω) (g : Ω → Θ) : Law Θ :=
  d.bind (fun x => point (g x))

/-- Choose the first law with probability `p` and the second otherwise. -/
def mix (d e : Law Ω) (p : ℚ) (hp : p ∈ Set.Icc 0 1) : Law Ω where
  mass x := p * d.mass x + (1 - p) * e.mass x
  nonneg x := add_nonneg (mul_nonneg hp.1 (d.nonneg x))
    (mul_nonneg (sub_nonneg.mpr hp.2) (e.nonneg x))
  total := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, d.total, e.total, mul_one]
    ring

@[simp] theorem mix_mass (d e : Law Ω) (p : ℚ) (hp : p ∈ Set.Icc 0 1) (x : Ω) :
    (d.mix e p hp).mass x = p * d.mass x + (1 - p) * e.mass x := rfl

/-- The expected value of a single draw, with scores in a characteristic-zero field. -/
def mean {R : Type*} [Field R] [CharZero R] (d : Law Ω) (f : Ω → R) : R :=
  ∑ x, (d.mass x : R) * f x

section Field

variable {R : Type*} [Field R] [CharZero R]

@[simp] theorem mean_point (a : Ω) (f : Ω → R) : (point a).mean f = f a := by
  classical
  simp [mean, point, apply_ite]

theorem mean_bind (d : Law Ω) (k : Ω → Law Θ) (f : Θ → R) :
    (d.bind k).mean f = d.mean (fun x => (k x).mean f) := by
  simp only [mean, bind, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem mean_map (d : Law Ω) (g : Ω → Θ) (f : Θ → R) :
    (d.map g).mean f = d.mean (fun x => f (g x)) := by
  simp [map, mean_bind]

/-- The mean on two independent coordinates can be evaluated in succession. -/
theorem mean_product (d : Law Ω) (e : Law Θ) (f : Ω × Θ → R) :
    (d.product e).mean f = d.mean (fun x => e.mean (fun y => f (x, y))) := by
  simp only [mean, Fintype.sum_prod_type, product_mass, Rat.cast_mul,
    Finset.mul_sum, mul_assoc]

theorem mean_mix (d e : Law Ω) (p : ℚ) (hp : p ∈ Set.Icc 0 1) (f : Ω → R) :
    (d.mix e p hp).mean f = (p : R) * d.mean f + (1 - (p : R)) * e.mean f := by
  simp only [mean, mix, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

@[simp] theorem mean_const (d : Law Ω) (c : R) : d.mean (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, ← Rat.cast_sum, d.total, Rat.cast_one, one_mul]

theorem mean_add (d : Law Ω) (f g : Ω → R) :
    d.mean (fun x => f x + g x) = d.mean f + d.mean g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_mul_left (d : Law Ω) (a : R) (f : Ω → R) :
    d.mean (fun x => a * f x) = a * d.mean f := by
  simp only [mean, Finset.mul_sum, mul_left_comm a]

theorem mean_sum {ι : Type*} (d : Law Ω) (s : Finset ι) (f : ι → Ω → R) :
    d.mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, d.mean (f i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

end Field

theorem mean_mono {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (d : Law Ω) {f g : Ω → R} (h : ∀ x, f x ≤ g x) :
    d.mean f ≤ d.mean g := by
  exact Finset.sum_le_sum (fun x _ =>
    mul_le_mul_of_nonneg_left (h x) (Rat.cast_nonneg.mpr (d.nonneg x)))

theorem event_map (d : Law Ω) (g : Ω → Θ) (P : Θ → Prop) :
    (d.map g).event P = d.event (fun x => P (g x)) := by
  simpa only [mean, Rat.cast_id, event] using
    (d.mean_map g (fun y => indicator (P y)))

theorem event_bind (d : Law Ω) (k : Ω → Law Θ) (P : Θ → Prop) :
    (d.bind k).event P = d.mean (fun x => (k x).event P) := by
  simpa only [mean, Rat.cast_id, event] using
    (d.mean_bind k (fun y => indicator (P y)))

@[simp] theorem map_mass (d : Law Ω) (g : Ω → Θ) (y : Θ) :
    (d.map g).mass y = d.event (fun x => g x = y) := by
  rw [← event_point, event_map]

end Engine.Independent.Law
