import Engine.Incidence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators

/-! Weighted accounting for finite directed edges, with sharp bounds
from independent intervals on their quantities. -/
namespace Engine.Incidence

variable {V E R : Type*} [CommRing R] (g : Incidence V E)

/-- The signed difference of a vertex potential across an edge. -/
def price (p : V → R) (e : E) : R := p (g.src e) - p (g.dst e)

section Pairing
variable [DecidableEq V] [Fintype V]

theorem pair_transfer (p : V → R) (s t : V) (q : R) :
    ∑ i, p i * transfer s t q i = (p s - p t) * q := by
  simp [transfer, mul_sub, mul_ite, Finset.sum_sub_distrib, sub_mul]

variable [Fintype E]

/-- A potential applied to vertex net quantities pairs with edge prices. -/
theorem pairing (x : E → R) (p : V → R) :
    ∑ i, p i * g.net x i = ∑ e, g.price p e * x e := by
  simp only [net, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [pair_transfer, price]

omit [Fintype V] in
theorem pairing_of_net [Finite V] (x : E → R) (p : V → R) (s t : V) (q : R)
    (h : g.net x = transfer s t q) :
    ∑ e, g.price p e * x e = (p s - p t) * q := by
  letI := Fintype.ofFinite V
  rw [← g.pairing, h, pair_transfer]

end Pairing

section Ordered
variable [Fintype E] [LinearOrder R] [IsStrictOrderedRing R]

/-- Upper bound for a weighted sum over independent closed intervals. -/
def bound (p : V → R) (lo hi : E → R) : R :=
  ∑ e, g.price p e * (if 0 ≤ g.price p e then hi e else lo e)

omit [Fintype E] in
private theorem price_mul_le (p : V → R) (x lo hi : E → R)
    (hl : ∀ e, lo e ≤ x e) (hu : ∀ e, x e ≤ hi e) (e : E) :
    g.price p e * x e ≤ g.price p e * (if 0 ≤ g.price p e then hi e else lo e) := by
  split
  · exact mul_le_mul_of_nonneg_left (hu e) ‹_›
  · exact mul_le_mul_of_nonpos_left (hl e) (le_of_not_ge ‹_›)

theorem sum_price_le_bound (p : V → R) (x lo hi : E → R)
    (hl : ∀ e, lo e ≤ x e) (hu : ∀ e, x e ≤ hi e) :
    ∑ e, g.price p e * x e ≤ g.bound p lo hi :=
  Finset.sum_le_sum fun e _ => g.price_mul_le p x lo hi hl hu e

/-- Equality requires saturation at the indicated endpoint for every
edge with strictly positive or strictly negative price. -/
theorem sum_price_eq_bound_iff (p : V → R) (x lo hi : E → R)
    (hl : ∀ e, lo e ≤ x e) (hu : ∀ e, x e ≤ hi e) :
    ∑ e, g.price p e * x e = g.bound p lo hi ↔
      (∀ e, 0 < g.price p e → x e = hi e) ∧
      (∀ e, g.price p e < 0 → x e = lo e) := by
  unfold bound
  rw [Finset.sum_eq_sum_iff_of_le (fun e _ => g.price_mul_le p x lo hi hl hu e)]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h
    constructor
    · intro e hp
      exact mul_left_cancel₀ hp.ne' (by simpa [hp.le] using h e)
    · intro e hp
      exact mul_left_cancel₀ hp.ne (by simpa [not_le.mpr hp] using h e)
  · rintro ⟨hpos, hneg⟩ e
    rcases lt_trichotomy (g.price p e) 0 with h | h | h
    · simp [not_le.mpr h, hneg e h]
    · simp [h]
    · simp [h.le, hpos e h]

variable [DecidableEq V] [Fintype V]

theorem net_pair_le_bound (p : V → R) (x lo hi : E → R)
    (hl : ∀ e, lo e ≤ x e) (hu : ∀ e, x e ≤ hi e) :
    ∑ i, p i * g.net x i ≤ g.bound p lo hi := by
  rw [g.pairing]
  exact g.sum_price_le_bound p x lo hi hl hu

theorem net_pair_eq_bound_iff (p : V → R) (x lo hi : E → R)
    (hl : ∀ e, lo e ≤ x e) (hu : ∀ e, x e ≤ hi e) :
    ∑ i, p i * g.net x i = g.bound p lo hi ↔
      (∀ e, 0 < g.price p e → x e = hi e) ∧
      (∀ e, g.price p e < 0 → x e = lo e) := by
  rw [g.pairing, g.sum_price_eq_bound_iff p x lo hi hl hu]

omit [Fintype V] in
theorem transfer_le_bound [Finite V] (p : V → R) (x lo hi : E → R)
    (s t : V) (q : R) (h : g.net x = transfer s t q)
    (hl : ∀ e, lo e ≤ x e) (hu : ∀ e, x e ≤ hi e) :
    (p s - p t) * q ≤ g.bound p lo hi := by
  rw [← g.pairing_of_net x p s t q h]
  exact g.sum_price_le_bound p x lo hi hl hu

omit [Fintype V] in
theorem transfer_eq_bound_iff [Finite V] (p : V → R) (x lo hi : E → R)
    (s t : V) (q : R) (h : g.net x = transfer s t q)
    (hl : ∀ e, lo e ≤ x e) (hu : ∀ e, x e ≤ hi e) :
    (p s - p t) * q = g.bound p lo hi ↔
      (∀ e, 0 < g.price p e → x e = hi e) ∧
      (∀ e, g.price p e < 0 → x e = lo e) := by
  rw [← g.pairing_of_net x p s t q h, g.sum_price_eq_bound_iff p x lo hi hl hu]

end Ordered

section Subset
variable [DecidableEq V]

/-- The potential of a vertex subset, taking value one on the subset. -/
def indicator (S : Finset V) (i : V) : R := if i ∈ S then 1 else 0

@[simp] theorem indicator_of_mem (S : Finset V) (i : V) (h : i ∈ S) :
    indicator S i = (1 : R) := by simp [indicator, h]

@[simp] theorem indicator_of_not_mem (S : Finset V) (i : V) (h : i ∉ S) :
    indicator S i = (0 : R) := by simp [indicator, h]

theorem price_indicator (S : Finset V) (e : E) :
    g.price (indicator S : V → R) e =
      (if g.src e ∈ S ∧ g.dst e ∉ S then 1 else
        if g.src e ∉ S ∧ g.dst e ∈ S then -1 else 0) := by
  by_cases hs : g.src e ∈ S <;> by_cases ht : g.dst e ∈ S <;>
    simp [price, indicator, hs, ht]

variable [Fintype E]

theorem sum_net_eq_sum_price_indicator (S : Finset V) (x : E → R) :
    ∑ i ∈ S, g.net x i = ∑ e, g.price (indicator S) e * x e := by
  rw [g.sum_net]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : g.src e ∈ S <;> by_cases ht : g.dst e ∈ S <;>
    simp [price, indicator, hs, ht]

variable [LinearOrder R] [IsStrictOrderedRing R]

omit [Fintype E] in
@[simp] theorem price_indicator_pos (S : Finset V) (e : E) :
    0 < g.price (indicator S : V → R) e ↔ g.src e ∈ S ∧ g.dst e ∉ S := by
  by_cases hs : g.src e ∈ S <;> by_cases ht : g.dst e ∈ S <;>
    simp [price, indicator, hs, ht]

omit [Fintype E] in
@[simp] theorem price_indicator_neg (S : Finset V) (e : E) :
    g.price (indicator S : V → R) e < 0 ↔ g.src e ∉ S ∧ g.dst e ∈ S := by
  by_cases hs : g.src e ∈ S <;> by_cases ht : g.dst e ∈ S <;>
    simp [price, indicator, hs, ht]

/-- At zero lower endpoints, only edges leaving the subset contribute
to its potential bound. -/
theorem bound_indicator_zero (S : Finset V) (hi : E → R) :
    g.bound (indicator S) (fun _ => 0) hi =
      ∑ e ∈ Finset.univ.filter (fun e => g.src e ∈ S ∧ g.dst e ∉ S), hi e := by
  rw [Finset.sum_filter]
  unfold bound
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : g.src e ∈ S <;> by_cases ht : g.dst e ∈ S <;>
    simp [price, indicator, hs, ht]

theorem sum_net_le_crossing (S : Finset V) (x hi : E → R)
    (hl : ∀ e, 0 ≤ x e) (hu : ∀ e, x e ≤ hi e) :
    ∑ i ∈ S, g.net x i ≤
      ∑ e ∈ Finset.univ.filter (fun e => g.src e ∈ S ∧ g.dst e ∉ S), hi e := by
  rw [g.sum_net_eq_sum_price_indicator, ← g.bound_indicator_zero]
  exact g.sum_price_le_bound _ _ _ _ hl hu

theorem sum_net_eq_crossing_iff (S : Finset V) (x hi : E → R)
    (hl : ∀ e, 0 ≤ x e) (hu : ∀ e, x e ≤ hi e) :
    ∑ i ∈ S, g.net x i =
      ∑ e ∈ Finset.univ.filter (fun e => g.src e ∈ S ∧ g.dst e ∉ S), hi e ↔
      (∀ e, g.src e ∈ S → g.dst e ∉ S → x e = hi e) ∧
      (∀ e, g.src e ∉ S → g.dst e ∈ S → x e = 0) := by
  rw [g.sum_net_eq_sum_price_indicator, ← g.bound_indicator_zero,
    g.sum_price_eq_bound_iff _ _ _ _ hl hu]
  simp only [price_indicator_pos, price_indicator_neg, and_imp]

/-- A subset containing the source but excluding the target bounds the
transferred quantity by the total upper endpoints on its leaving edges. -/
theorem transfer_le_crossing (S : Finset V) (x hi : E → R)
    (s t : V) (q : R) (h : g.net x = transfer s t q)
    (hs : s ∈ S) (ht : t ∉ S)
    (hl : ∀ e, 0 ≤ x e) (hu : ∀ e, x e ≤ hi e) :
    q ≤ ∑ e ∈ Finset.univ.filter (fun e => g.src e ∈ S ∧ g.dst e ∉ S), hi e := by
  have hsum := g.sum_net_le_crossing S x hi hl hu
  rwa [h, sum_transfer, if_pos hs, if_neg ht, sub_zero] at hsum

theorem transfer_eq_crossing_iff (S : Finset V) (x hi : E → R)
    (s t : V) (q : R) (h : g.net x = transfer s t q)
    (hs : s ∈ S) (ht : t ∉ S)
    (hl : ∀ e, 0 ≤ x e) (hu : ∀ e, x e ≤ hi e) :
    q = ∑ e ∈ Finset.univ.filter (fun e => g.src e ∈ S ∧ g.dst e ∉ S), hi e ↔
      (∀ e, g.src e ∈ S → g.dst e ∉ S → x e = hi e) ∧
      (∀ e, g.src e ∉ S → g.dst e ∈ S → x e = 0) := by
  have hsum := g.sum_net_eq_crossing_iff S x hi hl hu
  rwa [h, sum_transfer, if_pos hs, if_neg ht, sub_zero] at hsum

end Subset

end Engine.Incidence
