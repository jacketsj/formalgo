import CompilerLab.Work
import Mathlib

open scoped BigOperators
open CompilerLab

namespace Packing

structure LP (m n : ℕ) where
  a : Fin m → Fin n → ℚ
  b : Fin m → ℚ
  c : Fin n → ℚ
  upper : Fin n → ℚ
  aNonneg : ∀ i j, 0 ≤ a i j
  bNonneg : ∀ i, 0 ≤ b i
  cNonneg : ∀ j, 0 ≤ c j
  upperNonneg : ∀ j, 0 ≤ upper j

variable {m n : ℕ}

def value (p : LP m n) (x : Fin n → ℚ) : ℚ :=
  ∑ j, p.c j * x j

def feasible (p : LP m n) (x : Fin n → ℚ) : Prop :=
  (∀ j, 0 ≤ x j ∧ x j ≤ p.upper j) ∧
    ∀ i, (∑ j, p.a i j * x j) ≤ p.b i

def rowCap (p : LP m n) (j : Fin n) (i : Fin m) : ℚ :=
  if p.a i j = 0 then p.upper j else p.b i / p.a i j

def cap (p : LP m n) (j : Fin n) : List (Fin m) → ℚ
  | [] => p.upper j
  | i :: rows => min (rowCap p j i) (cap p j rows)

theorem cap_bounds (p : LP m n) (j : Fin n) (rows : List (Fin m)) :
    0 ≤ cap p j rows ∧ cap p j rows ≤ p.upper j ∧
      ∀ i ∈ rows, cap p j rows ≤ rowCap p j i := by
  induction rows with
  | nil => simp [cap, p.upperNonneg]
  | cons i rows ih =>
    have hr : 0 ≤ rowCap p j i := by
      unfold rowCap
      split
      · exact p.upperNonneg j
      · exact div_nonneg (p.bNonneg i) (p.aNonneg i j)
    refine ⟨le_min hr ih.1, (min_le_right _ _).trans ih.2.1, ?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih.2.2 k hk)

theorem contribution_le (p : LP m n) {x : Fin n → ℚ} (hx : feasible p x)
    (j : Fin n) (rows : List (Fin m)) : x j ≤ cap p j rows := by
  induction rows with
  | nil => exact (hx.1 j).2
  | cons i rows ih =>
    apply le_min _ ih
    unfold rowCap
    split
    · exact (hx.1 j).2
    · rename_i h
      apply (le_div_iff₀ (lt_of_le_of_ne (p.aNonneg i j) (Ne.symm h))).2
      rw [mul_comm]
      exact (Finset.single_le_sum
        (f := fun k => p.a i k * x k)
        (fun k _ => mul_nonneg (p.aNonneg i k) (hx.1 k).1)
        (Finset.mem_univ j)).trans (hx.2 i)

def axis (j : Fin n) (q : ℚ) (k : Fin n) : ℚ :=
  if k = j then q else 0

theorem axis_sum (f : Fin n → ℚ) (j : Fin n) (q : ℚ) :
    (∑ k, f k * axis j q k) = f j * q := by
  simp [axis, mul_ite]

abbrev rows (m : ℕ) : List (Fin m) := List.finRange m

theorem axis_feasible (p : LP m n) (j : Fin n) :
    feasible p (axis j (cap p j (rows m))) := by
  obtain ⟨hn, hu, hr⟩ := cap_bounds p j (rows m)
  constructor
  · intro k
    by_cases h : k = j
    · subst k
      simpa [axis] using And.intro hn hu
    · simpa [axis, h] using p.upperNonneg k
  · intro i
    rw [axis_sum]
    by_cases h : p.a i j = 0
    · simpa [h] using p.bNonneg i
    · have hc := hr i (by simp [rows])
      rw [rowCap, if_neg h] at hc
      rw [mul_comm]
      exact (le_div_iff₀ (lt_of_le_of_ne (p.aNonneg i j) (Ne.symm h))).1 hc

def candidate (p : LP m n) (j : Fin n) : Fin n → ℚ :=
  axis j (cap p j (rows m))

/-- One charge per row visit and one per column visited. Each charge models
a bounded bundle of exact rational operations and index accesses. -/
def choose (p : LP m n) (j : Fin n) (s : (Fin n → ℚ) × ℚ) :
    Job ((Fin n → ℚ) × ℚ) :=
  let q := cap p j (rows m)
  let score := p.c j * q
  ⟨if s.2 < score then (axis j q, score) else s, (rows m).length + 1⟩

def valid (p : LP m n) (s : (Fin n → ℚ) × ℚ) : Prop :=
  feasible p s.1 ∧ s.2 = value p s.1

theorem choose_spec (p : LP m n) (j : Fin n) (s : (Fin n → ℚ) × ℚ)
    (hs : valid p s) :
    (choose p j s).Meets
      (fun t => valid p t ∧ s.2 ≤ t.2 ∧ value p (candidate p j) ≤ t.2)
      ((rows m).length + 1) := by
  have hv : value p (candidate p j) = p.c j * cap p j (rows m) :=
    axis_sum p.c j _
  unfold Job.Meets choose
  dsimp only
  split
  · rename_i h
    exact ⟨⟨⟨axis_feasible p j, hv.symm⟩, le_of_lt h, hv.le⟩, le_rfl⟩
  · rename_i h
    refine ⟨⟨hs, le_rfl, ?_⟩, le_rfl⟩
    rw [hv]
    exact le_of_not_gt h

def scan (p : LP m n) : List (Fin n) → ((Fin n → ℚ) × ℚ) →
    Job ((Fin n → ℚ) × ℚ)
  | [], s => ⟨s, 0⟩
  | j :: js, s => (choose p j s).thenDo (scan p js)

theorem scan_spec (p : LP m n) (js : List (Fin n)) (s : (Fin n → ℚ) × ℚ)
    (hs : valid p s) :
    (scan p js s).Meets
      (fun t => valid p t ∧ s.2 ≤ t.2 ∧
        ∀ j ∈ js, value p (candidate p j) ≤ t.2)
      (js.length * ((rows m).length + 1)) := by
  induction js generalizing s with
  | nil => exact ⟨⟨hs, le_rfl, by simp⟩, Nat.zero_le _⟩
  | cons j js ih =>
    simp only [scan, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (js.length * ((rows m).length + 1))]
    apply Job.seq (choose_spec p j s hs)
    intro t ht
    obtain ⟨⟨hu, htu, hjs⟩, hw⟩ := ih t ht.1
    refine ⟨⟨hu, ht.2.1.trans htu, ?_⟩, hw⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ht.2.2.trans htu
    · exact hjs k hk

def solve (p : LP m n) : Job ((Fin n → ℚ) × ℚ) :=
  scan p (rows n) (fun _ => 0, 0)

/-- A feasible solution with a certified score. Multiplying its score by the
number of columns bounds the objective of every feasible point. -/
theorem solve_spec (p : LP m n) :
    (solve p).Meets
      (fun s => valid p s ∧ ∀ x, feasible p x → value p x ≤ (n : ℚ) * s.2)
      (n * (m + 1)) := by
  have hzero : valid p ((fun _ => 0), 0) :=
    ⟨⟨fun j => ⟨le_rfl, p.upperNonneg j⟩,
       fun i => by simpa using p.bNonneg i⟩, by simp [value]⟩
  obtain ⟨⟨hs, _, hj⟩, hw⟩ := scan_spec p (rows n) _ hzero
  refine ⟨⟨hs, ?_⟩, ?_⟩
  · intro x hx
    calc
      value p x ≤ ∑ _j : Fin n, (solve p).result.2 := by
        apply Finset.sum_le_sum
        intro j _
        have h := hj j (by simp [rows])
        have hv : value p (candidate p j) = p.c j * cap p j (rows m) :=
          axis_sum p.c j _
        rw [hv] at h
        exact (mul_le_mul_of_nonneg_left (contribution_le p hx j _) (p.cNonneg j)).trans h
      _ = (n : ℚ) * (solve p).result.2 := by simp [nsmul_eq_mul]
  · simpa [solve, rows] using hw

end Packing
