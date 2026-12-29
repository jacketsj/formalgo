import Engine.Library.Averaging

/-! Nonnegative affine forms on a finite coordinate set, with compositional
evaluation and the interface to simultaneous affine inequalities. -/

namespace Engine.Library

structure Form (J : Type) where
  base : Nat
  coeff : J → Nat

namespace Form

variable {J K I R : Type}

/-- A form independent of the coordinates. -/
def const (n : Nat) : Form J := ⟨n, fun _ => 0⟩

/-- A coordinate projection. -/
def coord [DecidableEq J] (j : J) : Form J :=
  ⟨0, fun k => if k = j then 1 else 0⟩

instance : Zero (Form J) := ⟨const 0⟩

instance : Add (Form J) :=
  ⟨fun p q => ⟨p.base + q.base, fun j => p.coeff j + q.coeff j⟩⟩

instance : SMul Nat (Form J) :=
  ⟨fun n p => ⟨n * p.base, fun j => n * p.coeff j⟩⟩

/-- The sum of a finite family of forms. -/
def sum [Fintype K] (p : K → Form J) : Form J :=
  ⟨∑ k, (p k).base, fun j => ∑ k, (p k).coeff j⟩

/-- The sum of the coordinates selected by a decidable predicate. -/
def mask (s : J → Prop) [DecidablePred s] : Form J :=
  ⟨0, fun j => if s j then 1 else 0⟩

/-- Retain the constant and only the selected coordinates of a form. -/
def restrict (p : Form J) (s : J → Prop) [DecidablePred s] : Form J :=
  ⟨p.base, fun j => if s j then p.coeff j else 0⟩

variable [Fintype J]

/-- Evaluate a form with a common multiplier on its constant term. -/
def eval [Semiring R] (p : Form J) (d : R) (x : J → R) : R :=
  (p.base : R) * d + ∑ j, (p.coeff j : R) * x j

/-- Evaluation in the numerator domain. -/
abbrev atScale (p : Form J) (d : Nat) (x : J → Nat) : Nat :=
  p.eval d x

/-- Evaluation in any semiring, with no scaling of the constant. -/
abbrev value [Semiring R] (p : Form J) (x : J → R) : R :=
  p.eval 1 x

variable [Semiring R]

@[simp] theorem eval_const (n : Nat) (d : R) (x : J → R) :
    (const n : Form J).eval d x = (n : R) * d := by
  simp [eval, const]

@[simp] theorem eval_zero (d : R) (x : J → R) :
    (0 : Form J).eval d x = 0 := by
  change (const 0 : Form J).eval d x = 0
  simp

@[simp] theorem eval_coord [DecidableEq J] (j : J) (d : R) (x : J → R) :
    (coord j).eval d x = x j := by
  simp [eval, coord, apply_ite]

@[simp] theorem eval_add (p q : Form J) (d : R) (x : J → R) :
    (p + q).eval d x = p.eval d x + q.eval d x := by
  change (((p.base + q.base : Nat) : R) * d +
      ∑ j, ((p.coeff j + q.coeff j : Nat) : R) * x j) = _
  simp only [eval, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  ac_rfl

@[simp] theorem eval_smul (n : Nat) (p : Form J) (d : R) (x : J → R) :
    (n • p).eval d x = (n : R) * p.eval d x := by
  change (((n * p.base : Nat) : R) * d +
      ∑ j, ((n * p.coeff j : Nat) : R) * x j) = _
  simp only [eval, Nat.cast_mul, mul_assoc, mul_add, Finset.mul_sum]

@[simp] theorem eval_sum [Fintype K] (p : K → Form J) (d : R) (x : J → R) :
    (sum p).eval d x = ∑ k, (p k).eval d x := by
  simp only [eval, sum, Nat.cast_sum, Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

@[simp] theorem eval_mask (s : J → Prop) [DecidablePred s] (d : R) (x : J → R) :
    (mask s).eval d x = ∑ j, if s j then x j else 0 := by
  simp [eval, mask, apply_ite, ite_mul]

@[simp] theorem eval_restrict (p : Form J) (s : J → Prop) [DecidablePred s]
    (d : R) (x : J → R) :
    (p.restrict s).eval d x = p.eval d (fun j => if s j then x j else 0) := by
  simp [eval, restrict, apply_ite, ite_mul]

@[simp] theorem eval_ite (s : Prop) [Decidable s] (p q : Form J) (d : R) (x : J → R) :
    (if s then p else q).eval d x =
      if s then p.eval d x else q.eval d x := by
  split <;> rfl

@[simp] theorem cast_atScale (p : Form J) (d : Nat) (x : J → Nat) :
    (p.atScale d x : R) = p.eval (d : R) (fun j => (x j : R)) := by
  simp [eval, Nat.cast_sum]

/-- Evaluating the scaled numerator at denominator one agrees with
evaluation in the comparison semiring. -/
theorem cast_at_one (p : Form J) (x : J → Nat) :
    (p.atScale 1 x : R) = p.value (fun j => (x j : R)) := by
  simpa only [Nat.cast_one] using (cast_atScale (R := R) p 1 x)

/-- Finite families of forms give the two-dimensional affine table. -/
def table (p : I → Form J) : AffineTable I J :=
  ⟨fun i => (p i).base, fun i j => (p i).coeff j⟩

omit [Semiring R] in
@[simp] theorem table_atScale (p : I → Form J) (d : Nat) (x : J → Nat) (i : I) :
    (table p).atScale d x i = (p i).atScale d x := by
  simp [AffineTable.atScale, FinitePairing.mulVec, table, eval, Nat.mul_comm d]

@[simp] theorem table_value (p : I → Form J) (x : J → R) (i : I) :
    (table p).value x i = (p i).value x := by
  simp [AffineTable.value, FinitePairing.mulVec, FinitePairing.liftMatrix, table, eval]

omit [Semiring R] in
theorem atScale_ones (p : Form J) :
    p.atScale 1 (fun _ => 1) = p.base + ∑ j, p.coeff j := by
  simp [eval]

omit [Semiring R] in
@[simp] theorem table_small (p : I → Form J) (B : Nat) :
    Averaging.Small (table p) B ↔ ∀ i, (p i).atScale 1 (fun _ => 1) ≤ B := by
  simp [Averaging.Small, table, FinitePairing.total, atScale_ones]

end Form

namespace Form

variable {I J R : Type} [Fintype I] [Fintype J]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- With positive scale, sufficiently many responses approximate a feasible
family of affine inequalities using bounded integer coordinates. -/
theorem accuracy (p q : I → Form J) (x : J → R)
    (lo : ∀ j, 0 ≤ x j) (hi : ∀ j, x j ≤ 1)
    (fits : ∀ i, (p i).value x ≤ (q i).value x)
    {B T : Nat}
    (hp : ∀ i, (p i).atScale 1 (fun _ => 1) ≤ B)
    (hq : ∀ i, (q i).atScale 1 (fun _ => 1) ≤ B)
    (rate : Fintype.card I * B ^ 2 ≤ T) (positive : 0 < T) :
    let y := Averaging.counts (table p) (table q) T
    0 < T ∧ (∀ j, y j ≤ T) ∧
      (∀ i, (p i).atScale T y ≤ (q i).atScale T y + T) := by
  dsimp
  refine ⟨positive, Averaging.counts_le _ _ _, ?_⟩
  intro i
  simpa using Averaging.accuracy (table p) (table q) x lo hi
    (by simpa using fits) ((table_small p B).mpr hp) ((table_small q B).mpr hq)
    rate i

/-- A concrete positive scale for a family bounded on the all-ones vertex. -/
theorem approximate (p q : I → Form J) (x : J → R)
    (lo : ∀ j, 0 ≤ x j) (hi : ∀ j, x j ≤ 1)
    (fits : ∀ i, (p i).value x ≤ (q i).value x)
    {B : Nat}
    (hp : ∀ i, (p i).atScale 1 (fun _ => 1) ≤ B)
    (hq : ∀ i, (q i).atScale 1 (fun _ => 1) ≤ B) :
    let T := Fintype.card I * B ^ 2 + 1
    let y := Averaging.counts (table p) (table q) T
    0 < T ∧ (∀ j, y j ≤ T) ∧
      (∀ i, (p i).atScale T y ≤ (q i).atScale T y + T) := by
  exact accuracy p q x lo hi fits hp hq (Nat.le_succ _) (Nat.zero_lt_succ _)

end Form
end Engine.Library
