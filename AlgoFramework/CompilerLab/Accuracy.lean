import CompilerLab.Source
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compositional forward error for arithmetic expressions

LLM-generated; not checked by a human.

The inputs carry absolute magnitude and error bounds. Each approximate operation carries
an absolute error bound relative to applying the exact operation to its approximate operands.
The evaluation relation permits an independent choice within that bound at each node.
-/

namespace CompilerLab

/-- An absolute magnitude bound for the exact value and an absolute forward-error radius. -/
structure ErrorBound where
  magnitude : ℝ
  radius : ℝ

/-- Combine the bounds of the operands and the local rounding error. -/
def Arith.errorBound (rounding : Arith → ℝ) (op : Arith) (a b : ErrorBound) : ErrorBound :=
  match op with
  | .add => ⟨a.magnitude + b.magnitude, a.radius + b.radius + rounding .add⟩
  | .mul =>
    ⟨a.magnitude * b.magnitude,
      a.magnitude * b.radius + b.magnitude * a.radius + a.radius * b.radius + rounding .mul⟩

/-- Synthesize the bounds bottom up from the two input bounds. -/
def Term.errorBound (rounding : Arith → ℝ) (left right : ErrorBound) :
    Term Arith → ErrorBound
  | .left => left
  | .right => right
  | .app op a b =>
    op.errorBound rounding (a.errorBound rounding left right) (b.errorBound rounding left right)

/-- Evaluation with a local additive error guarantee at every arithmetic node. -/
inductive ApproxEval (rounding : Arith → ℝ) (x y : ℝ) : Term Arith → ℝ → Prop where
  | left : ApproxEval rounding x y .left x
  | right : ApproxEval rounding x y .right y
  | app {op : Arith} {a b : Term Arith} {u v z : ℝ} :
      ApproxEval rounding x y a u →
      ApproxEval rounding x y b v →
      |z - Arith.eval op u v| ≤ rounding op →
      ApproxEval rounding x y (.app op a b) z

private theorem add_forward_error {a b u v ea eb : ℝ}
    (ha : |u - a| ≤ ea) (hb : |v - b| ≤ eb) :
    |u + v - (a + b)| ≤ ea + eb := by
  have heq : u + v - (a + b) = (u - a) + (v - b) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

private theorem mul_forward_error {a b u v A B ea eb : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hea : |u - a| ≤ ea) (heb : |v - b| ≤ eb) :
    |u * v - a * b| ≤ A * eb + B * ea + ea * eb := by
  have heq : u * v - a * b =
      (a * (v - b) + b * (u - a)) + (u - a) * (v - b) := by ring
  rw [heq]
  calc
    _ ≤ |a * (v - b) + b * (u - a)| + |(u - a) * (v - b)| := abs_add_le _ _
    _ ≤ (|a * (v - b)| + |b * (u - a)|) + |(u - a) * (v - b)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by
      simp only [abs_mul]
      exact add_le_add
        (add_le_add
          (mul_le_mul ha heb (abs_nonneg _) ((abs_nonneg _).trans ha))
          (mul_le_mul hb hea (abs_nonneg _) ((abs_nonneg _).trans hb)))
        (mul_le_mul hea heb (abs_nonneg _) ((abs_nonneg _).trans hea))

private theorem add_local_error {z candidate exactValue error radius : ℝ}
    (hround : |z - candidate| ≤ error) (hprop : |candidate - exactValue| ≤ radius) :
    |z - exactValue| ≤ radius + error := by
  calc
    _ ≤ |z - candidate| + |candidate - exactValue| := abs_sub_le _ _ _
    _ ≤ error + radius := add_le_add hround hprop
    _ = _ := add_comm _ _

private theorem op_errorBound_sound {rounding : Arith → ℝ} {op : Arith}
    {left right : ErrorBound} {a b u v z : ℝ}
    (ha : |a| ≤ left.magnitude ∧ |u - a| ≤ left.radius)
    (hb : |b| ≤ right.magnitude ∧ |v - b| ≤ right.radius)
    (hround : |z - Arith.eval op u v| ≤ rounding op) :
    |Arith.eval op a b| ≤ (op.errorBound rounding left right).magnitude ∧
      |z - Arith.eval op a b| ≤ (op.errorBound rounding left right).radius := by
  cases op with
  | add =>
    exact ⟨(abs_add_le _ _).trans (add_le_add ha.1 hb.1),
      add_local_error hround (add_forward_error ha.2 hb.2)⟩
  | mul =>
    refine ⟨?_, add_local_error hround (mul_forward_error ha.1 hb.1 ha.2 hb.2)⟩
    rw [show Arith.eval .mul a b = a * b from rfl, abs_mul]
    exact mul_le_mul ha.1 hb.1 (abs_nonneg _) ((abs_nonneg _).trans ha.1)

/-- Any evaluation satisfying the local certificates is within the synthesized error radius. -/
theorem ApproxEval.sound {rounding : Arith → ℝ} {left right : ErrorBound} {x y u v z : ℝ}
    {e : Term Arith} (h : ApproxEval rounding u v e z)
    (hx : |x| ≤ left.magnitude ∧ |u - x| ≤ left.radius)
    (hy : |y| ≤ right.magnitude ∧ |v - y| ≤ right.radius) :
    |e.eval Arith.eval x y| ≤ (e.errorBound rounding left right).magnitude ∧
      |z - e.eval Arith.eval x y| ≤ (e.errorBound rounding left right).radius := by
  induction h with
  | left => exact hx
  | right => exact hy
  | app _ _ hround ihA ihB => exact op_errorBound_sound ihA ihB hround

/-- An approximate result above the threshold by more than the radius certifies the comparison. -/
theorem ApproxEval.exact_gt_of_margin {rounding : Arith → ℝ} {left right : ErrorBound}
    {x y u v z threshold : ℝ} {e : Term Arith} (h : ApproxEval rounding u v e z)
    (hx : |x| ≤ left.magnitude ∧ |u - x| ≤ left.radius)
    (hy : |y| ≤ right.magnitude ∧ |v - y| ≤ right.radius)
    (hmargin : threshold + (e.errorBound rounding left right).radius < z) :
    threshold < e.eval Arith.eval x y := by
  have herr := (abs_le.mp (h.sound hx hy).2).2
  linarith only [herr, hmargin]

/-- The energy expression inherits its error certificate from the general theorem. -/
theorem energy_forward_error {rounding : Arith → ℝ} {left right : ErrorBound}
    {x y u v z : ℝ} (h : ApproxEval rounding u v energy z)
    (hx : |x| ≤ left.magnitude ∧ |u - x| ≤ left.radius)
    (hy : |y| ≤ right.magnitude ∧ |v - y| ≤ right.radius) :
    |z - (x * x + y * y)| ≤
      (left.magnitude * left.radius + left.magnitude * left.radius + left.radius * left.radius +
        rounding .mul) +
      (right.magnitude * right.radius + right.magnitude * right.radius +
        right.radius * right.radius + rounding .mul) + rounding .add :=
  (h.sound hx hy).2

end CompilerLab
