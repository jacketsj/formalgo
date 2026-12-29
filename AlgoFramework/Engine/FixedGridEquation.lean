import Engine.FixedGridDyadicPlan
import Engine.FixedGridRational

/-! A finite evaluator for an odd dyadic regularizer plus a rational
barrier term and a signed right side. The coefficients and the test
point are all represented on the same grid. One dyadic quotient and
one barrier quotient are rounded; all other operations are exact
signed numerator arithmetic. -/

namespace Engine.FixedGrid.Equation

/-- Coefficients in the order `A, B, R, h, rhs`. -/
abbrev Coeffs := Parts × Parts × Parts × Parts × Parts
abbrev EvalInput := Nat × Coeffs × Parts

def fraction (x : EvalInput) : Parts :=
  barrierFraction x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2.1 x.2.2

def rhs (x : EvalInput) : Parts := x.2.1.2.2.2.2

def eval (x : EvalInput) : Parts :=
  sub (add (Dyadic.forward x.1 x.2.2) (fraction x)) (rhs x)

/-- Work accounting uses a log bound on the actual signed argument's
numerator and denominator. It applies to all finite inputs. -/
def evalWork (x : EvalInput) : Nat :=
  4 * (x.2.2.1 + x.2.2.2 + x.1).log2 + 15

private theorem level_le (S : Nat) (p : Parts) :
    Dyadic.level S (magnitude (normalize p)) ≤ (p.1+p.2+S).log2 := by
  have hm := normalize_magnitude p
  have h := Library.ratioLength_le (magnitude (normalize p)+S) S
  have hlog : (magnitude (normalize p)+S).log2 ≤ (p.1+p.2+S).log2 := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.add_le_add_right hm S)
  exact h.trans ((Nat.sub_le _ _).trans hlog)

/-- Prepare the exact denominator once before forming the two products.
The signed quotient is a separate scalar action. -/
def fractionPlan : Algorithm fraction :=
  let init := Algorithm.act (fun x : EvalInput =>
    (x, affineDenom x.1 x.2.1.2.2.2.1 x.2.2))
  let args := init.map (fun z => (z.1.1,
    sub (rawMul z.1.2.1.1 z.2) (scale (z.1.1*z.1.1) z.1.2.1.2.1),
    rawMul z.1.2.1.2.2.1 z.2))
  args.map (fun z => div z.1 z.2.1 z.2.2)

/-- Evaluate H and the exact rational kernel once each, then combine
both signed grid values with the right side. -/
def evalPlan : Algorithm eval :=
  let init := (Dyadic.forwardPlan.first EvalInput).prepare
    (fun x : EvalInput => ((x.1,x.2.2),x))
  let tail := (fractionPlan.first (Parts × Parts)).prepare
    (fun z : Parts × EvalInput => (z.2,z.1,rhs z.2))
  let plan : Algorithm eval := (init.thenDo tail).map
    (fun z => sub (add z.2.1 z.1) z.2.2)
  plan.bound evalWork (by
    intro x
    change 1 + Dyadic.forwardPlan.cost (x.1,x.2.2) + (1 + 3) + 1 ≤ _
    rw [Dyadic.forwardPlan_cost]
    have h := level_le x.1 x.2.2
    change 1 + (4 * Dyadic.level x.1 (magnitude (normalize x.2.2)) + 9) + (1 + 3) + 1 ≤
      4 * (x.2.2.1+x.2.2.2+x.1).log2 + 15
    omega)

@[simp] theorem evalPlan_cost (x : EvalInput) : evalPlan.cost x = evalWork x := rfl

theorem evalSolves : evalPlan.kernel.Solves (fun x y => y = eval x) evalWork := evalPlan.correct

set_option maxHeartbeats 2000000 in
-- The composed scalar actions expand the signed arithmetic providers at publication.
build_word evalCompiled from evalSolves

end Engine.FixedGrid.Equation
