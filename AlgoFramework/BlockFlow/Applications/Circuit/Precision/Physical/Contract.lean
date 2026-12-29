import BlockFlow.Applications.Circuit.Precision.Physical.ReverseSource

/-! # Contract for the complete circuit evaluator (§8)

One compiled region accepts runtime tables of arbitrary dimensions.
Its output contains only the value and the signed derivatives. A
separate input lemma must establish that the clamps never change
the represented results. -/
namespace BlockFlow.Applications.Circuit.Precision.Physical

open FloatWords Gen.Curvature MachineKit.Control

abbrev Answer := Words × List SignedWords

/-- The client supplies represented leaves and enough storage for
the forward and output words. The reverse scan uses the adjoint bound W.
The caller can apply finite_service_error without reopening a scan. -/
def Evaluates {run : Static → Answer} (program : VerifiedRegion run) : Prop :=
  ∃ A : ℕ, ∀ {J : ℕ} (b C W : ℕ) (_ : 1 ≤ b) (c : Circuit J)
    (literal : ℝ → Words) (input : Fin J → Words) (x : Fin J → ℝ),
    LeafRep b literal input x → c.SafeAtZero → x ∈ posOrthant →
    ∀ Q : ℕ, 1 ≤ Q → (∀ i : Fin c.size, c.dag.degrees[i.val] ≤ Q) →
    (scale b : ℝ)*((c.formalDegree : ℝ)+2*(c.size : ℝ)*(2/(scale b : ℝ))*Q) ≤ 2^W →
    3*2^W ≤ C →
    (∀ i : Fin c.size, FitsWord C (forwardCounted b literal input c.dag).1[i.val]) →
    let z := finiteService b c literal input
    (∀ j : Fin J, FitsWord C z.gradient[j.val].2) →
    let p := sourceStatic b C c literal input
    run p = (z.cost,z.gradient.toList) ∧
      program.plan.cost p ≤ A * (c.size+J+1) * (b+W+1)

end BlockFlow.Applications.Circuit.Precision.Physical
