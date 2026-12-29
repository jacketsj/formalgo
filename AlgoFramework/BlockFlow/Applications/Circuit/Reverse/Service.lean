import BlockFlow.Applications.Circuit.Reverse.Work

/-! # Cost and gradient service contract

Exact arithmetic supplies the actual circuit value and gradient.
The scalar service method remains open to other providers, with
the separately established structural and query allowance.
-/
namespace BlockFlow.Applications.Circuit.Reverse

open Engine BlockFlow.Spec Gen.Curvature

variable {J : ℕ}

theorem valueGradientM_ensures (c : Circuit J) (hs : c.SafeAtZero) {x : Fin J → ℝ}
    (hx : x ∈ posOrthant) :
    ((valueGradientM c id x).link exact).Ensures (fun r =>
      r.1 = c.cost x ∧ ∀ j : Fin J, r.2[j.val] = costGrad c.cost x j) :=
  (link_exact_iff _ _).mpr (valueGradientM_correct c hs hx)

theorem valueGradientCounted_ensures (c : Circuit J) (hs : c.SafeAtZero) {x : Fin J → ℝ}
    (hx : x ∈ posOrthant) :
    ((valueGradientCountedM c id x).link exact).Ensures (fun z =>
      z.value.1 = c.cost x ∧ ∀ j : Fin J, z.value.2[j.val] = costGrad c.cost x j) := by
  apply (link_exact_iff _ _).mpr
  rw [valueGradientCounted_exact]
  exact valueGradientM_correct c hs hx

end BlockFlow.Applications.Circuit.Reverse
