import Applications.Descent
import Engine.OracleLoop

/-! Apply the existing geometric argument to a cut service with arbitrary
private state and amortized pricing. The space can be infinite as a set. -/
namespace Descent
open MeasureTheory EllipsoidCuts FeasibilityTrial Engine

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

abbrev Cut (K : Set E) (a : Chart E) :=
  {e : E // ‖e‖ = 1 ∧ K ∩ region a.point ⊆ retained a.point e} ⊕ PLift (a.center ∈ K)

/-- Only the chart update depends on the choice of coordinates. -/
noncomputable def advance (m : Nat) (a : Chart E) :
    Cut K a → Decision.Reply (Transition m K) (fun b => b.center ∈ K) a
  | .inl e => .inl ⟨update m a e.val, e.val, e.property.1, e.property.2, rfl⟩
  | .inr accepted => .inr accepted

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The solver returns a feasible center, a containing chart and an operation
bound. The service may reuse information across successive cuts. -/
noncomputable def solveWith {State : Type} {d : Provider (Cut K) State}
    (rates : d.Pricing) {L : Nat} (price : ∀ a, rates.fee a ≤ L)
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : Nat} (hdim : Module.finrank ℝ E = p + 1) (hp : 1 ≤ p)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {z : E} (innerBall : Metric.closedBall z r ⊆ K) (outer : K ⊆ Metric.closedBall 0 R) :
    Plan {a : Chart E // a.center ∈ K ∧ K ⊆ region a.point} :=
  Decision.solve (certificate μ hdim hp hr innerBall) (initial_contains hR outer)
    (rates.map (advance (p + 1))) price

end Descent
