import BlockFlow.MaxFlow.DecisionReply
import Engine.Randomized

/-!
# L7: conditional decision law from a strict approximate solution

The solver law may depend on the queried threshold. Its supported
successful results carry the L6 correctness and margin properties;
failure is returned as none. On any supported successful result,
A4b gives a certified reply without introducing additional risk.
The proof-dependent composition uses PMF.bindOnSupport.
-/

namespace BlockFlow.MaxFlow.Input

open BlockFlow.Ipm.Driver Engine
open scoped ENNReal

variable (P : Input)

/-- Strict linear approximate solve contract for a decision threshold. -/
structure ApproxLaw (F : ℕ) (hcap : ∀ e, 0 < P.cap e) (risk : ℝ≥0∞) where
  draw : PMF (Option (ExitResult (P.reduced F hcap)))
  almost : Almost draw
    (fun out => ∃ sol, out = some sol ∧ Solved 1 (1 / 4) sol ∧
      Margin (exitMargin P.decisionScale) sol) risk
  sound : ∀ sol, some sol ∈ draw.support →
    Solved 1 (1 / 4) sol ∧ Margin (exitMargin P.decisionScale) sol

/-- Extract a certified reply from a supported solver outcome. The
soundness proof is available by membership in the law's support. -/
noncomputable def ApproxLaw.reply {F : ℕ} {hcap : ∀ e, 0 < P.cap e} {risk : ℝ≥0∞}
    (approx : P.ApproxLaw F hcap risk) (hF : F ≤ P.capSum)
    (out : Option (ExitResult (P.reduced F hcap))) (ho : out ∈ approx.draw.support) :
    Option (P.DecisionReply F) :=
  match out with
  | none => none
  | some sol =>
    let hsol := approx.sound sol ho
    some (P.solvedReply F hF hcap sol hsol.1 hsol.2)

/-- The conditional threshold decision law. -/
noncomputable def ApproxLaw.decisionLaw {F : ℕ} {hcap : ∀ e, 0 < P.cap e} {risk : ℝ≥0∞}
    (approx : P.ApproxLaw F hcap risk) (hF : F ≤ P.capSum) :
    PMF (Option (P.DecisionReply F)) :=
  approx.draw.bindOnSupport fun out ho => PMF.pure (approx.reply P hF out ho)

/-- The threshold law succeeds with the same failure bound as its L6
provider. Every non-failure reply is certified by its type. -/
-- Sketch: The proof-dependent map has a total extension off the
-- support. Apply Almost.bind to the extension; the continuation
-- succeeds with zero extra risk on supported successful inputs.
theorem ApproxLaw.decisionLaw_almost {F : ℕ} {hcap : ∀ e, 0 < P.cap e} {risk : ℝ≥0∞}
    (approx : P.ApproxLaw F hcap risk) (hF : F ≤ P.capSum) :
    Almost (approx.decisionLaw P hF) (fun out => out ≠ none) risk := by
  classical
  let next := fun out ho => PMF.pure (approx.reply P hF out ho)
  let f := fun out => if ho : out ∈ approx.draw.support then next out ho else PMF.pure none
  have heq : approx.draw.bindOnSupport next = approx.draw.bind f := by
    rw [← PMF.bindOnSupport_eq_bind]
    congr 1
    funext out ho
    dsimp only [f]
    rw [dif_pos ho]
  change Almost (approx.draw.bindOnSupport next) (fun out => out ≠ none) risk
  rw [heq]
  have hnext : ∀ out ∈ approx.draw.support,
      (∃ sol, out = some sol ∧ Solved 1 (1 / 4) sol ∧ Margin (exitMargin P.decisionScale) sol) →
        Almost (f out) (fun out => out ≠ none) 0 := by
    intro out ho hg
    obtain ⟨sol, rfl, _⟩ := hg
    dsimp only [f]
    rw [dif_pos ho]
    simp [next, ApproxLaw.reply, Almost, PMF.toOuterMeasure_pure_apply]
  change Almost (approx.draw >>= f) (fun out => out ≠ none) risk
  simpa using approx.almost.bind hnext

/-- Uniform threshold provider on the search's allowed interval. -/
structure DecisionOracle (risk : ℝ≥0∞) where
  draw : ∀ F : ℕ, F ≤ P.capSum → PMF (Option (P.DecisionReply F))
  almost : ∀ F hF, Almost (draw F hF) (fun out => out ≠ none) risk

/-- Any family of strict approximate-solution laws discharges the
threshold-oracle contract. -/
noncomputable def DecisionOracle.ofApprox {risk : ℝ≥0∞} {hcap : ∀ e, 0 < P.cap e}
    (approx : ∀ F : ℕ, F ≤ P.capSum → P.ApproxLaw F hcap risk) : P.DecisionOracle risk where
  draw F hF := (approx F hF).decisionLaw P hF
  almost F hF := (approx F hF).decisionLaw_almost P hF

end BlockFlow.MaxFlow.Input
