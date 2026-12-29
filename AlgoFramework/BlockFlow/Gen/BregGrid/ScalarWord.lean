import BlockFlow.Gen.BregGrid.BracketRegion

/-! Specialize the checked finite bracket construction and bisection
machine to the actual scalar equation's error and domain contract. -/

namespace BlockFlow.Gen.BregGrid
open Engine.FixedGrid Engine.FixedGrid.Equation Formalgo MachineKit

namespace EquationParams

noncomputable def autoError (p : EquationParams) (x : BracketInput) (e alpha r T : ℝ) : ℝ :=
  p.rootError (bracket x) e T (bracketMargin x) r (p.endpointError x e alpha r)

/-- The computed response satisfies the open-domain and residual
contract using the constructed bracket, with no supplied endpoints. -/
theorem auto_approx {p : EquationParams} {x : BracketInput} {e alpha r T : ℝ}
    (h : p.BracketConditions x e alpha r T) :
    bracketMargin x ≤ 1 + p.h * value x.1 (autoSolve x) ∧
      |value x.1 (autoSolve x)| ≤ T ∧
      |p.phi (value x.1 (autoSolve x))| ≤ p.autoError x e alpha r T := by
  have hregion := bracket_region h
  have hsol := solve_approx hregion
  have hmem : lo (bracket x) ≤ value x.1 (autoSolve x) ∧
    value x.1 (autoSolve x) ≤ hi (bracket x) := ⟨hsol.1,hsol.2.1⟩
  exact ⟨hsol.2.2.1, abs_le.mpr ⟨(abs_le.mp hregion.lo_bound).1.trans hmem.1,
    hmem.2.trans (abs_le.mp hregion.hi_bound).2⟩, hsol.2.2.2⟩

end EquationParams

/-- The actual word kernel always computes the finite source response.
Its analytical premises give a strictly positive denominator and a
quantified residual on the original scalar equation. -/
def ScalarValid (x : BracketInput) (y : Parts) : Prop :=
  y = autoSolve x ∧ ∀ (p : EquationParams) (e alpha r T : ℝ),
    p.BracketConditions x e alpha r T →
      EquationParams.bracketMargin x ≤ 1 + p.h * value x.1 y ∧ |value x.1 y| ≤ T ∧
      |p.phi (value x.1 y)| ≤ p.autoError x e alpha r T

theorem scalar_valid (x : BracketInput) : ScalarValid x (autoSolve x) :=
  ⟨rfl, fun _ _ _ _ _ h => EquationParams.auto_approx h⟩

theorem scalar_word : ∃ C : Nat,
    (tdWordRAM Portable.wordArithmetic).SolvableWithin (⟨ScalarValid⟩ : IOSpec BracketInput Parts)
      (fun x => C * Control.total autoWork x) := by
  obtain ⟨C, PC, hPC, width, prog, scale, hs, ht⟩ := autoCompiled
  refine ⟨C, PC, hPC, width, prog, scale, ?_, ht⟩
  intro x
  obtain ⟨y, hy, he⟩ := hs x
  refine ⟨y, hy, ?_⟩
  change y = autoSolve x at he
  rw [he]
  exact scalar_valid x

end BlockFlow.Gen.BregGrid
