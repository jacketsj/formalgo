import Engine.FixedGridTrim
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! Word execution of the bounded fixed-grid trim, with its robust real
contract in the machine result predicate. The test data is entirely finite:
scale, upper load, iteration count and original coefficient and flow numerators. -/

namespace Engine.FixedGridTrim

open GridBracket FixedGridFraction

abbrev Input := Nat × Nat × Nat × List Row

def choose (x : Input) : Nat := chooseIndex x.1 x.2.1 x.2.2.1 x.2.2.2

/-- The word result decodes to a mathematically admissible multiplier;
all assumptions concerning real values and grid precision are explicit. -/
def Valid (x : Input) (r : Nat) : Prop :=
  r = choose x ∧ r ≤ upperIndex x.1 x.2.2.2.length x.2.1 ∧
  ∀ (ps : List ℝ) (ep M z : ℝ),
    0 < x.1 → 0 < z → z ≤ point x.1 x.2.1 →
    point x.1 x.2.1 ≤ (11 / 10 : ℝ) * z →
    List.Forall₂ (RowApprox x.1 ep M) x.2.2.2 ps →
    (x.2.2.2.length : ℝ) * (ep + (1 + M) / x.1) ≤ z / 8 →
    ps.sum ^ 2 / (x.1 : ℝ) ≤ z / 8 →
    ps.sum ^ 2 * ((x.2.2.2.length : ℝ) / z) / 2 ^ x.2.2.1 ≤ z / 8 →
    let lam := point x.1 r
    0 ≤ lam ∧ lam * z ≤ x.2.2.2.length ∧
      (0 < lam → 2 * z ≤ NonnegativeFraction.sum ps lam) ∧
      NonnegativeFraction.sum ps lam ≤ 3 * z

theorem correct : Method.FunctionSolves choose Valid := by
  intro x
  refine ⟨rfl, GridBracket.search_le _ _ _, ?_⟩
  intro ps ep M z hS hz hlo hhi hrows hE hg hd
  exact choose_good x.1 x.2.1 x.2.2.1 hS hz hlo hhi hrows hE hg hd

build_word compiled from correct

end Engine.FixedGridTrim
