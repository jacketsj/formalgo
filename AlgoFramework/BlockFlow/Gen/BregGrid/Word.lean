import BlockFlow.Gen.BregGrid.Regularizer
import Engine.FixedGridDyadicPlan

/-! Specialize the shared machine theorems to the actual regularizer and
its inverse. The program and its finite encodings are unchanged; output
correctness now includes their mathematical approximation laws. -/

namespace BlockFlow.Gen.BregGrid
open Engine.FixedGrid Engine.FixedGrid.Dyadic Formalgo MachineKit

/-- Forward word output, including perturbed real inputs. -/
def ForwardValid (x : ForwardInput) (p : Parts) : Prop :=
  p = forward x.1 x.2 ∧ canonical p ∧
    (0 < x.1 → |value x.1 p - H (value x.1 x.2)| < 1 / (x.1 : ℝ)) ∧
    ∀ t e : ℝ, 0 < x.1 → |value x.1 x.2 - t| ≤ e →
      |value x.1 p - H t| ≤ 1 / (x.1 : ℝ) + e

def InverseValid (x : InverseInput) (p : Parts) : Prop :=
  p = inverse x.1 x.2.1 x.2.2 ∧ canonical p ∧
    (0 < x.1 → 2 ^ inverseLevel x.1 (magnitude (Engine.FixedGrid.normalize x.2.2)) ≤ x.2.1 →
      value x.1 p = Hinv (value x.1 x.2.2)) ∧
    ∀ y e : ℝ, 0 < x.1 → |value x.1 x.2.2 - H y| ≤ e → e ≤ 1 / 4 →
      2 * (1 + |y|) ≤ (x.2.1 : ℝ) → |value x.1 p - y| ≤ 2 * (1 + |y|) * e

theorem forward_valid (x : ForwardInput) : ForwardValid x (forward x.1 x.2) :=
  ⟨rfl, forward_canonical _ _, fun hS => forward_error hS _,
    fun _ _ hS h => forward_approx hS h⟩

theorem inverse_valid (x : InverseInput) : InverseValid x (inverse x.1 x.2.1 x.2.2) :=
  ⟨rfl, inverse_canonical _ _ _, fun hS hc => inverse_exact hS _ hc,
    fun _ _ hS h he hc => inverse_approx hS h he hc⟩

/-- Real interpretation of the actual TD word RAM forward program. -/
theorem forward_word : ∃ C : Nat,
    (tdWordRAM Portable.wordArithmetic).SolvableWithin (⟨ForwardValid⟩ : IOSpec ForwardInput Parts)
      (fun x => C * Control.total (fun i : ForwardInput =>
        4 * level i.1 (magnitude (Engine.FixedGrid.normalize i.2)) + 9) x) := by
  obtain ⟨C,PC,hPC,alg,hs,ht⟩ := forwardCompiled
  refine ⟨C,PC,hPC,alg,?_,ht⟩
  intro x
  obtain ⟨y,hy,he⟩ := hs x
  refine ⟨y,hy,?_⟩
  change y = forward x.1 x.2 at he
  rw [he]
  exact forward_valid x

/-- Real interpretation of the actual TD word RAM inverse program. Work
is bounded by the cap bit length, even if the input exponent is huge. -/
theorem inverse_word : ∃ C : Nat,
    (tdWordRAM Portable.wordArithmetic).SolvableWithin (⟨InverseValid⟩ : IOSpec InverseInput Parts)
      (fun x => C * Control.total (fun i : InverseInput => 2 * (i.2.1.log2 + 1) + 6) x) := by
  obtain ⟨C,PC,hPC,alg,hs,ht⟩ := inverseCompiled
  refine ⟨C,PC,hPC,alg,?_,ht⟩
  intro x
  obtain ⟨y,hy,he⟩ := hs x
  refine ⟨y,hy,?_⟩
  change y = inverse x.1 x.2.1 x.2.2 at he
  rw [he]
  exact inverse_valid x

end BlockFlow.Gen.BregGrid
