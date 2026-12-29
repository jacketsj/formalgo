import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.CircuitMachine
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.CircuitPrecision
import BlockFlow.Applications.Circuit.Precision.Physical.Width.Service

set_option linter.all false

/-! # Accuracy and time of the same compiled circuit evaluator

The input consists of encoded gates and normalized leaf words. E bounds
the absolute binary exponents of the leaves. R bounds the gate count and
every formal degree. The clock includes loading the entire gate table. -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Applications Circuit Circuit.Precision FloatWords Gen.Curvature
open Circuit.Precision.Physical Physical.Width
open Engine Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Portable

theorem circuitEvaluation :
    ∃ (time : Static → ℕ) (K : ℕ),
      (tdWordRAM wordArithmetic).SolvableWithin
        ⟨fun (p : Static) (y : Answer) => y = verifiedEvaluator.run p⟩ time ∧
      ∀ {J : ℕ} (c : Circuit J) (x : Fin J → ℝ)
        (hs : c.SafeAtZero) (hx : x ∈ posOrthant)
        (R : ℕ) (hr : 1 ≤ R) (hn : c.size ≤ R)
        (hd : ∀ i : Fin c.size, c.dag.degrees[i.val] ≤ R)
        (ε : ℝ) (hε : ε ≤ 1) (b : ℕ) (hb : 1 ≤ b)
        (hscl : 512 * (R : ℝ)^4 ≤ ε * 2^b)
        (literal : ℝ → Words) (input : Fin J → Words) (hl : LeafRep b literal input x)
        (E : ℕ), LiteralWidths b E literal c.dag → (∀ j, LeafWidth b E (input j)) →
      let W := b + 2 * Nat.clog 2 R + 3
      let C := cap b W E c.size R
      let p := sourceStatic b C c literal input
      let y := verifiedEvaluator.run p
      time p ≤ K * (c.size+J+1) * (b+W+1) ∧
      C ≤ 2^(capBits b W E c.size R) ∧
      |real b y.1 - c.cost x| ≤ ε * c.cost x ∧
      y.2.length = J ∧
      ∀ j : Fin J, |signedReal b (y.2[j.val]?.getD (0,zeroWord)) - costGrad c.cost x j| *
        x j ≤ ε * c.cost x := by
  obtain ⟨D,hD⟩ := circuitEvaluatorOnWords
  obtain ⟨A,hA⟩ := Physical.Width.service
  refine ⟨_,D*A,hD,?_⟩
  intro J c x hs hx R hr hn hd ε hε b hb hscl literal input hl E hL hi W C p y
  obtain ⟨hc,he,ht⟩ := hA b E hb c literal input x hl hs hx hL hi R hr hn hd
  obtain ⟨_,hv,hg⟩ := circuitPrecision c x hs hx R hr hn hd ε hε b hb hscl literal input hl
  constructor
  · simpa only [mul_assoc] using Nat.mul_le_mul_left D ht
  refine ⟨hc,?_⟩
  dsimp only [y,p,C,W]
  rw [he]
  refine ⟨hv,by simp,?_⟩
  intro j
  simpa [j.isLt] using hg j

end Formalgo.Algorithms.BlockConvexFlow
