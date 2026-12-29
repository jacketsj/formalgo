import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.CircuitPrecision
import BlockFlow.Applications.Circuit.Precision.Ratio.Region
import BlockFlow.Applications.Circuit.Precision.Ratio.Length
import MachineKit.VerifiedWord

set_option linter.all false

/-! # Evaluating cost circuits directly on rational words

The packet stores a header, rational inputs and gate rows. Each
rational is a pair of numerator parts and a denominator. The program
normalizes these records, evaluates the circuit and computes all
partial derivatives. Its time includes reading the packet. -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Applications Circuit Circuit.Precision FloatWords Gen.Curvature
open Circuit.Precision.Physical Circuit.Precision.Rational
open Engine Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Portable

theorem rationalCircuitOnWords : ∃ C : ℕ, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (p : Packet) (y : Answer) => y = answer p⟩
    (fun p => C * total answerRegion.plan.cost p) :=
  answerRegion.word

/-- The same machine works for all input widths W and precisions b.
R bounds the number of gates and the degree of each gate. The error
in each derivative is weighted by its positive input coordinate. -/
theorem rationalCircuitEvaluation :
    ∃ (time : Packet → ℕ) (K : ℕ),
      (tdWordRAM wordArithmetic).SolvableWithin
        ⟨fun (p : Packet) (y : Answer) => y = answer p⟩ time ∧
      ∀ {J : ℕ} (c : Circuit J) (x : Fin J → ℝ)
        (_ : c.SafeAtZero) (_ : x ∈ posOrthant)
        (R : ℕ) (_ : 1 ≤ R) (_ : c.size ≤ R)
        (_ : ∀ i : Fin c.size, c.dag.degrees[i.val] ≤ R)
        (ε : ℝ) (_ : ε ≤ 1) (b : ℕ) (_ : 1 ≤ b)
        (_ : 512 * (R : ℝ)^4 ≤ ε * 2^b)
        (W : ℕ) (rows : List RatRow) (input : Fin J → SignedRatio.Ratio),
        RowsRep W c.dag rows → (∀ j, SignedRatio.model (input j) = x j) →
        (∀ j, SignedRatio.Fits (input j) W) →
      let p := packet b W R c rows input
      let y := answer p
      (words p).length = 3*J + 6*c.size + 6 ∧
      time p ≤ K * (J+c.size+1) * (b+W+Nat.clog 2 R+1) ∧
      |real b y.1 - c.cost x| ≤ ε * c.cost x ∧
      y.2.length = J ∧
      ∀ j : Fin J, |signedReal b (y.2[j.val]?.getD (0,zeroWord)) - costGrad c.cost x j| *
        x j ≤ ε * c.cost x := by
  obtain ⟨D,hD⟩ := rationalCircuitOnWords
  obtain ⟨A,hA⟩ := answerRegion_cost
  refine ⟨_,D*(4*A+70),hD,?_⟩
  intro J c x hs hx R hr hn hd ε hε b hb hscl W rows input ht hi hw p y
  have hc := hA b R c rows ht input x hi hw hx hs hb hr hn hd
  have htime := total_bound b R c rows ht input A hc
  refine ⟨packet_length b R c rows ht input,?_,?_⟩
  · simpa only [mul_assoc] using Nat.mul_le_mul_left D htime
  obtain ⟨_,hv,hg⟩ := circuitPrecision c x hs hx R hr hn hd ε hε b hb hscl
    _ _ (rounded_rep b input x hi hx)
  dsimp only [y,p]
  rw [answer_exact b R c rows ht input x hi hw hx hs hb hr hn hd]
  refine ⟨hv,by simp,?_⟩
  intro j
  simpa [j.isLt] using hg j

end Formalgo.Algorithms.BlockConvexFlow
