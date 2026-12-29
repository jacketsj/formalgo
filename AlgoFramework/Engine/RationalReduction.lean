import Engine.RationalWords
import Engine.Library.BinaryGcd
import Engine.Library.DivisionLoop

/-! Canonical rational reduction as a composition of checked numerical
algorithms. One binary gcd and two stackless quotients suffice. No
unbounded instruction for rational normalization occurs in the kernel. -/

namespace Engine.RationalWords
open Engine.FixedGrid
open Engine.Library

private def gcdInput (x : Words) : Nat × Nat :=
  (magnitude (FixedGrid.normalize x.1), x.2)

private abbrev Quotients := (Nat × Nat) × (Nat × Nat)

private def prepareQuotients (z : Nat × Words) : Quotients × Parts :=
  let p := FixedGrid.normalize z.2.1
  (((magnitude p, z.1), (z.2.2, z.1)), p)

private def answer (z : (Nat × Nat) × Parts) : Words :=
  (if z.2.2 = 0 then (z.1.1, 0) else (0, z.1.1), z.1.2)

private def gcdPlan : Algorithm (fun x : Words => ((gcdInput x).1.gcd x.2, x)) :=
  (BinaryGcd.algorithm.first Words).prepare (fun x => (gcdInput x, x))

private def quotientPlan : Algorithm (fun z : Quotients => (z.1.1 / z.1.2, z.2.1 / z.2.2)) :=
  (DivisionLoop.quotient.first (Nat × Nat)).thenDo (DivisionLoop.quotient.second Nat)

private def positiveReduce (x : Words) : Words :=
  let p := FixedGrid.normalize x.1
  let g := (magnitude p).gcd x.2
  (FixedGrid.trunc g p, x.2 / g)

private def positivePlan : Algorithm positiveReduce :=
  ((gcdPlan.thenDo ((quotientPlan.first Parts).prepare prepareQuotients)).map answer).congr
    (by
      intro x
      have hc := normalize_canonical x.1
      rcases hc with ha | hb
      · by_cases hz : (FixedGrid.normalize x.1).2 = 0
        · simp [positiveReduce, answer, prepareQuotients, gcdInput, ha, hz, magnitude, FixedGrid.trunc]
        · simp [positiveReduce, answer, prepareQuotients, gcdInput, ha, hz, magnitude, FixedGrid.trunc]
      · simp [positiveReduce, answer, prepareQuotients, gcdInput, hb, magnitude, FixedGrid.trunc])

def reducePlan : Algorithm reduce :=
  (Algorithm.branch (fun x : Words => x.2 = 0) (Algorithm.act (fun _ => zero)) positivePlan).congr
    (fun _ => rfl)

/-- The charge is linear in the source operand bit lengths. Bounding the
unnormalized magnitude also covers representations outside the image
of the canonical rational encoding. -/
def reduceWork (x : Words) : Nat :=
  6 * ((x.1.1 + x.1.2).log2 + x.2.log2) + 23

theorem reducePlan_cost (x : Words) : reducePlan.cost x ≤ reduceWork x := by
  have hm : (magnitude (FixedGrid.normalize x.1)).log2 ≤ (x.1.1 + x.1.2).log2 := by
    simpa only [Nat.log2_eq_log_two, magnitude] using Nat.log_mono_right (b := 2) (normalize_magnitude x.1)
  have hn := DivisionLoop.quotient_cost_le (magnitude (FixedGrid.normalize x.1))
    ((magnitude (FixedGrid.normalize x.1)).gcd x.2)
  have hd := DivisionLoop.quotient_cost_le x.2
    ((magnitude (FixedGrid.normalize x.1)).gcd x.2)
  change 1 + max 1 (1 + BinaryGcd.algorithm.cost (gcdInput x) +
    (1 + (DivisionLoop.quotient.cost (magnitude (FixedGrid.normalize x.1),
      (magnitude (FixedGrid.normalize x.1)).gcd x.2) + DivisionLoop.quotient.cost
      (x.2, (magnitude (FixedGrid.normalize x.1)).gcd x.2))) + 1) ≤ _
  change 1 + max 1 (1 + (2 * ((magnitude (FixedGrid.normalize x.1)).log2 + x.2.log2 + 2) + 3) +
    (1 + (DivisionLoop.quotient.cost (magnitude (FixedGrid.normalize x.1),
      (magnitude (FixedGrid.normalize x.1)).gcd x.2) + DivisionLoop.quotient.cost
      (x.2, (magnitude (FixedGrid.normalize x.1)).gcd x.2))) + 1) ≤ _
  unfold reduceWork
  omega

theorem reduceWork_le_bits {x : Words} {w : Nat} (h : SignedRatio.Fits x w) :
    reduceWork x ≤ 12 * w + 23 := by
  have hm := Nat.log_mono_right (b := 2) h.num
  have hd := Nat.log_mono_right (b := 2) h.den
  rw [← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two, Nat.log2_two_pow] at hm hd
  unfold reduceWork
  change (x.1.1 + x.1.2).log2 ≤ w at hm
  omega

/-- Reduction cannot increase either operand magnitude, except for the
unit denominator in the totalized zero-denominator branch. -/
theorem reduce_fits {x : Words} {w : Nat} (h : SignedRatio.Fits x w) :
    SignedRatio.Fits (reduce x) w := by
  unfold reduce
  split
  · exact ⟨by simp [zero, magnitude], Nat.pow_pos (by decide)⟩
  · exact ⟨(trunc_magnitude _ _).trans ((normalize_magnitude _).trans h.num),
      (Nat.div_le_self _ _).trans h.den⟩

end Engine.RationalWords
