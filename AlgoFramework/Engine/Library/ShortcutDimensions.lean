import Engine.Library.CeilLogAlgorithm
import Engine.Library.ShortcutSeedWords

/-! Public pairing and heap storage dimensions computed by
actual binary logarithm traversals. The mathematical bound
uses the harmonic pairing estimate on n vertices and R
initial occurrences; the reserved heap depth dominates the
sum of the ranks of either two children or one singleton
and a current heap. -/

namespace Engine.Library.ShortcutControlWords

open Engine Engine.Library MachineKit.Control

abbrev DimensionInput := Nat × Nat
abbrev Dimensions := Nat × Nat

def pairBound (x : DimensionInput) : Nat := 2*x.2*(Nat.clog 2 x.1+1)
def heapDepth (x : DimensionInput) : Nat := 2*Nat.clog 2 (x.1+2*pairBound x+1)+2

def dimensions (x : DimensionInput) : Dimensions := (pairBound x,heapDepth x)

def dimensionPlan : Algorithm dimensions :=
  ((((ceilLogAlgorithm.first DimensionInput).prepare (fun x : DimensionInput => (x.1,x))).map
      (fun z => (z.2.1,2*z.2.2*(z.1+1)))).thenDo
    ((ceilLogAlgorithm.first Nat).prepare (fun z : Nat × Nat => (z.1+2*z.2+1,z.2)))).map
      (fun z => (z.2,2*z.1+2))

def dimensionsWork (x : DimensionInput) : Nat := 2*x.1.log2+2*(x.1+2*pairBound x+1).log2+16

-- Sketch: Compute first the harmonic pairing allowance and
-- then the public heap depth. The two logarithm loops and
-- four scalar framing actions give the stated work.
theorem dimensions_cost (x : DimensionInput) : dimensionPlan.cost x ≤ dimensionsWork x := by
  change 1+ceilLogAlgorithm.cost x.1+1+(1+ceilLogAlgorithm.cost (x.1+2*pairBound x+1))+1 ≤ _
  have h₁ := ceilLogAlgorithm_cost x.1
  have h₂ := ceilLogAlgorithm_cost (x.1+2*pairBound x+1)
  unfold dimensionsWork
  omega

-- Sketch: Both log values are below their natural inputs,
-- giving a polynomial envelope for the generic word compiler.
theorem dimensionsWork_poly (x : DimensionInput) : dimensionsWork x ≤ 4*x.1+8*x.2*(x.1+1)+18 := by
  have hn : x.1.log2 ≤ x.1 := Nat.log2_le_self _
  have hc : Nat.clog 2 x.1 ≤ x.1 := Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_two_pow_self (n := x.1)))
  have hp : pairBound x ≤ 2*x.2*(x.1+1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hc 1)
  have hh := Nat.log2_le_self (x.1+2*pairBound x+1)
  unfold dimensionsWork
  rw [show 8*x.2*(x.1+1) = 4*(2*x.2*(x.1+1)) by ring]
  omega

instance : Growth dimensionsWork :=
  Growth.of_le (g := fun x : DimensionInput => 4*x.1+8*x.2*(x.1+1)+18) dimensionsWork_poly

noncomputable def dimensionsTree : InvariantProgram dimensionPlan.kernel := .infer _

set_option maxHeartbeats 12000000 in
-- Execute the two binary logarithm loops and exact public counts.
noncomputable def dimensionsCode := compile_invariant_region(dimensionsTree)

build_word dimensionsCompiled from (Mobile.certificate dimensionsCode (dimensionPlan.correct.bound dimensions_cost))

end Engine.Library.ShortcutControlWords
