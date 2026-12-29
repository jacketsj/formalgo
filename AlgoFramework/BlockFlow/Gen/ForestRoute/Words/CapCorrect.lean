import Engine.Library.ForestWords.Cap
import BlockFlow.Gen.ForestRoute.Range

/-! The actual routing cap bounds the absolute residual mass
without a feasibility premise. Each original edge changes two
vertex accumulators, costing at most twice its absolute signed
numerator. The raw nonnegative parts safely bound that magnitude. -/

namespace BlockFlow.Gen.ForestRoute.Words
open Engine Engine.Library Engine.FixedGrid BlockFlow.Gen.BinaryRounding Finset

variable {n m : ℕ}

/-- A single exact residual step increases absolute mass by
at most twice the absolute original edge numerator. -/
-- Sketch: Each of the two indexed writes changes one absolute
-- entry by at most the magnitude of its signed contribution.
theorem residualStep_mass (x : Euler.Input n m) (M : Vector ℤ m) (e : Fin m) (d : Vector ℤ n) :
    absMass (residualStep x M e d)≤absMass d+2*|vectorFn M e| := by
  let u := x.graph.src e
  let v := x.graph.dst e
  let f := vectorFn M e
  let z := d.set u.val (vectorFn d u+f)
  have hz : absMass z≤absMass d+|f| := by
    unfold z
    rw [absMass_set]
    have h := abs_add_le (vectorFn d u) f
    omega
  change absMass (z.set v.val (vectorFn z v-f))≤absMass d+2*|f|
  rw [absMass_set]
  have h := abs_add_le (vectorFn z v) (-f)
  rw [←sub_eq_add_neg,abs_neg] at h
  omega

-- Sketch: Sum the two-incidence absolute mass increase over
-- the actual edge enumeration.
theorem residualFold_mass (x : Euler.Input n m) (M : Vector ℤ m) (es : List (Fin m)) (D : Vector ℤ n) :
    absMass (residualFold x M es D).value≤
      absMass D+2*(es.map (fun e => |vectorFn M e|)).sum := by
  induction es generalizing D with
  | nil => simp [residualFold]
  | cons e es ih =>
    have h := residualStep_mass x M e D
    have h' := ih (residualStep x M e D)
    simp only [residualFold,residualStepPlan,Charged.thenDo_value,Charged.pay_value,
      List.map_cons,List.sum_cons]
    omega

-- Sketch: The finite edge enumeration supplies precisely the
-- mathematical absolute mass of the original numerator table.
theorem residualPlan_mass (x : Euler.Input n m) (M : Vector ℤ m) (D : Vector ℤ n) :
    absMass (residualPlan x M D).value≤absMass D+2*absMass M := by
  have h := residualFold_mass x M (List.finRange m) D
  rw [← List.sum_toFinset _ (List.nodup_finRange m),List.toFinset_finRange] at h
  exact h

-- Sketch: Absolute signed difference cannot exceed the sum of
-- its two natural sign parts.
theorem integer_abs_le_mag (p : Parts) : |integer p|≤(FixedGrid.magnitude p:ℤ) := by
  unfold integer FixedGrid.magnitude
  rw [abs_le]
  omega

/-- The actual raw magnitude scan dominates the mathematical
absolute mass of its represented signed integer vector. -/
-- Sketch: The actual array length and indexed reads enumerate
-- every source coordinate exactly once.
theorem raw_mass_bound {k : ℕ} {A : List Parts} {z : Vector ℤ k} (h : IntVectorRep A z) :
    absMass z≤(ForestWords.Cap.magSum A:ℤ) := by
  have he : A=List.ofFn (fun i : Fin k => Coordinates.read A i.val) := by
    apply Coordinates.ext h.length (by simp)
    funext i
    simp [Coordinates.vector,Coordinates.read,i.isLt]
  unfold ForestWords.Cap.magSum absMass
  conv => rhs; rw [he,List.map_ofFn,List.sum_ofFn,Nat.cast_sum]
  apply sum_le_sum
  intro i _
  change |z[i.val]|≤(FixedGrid.magnitude (Coordinates.read A i.val):ℤ)
  rw [←h.entry i]
  exact integer_abs_le_mag _

/-- The actual capped physical routing is exact for any
represented graph and signed numerator/demand arrays. -/
-- Sketch: Bound both input absolute masses by the actual
-- nonnegative scans and compose the two-incidence residual
-- estimate before doubling its allowance.
theorem actual_cap (x : Euler.Input n m) {A B : List Parts} {M : Vector ℤ m} {D : Vector ℤ n}
    (ha : IntVectorRep A M) (hb : IntVectorRep B D) :
    2*absMass (residualPlan x M D).value≤(ForestWords.Cap.output (A,B):ℤ) := by
  have hm := residualPlan_mass x M D
  have h₁ := raw_mass_bound ha
  have h₂ := raw_mass_bound hb
  unfold ForestWords.Cap.output
  push_cast
  omega

end BlockFlow.Gen.ForestRoute.Words
