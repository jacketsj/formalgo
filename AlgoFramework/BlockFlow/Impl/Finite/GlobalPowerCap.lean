import BlockFlow.Impl.Finite.OuterPowerCap
import BlockFlow.Impl.Finite.OuterGraphGuard
import BlockFlow.Impl.Finite.GlobalGraphCap
import BlockFlow.Impl.Services.RationalGraphGridInput

/-! The numerical controller's existing linear cap covers its
local arithmetic. The hierarchy has a larger, polynomial bit
envelope. Expose one public magnitude cap covering both. The
cap is supplied as part of the physical input, so this theorem
does not presume that a single machine word of logarithmic
width could grow to that magnitude from the original graph. -/
namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Approx.Level BlockFlow.Impl.Fair BlockFlow.Impl.Level
open BlockFlow.Impl.Services BlockFlow.Impl.Sampling BlockFlow.Ipm.Driver
open BlockFlow.Impl.Hierarchy

def globalCapBits (a ell g : Nat) :=
  max (outerCapBits a ell g) (graphCapBits a ell g)

theorem graphInputBits_stage {S ell g : Nat} (hS : S ≤ 2^(g*ell)) :
    graphInputBits S ell ≤ graphStageBits ell g := by
  have h := Nat.clog_le_of_le_pow hS
  unfold graphInputBits graphStageBits
  rw [Nat.add_mul]
  omega

theorem graphInputBits_source (ell g : Nat) :
    graphInputBits (2^(g*ell)) ell=graphStageBits ell g := by
  unfold graphInputBits graphStageBits
  rw [Nat.clog_pow 2 _ (by decide),Nat.add_mul]

theorem graphOperandBits_graphCap {S a ell g : Nat} (hS : S ≤ 2^(g*ell)) :
    graphOperandBits ell a (graphInputBits S ell) ≤ graphCapBits a ell g := by
  have h := hierarchyWidth_mono (Online.bound ell) (gameExponent (a+1))
    (graphInputBits_stage hS)
  change graphOperandBits ell a (graphInputBits S ell) ≤
    hierarchyWidthPolynomial (Online.bound ell) (gameExponent (a+1)) (graphStageBits ell g) at h
  unfold graphCapBits graphOperandBits at *
  omega

theorem graphOperandBits_global {S a ell g : Nat} (hS : S ≤ 2^(g*ell)) :
    graphOperandBits ell a (graphInputBits S ell) ≤ globalCapBits a ell g :=
  (graphOperandBits_graphCap hS).trans (le_max_right _ _)

theorem globalCap_numerical {a ell g C : Nat} (hC : 2^(globalCapBits a ell g) ≤ C) :
    2^(outerCapBits a ell g) ≤ C :=
  (Nat.pow_le_pow_right (by decide) (le_max_left _ _)).trans hC

theorem globalCap_graph {S a ell g C : Nat} (hS : S ≤ 2^(g*ell))
    (hC : 2^(globalCapBits a ell g) ≤ C) :
    2^(hierarchyWidthPolynomial (Online.bound ell) (gameExponent (a+1)) (graphInputBits S ell)) ≤ C :=
  (Nat.pow_le_pow_right (by decide) (graphOperandBits_global hS)).trans hC

/-- The checked graph input guard supplies the exact scaled
capacity grid used by the width envelope. -/
theorem guardedGraph_grid {n m J S ell : Nat} (p : PointData n m J)
    (h : (splitGuardPlan p S ell).value=true) :
    0<S ∧ ∀ e, GridBound S (Online.bound ell+1)
      (Method.readVector (rationalScalePlan (fun e => primalRat S (p.splitNum e)) ell).value e) := by
  obtain ⟨hS,hcap⟩ := splitGuardPlan_rational p S ell h
  refine ⟨hS,rationalScale_grid _ _ (splitWeights_denom p.splitNum S) ?_⟩
  intro e
  rw [abs_of_nonneg (by have := (hcap e).1; linarith)]
  exact (hcap e).2

/-- For fixed accuracy and input-grid exponents, the complete
physical magnitude cap has polynomial bit length in ell. -/
theorem globalCapBits_poly (a g : Nat) :
    ∃ C d : Nat, ∀ ell, 1 ≤ ell → globalCapBits a ell g ≤ C*ell^d := by
  obtain ⟨C,d,h⟩ := graphCapBits_poly a g
  let K := outerCapBits a 1 g
  refine ⟨C+K,max d 1,fun ell he => ?_⟩
  have h1 := (h ell he).trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_right he (le_max_left d 1)))
  have h2 : ell ≤ ell^max d 1 := by
    simpa using Nat.pow_le_pow_right he (le_max_right d 1)
  apply max_le
  · rw [outerCapBits_linear]
    unfold K
    exact (Nat.mul_le_mul_left _ h2).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

end BlockFlow.Impl.Finite.Outer
