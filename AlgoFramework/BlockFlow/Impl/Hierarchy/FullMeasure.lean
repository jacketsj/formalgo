import BlockFlow.Impl.Hierarchy.FullMeasureRun
import BlockFlow.Impl.Hierarchy.BuilderCorrect

/-!
# Complete eager measured hierarchy builder

Account for the complete compact recursion and its actual fair
and game calls on every visited prefix, together with deterministic
layout assembly and public setup. The returned family and opaque
request law agree with the certified original builder.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine Engine.Library BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level

variable {V : Type} [Inhabited V] {n m : ℕ}

/-- Measure the complete builder's structural passes.
The final layout allowance also covers an inverse-index construction,
though the final returned family needs only its row vector. -/
def fullMeasuredBuilderM (G : Digraph n m) (c : Fin m → V) (B a : ℕ) :
    Method (Level.Ret V) (Option (BlockFlow.Impl.Sampling.Family n) × ℕ) := do
  let inc := Incidence.make G
  let steps := hierarchyStepsPlan n m B
  let out ← fullMeasuredRun inc c B (gameExponent a) steps.value (PrefixData.start n)
  let d := refinementDataPlan out.1
  pure (some d.value.family, out.2 + d.cost + d.value.assemblyBill +
    steps.cost + 16 * (1 + n + 2 * m))

-- Sketch: The measured prefix loop projects to the actual loop.
-- Both continuations assemble the same final represented row vector.
theorem fullMeasuredBuilderM_value (G : Digraph n m) (c : Fin m → V) (B a : ℕ) :
    Prod.fst <$> fullMeasuredBuilderM G c B a = builderM G c B a := by
  unfold fullMeasuredBuilderM builderM prefixM
  rw [← bind_pure_comp, bind_assoc]
  change _ = (runM (Incidence.make G) c B (gameExponent a) (hierarchyStepsPlan n m B).value
    (PrefixData.start n) >>= fun s => pure (some (refinementDataPlan s).value.family))
  conv_rhs => rw [← fullMeasuredRun_value, ← bind_pure_comp, bind_assoc]
  congr 1

/-- Explicit polynomial structural coefficient including internal
node work and complete hierarchy assembly. -/
def fullHierarchyStructuralPolynomial (B a : ℕ) : ℕ :=
  3 * logCount B * fullAdvanceStructuralPolynomial B (gameExponent a) +
    prefixLayoutPolynomial B + 6 * logCount B + 21

-- Sketch: The level count bounds the number of measured transitions.
-- The final layout obeys the same prefix bound, and the one-time
-- initialization and step-count plan fit their linear/log charges.
-- Inflate each to the common original-incidence size factor.
theorem fullMeasuredBuilderM_work (G : Digraph n m) (c : Fin m → V) (B a : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) :
    (fullMeasuredBuilderM G c B a).Ensures (fun out =>
      out.2 ≤ fullHierarchyStructuralPolynomial B a * (1 + n + 2 * m)) := by
  let J := logCount B
  let w := 1 + n + 2 * m
  let S := fullAdvanceStructuralPolynomial B (gameExponent a)
  let H := prefixLayoutPolynomial B
  let steps := hierarchyStepsPlan n m B
  have hk : steps.value ≤ 3 * J := hierarchyStepsPlan_le B n m hn hm
  have hL : (PrefixData.start n).length + steps.value ≤ levelCountBound B := by
    change 1 + steps.value ≤ 1 + 3 * J
    omega
  have hsteps : steps.cost ≤ 6 * J + 5 := by
    have h := ceilLogPlan_cost (Level.depthRatio n m B)
    change steps.cost ≤ 2 * Nat.clog 2 (Level.depthRatio n m B) + 5 at h
    have he : steps.value = Nat.clog 2 (Level.depthRatio n m B) := ceilLogPlan_value _
    omega
  unfold fullMeasuredBuilderM
  rw [Method.ensures_bind]
  refine (fullMeasuredRun_work (Incidence.make G) c B (gameExponent a) hn hm steps.value
    (PrefixData.start n) hL).weaken ?_
  intro out hout
  have hOut : out.1.length ≤ levelCountBound B := by
    rw [hout.1]
    exact hL
  have hfin := layout_append_le out.1 B hn hOut
  have hf : layoutBill out.1 ≤ H * w :=
    (show layoutBill out.1 ≤ H * (n + 1) by change _ ≤ H * (n + 1) at hfin; omega).trans
      (Nat.mul_le_mul_left _ (by dsimp [w]; omega))
  have hrun : out.2 ≤ steps.value * (S * w) := hout.2
  have hr : out.2 ≤ (3 * J * S) * w := by
    rw [Nat.mul_assoc]
    exact hrun.trans (Nat.mul_le_mul_right _ hk)
  apply (Method.ensures_pure _ _).mpr
  let d := refinementDataPlan out.1
  change out.2 + d.cost + d.value.assemblyBill + steps.cost + 16 * w ≤ _
  rw [Nat.add_assoc out.2 d.cost d.value.assemblyBill]
  change out.2 + layoutBill out.1 + steps.cost + 16 * w ≤ _
  unfold fullHierarchyStructuralPolynomial
  change _ ≤ (3 * J * S + H + 6 * J + 21) * w
  have hw : 1 ≤ w := by dsimp [w]; omega
  have hj : 6 * J + 5 ≤ (6 * J + 5) * w := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (6 * J + 5) hw
  calc
    _ ≤ (3 * J * S) * w + H * w + (6 * J + 5) * w + 16 * w :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hr hf) (hsteps.trans hj)) le_rfl
    _ = _ := by ring

/-- Executable eager hierarchy service, discarding its structural
meter after the measured computation returns. -/
def eagerBuilderM (G : Digraph n m) (c : Fin m → V) (B a : ℕ) :
    Method (Level.Ret V) (Option (BlockFlow.Impl.Sampling.Family n)) :=
  Prod.fst <$> fullMeasuredBuilderM G c B a

-- Sketch: The fully measured builder has exactly the original
-- opaque result and request tree after discarding the meter.
theorem eagerBuilderM_eq (G : Digraph n m) (c : Fin m → V) (B a : ℕ) :
    eagerBuilderM G c B a = builderM G c B a :=
  fullMeasuredBuilderM_value G c B a

-- Sketch: Use the previously proved exact-linked hierarchy guarantee
-- on the equal opaque method.
theorem eagerBuilderM_reliable : BlockFlow.Impl.Services.Reliable (eagerBuilderM (V := ℝ)) := by
  intro n m G c B a hB hn hm hc hupper
  change Almost ((eagerBuilderM G c B a).interpret Level.provide) _ _
  rw [eagerBuilderM_eq]
  exact builderM_reliable G c B a hB hn hm hc hupper

-- Sketch: Equality of the opaque request tree preserves the
-- uniform scalar and sign-bit allowance on every reply path.
theorem eagerBuilderM_within (G : Digraph n m) (c : Fin m → V) (B a hCost : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) :
    (eagerBuilderM G c B a).Within (Level.queryFee hCost)
      (hierarchyPolynomial B a * (1 + n + 2 * m)) := by
  rw [eagerBuilderM_eq]
  exact builderM_within G c B a hCost hn hm

end BlockFlow.Impl.Hierarchy
