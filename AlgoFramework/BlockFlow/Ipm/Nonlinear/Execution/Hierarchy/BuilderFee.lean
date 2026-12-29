import BlockFlow.Impl.Hierarchy.RoundedBuilder
import BlockFlow.Impl.Hierarchy.Work
import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.LevelFee
import BlockFlow.Impl.Hierarchy.RoundedWork

/-!
# All-reply scalar and tape fee with comparison rounding

Every level replaces the former allowance by the same linear
factor in the callback fee. The public prefix length bounds the
number of levels, yielding the same factor for the whole builder.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine Engine.Library BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level BlockFlow.Spec

variable {V : Type} [Inhabited V] {n m : ℕ} {G : Digraph n m}

-- Sketch: The actual represented prefix input has L=s.length. Its
-- uniform public level bound applies on every opaque reply path.
theorem roundedAdvanceM_within_fee (round : ℕ → V → Method (OpRet V) V) (inc : Incidence G) (c : Fin m → V) (B r hCost roundCost : ℕ)
    (hr : ∀ D x, (round D x).Within (opFee hCost) roundCost)
    (hn : n ≤ B) (hm : m ≤ B) (s : PrefixData n) (hL : s.length ≤ levelCountBound B) :
    (roundedAdvanceM round inc c B r s).Within (Level.queryFee hCost) ((roundCost+1)*roundFee B r n m) := by
  let d := (refinementDataPlan s).value
  have h := Level.roundedPublicLevelM_within_uniform_fee (d.input inc c) round B r hCost roundCost hn hm hL hr
  have hb := h.bind (m := 0) (f := fun Q => (pure (s.push Q) : Method (Level.Ret V) (PrefixData n)))
    (fun _ => Method.within_pure _ _)
  rw [Nat.add_zero] at hb
  unfold roundedAdvanceM roundFee
  exact hb

-- Sketch: Induct on the remaining level count. The all-reply length
-- theorem ensures that the continuation's prefix still fits the
-- public level count. Add one full uniform level charge at each step.
theorem roundedHierarchyRunM_within_fee (round : ℕ → V → Method (OpRet V) V) (inc : Incidence G) (c : Fin m → V) (B r hCost roundCost : ℕ)
    (hr : ∀ D x, (round D x).Within (opFee hCost) roundCost)
    (hn : n ≤ B) (hm : m ≤ B) (k : ℕ) (s : PrefixData n)
    (hk : s.length + k ≤ levelCountBound B) :
    (roundedHierarchyRunM round inc c B r k s).Within (Level.queryFee hCost) (k * ((roundCost+1)*roundFee B r n m)) := by
  induction k generalizing s with
  | zero => exact Method.within_pure _ _
  | succ k ih =>
    unfold roundedHierarchyRunM
    have h := roundedAdvanceM_within_fee round inc c B r hCost roundCost hr hn hm s (by omega)
    have hp := roundedAdvanceM_length round inc c B r s
    refine (h.bind_ensures hp (m := k * ((roundCost+1)*roundFee B r n m)) ?_).mono ?_
    · intro t ht
      exact ih t (by omega)
    · exact Nat.le_of_eq (by ring)


-- Sketch: Apply the uniform sequence bound at the singleton start
-- and enlarge the actual step count to the public logarithm.
theorem roundedPrefixM_within_fee (round : ℕ → V → Method (OpRet V) V) (G : Digraph n m) (c : Fin m → V) (B r hCost roundCost : ℕ)
    (hr : ∀ D x, (round D x).Within (opFee hCost) roundCost)
    (hn : n ≤ B) (hm : m ≤ B) :
    (roundedPrefixM round G c B r).Within (Level.queryFee hCost) (3 * logCount B * ((roundCost+1)*roundFee B r n m)) := by
  let k := (hierarchyStepsPlan n m B).value
  have hk := hierarchyStepsPlan_le B n m hn hm
  have hL : (PrefixData.start n).length + k ≤ levelCountBound B := by
    change 1 + k ≤ 1 + 3 * logCount B
    exact Nat.add_le_add_left hk 1
  exact (roundedHierarchyRunM_within_fee round (Incidence.make G) c B r hCost roundCost hr hn hm k (PrefixData.start n) hL).mono
    (Nat.mul_le_mul_right _ hk)


-- Sketch: Final family assembly has no opaque requests. Factor
-- the common original-incidence size from the accumulated level fees.
set_option maxHeartbeats 1000000 in
theorem roundedBuilderM_within_fee (round : ℕ → V → Method (OpRet V) V) (G : Digraph n m) (c : Fin m → V) (B a hCost roundCost : ℕ)
    (hr : ∀ D x, (round D x).Within (opFee hCost) roundCost)
    (hn : n ≤ B) (hm : m ≤ B) :
    (roundedBuilderM round G c B a).Within (Level.queryFee hCost)
      ((roundCost+1)*hierarchyPolynomial B a * (1 + n + 2 * m)) := by
  have h := roundedPrefixM_within_fee round G c B (gameExponent a) hCost roundCost hr hn hm
  have hb := h.bind (m := 0) (f := fun s =>
    (pure (some (refinementDataPlan s).value.family) : Method (Level.Ret V) (Option (BlockFlow.Impl.Sampling.Family n))))
    (fun _ => Method.within_pure _ _)
  have hfee := factor_budget (3 * logCount B) (Level.levelPolynomial B (gameExponent a))
    (1 + n + 2 * m) (by omega)
  unfold roundedBuilderM
  have hbound : 3*logCount B*((roundCost+1)*roundFee B (gameExponent a) n m)+0 ≤
      (roundCost+1)*hierarchyPolynomial B a * (1+n+2*m) := by
    calc
      _ = (roundCost+1)*(3*logCount B*roundFee B (gameExponent a) n m+0) := by ring
      _ ≤ (roundCost+1)*(hierarchyPolynomial B a*(1+n+2*m)) :=
        Nat.mul_le_mul_left _ hfee
      _ = _ := by ring
  exact hb.mono hbound


end BlockFlow.Impl.Hierarchy
