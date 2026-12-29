import BlockFlow.Impl.Hierarchy.RoundedBuilder
import BlockFlow.Impl.Hierarchy.Work
import BlockFlow.Impl.Level.RoundedWork

/-!
# All-reply scalar and tape fee of the rounded hierarchy

Replaying the same public hierarchy counts and node depths keeps
the original scalar/tape polynomial envelope. The rounded game
and matching each fit their former request allowances. Integer grid
floor and multiword arithmetic are accounted separately.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine Engine.Library BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level BlockFlow.Spec

variable {V : Type} [Inhabited V] {n m : ℕ} {G : Digraph n m}

-- Sketch: Every possible reply is an actual function on the
-- original vertices, and exactly one vector is appended.
theorem roundedAdvanceM_length (round : ℕ → V → Method (OpRet V) V) (inc : Incidence G) (c : Fin m → V) (B r : ℕ) (s : PrefixData n) :
    (roundedAdvanceM round inc c B r s).Ensures (fun t => t.length = s.length + 1) := by
  unfold roundedAdvanceM
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro Q
  exact s.push_length Q

-- Sketch: Each step appends one frame independently of scalar and
-- random replies. The remaining fuel is therefore the exact count.
theorem roundedHierarchyRunM_length (round : ℕ → V → Method (OpRet V) V) (inc : Incidence G) (c : Fin m → V) (B r : ℕ)
    (k : ℕ) (s : PrefixData n) :
    (roundedHierarchyRunM round inc c B r k s).Ensures (fun t => t.length = s.length + k) := by
  induction k generalizing s with
  | zero => simp [roundedHierarchyRunM]
  | succ k ih =>
    unfold roundedHierarchyRunM
    rw [Method.ensures_bind]
    refine (roundedAdvanceM_length round inc c B r s).weaken fun t ht => ?_
    exact (ih t).weaken fun u hu => by omega


-- Sketch: The actual represented prefix input has L=s.length. Its
-- uniform public level bound applies on every opaque reply path.
theorem roundedAdvanceM_within (round : ℕ → V → Method (OpRet V) V) (inc : Incidence G) (c : Fin m → V) (B r hCost : ℕ)
    (hr : ∀ D x, (round D x).Within (opFee hCost) 0)
    (hn : n ≤ B) (hm : m ≤ B) (s : PrefixData n) (hL : s.length ≤ levelCountBound B) :
    (roundedAdvanceM round inc c B r s).Within (Level.queryFee hCost) (roundFee B r n m) := by
  let d := (refinementDataPlan s).value
  have h := Level.roundedPublicLevelM_within_uniform (d.input inc c) round B r hCost hn hm hL hr
  have hb := h.bind (m := 0) (f := fun Q => (pure (s.push Q) : Method (Level.Ret V) (PrefixData n)))
    (fun _ => Method.within_pure _ _)
  rw [Nat.add_zero] at hb
  unfold roundedAdvanceM roundFee
  exact hb

-- Sketch: Induct on the remaining level count. The all-reply length
-- theorem ensures that the continuation's prefix still fits the
-- public level count. Add one full uniform level charge at each step.
theorem roundedHierarchyRunM_within (round : ℕ → V → Method (OpRet V) V) (inc : Incidence G) (c : Fin m → V) (B r hCost : ℕ)
    (hr : ∀ D x, (round D x).Within (opFee hCost) 0)
    (hn : n ≤ B) (hm : m ≤ B) (k : ℕ) (s : PrefixData n)
    (hk : s.length + k ≤ levelCountBound B) :
    (roundedHierarchyRunM round inc c B r k s).Within (Level.queryFee hCost) (k * roundFee B r n m) := by
  induction k generalizing s with
  | zero => exact Method.within_pure _ _
  | succ k ih =>
    unfold roundedHierarchyRunM
    have h := roundedAdvanceM_within round inc c B r hCost hr hn hm s (by omega)
    have hp := roundedAdvanceM_length round inc c B r s
    refine (h.bind_ensures hp (m := k * roundFee B r n m) ?_).mono ?_
    · intro t ht
      exact ih t (by omega)
    · rw [Nat.succ_mul, add_comm]


-- Sketch: Apply the uniform sequence bound at the singleton start
-- and enlarge the actual step count to the public logarithm.
theorem roundedPrefixM_within (round : ℕ → V → Method (OpRet V) V) (G : Digraph n m) (c : Fin m → V) (B r hCost : ℕ)
    (hr : ∀ D x, (round D x).Within (opFee hCost) 0)
    (hn : n ≤ B) (hm : m ≤ B) :
    (roundedPrefixM round G c B r).Within (Level.queryFee hCost) (3 * logCount B * roundFee B r n m) := by
  let k := (hierarchyStepsPlan n m B).value
  have hk := hierarchyStepsPlan_le B n m hn hm
  have hL : (PrefixData.start n).length + k ≤ levelCountBound B := by
    change 1 + k ≤ 1 + 3 * logCount B
    exact Nat.add_le_add_left hk 1
  exact (roundedHierarchyRunM_within round (Incidence.make G) c B r hCost hr hn hm k (PrefixData.start n) hL).mono
    (Nat.mul_le_mul_right _ hk)


-- Sketch: Final family assembly has no opaque requests. Factor
-- the common original-incidence size from the accumulated level fees.
theorem roundedBuilderM_within (round : ℕ → V → Method (OpRet V) V) (G : Digraph n m) (c : Fin m → V) (B a hCost : ℕ)
    (hr : ∀ D x, (round D x).Within (opFee hCost) 0)
    (hn : n ≤ B) (hm : m ≤ B) :
    (roundedBuilderM round G c B a).Within (Level.queryFee hCost)
      (hierarchyPolynomial B a * (1 + n + 2 * m)) := by
  have h := roundedPrefixM_within round G c B (gameExponent a) hCost hr hn hm
  have hb := h.bind (m := 0) (f := fun s =>
    (pure (some (refinementDataPlan s).value.family) : Method (Level.Ret V) (Option (BlockFlow.Impl.Sampling.Family n))))
    (fun _ => Method.within_pure _ _)
  have hfee := factor_budget (3 * logCount B) (Level.levelPolynomial B (gameExponent a))
    (1 + n + 2 * m) (by omega)
  unfold roundedBuilderM
  exact hb.mono hfee


end BlockFlow.Impl.Hierarchy
