import BlockFlow.Impl.Hierarchy.Run

/-!
# All-reply opaque hierarchy fee

The public hierarchy count is bounded by three copies of the common
size logarithm. Each visited prefix has at most the level-count
number of committed partitions. Hence its actual opaque clustering
method has the uniform polynomial fee from the represented level.
Only the structural layout assembly and the retained public integer
plans are accounted separately.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine Engine.Library BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level

variable {V : Type} [Inhabited V] {n m : ℕ} {G : Digraph n m}

/-- Uniform charge of one public level, including four injections. -/
def roundFee (B r n m : ℕ) : ℕ := 4 + Level.levelPolynomial B r * (1 + n + 2 * m)

-- Sketch: The actual represented prefix input has L=s.length. Its
-- uniform public level bound applies on every opaque reply path.
theorem advanceM_within (inc : Incidence G) (c : Fin m → V) (B r hCost : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (s : PrefixData n) (hL : s.length ≤ levelCountBound B) :
    (advanceM inc c B r s).Within (Level.queryFee hCost) (roundFee B r n m) := by
  let d := (refinementDataPlan s).value
  have h := Level.publicLevelM_within_uniform (d.input inc c) B r hCost hn hm hL
  have hb := h.bind (m := 0) (f := fun Q => (pure (s.push Q) : Method (Level.Ret V) (PrefixData n)))
    (fun _ => Method.within_pure _ _)
  rw [Nat.add_zero] at hb
  unfold advanceM roundFee
  exact hb

-- Sketch: Induct on the remaining level count. The all-reply length
-- theorem ensures that the continuation's prefix still fits the
-- public level count. Add one full uniform level charge at each step.
theorem runM_within (inc : Incidence G) (c : Fin m → V) (B r hCost : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (k : ℕ) (s : PrefixData n)
    (hk : s.length + k ≤ levelCountBound B) :
    (runM inc c B r k s).Within (Level.queryFee hCost) (k * roundFee B r n m) := by
  induction k generalizing s with
  | zero => exact Method.within_pure _ _
  | succ k ih =>
    unfold runM
    have h := advanceM_within inc c B r hCost hn hm s (by omega)
    have hp := advanceM_length inc c B r s
    refine (h.bind_ensures hp (m := k * roundFee B r n m) ?_).mono ?_
    · intro t ht
      exact ih t (by omega)
    · rw [Nat.succ_mul, add_comm]

-- Sketch: The depth ratio contains three public-size factors and
-- one factor two. Its ceiling logarithm is at most 3 logCount.
theorem hierarchyStepsPlan_le (B n m : ℕ) (hn : n ≤ B) (hm : m ≤ B) :
    (hierarchyStepsPlan n m B).value ≤ 3 * logCount B := by
  unfold hierarchyStepsPlan
  rw [ceilLogPlan_value]
  have h := Level.depthRatio_log B n m hn hm
  unfold logCount
  omega

-- Sketch: Apply the uniform sequence bound at the singleton start
-- and enlarge the actual step count to the public logarithm.
theorem prefixM_within (G : Digraph n m) (c : Fin m → V) (B r hCost : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) :
    (prefixM G c B r).Within (Level.queryFee hCost) (3 * logCount B * roundFee B r n m) := by
  let k := (hierarchyStepsPlan n m B).value
  have hk := hierarchyStepsPlan_le B n m hn hm
  have hL : (PrefixData.start n).length + k ≤ levelCountBound B := by
    change 1 + k ≤ 1 + 3 * logCount B
    exact Nat.add_le_add_left hk 1
  exact (runM_within (Incidence.make G) c B r hCost hn hm k (PrefixData.start n) hL).mono
    (Nat.mul_le_mul_right _ hk)

/-- Explicit polynomial coefficient for the complete hierarchy. -/
def hierarchyPolynomial (B a : ℕ) : ℕ :=
  3 * logCount B * (4 + Level.levelPolynomial B (gameExponent a))

-- Sketch: The constant injection charge fits one copy of each
-- original-incidence size unit.
theorem factor_budget (J F w : ℕ) (hw : 1 ≤ w) :
    J * (4 + F * w) + 0 ≤ J * (4 + F) * w := by
  rw [Nat.add_zero, Nat.mul_assoc, Nat.add_mul]
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add_right (by omega) _

-- Sketch: Final family assembly has no opaque requests. Factor
-- the common original-incidence size from the accumulated level fees.
theorem builderM_within (G : Digraph n m) (c : Fin m → V) (B a hCost : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) :
    (builderM G c B a).Within (Level.queryFee hCost)
      (hierarchyPolynomial B a * (1 + n + 2 * m)) := by
  have h := prefixM_within G c B (gameExponent a) hCost hn hm
  have hb := h.bind (m := 0) (f := fun s =>
    (pure (some (refinementDataPlan s).value.family) : Method (Level.Ret V) (Option (BlockFlow.Impl.Sampling.Family n))))
    (fun _ => Method.within_pure _ _)
  have hfee := factor_budget (3 * logCount B) (Level.levelPolynomial B (gameExponent a))
    (1 + n + 2 * m) (by omega)
  unfold builderM
  exact hb.mono hfee

end BlockFlow.Impl.Hierarchy
