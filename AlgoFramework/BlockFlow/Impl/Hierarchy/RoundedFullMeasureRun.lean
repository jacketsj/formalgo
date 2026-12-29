import BlockFlow.Impl.Hierarchy.MeasureRun
import BlockFlow.Impl.Hierarchy.RoundedFullLevelMeasure
import BlockFlow.Impl.Hierarchy.RoundedBuilder

/-!
# Prefix loop with fully measured eager levels

Every level retains actual local node work in addition to its packing,
label and public setup allowances. The prefix iteration sums these
fees over its exact public level count and reconstructs the final row
family from the returned labels.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Spec BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level

variable {V : Type} [Inhabited V] {n m : ℕ} {G : Digraph n m}

/-- Measured one-level transition. The vector append includes a
possible copy of the prefix's row-header array as well as the new
original-vertex label vector. -/
def roundedFullMeasuredAdvanceM (round : ℕ → V → Method (OpRet V) V)
    (inc : Incidence G) (c : Fin m → V) (B r : ℕ)
    (s : PrefixData n) : Method (Level.Ret V) (PrefixData n × ℕ) := do
  let d := refinementDataPlan s
  let Q ← roundedFullMeasuredPublicLevelM round (d.value.input inc c) B r
  pure (s.push Q.1, d.cost + d.value.assemblyBill + Q.2 + 4 * n + s.length + 4)

-- Sketch: Erase the measured level, then append exactly its returned
-- original-index labels.
theorem roundedFullMeasuredAdvanceM_value (round : ℕ → V → Method (OpRet V) V)
    (inc : Incidence G) (c : Fin m → V) (B r : ℕ)
    (s : PrefixData n) : Prod.fst <$> roundedFullMeasuredAdvanceM round inc c B r s = roundedAdvanceM round inc c B r s := by
  unfold roundedFullMeasuredAdvanceM roundedAdvanceM
  rw [← bind_pure_comp, bind_assoc]
  let d := (refinementDataPlan s).value
  change _ = (Level.roundedPublicLevelM round (d.input inc c) B r >>= fun Q => pure (s.push Q))
  conv_rhs => rw [← roundedFullMeasuredPublicLevelM_value, ← bind_pure_comp, bind_assoc]
  congr 1

/-- Combined prefix and public level structural coefficient. -/
def roundedFullAdvanceStructuralPolynomial (B r : ℕ) : ℕ :=
  prefixLayoutPolynomial B + roundedFullPublicStructuralPolynomial B r

-- Sketch: Every possible returned partition has one label per
-- original vertex. Charge its layout and append, and the measured
-- public driver's structural meter. Their original-size factors
-- fit a common incidence-size envelope.
theorem roundedFullMeasuredAdvanceM_work (round : ℕ → V → Method (OpRet V) V)
    (inc : Incidence G) (c : Fin m → V) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (s : PrefixData n) (hL : s.length ≤ levelCountBound B) :
    (roundedFullMeasuredAdvanceM round inc c B r s).Ensures (fun out =>
      out.1.length = s.length + 1 ∧
      out.2 ≤ roundedFullAdvanceStructuralPolynomial B r * (1 + n + 2 * m)) := by
  unfold roundedFullMeasuredAdvanceM
  rw [Method.ensures_bind]
  let d := refinementDataPlan s
  refine (roundedFullMeasuredPublicLevelM_work round (d.value.input inc c) B r hn hm hL d.value.cutLayers.nonempty).weaken ?_
  intro out hout
  apply (Method.ensures_pure _ _).mpr
  refine ⟨s.push_length out.1, ?_⟩
  have hL' := layout_append_le s B hn hL
  change d.cost + d.value.assemblyBill + 4 * n + s.length + 4 ≤
    prefixLayoutPolynomial B * (n + 1) at hL'
  have ha := Nat.mul_le_mul_left (prefixLayoutPolynomial B) (show n + 1 ≤ 1 + n + 2 * m by omega)
  unfold roundedFullAdvanceStructuralPolynomial
  rw [Nat.add_mul]
  change d.cost + d.value.assemblyBill + out.2 + 4 * n + s.length + 4 ≤ _
  omega

/-- Measure the exact finite prefix loop, adding the actual charges
of each transition. -/
def roundedFullMeasuredRun (round : ℕ → V → Method (OpRet V) V)
    (inc : Incidence G) (c : Fin m → V) (B r : ℕ) :
    ℕ → PrefixData n → Method (Level.Ret V) (PrefixData n × ℕ)
  | 0, s => pure (s, 0)
  | k + 1, s => do
    let first ← roundedFullMeasuredAdvanceM round inc c B r s
    let rest ← roundedFullMeasuredRun round inc c B r k first.1
    pure (rest.1, first.2 + rest.2)

-- Sketch: Erase the first transition's charge, then erase the
-- induction hypothesis for the continuation.
theorem roundedFullMeasuredRun_value (round : ℕ → V → Method (OpRet V) V)
    (inc : Incidence G) (c : Fin m → V) (B r : ℕ)
    (k : ℕ) (s : PrefixData n) :
    Prod.fst <$> roundedFullMeasuredRun round inc c B r k s = roundedHierarchyRunM round inc c B r k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold roundedFullMeasuredRun roundedHierarchyRunM
    rw [← bind_pure_comp, bind_assoc]
    conv_rhs => rw [← roundedFullMeasuredAdvanceM_value, ← bind_pure_comp, bind_assoc]
    apply congrArg (fun f => roundedFullMeasuredAdvanceM round inc c B r s >>= f)
    funext out
    simp only [pure_bind]
    rw [bind_assoc]
    simp only [pure_bind]
    rw [bind_pure_comp, ih]

-- Sketch: On every possible transition result the prefix consumes
-- one slot. Sum the local affine allowance over the exact remaining
-- number of levels, keeping the length invariant for continuation.
theorem roundedFullMeasuredRun_work (round : ℕ → V → Method (OpRet V) V)
    (inc : Incidence G) (c : Fin m → V) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (k : ℕ) (s : PrefixData n)
    (hL : s.length + k ≤ levelCountBound B) :
    (roundedFullMeasuredRun round inc c B r k s).Ensures (fun out =>
      out.1.length = s.length + k ∧
      out.2 ≤ k * (roundedFullAdvanceStructuralPolynomial B r * (1 + n + 2 * m))) := by
  let F := roundedFullAdvanceStructuralPolynomial B r * (1 + n + 2 * m)
  induction k generalizing s with
  | zero => exact ⟨by change s.length = s.length + 0; simp, Nat.zero_le _⟩
  | succ k ih =>
    unfold roundedFullMeasuredRun
    rw [Method.ensures_bind]
    refine (roundedFullMeasuredAdvanceM_work round inc c B r hn hm s (by omega)).weaken ?_
    intro first hf
    rw [Method.ensures_bind]
    refine (ih first.1 (by omega)).weaken ?_
    intro rest hr
    apply (Method.ensures_pure _ _).mpr
    refine ⟨?_, ?_⟩
    · change rest.1.length = s.length + (k + 1)
      omega
    · change first.2 + rest.2 ≤ (k + 1) * F
      have hf' : first.2 ≤ F := hf.2
      have hr' : rest.2 ≤ k * F := hr.2
      rw [Nat.add_mul, Nat.one_mul]
      exact (Nat.add_le_add hf' hr').trans_eq (by rw [add_comm])

end BlockFlow.Impl.Hierarchy
