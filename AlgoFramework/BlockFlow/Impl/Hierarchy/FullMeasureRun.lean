import BlockFlow.Impl.Hierarchy.MeasureRun
import BlockFlow.Impl.Hierarchy.FullLevelMeasure

/-!
# Prefix loop with fully measured eager levels

Every level retains actual local node work in addition to its packing,
label and public setup allowances. The prefix iteration sums these
fees over its exact public level count and reconstructs the final row
family from the returned labels.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level

variable {V : Type} [Inhabited V] {n m : ℕ} {G : Digraph n m}

/-- Measured one-level transition. The vector append includes a
possible copy of the prefix's row-header array as well as the new
original-vertex label vector. -/
def fullMeasuredAdvanceM (inc : Incidence G) (c : Fin m → V) (B r : ℕ)
    (s : PrefixData n) : Method (Level.Ret V) (PrefixData n × ℕ) := do
  let d := refinementDataPlan s
  let Q ← fullMeasuredPublicLevelM (d.value.input inc c) B r
  pure (s.push Q.1, d.cost + d.value.assemblyBill + Q.2 + 4 * n + s.length + 4)

-- Sketch: Erase the measured level, then append exactly its returned
-- original-index labels.
theorem fullMeasuredAdvanceM_value (inc : Incidence G) (c : Fin m → V) (B r : ℕ)
    (s : PrefixData n) : Prod.fst <$> fullMeasuredAdvanceM inc c B r s = advanceM inc c B r s := by
  unfold fullMeasuredAdvanceM advanceM
  rw [← bind_pure_comp, bind_assoc]
  let d := (refinementDataPlan s).value
  change _ = (Level.publicLevelM (d.input inc c) B r >>= fun Q => pure (s.push Q))
  conv_rhs => rw [← fullMeasuredPublicLevelM_value, ← bind_pure_comp, bind_assoc]
  congr 1

/-- Combined prefix and public level structural coefficient. -/
def fullAdvanceStructuralPolynomial (B r : ℕ) : ℕ :=
  prefixLayoutPolynomial B + fullPublicStructuralPolynomial B r

-- Sketch: Every possible returned partition has one label per
-- original vertex. Charge its layout and append, and the measured
-- public driver's structural meter. Their original-size factors
-- fit a common incidence-size envelope.
theorem fullMeasuredAdvanceM_work (inc : Incidence G) (c : Fin m → V) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (s : PrefixData n) (hL : s.length ≤ levelCountBound B) :
    (fullMeasuredAdvanceM inc c B r s).Ensures (fun out =>
      out.1.length = s.length + 1 ∧
      out.2 ≤ fullAdvanceStructuralPolynomial B r * (1 + n + 2 * m)) := by
  unfold fullMeasuredAdvanceM
  rw [Method.ensures_bind]
  let d := refinementDataPlan s
  refine (fullMeasuredPublicLevelM_work (d.value.input inc c) B r hn hm hL d.value.cutLayers.nonempty).weaken ?_
  intro out hout
  apply (Method.ensures_pure _ _).mpr
  refine ⟨s.push_length out.1, ?_⟩
  have hL' := layout_append_le s B hn hL
  change d.cost + d.value.assemblyBill + 4 * n + s.length + 4 ≤
    prefixLayoutPolynomial B * (n + 1) at hL'
  have ha := Nat.mul_le_mul_left (prefixLayoutPolynomial B) (show n + 1 ≤ 1 + n + 2 * m by omega)
  unfold fullAdvanceStructuralPolynomial
  rw [Nat.add_mul]
  change d.cost + d.value.assemblyBill + out.2 + 4 * n + s.length + 4 ≤ _
  omega

/-- Measure the exact finite prefix loop, adding the actual charges
of each transition. -/
def fullMeasuredRun (inc : Incidence G) (c : Fin m → V) (B r : ℕ) :
    ℕ → PrefixData n → Method (Level.Ret V) (PrefixData n × ℕ)
  | 0, s => pure (s, 0)
  | k + 1, s => do
    let first ← fullMeasuredAdvanceM inc c B r s
    let rest ← fullMeasuredRun inc c B r k first.1
    pure (rest.1, first.2 + rest.2)

-- Sketch: Erase the first transition's charge, then erase the
-- induction hypothesis for the continuation.
theorem fullMeasuredRun_value (inc : Incidence G) (c : Fin m → V) (B r : ℕ)
    (k : ℕ) (s : PrefixData n) :
    Prod.fst <$> fullMeasuredRun inc c B r k s = runM inc c B r k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold fullMeasuredRun runM
    rw [← bind_pure_comp, bind_assoc]
    conv_rhs => rw [← fullMeasuredAdvanceM_value, ← bind_pure_comp, bind_assoc]
    apply congrArg (fun f => fullMeasuredAdvanceM inc c B r s >>= f)
    funext out
    simp only [pure_bind]
    rw [bind_assoc]
    simp only [pure_bind]
    rw [bind_pure_comp, ih]

-- Sketch: On every possible transition result the prefix consumes
-- one slot. Sum the local affine allowance over the exact remaining
-- number of levels, keeping the length invariant for continuation.
theorem fullMeasuredRun_work (inc : Incidence G) (c : Fin m → V) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (k : ℕ) (s : PrefixData n)
    (hL : s.length + k ≤ levelCountBound B) :
    (fullMeasuredRun inc c B r k s).Ensures (fun out =>
      out.1.length = s.length + k ∧
      out.2 ≤ k * (fullAdvanceStructuralPolynomial B r * (1 + n + 2 * m))) := by
  let F := fullAdvanceStructuralPolynomial B r * (1 + n + 2 * m)
  induction k generalizing s with
  | zero => exact ⟨by change s.length = s.length + 0; simp, Nat.zero_le _⟩
  | succ k ih =>
    unfold fullMeasuredRun
    rw [Method.ensures_bind]
    refine (fullMeasuredAdvanceM_work inc c B r hn hm s (by omega)).weaken ?_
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
