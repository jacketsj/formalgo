import BlockFlow.Impl.Hierarchy.LayoutWork
import BlockFlow.Impl.Hierarchy.LevelMeasure
import BlockFlow.Impl.Hierarchy.Work

/-!
# Structural measurement of the complete prefix loop

Retain actual prefix-layout, public setup, represented driver and
label-vector append charges. The measurement observes the pure
structural plans so its added counters do not alter numerical or
random requests. Every successful or unsuccessful reply path appends
exactly one bounded-size frame at the next level.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level

variable {V : Type} [Inhabited V] {n m : ℕ} {G : Digraph n m}

/-- Measured one-level transition. The vector append includes a
possible copy of the prefix's row-header array as well as the new
original-vertex label vector. -/
def measuredAdvanceM (inc : Incidence G) (c : Fin m → V) (B r : ℕ)
    (s : PrefixData n) : Method (Level.Ret V) (PrefixData n × ℕ) := do
  let d := refinementDataPlan s
  let Q ← measuredPublicLevelM (d.value.input inc c) B r
  pure (s.push Q.1, d.cost + d.value.assemblyBill + Q.2 + 4 * n + s.length + 4)

-- Sketch: Erase the measured level, then append exactly its returned
-- original-index labels.
theorem measuredAdvanceM_value (inc : Incidence G) (c : Fin m → V) (B r : ℕ)
    (s : PrefixData n) : Prod.fst <$> measuredAdvanceM inc c B r s = advanceM inc c B r s := by
  unfold measuredAdvanceM advanceM
  rw [← bind_pure_comp, bind_assoc]
  let d := (refinementDataPlan s).value
  change _ = (Level.publicLevelM (d.input inc c) B r >>= fun Q => pure (s.push Q))
  conv_rhs => rw [← measuredPublicLevelM_value, ← bind_pure_comp, bind_assoc]
  congr 1

/-- Public structural coefficient for prefix reconstruction and
the append, even at the largest permitted prefix. -/
def prefixLayoutPolynomial (B : ℕ) : ℕ := 512 * logCount B ^ 2

-- Sketch: The prefix has at most four logarithmic units in length.
-- Substitute that bound into the complete layout fee, and add the
-- new label-vector fill and bounded prefix-header append.
theorem layout_append_le (s : PrefixData n) (B : ℕ) (hn : n ≤ B)
    (hL : s.length ≤ levelCountBound B) :
    layoutBill s + 4 * n + s.length + 4 ≤ prefixLayoutPolynomial B * (n + 1) := by
  let J := logCount B
  have hJ : 1 ≤ J := logCount_pos B
  have hL' : s.length ≤ 4 * J := by
    unfold levelCountBound at hL
    change s.length ≤ 1 + 3 * J at hL
    omega
  have hl : layoutBill s ≤ 480 * J ^ 2 * (n + 1) := calc
    _ ≤ 96 * J * (s.length + 1) * (n + 1) := layoutBill_le s B hn
    _ ≤ 96 * J * (5 * J) * (n + 1) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring
  have hJ2 : J ≤ J ^ 2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left J hJ
  have hJn : n ≤ J ^ 2 * n := by
    have hJ' : 1 ≤ J ^ 2 := Nat.one_le_pow _ _ hJ
    simpa using Nat.mul_le_mul_right n hJ'
  unfold prefixLayoutPolynomial
  change _ ≤ 512 * J ^ 2 * (n + 1)
  rw [show 512 * J ^ 2 * (n + 1) = 512 * (J ^ 2 * (n + 1)) by ring]
  rw [show 480 * J ^ 2 * (n + 1) = 480 * (J ^ 2 * (n + 1)) by ring] at hl
  have hnJ : 4 * n + s.length + 4 ≤ 32 * (J ^ 2 * (n + 1)) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  omega

/-- Combined prefix and public level structural coefficient. -/
def advanceStructuralPolynomial (B r : ℕ) : ℕ :=
  prefixLayoutPolynomial B + publicStructuralPolynomial B r

-- Sketch: Every possible returned partition has one label per
-- original vertex. Charge its layout and append, and the measured
-- public driver's structural meter. Their original-size factors
-- fit a common incidence-size envelope.
theorem measuredAdvanceM_work (inc : Incidence G) (c : Fin m → V) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (s : PrefixData n) (hL : s.length ≤ levelCountBound B) :
    (measuredAdvanceM inc c B r s).Ensures (fun out =>
      out.1.length = s.length + 1 ∧
      out.2 ≤ advanceStructuralPolynomial B r * (1 + n + 2 * m)) := by
  unfold measuredAdvanceM
  rw [Method.ensures_bind]
  let d := refinementDataPlan s
  refine (measuredPublicLevelM_work (d.value.input inc c) B r hn hm hL d.value.cutLayers.nonempty).weaken ?_
  intro out hout
  apply (Method.ensures_pure _ _).mpr
  refine ⟨s.push_length out.1, ?_⟩
  have hL' := layout_append_le s B hn hL
  change d.cost + d.value.assemblyBill + 4 * n + s.length + 4 ≤
    prefixLayoutPolynomial B * (n + 1) at hL'
  have ha := Nat.mul_le_mul_left (prefixLayoutPolynomial B) (show n + 1 ≤ 1 + n + 2 * m by omega)
  unfold advanceStructuralPolynomial
  rw [Nat.add_mul]
  change d.cost + d.value.assemblyBill + out.2 + 4 * n + s.length + 4 ≤ _
  omega

/-- Measure the exact finite prefix loop, adding the actual charges
of each transition. -/
def measuredRun (inc : Incidence G) (c : Fin m → V) (B r : ℕ) :
    ℕ → PrefixData n → Method (Level.Ret V) (PrefixData n × ℕ)
  | 0, s => pure (s, 0)
  | k + 1, s => do
    let first ← measuredAdvanceM inc c B r s
    let rest ← measuredRun inc c B r k first.1
    pure (rest.1, first.2 + rest.2)

-- Sketch: Erase the first transition's charge, then erase the
-- induction hypothesis for the continuation.
theorem measuredRun_value (inc : Incidence G) (c : Fin m → V) (B r : ℕ)
    (k : ℕ) (s : PrefixData n) :
    Prod.fst <$> measuredRun inc c B r k s = runM inc c B r k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold measuredRun runM
    rw [← bind_pure_comp, bind_assoc]
    conv_rhs => rw [← measuredAdvanceM_value, ← bind_pure_comp, bind_assoc]
    apply congrArg (fun f => measuredAdvanceM inc c B r s >>= f)
    funext out
    simp only [pure_bind]
    rw [bind_assoc]
    simp only [pure_bind]
    rw [bind_pure_comp, ih]

-- Sketch: On every possible transition result the prefix consumes
-- one slot. Sum the local affine allowance over the exact remaining
-- number of levels, keeping the length invariant for continuation.
theorem measuredRun_work (inc : Incidence G) (c : Fin m → V) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (k : ℕ) (s : PrefixData n)
    (hL : s.length + k ≤ levelCountBound B) :
    (measuredRun inc c B r k s).Ensures (fun out =>
      out.1.length = s.length + k ∧
      out.2 ≤ k * (advanceStructuralPolynomial B r * (1 + n + 2 * m))) := by
  let F := advanceStructuralPolynomial B r * (1 + n + 2 * m)
  induction k generalizing s with
  | zero => exact ⟨by change s.length = s.length + 0; simp, Nat.zero_le _⟩
  | succ k ih =>
    unfold measuredRun
    rw [Method.ensures_bind]
    refine (measuredAdvanceM_work inc c B r hn hm s (by omega)).weaken ?_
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
