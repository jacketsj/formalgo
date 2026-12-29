import BlockFlow.Gen.Selection
import BlockFlow.Spec.Ops
import Engine.Protocol
import Engine.Allowance

/-!
# L1: weighted sampler (PLAN §3B)

Abstract state: a weight vector `w : Fin n → ℝ`. Operations: `load w` (bulk initialization),
`set i x`, `draw u` (the index `k` with `P_k < u ≤ P_{k+1}` for prefix sums `P`), `total`.
`draw` is specified only while all weights are nonnegative.

`select_eq_draw` connects it to the threshold selection used by the solver analysis
(`Gen.Selection.select`): the draw `x : Fin D` selects `drawSpec w ((x + 1) * B / D)`.

Implementation (task L1s): a sum tree, an `Object` over the L0 scalar services, with
`O(log n)` operations per `set`/`draw`, `O(1)` per `total`, `O(n)` per `load`.

Frozen (manager-written, PLAN D11).
-/

namespace BlockFlow.Spec

open Engine Finset

/-- Prefix sum `P_k = Σ_{i < k} w i`. -/
def prefixSum {n : ℕ} (w : Fin n → ℝ) (k : ℕ) : ℝ := ∑ i : Fin n with i.val < k, w i

/-- The index whose interval `(P_k, P_{k+1}]` contains `u`, if any. -/
noncomputable def drawSpec {n : ℕ} (w : Fin n → ℝ) (u : ℝ) : Option (Fin n) :=
  (univ.filter fun k : Fin n => prefixSum w k < u ∧ u ≤ prefixSum w (k + 1)).min

-- Sketch: `select D B w x` is the min of {k | threshold k ≤ x ∧ x < threshold (k+1)} with
-- `threshold k = ⌊D·P_k/B⌋₊`. For P ≥ 0, B > 0: `⌊t⌋₊ ≤ x ↔ t < x + 1` (`Nat.floor_le_iff`-style
-- lemmas, or `Nat.floor_lt` / `Nat.lt_floor_add_one`) and `x < ⌊t⌋₊ ↔ x + 1 ≤ t`
-- (`Nat.le_floor_iff`); divide through by D/B > 0. So the two filters coincide (`Finset.filter_congr`).
/-- **Threshold selection is a sampler draw.** -/
theorem select_eq_draw {n D : ℕ} [NeZero D] {B : ℝ} (hB : 0 < B) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (x : Fin D) :
    Gen.Selection.select D B w x = drawSpec w (((x : ℕ) + 1 : ℝ) * B / D) := by
  have hD : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hP : ∀ k : ℕ, 0 ≤ prefixSum w k := fun k =>
    Finset.sum_nonneg fun i _ => hw i
  have hcond : ∀ k : Fin n,
      (Gen.Selection.threshold D B w k ≤ x.val ∧
        x.val < Gen.Selection.threshold D B w (k + 1)) ↔
      (prefixSum w k < ((x : ℕ) + 1 : ℝ) * B / D ∧
        ((x : ℕ) + 1 : ℝ) * B / D ≤ prefixSum w (k + 1)) := by
    intro k
    have hk : Gen.Selection.threshold D B w k =
        ⌊(D : ℝ) * prefixSum w k / B⌋₊ := by
      simp [Gen.Selection.threshold, prefixSum]
    have hk1 : Gen.Selection.threshold D B w ((k : ℕ) + 1) =
        ⌊(D : ℝ) * prefixSum w ((k : ℕ) + 1) / B⌋₊ := by
      simp [Gen.Selection.threshold, prefixSum]
    have ht0 : 0 ≤ (D : ℝ) * prefixSum w k / B := by
      apply div_nonneg
      · exact mul_nonneg (Nat.cast_nonneg D) (hP k)
      · exact le_of_lt hB
    have ht1 : 0 ≤ (D : ℝ) * prefixSum w ((k : ℕ) + 1) / B := by
      apply div_nonneg
      · exact mul_nonneg (Nat.cast_nonneg D) (hP _)
      · exact le_of_lt hB
    constructor
    · rintro ⟨h1, h2⟩
      rw [hk] at h1
      rw [hk1] at h2
      have h1' : (D : ℝ) * prefixSum w k / B < ((x : ℕ) + 1 : ℝ) := by
        have hlt : ⌊(D : ℝ) * prefixSum w k / B⌋₊ < (x : ℕ) + 1 := by omega
        simpa [Nat.cast_add, Nat.cast_one] using (Nat.floor_lt ht0 (n := (x : ℕ) + 1)).mp hlt
      have h2' : ((x : ℕ) + 1 : ℝ) ≤ (D : ℝ) * prefixSum w ((k : ℕ) + 1) / B := by
        have hle : (x : ℕ) + 1 ≤ ⌊(D : ℝ) * prefixSum w ((k : ℕ) + 1) / B⌋₊ := by omega
        simpa [Nat.cast_add, Nat.cast_one] using (Nat.le_floor_iff ht1).mp hle
      constructor
      · rw [div_lt_iff₀ hB] at h1'
        rw [lt_div_iff₀ hD]
        nlinarith
      · rw [le_div_iff₀ hB] at h2'
        rw [div_le_iff₀ hD]
        nlinarith
    · rintro ⟨h1, h2⟩
      constructor
      · rw [hk, ← Nat.lt_succ_iff]
        apply (Nat.floor_lt ht0 (n := (x : ℕ) + 1)).mpr
        rw [lt_div_iff₀ hD] at h1
        rw [div_lt_iff₀ hB]
        push_cast
        nlinarith
      · rw [hk1, ← Nat.succ_le_iff]
        apply (Nat.le_floor_iff ht1).mpr
        rw [div_le_iff₀ hD] at h2
        rw [le_div_iff₀ hB]
        push_cast at h2 ⊢
        nlinarith
  unfold Gen.Selection.select drawSpec
  have hf : (univ.filter fun k : Fin n =>
      Gen.Selection.threshold D B w k ≤ x.val ∧
        x.val < Gen.Selection.threshold D B w (k + 1)) =
      (univ.filter fun k : Fin n =>
        prefixSum w k < ((x : ℕ) + 1 : ℝ) * B / D ∧
          ((x : ℕ) + 1 : ℝ) * B / D ≤ prefixSum w (k + 1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcond k
  rw [hf]

/-- Sampler requests. -/
inductive SReq (V : Type) (n : ℕ) where
  | load (w : Fin n → V)
  | set (i : Fin n) (x : V)
  | draw (u : V)
  | total

/-- Sampler responses. -/
inductive SResp (V : Type) (n : ℕ) where
  | ack
  | pick (k : Option (Fin n))
  | value (a : V)

/-- The public behavior of the sampler. -/
noncomputable def samplerSpec (n : ℕ) : Protocol (SReq ℝ n) (SResp ℝ n) (Fin n → ℝ) where
  initial := fun _ => 0
  step q w o w' :=
    match q with
    | .load w₀ => o = .ack ∧ w' = w₀
    | .set i x => o = .ack ∧ w' = Function.update w i x
    | .draw u => w' = w ∧ ((∀ i, 0 ≤ w i) → o = .pick (drawSpec w u))
    | .total => w' = w ∧ o = .value (∑ i, w i)

/-- Per-operation price of the sum tree (`L` = number of levels, `⌈log₂ n⌉ + 1`). -/
def samplerFee {V : Type} (n : ℕ) : SReq V n → ℕ
  | .load _ => 4 * n + 4
  | .set _ _ => 4 * (Nat.log 2 n + 2)
  | .draw _ => 4 * (Nat.log 2 n + 2)
  | .total => 1

end BlockFlow.Spec
